From Candidate Require Import ProofBatch0004 ProofBatch0000 ProofBatch0006 ProofBatch0119 ProofBatch0155 ProofBatch0005 ProofBatch0003 ProofBatch0002 ProofBatch0007 ProofBatch0001 ProofBatch0010 ProofBatch0013 ProofBatch0012 ProofBatch0014 ProofBatch0011 ProofBatch0009 ProofBatch0035 ProofBatch0083 ProofBatch0018 ProofBatch0015 ProofBatch0077 ProofBatch0019 ProofBatch0154 ProofBatch0017 ProofBatch0120 ProofBatch0021 ProofBatch0020 ProofBatch0028 ProofBatch0067 ProofBatch0045 ProofBatch0041 ProofBatch0044 ProofBatch0043 ProofBatch0023 ProofBatch0046 ProofBatch0034 ProofBatch0039 ProofBatch0063 ProofBatch0061 ProofBatch0022 ProofBatch0060 ProofBatch0056 ProofBatch0066 ProofBatch0065 ProofBatch0053 ProofBatch0054 ProofBatch0026 ProofBatch0037 ProofBatch0058 ProofBatch0024 ProofBatch0080 ProofBatch0095 ProofBatch0036 ProofBatch0091 ProofBatch0055 ProofBatch0029 ProofBatch0047 ProofBatch0040 ProofBatch0057 ProofBatch0146 ProofBatch0071 ProofBatch0051 ProofBatch0025 ProofBatch0074 ProofBatch0087 ProofBatch0145 ProofBatch0068 ProofBatch0042 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0085 ProofBatch0073 ProofBatch0059 ProofBatch0064 ProofBatch0086 ProofBatch0072 ProofBatch0082 ProofBatch0094 ProofBatch0096 ProofBatch0106 ProofBatch0113 ProofBatch0090 ProofBatch0078 ProofBatch0084 ProofBatch0092 ProofBatch0093 ProofBatch0008 ProofBatch0081 ProofBatch0033 ProofBatch0062 ProofBatch0052 ProofBatch0049 ProofBatch0038 ProofBatch0032 ProofBatch0050 ProofBatch0101 ProofBatch0100 ProofBatch0121 ProofBatch0108 ProofBatch0102 ProofBatch0122 ProofBatch0123 ProofBatch0125 ProofBatch0129 ProofBatch0138 ProofBatch0069 ProofBatch0089 ProofBatch0124 ProofBatch0098 ProofBatch0139 ProofBatch0126 ProofBatch0140 ProofBatch0142 ProofBatch0128 ProofBatch0133 ProofBatch0116 ProofBatch0132 ProofBatch0097 ProofBatch0076 ProofBatch0030 ProofBatch0031 ProofBatch0070 ProofBatch0079 ProofBatch0075 ProofBatch0127 ProofBatch0107 ProofBatch0088 ProofBatch0099 ProofBatch0134 ProofBatch0118 ProofBatch0143 ProofBatch0144 ProofBatch0112 ProofBatch0104 ProofBatch0105 ProofBatch0114 ProofBatch0115 ProofBatch0135 ProofBatch0130 ProofBatch0103 ProofBatch0131 ProofBatch0110 ProofBatch0111 ProofBatch0117.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Lia ZArith List NArith Relations.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.compiler.backend Require wordLang.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
Module QmX.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbn Qao QN QT Qa8 Qbx Qds QeC Qv8 Qhc Qfo QmY Qkw QbA.
Open Scope N_scope.
  Definition YoX:YoP:=YkVV YkXx.
Definition Ykdb(m:mlstring ->option N)f n:bool:=match m(strlit f)with Some k=>k=?n|None=>false end.
Lemma YHQ {F}:@Ydq F(YaI YoX).
Proof. exact(YkVX _(YkY2 F)). Qed.
Lemma Ykdc {F} m f p n:@Ydq F(YaI m) ->option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit f))=Some p ->Ykdb(YaI m)f n=true ->@Yb1 F YA p n.
Proof.
intros E D Q;unfold Ykdb in Q;destruct(YaI m(strlit f))as[k|]eqn:L;[|discriminate Q];apply N.eqb_eq in Q;subst k.
destruct(FLOOKUP Yi(strlit f))as[[ps[b sh]]|]eqn:T;[|discriminate D];injection D as<-;exact(E _ _ _ _ _ T L).
Qed.
Definition Ykdd:N:=8762041851617.
Lemma recover_checked:Ykdb(YaI YoX) "secp256k1_recover" Ykdd=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  End QmX.
Module QwT.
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
Import Qbe Qap Qam Qa7 Qum Qab QbS.
Import QbA Qao Qay QbM Qa8 QJ QQ Qbc FrameIterationWork QaF QfQ QN QT QaP Qf0 Qvx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Ykde {A} (a b:A):Some a=Some b ->a=b.
Proof. congruence. Qed.
Definition Ykdf(table:mlstring->option N) (v:N):option N:=match Ygr(n2w v:word 64)dispatcher with|Some(c,Some p)=>Yix c(Yda table p) |Some(c,None)=>Some c|None=>None end.
Definition Ykdg:list N:=Eval vm_compute in List.map N.of_nat(List.seq 0 256).
Definition listed(skip:list N)v:=List.existsb(N.eqb v)skip.
Fixpoint most_leaf table skip(vs:list N):option N:=match vs with| []=>Some 0|v::rest=>if listed skip v then most_leaf table skip rest else YyZ N.max(Ykdf table v) (most_leaf table skip rest)end.
Definition round_quote table skip:=YyZ N.max(Yix 31(Yda table Ybo)) (Yix 139(most_leaf table skip Ykdg)).
Lemma Ykdh(b:word 8):List.In(w2n b)Ykdg.
Proof.
pose proof(w2n_lt b)as L;change(dimword 8)with 256 in L.
change Ykdg with(List.map N.of_nat(List.seq 0 256));apply List.in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply List.in_seq;lia.
Qed.
  Definition YvB {F} (s t:state 64 F) (b:word 8)j:Prop:=exists pc,eval s(Ybc(strlit "ev")0)=Some pc/\eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ source_work YA dispatcher(Ya2(Ybp(YaZ s)pc) (w2w b))=Some j.
  Lemma Ykdi {F} f body(s z:state 64 F)r j:mapped s ->FLOOKUP Yi f=Some([],(body,One)) ->evaluate(Ykv f,s)=(r,z) ->r<>Some TimeOut ->source_work YA(Ykv f)s=Some j ->exists r' u h,evaluate(body,set_locals FEMPTY(dec_clock s))=(r',u) /\r'<>Some TimeOut/\ source_work YA body(set_locals FEMPTY(dec_clock s))=Some h/\j<=4+h.
Proof.
intros M Fn E Nt W;unfold Ykv in E,W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W;cbn[extra.OPT_MMAP]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E,W;cbn[evaluate_body extra.OPT_MMAP]in E,W.
rewrite(proj1 M),(Yx4 _ _ Fn)in E,W.
destruct(clock s=?0)eqn:C in E,W;[injection E as<- _;contradiction|].
rewrite !fix_clock_evaluate in E,W.
destruct(evaluate(body,set_locals FEMPTY(dec_clock s)))as[r' u]eqn:B.
destruct(Yaz YA body(set_locals FEMPTY(dec_clock s)))as(h&H).
exists r',u,h;split;[reflexivity|split;[intros ->;injection E as<- _;contradiction|split;[exact H|]]].
rewrite H in W.
assert(Ret:YA(panLang.Return(Const(n2w 0)):prog 64)<=2)by(vm_compute;discriminate).
destruct r' as[[| | | |v|tag ex|evt]|];try destruct(negb _);cbn beta iota in W;first[assert(1+(1+(h+0))=j)by exact(Ykde _ _ W);lia|assert(1+((1+(h+0))+(YA(panLang.Return(Const(n2w 0)):prog 64)+0))=j)by exact(Ykde _ _ W);lia].
Qed.
End QwT.
Module QjS.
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
Import Qbe Qap Qa7 Qum Qab Qay Qj3 QbM Qbc QaP Qf0 QN QT Qa8 Qbx.
Import FrameIterationWork QJ Qpq.
Import Qds QeC Qv8 Qhc Qfo QmP QmY Qkw QmX QwT QbA Qcl Qcn Qfl.
Open Scope N_scope.
  Definition Ykdj:list mlstring:=List.map strlit[
"op_blobbasefee";"destroy_account";"modify_state_commit";"increment_nonce";"move_ether";"set_code";"create_finish";"run_precompile";"frame_prologue";"frame_start";"ws_storage_trie";"ws_get_storage";"get_storage";"op_sload";"get_storage_original";"op_sstore";"start_child";"generic_create";"op_create";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_create2";"op_staticcall";"op_selfdestruct";"incorporate_child_on_success";"rollback_child_access";"op_dispatch";"finish_child";"frame_epilogue"].
Definition dispatch_name:mlstring:=strlit "op_dispatch".
Definition Ykdk:list rng:=[(0,83);(84,84);(85,85);(86,239);(240,240);(241,241);(242,242);(243,243);(244,244);(245,245);(246,253);(254,2^64-1)].
Definition Ykdl(P:list(mlstring*N))f:=List.existsb(fun a=>Ydc f(fst a))P.
Definition Yea:=all_loops trial_text YoX sharp_rows 40.
Definition Ykdm(P:list(mlstring*N)) (w:YoP)f:YoP:=if Ykdl P f then w else if Ydc f dispatch_name then match YkUk(known w sharp_rows)Yea 40(strlit "op") (Yh guestFn_op_dispatch)Ykdk with Some n=>w|+ (f,n)|None=>w end else YkUl Yea sharp_rows 40 w f.
Definition YBM(P:list(mlstring*N)):YoP:=List.fold_left(fun m a=>m|+ (fst a,snd a))P YoX.
Definition YbL P:YoP:=List.fold_left(Ykdm P)Ykdj(YBM P).
Definition round_price P:option N:=Yda(YaI(YbL P))YR.
Definition YaW {F} root(start:state 64 F) (a:mlstring*N):Prop:=forall ps p sh,FLOOKUP Yi(fst a)=Some(ps,(p,sh)) ->YbZ root start p(snd a).
Lemma Ykdn:covers 0 Ykdk=true. Proof. reflexivity. Qed.
Lemma YQB:FLOOKUP Yi dispatch_name=Some([(strlit "op",One)],(Yh guestFn_op_dispatch,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykdo a b:Ydc a b=true ->a=b.
Proof. intro H;destruct(Yc8 a b)as[E|E];[exact E|discriminate H]. Qed.
Lemma put_given {F} root(start:state 64 F)m a:Yhi root start(YaI m) ->YaW root start a ->Yhi root start(YaI(m|+ (fst a,snd a))).
Proof.
intros E G f ps p sh n D Q;unfold YaI in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[<-|Dif];[injection Q as<-;exact(G _ _ _ D)|exact(E _ _ _ _ _ D Q)].
Qed.
Definition insideb(a:rng)n:bool:=andb(fst a<=?n) (n<=?snd a).
Lemma Ykdp a n:insideb a n=true ->inside a n.
Proof. intro H;apply andb_true_iff in H as[A B];apply N.leb_le in A;apply N.leb_le in B;apply inside_of;split;assumption. Qed.
Local Opaque evaluate Yi source_work YaI YkXx sharp_rows YkVV.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma Ykdq:YkUh Yea F.
Proof. exact(all_loops_ok F _ 40 _ _(trial_text_ok F)YHQ(YSl F)). Qed.
Lemma YMa P:List.Forall(YaW root start)P ->Yhi root start(YaI(YBM P)).
Proof.
unfold YBM;assert(E:Yhi root start(YaI YoX))by(intros f ps p sh n D Q;apply Ydr;exact(YHQ _ _ _ _ _ D Q)).
revert E;generalize YoX as m;induction P as[|a r IH];intros m E G;[exact E|inversion G as[|? ? Ga Gr];subst;cbn[List.fold_left]].
exact(IH _(put_given root start m a E Ga)Gr).
Qed.
Lemma YPk P w f:Yhi root start(YaI w) ->Yhi root start(YaI(Ykdm P w f)).
Proof.
intro E;unfold Ykdm;destruct(Ykdl P f);[exact E|];destruct(Ydc f dispatch_name)eqn:N0.
- apply Ykdo in N0;subst f;destruct(YkUk _ _ _ _ _ _)as[n|]eqn:Q;[|exact E].
refine(YXE root start w _ _ _ _ n E YQB _).
exact(split_body root start YoX Yea YHQ Ykdq sharp_rows w 40 _ _ _ n(YSl F)E Ykdn Q).
- exact(YkUn root start YoX Yea YHQ Ykdq sharp_rows 40 w f(YSl F)E).
Qed.
Theorem YDH P:List.Forall(YaW root start)P ->Yhi root start(YaI(YbL P)).
Proof.
intro G;unfold YbL;apply(YkUm(Ykdm P) (fun w=>Yhi root start(YaI w)) (fun w f=>YPk P w f)).
exact(YMa P G).
Qed.
Theorem Ykdr P n:List.Forall(YaW root start)P ->round_price P=Some n ->YbZ root start YR n.
Proof. intros G Q;exact(YMu root start _ _(YDH P G)_ _(YSG _)Q). Qed.
  Definition split_quote P skip(rs:list rng):option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))Ykdg then match Yda(YaI(YbL P))Ybo,YkUk(known(YbL P)sharp_rows)Yea 40(strlit "op")dispatcher rs with|Some f,Some m=>Some(N.max(31+f) (139+m))|_,_=>None end else None.
Definition Ykds P skip(rs:list rng):option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))Ykdg then option_map(N.add 139) (YkUk(known(YbL P)sharp_rows)Yea 40(strlit "op")dispatcher rs)else None.
    End Round.
  Definition Ykdt(P:list(mlstring*N)):Prop:=covered_starts(fun _ _ s0 k=>List.Forall(YaW QG.entry_call(set_clock k s0))P).
Theorem covered_table P:Ykdt P ->covered_starts(fun _ _ s0 k=>Yhi QG.entry_call(set_clock k s0) (YaI(YbL P))).
Proof. exact(Ya8 _ _(fun _ _ s0 k G=>YDH QG.entry_call(set_clock k s0)P G)). Qed.
End QjS.
Module QdKn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qbl QJ Qak Qa5i Qa5j QU QT Qa8 Qbx Qay QbM.
Open Scope N_scope.
Definition YZK:=Yh guestFn_set_delegation.
Definition Ykdu:=panLang.Load One(increment(strlit "te") (n2w 152)).
Definition Ykdv:prog 64:=Seq YMS(panLang.Return(Const(n2w 0))).
Definition Ykdw:=Dec(strlit "n")One Ykdu(Dec(strlit "i")One(Const(n2w 0))Ykdv).
Definition Ykdx:=before_mark(Yaeu "n")YZK.
Definition prefix_cap:=39813036929749800234788689338144580399483.
Example prefix_price:Yda(YaI Yaur)Ykdx=Some prefix_cap.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YZK YAf YMS evaluate source_work YaI Yaur.
End QdKn.
Module QW0.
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
Import QT.
Open Scope N_scope.
Import Qay Qbx FrameIterationWork QJ QbM.
Import Qa5i Qa5j QdKn QaM.
Local Opaque YAf YMS evaluate source_work Yaur YaI.
Definition count_reads {F} root(start:state 64 F)n:=forall site count,reached root start Ykdw site ->eval site Ykdu=Some(ValWord count) ->w2n count<=n.
Definition no_loop(_:exp 64) (_:prog 64):option N:=None.
End QW0.
Module QEk.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qa8 Qbx Qds QeC Qv8 Qhc Qfo QmY Qkw QmX QbA.
Open Scope N_scope.
  Definition Ykdy:list order:=[Do(Row 40 "u256_byte_length" [top]);Do(Sink 300 "u256_to_be_min");Do(Sink 300 "rlp_put_u256");Do(Sink 300 "recover_authority");Do(Sink 300 "get_code");Do(Sink 300 "get_pre_state_account");Do(Sink 300 "is_valid_delegation");Do(Sink 300 "validate_authorization_checks");Do(Sink 300 "account_exists")].
Definition Ykdz:list string:=["u256_to_be_min";"rlp_put_u256";"recover_authority";"get_code";"get_pre_state_account";"is_valid_delegation";"validate_authorization_checks";"account_exists"].
Definition signed:state2:=List.fold_left(YkVp trial_text)Ykdy(YoX,sharp_rows).
Definition Yke0:list N:=Eval vm_compute in List.map(fun f=>match YaI(fst signed) (strlit f)with Some n=>n|None=>0 end)Ykdz.
Definition Yke1:list(mlstring*N):=List.combine(List.map strlit Ykdz)Yke0.
Lemma Yke2:List.forallb(YkXy(YaI(fst signed)))Yke1=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Ykdy YoX sharp_rows.
Lemma Yke3 F:good F signed.
Proof. unfold signed;apply(YkVr F _ _ _(trial_text_ok F));split;[exact YHQ|exact(YSl F)]. Qed.
Theorem Yke4 F:List.Forall(@YN9 F)Yke1.
Proof.
pose proof(proj1(Yke3 F))as Env;apply List.Forall_forall;intros a Ia;pose proof(proj1(List.forallb_forall _ _)Yke2 a Ia)as C;unfold YkXy in C.
destruct(YaI(fst signed) (fst a))as[n|]eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(Env _ _ _ _ _ D Q).
Qed.
Definition Yke5:YoP:=List.fold_left(fun m a=>m|+ (fst a,snd a))Yke1 YoX.
Local Opaque YaI.
Theorem Yke6 F:@Ydq F(YaI Yke5).
Proof.
unfold Yke5;pose proof(@YHQ F)as E;revert E;generalize YoX as m;generalize(Yke4 F);generalize Yke1 as l.
induction l as[|a l IH];intros G m E;[exact E|inversion G as[|? ? Ga Gl];subst;cbn[List.fold_left]].
apply(IH Gl);destruct a as[f n];exact(YsB _ _ _ E Ga).
Qed.
  End QEk.
Module Qxm.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QcQ QbA.
Import SourceSemantics.
Import Qfj.
Import Qay.
Import string.
Import mlstring.
Import Ast.
Import Qay QT.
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
Import Qay Qbx QbA FrameIterationWork QJ Qak QbM.
Import Qa5i Qa5j QdKn QaM QU QkT Qfj QW0 Qds QeC Qhc Qfo QmY Q7h Qkw QmX QEk QjS Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
  Local Opaque evaluate source_work.
Local Lemma signed_auth_guard {F} (s:state 64 F)i n w:Ya s(strlit "i")i ->Ya s(strlit "n")n ->eval s(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord w) ->w<>n2w 0 ->YeS i<YeS n.
Proof.
intros I N;cbn[eval];rewrite I,N;cbn[word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs i)(Zs n));intros[= <-]NZ;[pose proof(signed_index_Z i);pose proof(signed_index_Z n);lia|contradiction].
Qed.
  Definition counted_price item n:=5+2+1+4+(4+item)*N.min n(Qfj.Yko 120)+2.
Local Opaque YAf YMS evaluate source_work Yaur YaI.
Definition item_mark item n(p:prog 64):=if Yaeu "n" p then Some(counted_price item n)else None.
  Definition Yke7(m:YoP):YoP:=List.fold_left(fun m a=>m|+ (fst a,snd a))Yke1 m.
Definition Yke8 P:=Yke7(YbL P).
Definition Yke9 P:option N:=match cost(known(Yke8 P)sharp_rows)Yea 40 YAf[]with Some o=>Some(rc o)|None=>None end.
Definition YkeA P n:option N:=match Yke9 P with None=>None|Some item=>region_quote(item_mark item n)no_loop(YaI(Yke8 P))YZK end.
Local Opaque YoX sharp_rows Yea Yi.
Lemma YkeB {F} root(start:state 64 F)m:Yhi root start(YaI m) ->Yhi root start(YaI(Yke7 m)).
Proof.
unfold Yke7;generalize(Yke4 F);generalize Yke1 as l;intros l G;revert m;induction l as[|a l IH];intros m E;[exact E|inversion G as[|? ? Ga Gl];subst;cbn[List.fold_left]].
apply(IH Gl);refine(put_given root start m a E _);intros ps p sh D;apply Ydr;exact(Ga ps p sh D).
Qed.
  End Qxm.
Module Q6L.
Import QCY.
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
Import QaN5 Qaw Qcy Qa3.
Import Qfy QaH QeG Qa2 QQ QG QT QN QJ Qah Qgr Qb6 QafS QEl Q6O QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qar0.
Local Opaque YcAb baselineSubmission YYf.
Import QDK.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qap QaG QaH QJ Qa3 QaP Qcs Qf9 QkE.
Open Scope N_scope.
Open Scope N_scope.
Import Qa3 QaP QaG Qcs Qap Qbp QaX QJ QkE QcJG Qcl QxJ Qcn QpE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QQ QJ Qac QaN6 QaY Qjj Qbv QaQ.
Import QZ QbM Qap QpE QcU Qfu Qac2 Qat Qa2y Qab Qac4 Qa9 QEl Qd2b Qad Qay Qao Qfl.
Open Scope N_scope.
  Theorem YkeC:covered_starts(fun _ _ s0 k=>Yd6H(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 YkLD)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv beta.
set(start:=set_clock k s0)in*.
assert(Roots:YdYT start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydz2 input ctxt s0 k D Roots Next)as Records.
destruct(YhsN input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(YdxP input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdQQ(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ).
}
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yfa start M(Yaa _ _ _ D)(Yfb _(proj1 M)Sites))as[U0 P0].
destruct(YcDl QG.entry_call start 0 1 ltac:(lia)U0 P0)as(U1&P1).
assert(Frame:forall fin child,reached QG.entry_call start Qcs.finish_body fin ->QaG.YF fin child ->Qap.YH child).
{ intros fin child At Ev;destruct(YgNe input ctxt s0 k 0 fin D Zero Records U1 P1 At(N.le_0_l _))as(actual&rec&E&_&Fr&_).
unfold QaG.YF in Ev,E;rewrite Ev in E;injection E as<-;exact Fr.
}
pose proof(YgNg input ctxt s0 k D Sites Frame(fun fin At=>YhsO input ctxt s0 k 0 fin D Records U1 P1 At(N.le_0_l _))Zero)as Rollback.
exact Rollback.
Qed.
Lemma YkeD {F}(s:state 64 F)hp r:YaT s hp r ->w2n(load_table(memory s)(Yo r)24)<=2^27.
Proof.
intros((_&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_) &_).
destruct Layout as((A1&A2&A3) &_&_&Pc&_&_&_&_&_& (_&Cell) &_).
assert(E:load_table(memory s)(Yo r)24=pos)by(unfold load_table,Yl in*;rewrite Cell;reflexivity).
rewrite E;change(w2n Yy)with 2965299200 in A3||(let v:=eval vm_compute in(w2n Yy)in change(w2n Yy)with v in A3).
change(2^27)with 134217728;lia.
Qed.
Definition YkeE:N:=2^48.
Definition cut_rows_price size:=match Y2E size(2^27)with Some n=>n|None=>0 end.
Lemma YkeF:(Y2E 20(2^27)=Some(cut_rows_price 20) /\cut_rows_price 20<=YkeE) /\ Y2E 52(2^27)=Some(cut_rows_price 52) /\cut_rows_price 52<=YkeE.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma YkeG size a b x y:a<=b ->Y2E size a=Some x ->Y2E size b=Some y ->x<=y.
Proof.
intros L;unfold Y2E;destruct(YaZu _ _)as[p|];[|intro E;discriminate E].
intros E1 E2;change(Some(15+(7+(27+p))*a)=Some x)in E1;change(Some(15+(7+(27+p))*b)=Some y)in E2.
assert(X:x=15+(7+(27+p))*a)by congruence;assert(Y:y=15+(7+(27+p))*b)by congruence;rewrite X,Y.
apply(proj1(N.add_le_mono_l _ _ _));apply N.mul_le_mono_l;exact L.
Qed.
Lemma YkeH {F}(s:state 64 F)hp r saved:mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "n")saved ->YaT s hp r ->Yaw r=20 \/Yaw r=52 ->QbT.Ybq s(Yh guestFn_htab_truncate)YkeE.
Proof.
intros M T N Row Size.
assert(Fit:Yaw r+32<dimword 64)by(destruct Size as[-> | ->];vm_compute;reflexivity).
set(d:=w2n(load_table(memory s)(Yo r)24)-w2n saved).
assert(L:d<=2^27)by(pose proof(YkeD s hp r Row);unfold d;lia).
destruct YkeF as((Q1&B1) &Q2&B2).
assert(Q:exists bound,Y2E(Yaw r)d=Some bound/\bound<=YkeE).
{ destruct Size as[-> | ->].
- destruct(Y2E 20 d)as[x|]eqn:X;[exists x;split;[reflexivity|pose proof(YkeG _ _ _ _ _ L X Q1);lia]|].
exfalso;unfold Y2E in X,Q1;destruct(YaZu _ _);discriminate.
- destruct(Y2E 52 d)as[x|]eqn:X;[exists x;split;[reflexivity|pose proof(YkeG _ _ _ _ _ L X Q2);lia]|].
exfalso;unfold Y2E in X,Q2;destruct(YaZu _ _);discriminate. }
destruct Q as(bound&Q&Le);intros x t k E Ok W.
pose proof(Yd6C s hp r saved bound M T N Row Fit Q x t k E Ok W);lia.
Qed.
Theorem YkeI {F}(start:state 64 F):mapped start ->Yd6H start ->YbZ QG.entry_call start(Yh guestFn_htab_truncate)YkeE.
Proof.
intros Map Rows en x t k At _ E Ok W.
destruct(YcQ9 start en(proj1 Map)At)as(caller&child&ti&ni&Prefix&Here&Ch&_&_&Mem&T&N).
pose proof(path_mapped _ _ _ _ Map At)as Men.
destruct(Yjgq _ _ _ _ At)as(Da&Be);destruct(Yjgq _ _ _ _ Here)as(Da1&Be1).
assert(R:exists hp r,Yo r=load_table(memory caller)child ti/\YaT caller hp r/\(Yaw r=20 \/Yaw r=52)).
{ destruct Prefix as[(-> & -> &Site)|(-> & -> &s&Site&A)].
- destruct(Rows caller child Site Ch)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
exists hp,account;auto.
- assert(C:Ya s(strlit "child")child)by(unfold Ya in*;rewrite(Yil _ _ _ _ A)in Ch;exact Ch).
destruct(Rows s child Site C)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
pose proof(path_mapped _ _ _ _ Map Site)as M.
destruct(Yaz YA(YQd 168 264)s)as(j&J).
destruct(Yd6G s caller child 168 264 hp account 8234 j M C Ac AR ltac:(rewrite A20;reflexivity)ltac:(rewrite A20;vm_compute;reflexivity)A J)as(Loc&AM&Write&AC).
pose proof(Yd5y s caller hp account storage SR Away(proj1(evaluate_invariants _ _ _ _ A))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))Write)as SM.
assert(Slot:load_table(memory caller)child 176=load_table(memory s)child 176)by(unfold load_table;f_equal;exact(Write _ Outside)).
exists hp,storage;rewrite Slot;auto. }
destruct R as(hp&r&Addr&Row&Size).
refine(YkeH en hp r(load_table(memory caller)child ni)Men _ N _ Size x t k E Ok W).
- rewrite Addr;exact T.
- exact(Yh6 caller en hp r Mem(eq_trans Da(eq_sym Da1))(eq_trans Be(eq_sym Be1))Row).
Qed.
Theorem YkeJ:YjL(Yh guestFn_htab_truncate)YkeE.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 YkeC)).
intros input ctxt s0 k(D&Rows);unfold start_setup in D;refine(YkeI _ _ Rows).
exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
Qed.
End Q6L.
Module Q49.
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
Import QU Qab QcL QaM QaX QaE QaQ Qx2 Qat QnT QaCs ProtectedGlobal Qazl Qb0D Qazk Qao Qay Qac.
Import QN QT QG QQ QJ Qem QeN Qcn Qfl Qso Qwq QsZ QPV.
Open Scope N_scope.
Import QN QT QG QQ QJ Qem QeN Qcn Qso Qwq QsZ QPV QdJ6 QdJG QdJH QcR Qfl.
Open Scope N_scope.
Import QbY QdJG QdJI QdJO Qhj Qa8 FrameIterationWork QG.
Import QU QcL QQ Qqx QnT Qb0F QaE Qazk Qazl Qb0D ProtectedGlobal Qbn Qao Qay QbM Qbx.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition restore_list:list(mlstring*N):=[(strlit "htab_set",Yhwr);(strlit "htab_del",1255862677366)].
Definition restore_pass:=Eval vm_compute in match Yda(listed restore_list)journal_body with Some n=>n|None=>0 end.
Lemma restore_pass_checked:Yda(listed restore_list)journal_body=Some restore_pass.
Proof. vm_compute;reflexivity. Qed.
Definition capped_restore_price:N:=27073245761285128199.
Lemma capped_restore_checked:capped_restore_price=7+(4+restore_pass)*YbQ.
Proof. vm_compute;reflexivity. Qed.
Lemma set_declared:FLOOKUP Yi(strlit "htab_set")=Some(params_of(strlit "htab_set"),(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_declared:FLOOKUP Yi(strlit "htab_del")=Some(params_of(strlit "htab_del"),(Yh guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_listed:listed(YkRo++YkRm)(strlit "htab_del")=Some 1255862677366.
Proof. vm_compute;reflexivity. Qed.
Theorem restore_lookup_env {F}:@Ydq F(listed restore_list).
Proof.
unfold restore_list;refine(YkRq _ _ _ _ _ _ _ set_declared Yhwt).
refine(YkRq _ _ _ _ _ _ _ del_declared(YFD _ _ _ _ _ del_declared del_listed)).
intros f ps p sh n D Q;discriminate Q.
Qed.
Local Opaque restore_pass restore_list listed Yda Yhwr YaI.
Theorem set_loop_bound {F} (s t:state 64 F)r k:mapped s ->evaluate(YAu,s)=(r,t) ->r<>Some TimeOut ->source_work YA YAu s=Some k ->k<=4+(4+restore_pass)*Yx0 s.
Proof.
intros M E Good W;refine(Yos YA journal_guard journal_body(fun st n=>mapped st/\n=Yx0 st)restore_pass _(Yx0 s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros k' K;exact(YdY _ restore_lookup_env _ _ restore_pass_checked(dec_clock st)res u k' Map Run Nt K).
- assert(Positive:0<Yx0 st).
{ destruct(Yapn st v Guard Nz)as(snap&len&S&L&Less);unfold Yx0,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(YiM journal_body eq_refl(dec_clock st)u _ Run).
+exists(Yx0 u);split;[exact(Yapo(dec_clock st)u v Map Guard Nz Run)|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
Qed.
Theorem restore_work {F} (s t:state 64 F)r k:mapped s ->evaluate(Yh guestFn_state_restore,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh guestFn_state_restore)s=Some k ->k<=7+(4+restore_pass)*Yx0 s.
Proof.
intros M E Good W;change(evaluate(Seq YAu(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YA(Seq YAu(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaO in W;cbn[work_layer]in W;destruct(evaluate(YAu,s))as[[res|]u]eqn:Loop in E,W.
- injection E as<- <-;rewrite<-YaO in W;destruct(Yaz YA YAu s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop Good J);change(1+j<=7+(4+restore_pass)*Yx0 s);lia.
- rewrite<-YaO in W;destruct(Yaz YA YAu s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+restore_pass)*Yx0 s);lia.
Qed.
Lemma remaining_capacity {F}(s:state 64 F)n:FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=YbQ ->Yx0 s<=YbQ.
Proof. intros N Le;unfold Yx0;rewrite N;destruct(FLOOKUP(locals s)_)as[[[a]| | ]|];cbn[ValWord];lia. Qed.
Theorem capped_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in evaluate_decls before guestAst=Some initial ->mapped start ->YbZ QG.entry_call start(Yh guestFn_state_restore)capped_restore_price.
Proof.
intros start Decl M s r t k At _ E Ok W;destruct(YeZy before initial Decl)as(Count&Cap).
destruct(YeZt start(proj1 M)Count)with(p:=Yh guestFn_state_restore)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(Year start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(Yeaj start u(proj1 M)R).
- exact At.
- pose proof(restore_work s t r k(path_mapped _ _ _ _ M At)E Ok W)as Bound.
pose proof(remaining_capacity s n C Le)as Room.
rewrite capped_restore_checked;eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;exact Room].
Qed.
Theorem state_restore_covered:YjL(Yh guestFn_state_restore)capped_restore_price.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
exact(capped_restore _ _ k D M).
Qed.
End Q49.
Module Qjq.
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
Import Qbe Qap Qa7 Qum Qab QbM QaP Qf0 QN QT Qa8 Qbx.
Import FrameIterationWork QJ.
Import Qds QeC Qhc Qfo QmY QlU QjS Qfl.
Open Scope N_scope.
Import Qxm.
  Definition YE1:N:=186509966605924430386.
Definition YkeK:N:=108292931407104013087.
Definition YkeL:N:=6000000000000100.
Definition Yfd:list(mlstring*N):=[fact "destroy_storage" YE1;fact "htab_union_into" YkeK;fact "htab_truncate" (2^48);fact "state_restore" 27073245761285128199;fact "calculate_blob_gas_price" YkeL;fact "decode_witness_to_mpt" 8612008928130364014798].
Definition open_ranges:list rng:=[(0,83);(86,239);(240,240);(241,241);(242,242);(243,243);(244,244);(245,245);(246,253);(254,2^64-1)].
Definition YdF(o:option N)n:bool:=match o with Some k=>k=?n|None=>false end.
Lemma YdT o n:YdF o n=true ->o=Some n.
Proof. destruct o as[k|];[|discriminate];intro H;apply N.eqb_eq in H;subst k;reflexivity. Qed.
Definition YkeM:N:=1123001739358340616724.
Definition YkeN:N:=15224547099861900660579.
Definition YkeO:N:=32448573011986705955934.
Definition YkeP:N:=799777220828265598711050.
Definition YkeQ:N:=96692463168492412501954300170.
Lemma YkeR:andb(andb(andb(YdF(Ykds Yfd[84;85]open_ranges)YkeM) (YdF(Yda(YaI(YbL Yfd))Ybo)YkeN)) (YdF(round_price Yfd)YkeO)) (andb(YdF(YkeA Yfd 2144)YkeP) (YdF(YkeA Yfd(2^64))YkeQ))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Ykds YbL YaI normal_quote_using round_price YkeA Ybo.
Lemma totals:Ykds Yfd[84;85]open_ranges=Some YkeM/\Yda(YaI(YbL Yfd))Ybo=Some YkeN/\round_price Yfd=Some YkeO/\ YkeA Yfd 2144=Some YkeP/\YkeA Yfd(2^64)=Some YkeQ.
Proof.
pose proof YkeR as H;apply andb_true_iff in H as[H H2];apply andb_true_iff in H as[H H3];apply andb_true_iff in H as[H0 H1];apply andb_true_iff in H2 as[H4 H5].
exact(conj(YdT _ _ H0) (conj(YdT _ _ H1) (conj(YdT _ _ H3) (conj(YdT _ _ H4) (YdT _ _ H5))))).
Qed.
Lemma YdK {F} root(start:state 64 F)f p n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit f))=Some p ->YbZ root start p n ->YaW root start(fact f n).
Proof. intros D B ps q sh E;cbn[fact fst snd]in*;rewrite E in D;cbn in D;injection D as<-;exact B. Qed.
    End Qjq.
Module QlB.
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
Import Qbe Qap Qa7 Qum Qab QbS QrF Qay QbM Qbc Qgz QlP Qcm QaF QaP Qf0 Qao QN QT QQ.
Import FrameIterationWork QJ.
Import Qds QeC Qhc Qfo QmY Qkw QmX QwT QjS Qfl.
Open Scope N_scope.
Import QrF QBT QQ Qjq Qcz Qcg Qvu Qhf Qfo QeC.
Import QaF FrameIterationWork Qcm Qab.
Open Scope N_scope.
  Definition tops(f:string):list rng:=match FLOOKUP Yi(strlit f)with Some(ps,_)=>List.map(fun _=>top)ps|None=>[]end.
Definition YEG:list(mlstring*list rng):=Eval vm_compute in List.map(fun f=>(strlit f,tops f)) ["increment_nonce";"move_ether";"frame_prologue";"frame_start"]++ [(strlit "start_child",[top;(1,1);top;top;top;top;top;top])]++List.map(fun f=>(strlit f,tops f)) ["generic_call";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_selfdestruct"].
Definition Yel C T X fuel l R:list YbJ:=List.fold_left(fun R a=>YkV7 C T X R fuel a)l R.
Local Opaque YkV7 Yi evaluate source_work.
Lemma Yla {F:Type} root(start:state 64 F)C T X fuel l:(forall f args out,T f args=Some out ->YtU root start f args out) ->YAs root start X ->forall R,List.Forall(Yb2 C root start)R ->List.Forall(Yb2 C root start) (Yel C T X fuel l R).
Proof. intros Ts Xs;induction l as[|a l IH];intros R E;[exact E|unfold Yel in*;cbn[List.fold_left];apply IH;exact(YkV8 C T X R root start Ts Xs E fuel a)]. Qed.
Definition Y8I C m:list YbJ:=Yel C(known m sharp_rows)Yea 200 YEG[].
Definition YED C m R a:option N:=walk C(known m sharp_rows)Yea R 200[(strlit "op",a)]dispatcher.
Fixpoint most_of(g:rng ->option N) (rs:list rng):option N:=match rs with[]=>Some 0|a::r=>match g a,most_of g r with Some x,Some y=>Some(N.max x y)|_,_=>None end end.
Definition YuJ C m R:=most_of(YED C m R).
Definition YkeS C P skip rs:option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))Ykdg then let m:=YbL P in option_map(N.add 139) (YuJ C m(Y8I C m)rs)else None.
Lemma YD4 g rs c a:most_of g rs=Some c ->List.In a rs ->exists x,g a=Some x/\x<=c.
Proof.
revert c;induction rs as[|b l IH];intros c Q Ia;[destruct Ia|];cbn[most_of]in Q.
destruct(g b)as[x|]eqn:X;[|discriminate Q];destruct(most_of g l)as[y|];[|discriminate Q];injection Q as<-.
destruct Ia as[->|Ia];[exists x;split;[exact X|apply N.le_max_l]|].
destruct(IH y eq_refl Ia)as(x' &X' &L);exists x';split;[exact X'|exact(N.le_trans _ _ _ L(N.le_max_r _ _))].
Qed.
Local Opaque evaluate source_work Yi YoX sharp_rows Yea walk YbL YkV7 known.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma Yhp P:List.Forall(YaW root start)P ->forall f args out,known(YbL P)sharp_rows f args=Some out ->YtU root start f args out.
Proof. intro G;exact(YkUg root start YoX(YbL P)sharp_rows YHQ(YDH root start P G) (YSl F)). Qed.
Lemma YiE:YAs root start Yea.
Proof. exact(YkUi root start Yea Ykdq). Qed.
Lemma YkeT C P:List.Forall(YaW root start)P ->List.Forall(Yb2 C root start) (Y8I C(YbL P)).
Proof.
intro G;exact(Yla root start C(known(YbL P)sharp_rows)Yea 200 YEG(Yhp P G)YiE[] (Forall_nil _)).
Qed.
Lemma YYS:floor_ok YR=true. Proof. vm_compute;reflexivity. Qed.
Lemma Y1v:floor_ok Yxl=true. Proof. vm_compute;reflexivity. Qed.
Theorem YkeU C P skip rs n:List.Forall(YaW root start)P ->YkeS C P skip rs=Some n ->forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->has_heap t/\room t<=room s/\ (k+C*room t<=n+C*room s \/(exists b j,List.In(w2n b)skip/\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
Proof.
intros G Q s t k At M Heap Run W;unfold YkeS in Q.
destruct(YdS _ s t None YYS M Heap Run eq_refl)as[Down Ht].
split;[exact Ht|split;[exact Down|]].
destruct(List.forallb _ Ykdg)eqn:All;[|discriminate Q];cbv zeta in Q.
destruct(YuJ _ _ _ rs)as[m|]eqn:Most;[|discriminate Q];assert(En:n=139+m)by exact(eq_sym(f_equal(fun o=>match o with Some x=>x|None=>0 end)Q));clear Q;subst n.
destruct(classic(YbS s t k))as[Clean|NC];[right;right;exact Clean|].
destruct(Ym9 s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybp(YaZ s)pc)in*;set(entry:=Ya2 at_call(w2w b))in*.
destruct(YhL at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\resumes r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yj t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YMb YA 3 _ _ YW8(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yj t)<=room z);rewrite Same;exact(proj1(YdS _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None Y1v Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
destruct(listed skip(w2n b))eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as(v&In&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _)All(w2n b) (Ykdh b))as Rg;cbv beta in Rg;rewrite Open in Rg;cbn[orb]in Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
destruct(YD4 _ _ _ a Most Ia)as(x&X&L).
pose proof(Yk6 root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yjn root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(Yc8 y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,Ya2 in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(Ykdp a _ Ha). }
unfold YED in X.
destruct(walk_ok C _ Yea _ root start(Yhp P G)YiE(YkeT C P G)200%nat dispatcher _ x entry X There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J)as[Paid Hz].
specialize(Low(Hz Rs));unfold owed in Paid;rewrite Rs in Paid;change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ C Low);lia.
Qed.
End Round.
  Definition round_rate:N:=200000000000000000000.
Definition YkeV:N:=3931640584360237156.
Definition paid_ranges:list rng:=[(0,31);(32,63);(64,83);(86,95);(96,159);(160,164);(165,239);(241,241);(242,242);(243,243);(244,244);(246,253);(254,2^64-1)].
Lemma YkeW:YdF(YkeS round_rate Yfd[84;85;240;245]paid_ranges)YkeV=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YkeS.
  Theorem YkeX {F} root(start:state 64 F):List.Forall(YaW root start)Yfd ->forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->has_heap t/\room t<=room s/\ (k+round_rate*room t<=YkeV+round_rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245] /\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
Proof. intro G;exact(YkeU root start round_rate Yfd[84;85;240;245]paid_ranges YkeV G(YdT _ _ YkeW)). Qed.
End QlB.
Module QAt.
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
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QvJ QzQ Qzt Qwh Qzw Qff.
Import Qcg Qwc QeC FrameIterationWork.
Definition hot_calls:=List.map strlit["trap_with";"check_gas";"is_warm_storage_key";"warm_storage_key";"jset";"get_pre_state_account_optional";"get_account_optional";"set_storage";"get_storage";"get_storage_original";"op_sload";"op_sstore"].
Import QdJu QdIy.
Definition hot_seed:=(strlit "alloc",84)::ws_layers.
Definition hot_prices:=paid_table(over YkdY)hot_seed hot_calls.
Definition hot_layers:=Eval vm_compute in match hot_prices with Some l=>l|None=>[]end.
Lemma hot_checked:hot_prices=Some hot_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem hot_environment:covered_starts(fun _ _ s0 k=>YcM witness_rate QG.entry_call(set_clock k s0) (Ybh hot_layers)).
Proof.
refine(Ya8 _ _ _(Yab _ _ YkdZ ws_environment)).
intros input ctxt s0 k(E&R).
refine(Y53 witness_rate _ _ _ hot_calls E _ _ _ hot_checked).
apply Ywp;[exact R|].
intros ps p sh L;rewrite QdIy.alloc_lookup in L;injection L as _<- _;apply QdJu.alloc_paid.
Qed.
Lemma hot_prices_checked:Ybh hot_layers(strlit "op_sstore")=Some 13661053299522928/\ Ybh hot_layers(strlit "op_sload")=Some 5844696147918335.
Proof. vm_compute;split;reflexivity. Qed.
End QAt.
Module QGA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qwr SiteTracker Qaq Qk2 QJ QT QQ QaT QN.
Import QD2 Qap.
Import Qzk Qdx Qfz QsI Qaj Qbo.
Import Qgp.
Import extra.
Import panProps.
Import Qzk QT FirstDirectRows Qb9v QwW Qap QsI QJ Qdx Qfz SiteTracker.
Import Qaq QN Qf0 Qge Qac Qd0Q Qc0 QkO Qak QQ QaG QDA.
Import lemmas.
Import QbA QDA QCs Qay QbM Qao Qa8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Section Priced.
Variable leaf:prog 64->bool.
Variable least:N.
Definition YkeY(i:option(N*N)):bool:=match i with Some(l,_)=>least<=?l|None=>false end.
Fixpoint pays_by(env:ranges)(p:prog 64):bool:=if leaf p then false else match p with|panLang.Call(Some(None,None))f[e]=>is_nullary_charge f&&YkeY(erange 6 env e) |Seq a b=>pays_by env a|| (no_return a&&pays_by(after env a)b) |If _ a b=>pays_by env a&&pays_by env b|Dec x _ e b=>pays_by(put env x(erange 6 env e))b|DecCall x _ f args b=>pays_by(put env x(Y6u f(List.map(erange 6 env)args)))b|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64)(callee:funname->bool)(I:state 64 F->state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis move:forall o x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->I o x ->I o y.
Hypothesis here:forall o x,I o x ->I x x.
Hypothesis bound:forall o x,I o x ->YF x ev/\spendable x ev<=spendable o ev.
Hypothesis phrase:forall o p x r y,Yfm leaf callee p=true ->lreach root start p x ->I o x ->evaluate(p,x)=(r,y) ->YaX r ->I o y.
Hypothesis calls:forall o k sh f args q,callee f=true ->Yhc root start(I o)(DecCall k sh f args q)f args.
Theorem YkeZ p:forall env o x r y,Yfm leaf callee p=true ->pays_by env p=true ->lreach root start p x ->fits env x ->I o x ->evaluate(p,x)=(r,y) ->returning_flow r ->spendable y ev+least<=spendable x ev.
Proof using M Fr move here bound phrase calls.
induction p;intros env og x r y Check Pay At Fit Own Run Flow;cbn[pays_by]in Pay;lazymatch type of Pay with(if leaf ?q then _ else _)=true=>destruct(leaf q)eqn:Hit;[discriminate Pay|];cbn[Yfm]in Check;rewrite Hit in Check end;try discriminate Pay.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- <-.
refine(IHp _ og en q u Check Pay(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move og x en eq_refl eq_refl eq_refl Own)Body Flow).
refine(YjUF env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(YjUI 6 env x Fit e i R val Ev).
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
pose proof(IHp2 _ x u r y B Pay Right(YjUM p1 env x u(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))L Fit)Mid Run Flow)as Drop.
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
destruct Args as(v&V);destruct(YjUI 6 env x Fit e _ R v V)as(amt& -> &Low&_);cbn[fst]in Low.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+exfalso;exact(charge_never_returns _ _ _ _ Run).
+pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(charge_call_exact e amt x y ev Mx Fr(proj1(bound _ _ Own))V Run)as Exact;lia.
- apply andb_true_iff in Check as(K&B).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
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
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(FitNext:fits(put env key(Y6u f(List.map(erange 6 env)args)))next)end.
{ refine(YjUF env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(YjUK x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ x next q v B Pay AtNext FitNext(move x u next eq_refl eq_refl eq_refl Mid)Post Flow)as Drop.
change(spendable v ev+least<=spendable u ev)in Drop;change(spendable v ev+least<=spendable x ev).
pose proof(proj2(bound _ _ Mid))as Le;lia.
Qed.
  Variable table:mlstring->option N.
Fixpoint early(env:ranges)(p:prog 64):option N:=match Yda table p with Some n=>Some n|None=>if leaf p then None else match p with|Seq a b=>Yix 1(if pays_by env a then early env a else Yn4(Yda table a)(early(after env a)b)) |If e a b=>Yix(YA p)(YyZ N.max(early env a)(early env b)) |Dec x _ e b=>Yix(YA p)(early(put env x(erange 6 env e))b) |DecCall x _ f args b=>Yix(YA p)(Yn4(table f)(early(put env x(Y6u f(List.map(erange 6 env)args)))b)) |_=>None end end.
Hypothesis prices:@Ydq F table.
Hypothesis poor:spendable start ev<least.
Lemma Ykea(a b:N):Some a=Some b ->b=a.
Proof. congruence. Qed.
Lemma quoted p x r y n k:Yda table p=Some n ->lreach root start p x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->source_work YA p x=Some k ->k<=n.
Proof using M prices.
intros Q At Run Nt W;exact(YdY table prices p n Q x r y k(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))Run Nt W).
Qed.
Theorem Ykeb p:forall env x r y n k,Yfm leaf callee p=true ->early env p=Some n ->lreach root start p x ->fits env x ->I start x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->source_work YA p x=Some k ->k<=n.
Proof using M Fr move here bound phrase calls prices poor.
induction p;intros env x r y n k Check Quote At Fit Own Run Nt W;cbn[early]in Quote;lazymatch type of Quote with(match Yda table ?q with _=>_ end)=_=>destruct(Yda table q)as[w|]eqn:Q;[injection Quote as Quote;subst n;exact(quoted q x r y w k Q At Run Nt W)|clear Q]end;lazymatch type of Quote with(if leaf ?q then _ else _)=_=>destruct(leaf q)eqn:Hit;[discriminate Quote|];cbn[Yfm]in Check;rewrite Hit in Check end;try discriminate Quote.
- lazymatch type of Quote with context[early ?e2 p]=>destruct(early e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykea in Quote;subst n.
rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run,W;[|injection W as<-;lia].
destruct(bool_decide _)eqn:Shape in Run,W;[apply bool_decide_spec in Shape|injection W as<-;lia].
rewrite<-YaO in W.
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run,W end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- _.
destruct(Yaz YA p en)as(j&J);rewrite J in W;injection W as<-.
refine(proj1(N.add_le_mono_l _ _ _)_).
refine(IHp _ en q u a j Check A(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move start x en eq_refl eq_refl eq_refl Own)Body Nt J).
refine(YjUF env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(YjUI 6 env x Fit e i R val Ev).
- apply andb_true_iff in Check as(A&B).
rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run,W;rewrite<-?YaO in W;destruct(Yaz YA p1 x)as(j&J);rewrite J in W.
+injection Run as<- <-;injection W as<-;change(1+j<=n).
destruct(pays_by env p1)eqn:Pay.
*destruct(early env p1)as[a|]eqn:E1;[|discriminate Quote];apply Ykea in Quote;subst n.
pose proof(IHp1 env x _ u a j A E1 Left Fit Own L Nt J);lia.
*destruct(Yda table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(early _ p2)as[b|]in Quote;[|discriminate Quote];apply Ykea in Quote;subst n.
pose proof(quoted p1 x _ u a j Q1 Left L Nt J);lia.
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase start p1 x None u A Left Own L Logic.I)as Mid.
destruct(Yaz YA p2 u)as(h&H);rewrite H in W;injection W as<-;change(1+(j+h)<=n).
destruct(pays_by env p1)eqn:Pay.
*exfalso;pose proof(YkeZ p1 env start x None u A Pay Left Fit Own L Logic.I)as Drop.
pose proof(proj2(bound _ _ Own))as Le;lia.
*destruct(Yda table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(early _ p2)as[b|]eqn:E2 in Quote;[|discriminate Quote];apply Ykea in Quote;subst n.
pose proof(quoted p1 x _ u a j Q1 Left L ltac:(discriminate)J).
pose proof(IHp2 _ u r y b h B E2 Right(YjUM p1 env x u(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))L Fit)Mid Run Nt H);lia.
- apply andb_true_iff in Check as(A&B).
destruct(early env p1)as[a|]eqn:E1;[|discriminate Quote];destruct(early env p2)as[b|]eqn:E2;[|discriminate Quote];apply Ykea in Quote;subst n.
rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]|fs|nm fs]|]eqn:V in Run,W;try solve[injection W as<-;lia].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On,W;rewrite<-YaO in W;lazymatch type of Run with evaluate(?q,_)=_=>destruct(Yaz YA q x)as(j&J);rewrite J in W;injection W as<- end.
+pose proof(IHp1 env x r y a j A E1 On Fit Own Run Nt J);lia.
+pose proof(IHp2 env x r y b j B E2 On Fit Own Run Nt J);lia.
- lazymatch type of Quote with context[Yn4(table ?f)(early ?e2 p)]=>destruct(table f)as[c|]eqn:Price;[|discriminate Quote];destruct(early e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykea in Quote;subst n.
apply andb_true_iff in Check as(K&B).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run,W;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run,W;[|injection W as<-;lia].
destruct(clock x=?0)eqn:Tick in Run,W;[injection W as<-;lia|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run;rewrite<-?YaO in W.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);pose proof(calls start key sh f args p K)as Call;assert(Known:exists ps,FLOOKUP Yi f=Some(ps,(body,rt)))end.
{ unfold lookup_code in Lookup;rewrite(proj1 Mx)in Lookup.
lazymatch type of Lookup with context[FLOOKUP Yi ?f]=>destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]in Lookup|- *;[|discriminate Lookup]end.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup];injection Lookup as<- _<-;eauto. }
destruct Known as(ps&Known).
destruct(Yaz YA body(set_locals ls(dec_clock x)))as(j&J);rewrite J in W.
destruct(evaluate(body,set_locals ls(dec_clock x)))as[ret u]eqn:E in Run,W.
assert(Fine:ret<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
pose proof(prices _ _ _ _ _ Known Price _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))E Fine J)as Body.
destruct ret as[[| | | |value|tag exn|evt]|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(_&&_)%bool eqn:Shape in Run,W;[|injection W as<-;lia].
apply andb_true_iff in Shape as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run,W end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- _.
destruct(Yaz YA p next)as(h&H);rewrite H in W;injection W as<-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E S1 S2))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At Own Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(FitNext:fits(put env key(Y6u f(List.map(erange 6 env)args)))next)end.
{ refine(YjUF env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(YjUK x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ next q v a h B A AtNext FitNext(move start u next eq_refl eq_refl eq_refl Mid)Post Nt H);lia.
Qed.
End Priced.
  Theorem Ykec {F}least(callee:funname->bool)(p:prog 64)env(h t:state 64 F)ev rec v:mapped h ->YH ev -> (forall o site f args,callee f=true ->YJ site f args ->Yhc p h(YJl h ev rec o)site f args) ->Yfm Yqe callee p=true ->pays_by Yqe least env p=true ->fits env h ->Yiq h ev rec ->evaluate(p,h)=(Some(panSem.Return v),t) ->spendable t ev+least<=spendable h ev.
Proof.
intros M Fr Sites Check Pay Fit Live Run.
refine(YkeZ Yqe least p h ev callee(YJl h ev rec)M Fr _ _ _ _ _ p env h h _ t Check Pay(lr0 _ _)Fit(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Logic.I).
- intros o x y Eq _ _;exact(Y8l h ev rec o x y Eq).
- intros o x W;exact(YjUN h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r y Ok At Own Ev Flow.
exact(ProofBatch0063.Qfz.Ydgm p h(YJl h ev rec o)(Y8l h ev rec o)(proj1 M)callee(Sites o)q Ok x r y At Own Ev Flow).
- intros o k sh f args q Ok;exact(Sites o(DecCall k sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
  End QGA.
Module Qsf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qwr SiteTracker Qaq QdF Qf2 Qbz Qk2 QJ QT QQ QaT QN.
Import QD2 Qap QgJ.
Import QbIn Qtq Qzk Qdx Qfz Qbf QsI Qaj Qbo.
Import Qgp.
Import extra.
Import panProps.
Import Qbf Qtq Qzk QbIn QT FirstDirectRows Qb9v QwW Qap QgJ QsI Qf2 QdF QJ Qdx Qfz SiteTracker Qbz.
Import Qaq QN Qf0 Qge Qac Qd0Q Qc0 QkO QQ QaG QDA.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qbf Qtq Qzk QbIn QT FirstDirectRows Qb9v QwW Qap QgJ QsI QQ Qf2 QdF Qaq QJ Qdx Qfz QN SiteTracker Qbz.
Import list.
Import Qwr SiteTracker Qaq QdF Qf2 Qbz Qk2 QJ QT QQ QaT QN.
Import QD2 Qap QgJ QbIn Qtq Qzk Qdx Qfz Qbf QsI Qaj Qbo Qgp Qge QbA QDA QCs Qay QbM Qao Qa8 Qbx QF6 QDN QGA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Section Stops.
Variable leaf:prog 64->bool.
Variable least:N.
Variable table:mlstring->option N.
Variable callee:funname->bool.
Fixpoint stops(env:ranges)(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f[e]=>is_nullary_charge f&&YkeY least(erange 6 env e) |Seq a b=>stops env a|| (Yfm leaf callee a&&no_return a&&stops(after env a)b) |If _ a b=>stops env a&&stops env b|Dec x _ e b=>stops(put env x(erange 6 env e))b|DecCall x _ f args b=>callee f&&stops(put env x(Y6u f(List.map(erange 6 env)args)))b|_=>false end.
Fixpoint before(env:ranges)(p:prog 64):option N:=match Yda table p with Some n=>Some n|None=>match p with|Seq a b=>Yix 1(if stops env a then before env a else if Yfm leaf callee a then Yn4(Yda table a)(before(after env a)b)else None) |If e a b=>Yix(YA p)(YyZ N.max(before env a)(before env b)) |Dec x _ e b=>Yix(YA p)(before(put env x(erange 6 env e))b) |DecCall x _ f args b=>if callee f then Yix(YA p)(Yn4(table f)(before(put env x(Y6u f(List.map(erange 6 env)args)))b))else None|_=>None end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64)(I:state 64 F->state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis move:forall o x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->I o x ->I o y.
Hypothesis here:forall o x,I o x ->I x x.
Hypothesis bound:forall o x,I o x ->YF x ev/\spendable x ev<=spendable o ev.
Hypothesis phrase:forall o p x r y,Yfm leaf callee p=true ->lreach root start p x ->I o x ->evaluate(p,x)=(r,y) ->YaX r ->I o y.
Hypothesis calls:forall o k sh f args q,callee f=true ->Yhc root start(I o)(DecCall k sh f args q)f args.
Hypothesis prices:@Ydq F table.
Hypothesis poor:spendable start ev<least.
Theorem Yked p:forall env x r y,stops env p=true ->lreach root start p x ->fits env x ->I start x ->evaluate(p,x)=(r,y) ->returning_flow r ->False.
Proof using M Fr move here bound phrase calls poor.
induction p;intros env x r y Pay At Fit Own Run Flow;cbn[stops]in Pay;try discriminate Pay.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- <-.
refine(IHp _ en q u Pay(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move start x en eq_refl eq_refl eq_refl Own)Body Flow).
refine(YjUF env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(YjUI 6 env x Fit e i R val Ev).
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
exact(IHp2 _ u r y Rest Right(YjUM p1 env x u(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))L Fit)Mid Run Flow).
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
destruct Args as(v&V);destruct(YjUI 6 env x Fit e _ R v V)as(amt& -> &Low&_);cbn[fst]in Low.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+exact(charge_never_returns _ _ _ _ Run).
+pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(charge_call_exact e amt x y ev Mx Fr(proj1(bound _ _ Own))V Run)as Exact.
pose proof(proj2(bound _ _ Own));lia.
- apply andb_true_iff in Pay as(K&Pay).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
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
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(FitNext:fits(put env key(Y6u f(List.map(erange 6 env)args)))next)end.
{ refine(YjUF env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(YjUK x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
exact(IHp _ next q v Pay AtNext FitNext(move start u next eq_refl eq_refl eq_refl Mid)Post Flow).
Qed.
Lemma quoted p x r y n k:Yda table p=Some n ->lreach root start p x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->source_work YA p x=Some k ->k<=n.
Proof using M prices.
intros Q At Run Nt W;exact(YdY table prices p n Q x r y k(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))Run Nt W).
Qed.
Theorem Ykee p:forall env x r y n k,before env p=Some n ->lreach root start p x ->fits env x ->I start x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->source_work YA p x=Some k ->k<=n.
Proof using M Fr move here bound phrase calls prices poor.
induction p;intros env x r y n k Quote At Fit Own Run Nt W;cbn[before]in Quote;lazymatch type of Quote with(match Yda table ?q with _=>_ end)=_=>destruct(Yda table q)as[w|]eqn:Q;[injection Quote as Quote;subst n;exact(quoted q x r y w k Q At Run Nt W)|clear Q]end;try discriminate Quote.
- lazymatch type of Quote with context[before ?e2 p]=>destruct(before e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykea in Quote;subst n.
rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run,W;[|injection W as<-;lia].
destruct(bool_decide _)eqn:Shape in Run,W;[apply bool_decide_spec in Shape|injection W as<-;lia].
rewrite<-YaO in W.
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run,W end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- _.
destruct(Yaz YA p en)as(j&J);rewrite J in W;injection W as<-.
refine(proj1(N.add_le_mono_l _ _ _)_).
refine(IHp _ en q u a j A(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move start x en eq_refl eq_refl eq_refl Own)Body Nt J).
refine(YjUF env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(YjUI 6 env x Fit e i R val Ev).
- rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run,W;rewrite<-?YaO in W;destruct(Yaz YA p1 x)as(j&J);rewrite J in W.
+injection Run as<- <-;injection W as<-;change(1+j<=n).
destruct(stops env p1)eqn:Pay.
*destruct(before env p1)as[a|]eqn:E1;[|discriminate Quote];apply Ykea in Quote;subst n.
pose proof(IHp1 env x _ u a j E1 Left Fit Own L Nt J);lia.
*destruct(Yfm leaf callee p1)eqn:A;[|discriminate Quote].
destruct(Yda table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(before _ p2)as[b|]in Quote;[|discriminate Quote];apply Ykea in Quote;subst n.
pose proof(quoted p1 x _ u a j Q1 Left L Nt J);lia.
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
destruct(Yaz YA p2 u)as(h&H);rewrite H in W;injection W as<-;change(1+(j+h)<=n).
destruct(stops env p1)eqn:Pay.
*exfalso;exact(Yked p1 env x None u Pay Left Fit Own L Logic.I).
*destruct(Yfm leaf callee p1)eqn:A;[|discriminate Quote].
destruct(Yda table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(before _ p2)as[b|]eqn:E2 in Quote;[|discriminate Quote];apply Ykea in Quote;subst n.
pose proof(phrase start p1 x None u A Left Own L Logic.I)as Mid.
pose proof(quoted p1 x _ u a j Q1 Left L ltac:(discriminate)J).
pose proof(IHp2 _ u r y b h E2 Right(YjUM p1 env x u(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))L Fit)Mid Run Nt H);lia.
- destruct(before env p1)as[a|]eqn:E1;[|discriminate Quote];destruct(before env p2)as[b|]eqn:E2;[|discriminate Quote];apply Ykea in Quote;subst n.
rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]|fs|nm fs]|]eqn:V in Run,W;try solve[injection W as<-;lia].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On,W;rewrite<-YaO in W;lazymatch type of Run with evaluate(?q,_)=_=>destruct(Yaz YA q x)as(j&J);rewrite J in W;injection W as<- end.
+pose proof(IHp1 env x r y a j E1 On Fit Own Run Nt J);lia.
+pose proof(IHp2 env x r y b j E2 On Fit Own Run Nt J);lia.
- lazymatch type of Quote with(if callee ?f then _ else _)=_=>destruct(callee f)eqn:K;[|discriminate Quote]end.
lazymatch type of Quote with context[Yn4(table ?f)(before ?e2 p)]=>destruct(table f)as[c|]eqn:Price;[|discriminate Quote];destruct(before e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykea in Quote;subst n.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run,W;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run,W;[|injection W as<-;lia].
destruct(clock x=?0)eqn:Tick in Run,W;[injection W as<-;lia|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run;rewrite<-?YaO in W.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);pose proof(calls start key sh f args p K)as Call;assert(Known:exists ps,FLOOKUP Yi f=Some(ps,(body,rt)))end.
{ unfold lookup_code in Lookup;rewrite(proj1 Mx)in Lookup.
lazymatch type of Lookup with context[FLOOKUP Yi ?f]=>destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]in Lookup|- *;[|discriminate Lookup]end.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup];injection Lookup as<- _<-;eauto. }
destruct Known as(ps&Known).
destruct(Yaz YA body(set_locals ls(dec_clock x)))as(j&J);rewrite J in W.
destruct(evaluate(body,set_locals ls(dec_clock x)))as[ret u]eqn:E in Run,W.
assert(Fine:ret<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
pose proof(prices _ _ _ _ _ Known Price _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))E Fine J)as Body.
destruct ret as[[| | | |value|tag exn|evt]|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(_&&_)%bool eqn:Shape in Run,W;[|injection W as<-;lia].
apply andb_true_iff in Shape as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run,W end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- _.
destruct(Yaz YA p next)as(h&H);rewrite H in W;injection W as<-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E S1 S2))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At Own Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(FitNext:fits(put env key(Y6u f(List.map(erange 6 env)args)))next)end.
{ refine(YjUF env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(YjUK x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ next q v a h A AtNext FitNext(move start u next eq_refl eq_refl eq_refl Mid)Post Nt H);lia.
Qed.
End Stops.
  Definition Ykef f:=Yux f||arithmetic_reader 8 f||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "is_warm_storage_key").
Definition early_table:=YaI YkTE.
Lemma early_table_sound F:@Ydq F early_table.
Proof. exact(YkTI F). Qed.
Definition load_early:=Eval vm_compute in match before Yqe 100 early_table Ykef[] (Yh guestFn_op_sload)with Some n=>n|None=>0 end.
Definition store_early:=Eval vm_compute in match before Yqe 100 early_table Ykef[] (Yh guestFn_op_sstore)with Some n=>n|None=>0 end.
Lemma load_early_checked:before Yqe 100 early_table Ykef[] (Yh guestFn_op_sload)=Some load_early.
Proof. vm_compute;reflexivity. Qed.
Lemma store_early_checked:before Yqe 100 early_table Ykef[] (Yh guestFn_op_sstore)=Some store_early.
Proof. vm_compute;reflexivity. Qed.
Local Definition scratchStart:N:=2952790016.
  Theorem poor_handler {F} fn(h t:state 64 F)ev rec kb kaddr n r k:List.In fn[guestFn_op_sload;guestFn_op_sstore] ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n kaddr+52<=scratchStart -> (forall p u,reached(Yh fn)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord kaddr)) ->Yiq h ev rec ->spendable h ev<100 ->before Yqe 100 early_table Ykef[] (Yh fn)=Some n ->evaluate(Yh fn,h)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh fn)h=Some k ->k<=n.
Proof.
intros In M Fr Gap Kb Fit Fits All Live Poor Quote Run Nt Paid.
assert(Handler:List.In fn YFa)by(unfold YFa;cbn[List.In]in*;tauto).
assert(Sites:forall o site f args,Ykef f=true ->YJ site f args ->Yhc(Yh fn)h(YJl h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold Ykef in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjUQ _ h ev rec M Fr Gap o site f args _ Here).
unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjUR _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(Yxe fn h x z site args b ls rt q kb Handler(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjUP h ev rec Fr Gap o x z W);[intros k0 _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeU(strlit "is_warm_storage_key")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv& ->).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
pose proof(All _ _(Y8 _ _ _ _ At))as K.
destruct(YLe(set_locals ls(dec_clock x))z rv kaddr C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(YjUP h ev rec Fr Gap o x z W);[intros k0 _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))). }
refine(Ykee Yqe 100 early_table Ykef(Yh fn)h ev(YJl h ev rec)M Fr _ _ _ _ _(early_table_sound F)Poor(Yh fn) []h r t n k Quote(lr0 _ _)(fits_none h) (conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(Y8l h ev rec o x y Eq).
- intros o x W;exact(YjUN h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.Qfz.Ydgm(Yh fn)h(YJl h ev rec o)(Y8l h ev rec o)(proj1 M)Ykef(Sites o)q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
End Qsf.
Module QdKo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qtq Qzk QbIa QbIm QbFj QbIb QbFk QbIn QT Qa4 QeY FirstDirectRows Qb9v QwW Qap QgJ QsI QdJ QQ Qba Qf2 Qij QdF Qaq QJ Qdx Qfz QN SiteTracker Qaz Qbz Qad.
Import list.
Import Qwr SiteTracker Qaq QdF Qf2 Qaz Qbz Qba Qk2 QJ QT QQ QaT QN.
Import QD2 Qap QgJ QbIn Qtq Qzk Qdx Qfz QsI Qgp QeY Qge QbIr QCs QF6 QbM QGA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Lemma Ykeg:pays_by Yqe 100[](Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition scratchStart:N:=2952790016.
Theorem Ykeh {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yiq h ev rec ->(forall v t,evaluate(Yh guestFn_op_sload,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
assert(Sites:forall o site f args,YP8 f=true ->YJ site f args ->Yhc(Yh guestFn_op_sload)h(YJl h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold YP8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjUQ _ h ev rec M Fr Gap o site f args _ Here).
unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjUR _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(Yxe guestFn_op_sload h x z site args b ls rt q kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjUP h ev rec Fr Gap o x z W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt q z At W En Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeU f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv& ->).
destruct Ch as[->|Writers].
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
pose proof(All _ _(Y8 _ _ _ _ At))as K.
destruct(YLe(set_locals ls(dec_clock x))z rv(YE bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(YjUP h ev rec Fr Gap o x z W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+destruct(Yfh7 h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
apply(YjUP h ev rec Fr Gap o x z W).
-- intros k In;exact(YbU k _(@Yoh F k)_(proj1(forallb_forall _ _)ProofBatch0145.QF6.warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
-- exact(YfZA(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first rv Mx R' E Fr Links K Order Body).
*pose proof(Frames site x args b ls rt z rv At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En ProofBatch0145.QF6.storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YfgB(set_locals ls(dec_clock x))z top rv Mx Ptr Body). }
apply(YjUO h ev rec Fr Gap o x z W).
-- exact(YfhG(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfZE(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)rv Mx R' K Order(YcS x ev rec(proj1(proj1 W))) (YfgL(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcS x ev rec(proj1(proj1 W)))H)Body). }
intros v t Run;exact(Ykec 100 YP8(Yh guestFn_op_sload)[]h t ev rec v M Fr Sites sload_checked Ykeg(fits_none h)Live Run).
Qed.
End QdKo.
Module QdKp.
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
Import Qbf QbIW QbVH QbVJ QbsS QbsR QbIn Qh0 QZ QT QeY QwW Qaa Qap Qcf QbOQ QgJ QbOP Qj7 Qs4 QcKR QQ QbF Qac QdF QJ Qab Qaj QN Qa2 Qge Qaz Qbz QcKQ.
Import Qaq SiteTracker Qfz QpI.
Import Qd0U QbM QGA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma Ykei:pays_by YFq 100[]opcode=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition scratchStart:N:=2952790016.
Theorem Ykej {F}(s h:state 64 F)ev rec kb bs lower:mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart -> (forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yi0L s h ev rec lower ->qbb s ev rec h ->(forall v t,evaluate(opcode,h)=(Some(panSem.Return v),t) ->lower<=clock t ->spendable t ev+100<=spendable h ev).
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live.
assert(Move:forall og x y,Yx y=Yx x ->YjVq s ev rec og x ->YjVq s ev rec og y).
{ intros og x y Eq(Q&Old);split;[exact(YqP s x y ev rec Eq Q)|].
unfold spendable,Ybw,Yl;rewrite(f_equal fst Eq:memory y=memory x);exact Old. }
assert(Leaves:forall og q,YFq q=true ->ProofBatch0063.Qfz.Yyn opcode h(YjVq s ev rec og)q).
{ intro og.
intros q Check x o z L(Q&Old)Body Flow.
pose proof(proj1(proj1(proj1 Q)))as Px.
split.
{ apply orb_true_iff in Check as[Check|Sq].
- assert(Read:YmY(fun _=>false)q=true).
{ destruct q;cbn[Yqe]in Check;try discriminate Check;cbn[Qaj.YmY Qab.YmY];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
exact(YqP s x z ev rec(YgH _ NoCalls q Read x z o(Ydb _ _ _ _(proj1 M)L)Body)Q).
- destruct q;try discriminate Sq.
exact(proj1(Yi0G x z s ev rec _ _ o _(or_introl eq_refl)Sq Fr Gap Q Body Flow)). }
assert(Keep:forall i,i=64 \/i=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply(Yh6v h x z ev q o _(proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !Yq in E by lia;lia. }
rewrite(YP9 x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old. }
assert(Calls:forall r t,evaluate(opcode,h)=(r,t) ->lower<=clock t ->forall og site f args,YgJ9 f=true ->YJ site f args ->Yhc opcode h(YjVq s ev rec og)site f args).
{ intros end_r t Run Time og.
intros site f args Check Here x body ls rt o z L(Q&Old)En Body Flow.
pose proof(Y8 _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgJ9 in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[exact(YqP s x z ev rec Eq Q)|unfold spendable,Ybw,Yl;rewrite(f_equal fst Eq:memory z=memory x);exact Old].
+split.
2:{ exact(N.le_trans _ _ _(Yh6u x z ev rec site f args body ls rt o Mx Fr(proj1(proj1(proj1 Q)))Gas Here En Body Flow)Old). }
apply Ync in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
1-3:refine(YX5 opcode h s ev rec site _ args M Fr Gap _ Here x body ls rt o z At Q En Body Flow);reflexivity.
*exact(Yfxw opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
*exact(Yfy9 opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
+apply Ync in W.
pose proof((proj1(List.forallb_forall _ _))YgJC f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeF _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Keep:forall addr,w2n rec<=w2n addr ->qbb s ev rec z/\memory z addr=memory x addr).
{ intros addr A.
pose proof(YcS x ev rec(proj1(proj1 Q)))as Floor.
change(2952790016<=w2n rec)in Floor;change scratchStart with 2952790016 in Fit,Fits.
destruct W as[<-|[<-|W]].
- destruct(Yxe guestFn_op_sstore h x z site args body ls rt _ kb(or_intror(or_introl eq_refl))(proj1 M)Kb Fit L Here En Body Logic.I)as(G&Words).
split;[|apply Words;right;lia].
refine(YDV s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;now rewrite G|].
intros a B;apply Words;right;lia.
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YJU)as ->.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)(proj1 Mx) (All _ _ At)ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
split;[|apply Words;right;lia].
refine(YDV s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;rewrite G;reflexivity|].
intros a B;apply Words;right;lia.
- destruct(Frames site f args x body ls rt v z W L Here Q En Body ltac:(lia))as(G&Words).
exact(conj(YDV s x z ev rec Fr Gap G Words(proj1 Q)(proj2 Q))(Words addr A)). }
split;[exact(proj1(Keep rec(N.le_refl _)))|].
assert(Kept:forall i,i<=192 ->Yl z ev i=Yl x ev i).
{ intros i I;refine(proj2(Keep _ _)).
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite(YP9 x z ev(Kept 64 ltac:(lia))(Kept 192 ltac:(lia)));exact Old. }
intros v t Run Time.
{ refine(YkeZ YFq 100 opcode h ev YgJ9(YjVq s ev rec)M Fr _ _ _ _ _ opcode[]h h _ t YgJA Ykei(lr0 _ _)_(conj Live(N.le_refl _))Run Logic.I).
- intros og x y Eq _ _;exact(Move og x y Eq).
- intros og x(Q&_);exact(conj Q(N.le_refl _)).
- intros og x(Q&Old);exact(conj(proj1(proj1(proj1(proj1 Q))))Old).
- intros og q x r0 y Ok At Own Ev Flow.
exact(Yeu5 opcode h(YjVq s ev rec og)(Move og)YFq YgJ9(Leaves og)(Calls _ _ Run Time og)q Ok x r0 y At Own Ev Flow).
- intros og key sh f args q Ok;exact(Calls _ _ Run Time og(DecCall key sh f args q)f args Ok(conj eq_refl eq_refl)).
- intros x i L;discriminate L. }
Qed.
End QdKp.
Module QrP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlE QuZ QcE QmM Qb1 QyA QaF QeG Qcm FrameIterationWork Qa3 QbQ Qap QbS Qam QbP QaP QQ Qbu Qbc Qay QJ Q4q QWw QN QG Qao Qa2 Qge.
Import SourceSemantics.
Import Qus QE7 QeJ QbTZ Qb4 Qf4 QgZ Qeb Qzk QcE Qee QfW QlP QWw Qbc QaQ QaH Qab Qby Qag QY QaF Qay Qao Qaj.
Import QbP Qcm QEx Qkz Qbu QPT Qj5 Qai Qcj Qbp QG QaP Qah Qb7 Qa3 QR7 Qvr QAx Qvx.
Import ProtectedGlobal.
Import Qam QfQ FrameIterationWork QbS QeG.
Import Qxi Qdx Qkh Qfp QwK Qx8 QN QT Qaa QZ Qap QQ QbD Qge QbQ Qa7 QaG QmM Qgp Qhh Qvj Qb1 QdU Qbe Qa2 Qarr QJ Qac.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN Qot.
Import Qgk QaG QaH Qa3 Qb7 Qao Qay QaP.
Import QaF Qap FrameIterationWork Qbc.
Import QdJ Qbp QqR Qcs QbS Qef.
Import Q1E QbCq QbCu QbD QbCt QbCW QbCl QdU QbD0 QbQ QfW Qqb QAx QBh Qbu.
Import Qai.
Import QN QT QJ QaM Qdc ProtectedGlobal Qbz.
Import QQ QY QaX Qah QaT QG QZ Qam Qaa Qdf Qac Qaj QhI QaI QgP Qag QbY Qab Qat QfS Qa9 Qaz Qbe.
Import Ast HostMemory.
Import Qgp Qge.
Import QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QZ QT QaF Qaa QaG QbD QaM QQ Qbu Qac Qai QJ Qab QY QN SiteTracker.
Import QcLU Qzs QmM Qah QG.
Import panSem.
Import QfY QeJ QcE Qsm Qcm FrameIterationWork Qa3 QbS Qam Qbp QaP Qay Qb4 QiV Qao QoX Qr6.
Import QgQ Qb1 QaG Qat Qah Qaz QAx QxI QfQ QmM Qee QaF Qx8 QbF Qbu Qbc Qai QY QG Qge Qvx Qzs.
Import BBCopy QbD QdU QaH.
Import Qas QT Qap Qs4 QQ Qac QJ Qab Qaj QN QZ Qaa.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.
Import Qas QZ QT Qaa Qap Qah Qs4 QQ QbF Qac Qai QJ QY QN Qat QG Qab Qfp.
Import alignment.
Import SourceSemantics.
Import Qap QbF QhV QXY QUa QaI Qaz Qov QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qbc.
Import Qa3 QbD Qcj QY Qiq QmW QgA QdJ QaG Qb1 Qkh QZ QaF Qaa Qab Qac QfW Qfp Ql5 QfY QeJ Qa2 Qb4 Qbp Qb7 Qcm Qao Qay QaP QbS Qam Qf4 Qee Qjv.
Import QhH Qah QQ Qai QcE BBCopy.
Import QgZ Qeb.
Import SourceSemantics.
Import QlE BBPc QlP Qgd QUa QXY.
Import Q4T Qxi Qhb QeG QbTZ Qus QfW Q5Q QDn Qd0R.
Import QfY QeJ QcE Qsm Qcm FrameIterationWork Qa3 QbS Qam Qbp QaP Qay Qb4 QiV Qao QoX Qr6.
Import QgQ Qb1 QaG Qat Qah Qaz QAx QxI QfQ QmM Qee QaF Qx8 QbF Qbu Qbc Qai QY QG Qge Qvx Qzs.
Import BBCopy QbD QdU QaH.
Import Qas QT Qap Qs4 QQ Qac QJ Qab Qaj QN QZ Qaa.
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
Import Qas QZ QT Qaa Qap Qah Qs4 QQ QbF Qac Qai QJ QY QN Qat QG Qab Qfp.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QgA Qb1 QaF Qap QaG QbD Qah QQ QbF Qbc Qac QhV Qai QJ QY QN QG QXY QUa QaI Qaz Qov QT QgZ Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbc.
Import Qa3 QbD Qcj QY Qiq QmW QgA QdJ QaG Qb1 Qkh QZ QaF Qaa Qab Qac QfW Qfp Ql5 QfY QeJ Qa2 Qb4 Qbp Qb7 Qcm Qao Qay QaP QbS Qam Qf4 Qee Qjv.
Import QhH Qah QQ Qai QcE BBCopy.
Import QgZ Qeb.
Import SourceSemantics.
Import QeJ.
Import QlE BBPc Q5Q QlP Qus Qb4 Qr6 Qgd QUa QXY.
Import Q4T Qxi QeG.
Import QGr QBS QwW QpI Qa2 Qaa QdU QhH Qyf Qaj Qs4 Qdf QxI QbIr Qag Qzs QdJ.
Import Q1K QbIl Qab SiteTracker.
Import QAx QfY Qas QT QfQ Qee Qx8 QbF Qbu Qbc QY Qge Qvx.
Import QD2 FirstDirectRows Qzk Qbz Qaz.
Import QgA QbSb Qgd BBCopy QcE Qsm QcKB QmM Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QaG QbD Qah QaI Qcj QUa QcNy QcNo QcKA QcKS QcK7 Qbp QaP QQ QaH Qac Qai Qay QJ QN QYd QG Qao QoX.
Import QQz QcPg QcPv QZ.
Import HostMemory.
Import QfY QeJ QcE Qsm Qcm FrameIterationWork Qa3 QbS Qam Qbp QaP Qay Qb4 QiV Qao QoX Qr6.
Import QgQ Qb1 QaG Qat Qah Qaz QAx QxI QfQ QmM Qee QaF Qx8 QbF Qbu Qbc Qai QY QG Qge Qvx Qzs.
Import BBCopy QbD QdU QaH.
Import Qas QT Qap Qs4 QQ Qac QJ Qab Qaj QN QZ Qaa.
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
Import Qas QZ QT Qaa Qap Qah Qs4 QQ QbF Qac Qai QJ QY QN Qat QG Qab Qfp.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QgA Qb1 QaF Qap QaG QbD Qah QQ QbF Qbc Qac QhV Qai QJ QY QN QG QXY QUa QaI Qaz Qov QT QgZ Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbc.
Import Qa3 QbD Qcj QY Qiq QmW QgA QdJ QaG Qb1 Qkh QZ QaF Qaa Qab Qac QfW Qfp Ql5 QfY QeJ Qa2 Qb4 Qbp Qb7 Qcm Qao Qay QaP QbS Qam Qf4 Qee Qjv.
Import QhH Qah QQ Qai QcE BBCopy.
Import QgZ Qeb.
Import SourceSemantics.
Import QeJ.
Import QlE BBPc Q5Q QlP Qus Qb4 Qr6 Qgd QUa QXY.
Import QcYw Q4T Qco9 Qxi QEG QDn QGn QyA Q4q QbP QbJ Qhh Qo2 QjK Qih QE2 QGh Qao Qay QdKo QdKp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem Ykek {F}(s t:state 64 F)ev rec tail origin stack n amount:nested_frames origin stack((ev,rec)::tail) ->YaC s ev rec tail ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yeu s t ev rec ->YJa t(ev,rec)+amount<=YJa s(ev,rec) ->Yfx s n ->exists m,Yfx t m/\m+amount<=n.
Proof.
intros Nest(Es&Rs&Spill)Et Rt Obs Drop Input.
destruct(YaK _ _ _ Nest)as((_&Gap&_) &_).
assert(High:YYy tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaK _ _ _ Old)as(G&_);exact(YbUa parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Yhk t tail=Yhk s tail).
{ apply(Y83 s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YqU s t ev rec _ _ Spill(proj1(Yra _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Yhk s((ev,rec)::tail)).
{ apply(YHY s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
exists(Yhk t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto 8|].
rewrite N;change(YJa t(ev,rec)+Yhk t tail+amount<=YJa s(ev,rec)+Yhk s tail);lia.
Qed.
Definition YLl {F}(x:state 64 F):=exists ev rec,Yiq x ev rec/\YH ev/\w2n rec+104<=w2n ev/\spendable x ev<100.
Definition charged_call(start:S)(x y:S)pc(byte:word 8):=let en:=Ybp(YaZ(dec_clock x))pc in forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->mapped en ->YaE x ev rec ->Yiq en ev rec ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev ->YdX en u ev rec/\ forall z rv,evaluate(dispatcher,Ya2 en(w2w byte))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev.
Theorem charged_round input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte<>253 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ(dec_clock x))pc in eval en Yar=Some(ValWord(w2w byte)) ->Yb4 start x ->YlF x ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yfx x credit ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->charged_call start x y pc byte -> (exists m,Yfx y m/\m+100<=credit) \/YLl x.
Proof.
intros D start NR Pc en Fetch Bank Meter Loop On Run Pot W NC Rule.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
pose proof Bank as(ev&rec&tail&origin&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(Yk6 _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(Ym9(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yk6 _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya7 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Yiq en ev rec).
{ refine(YrJ x en ev rec eq_refl(conj Live _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
destruct(N.lt_ge_cases(spendable x ev)100)as[Poor|Rich].
{ right;exists ev,rec;split;[exact Aligned|split;[exact Fr|split;[exact Gap|exact Poor]]]. }
left;destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yem x en ev eq_refl Buf)Fr Gap)as((Next&Keep) &Ret).
destruct(proj1(YeG u y ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
assert(Obs:Yeu(dec_clock x)y ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory y=memory u);exact(Keep a A). }
destruct(YEO(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
destruct(Yaox(dec_clock x)y j(proj1 Mx)Run W)as(e&Event&_&_).
assert(Em:empty_word x)by exact(Ye8 input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
assert(Debit:spendable y ev+100<=spendable(dec_clock x)ev).
{ destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YCC(dec_clock x)y j q(proj1 Mx)Run W Event).
- destruct Event as(p1&z&rv&P1&F1&_&Body&Ez);pose proof(YiD(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
change(spendable(Yj y)ev+100<=spendable en ev);rewrite Ez;exact(Ret z rv Body).
- destruct(YfTO(dec_clock x)y(opcode_failed b0 q h)j ev rec Mx Em Fr Gap Et Rt Run W Event NC)as[Keep0|Burn].
+exfalso;destruct Event as(p1&z&ex&P1&F1&_);destruct Keep0 as(p2&u2&P0&Raise).
rewrite P1 in P0;injection P0 as<-;pose proof(YfTR(Ybp(YaZ(dec_clock x))p1)_ b0(proj1 Mx)Raise)as Revert.
pose proof(YiD(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;lia.
+rewrite Burn;exact Rich. }
assert(Bit:YgL y ev rec<=1)by(unfold YgL;destruct(_&&_)%bool;lia).
refine(Ykek(dec_clock x)y ev rec tail origin stack credit 100 Nest(conj E(conj R(Qhb.Yhj x(dec_clock x)ev rec _ eq_refl Spill)))Et Rt Obs _(YMr x(dec_clock x)credit eq_refl eq_refl Pot)).
change(spendable y ev+1+YgL y ev rec+100<=spendable(dec_clock x)ev+1+YgL(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia.
Qed.
Lemma Ykel {F}(en z:state 64 F)op f p rv ev: (exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(p,One)) ->mapped en -> (forall v u,evaluate(p,set_locals FEMPTY(dec_clock(Ya2 en op)))=(Some(panSem.Return v),u) ->spendable u ev+100<=spendable en ev) ->evaluate(dispatcher,Ya2 en op)=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev.
Proof.
intros(cost&R)Fn M Pay Body.
destruct(Yl2 _ _ _ R(Ya2 en op)eq_refl)as(_&Eq&_);rewrite Eq in Body.
destruct(YaSz f p(Ya2 en op)z rv(proj1 M)(Yx4 _ _ Fn)Body)as(v&last&E&Mem&_).
pose proof(Pay v last E)as Drop.
unfold spendable,Ybw,Yl in*;rewrite Mem;exact Drop.
Qed.
Definition Ykem(start:S)lower byte head x y j pc(b:word 8):=reached QG.entry_call start driver head/\Qbp.driver_prefix head x/\Yam Yap x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yam Yap y=true/\lower<clock y/\Yb4 start x/\YlF x/\ source_work YA YR(dec_clock x)=Some j/\~YbS(dec_clock x)y j/\w2n b=byte/\ eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc/\eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) /\ ~Ytg(dec_clock x)b/\~Ys1(dec_clock x)b.
Theorem load_round input ctxt s0 k lower head x y j pc b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->dispatch_ready 84(Y5I start)start lower ->Ykem start lower 84 head x y j pc b ->charged_call start x y pc b.
Proof.
intros D start U P Ready(At&Past&On&Run&Next&Time&Bank&Meter&W&NC&Byte&Pc&Fetch&NE&NS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
intros u ev rec Site Call Tu Men Live Aligned Pe Fr Gap.
pose proof(YWc input ctxt s0 k lower 84(Y5I start)D ltac:(unfold Yf2;cbn[List.In];tauto)Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
pose(a:=en);assert(Frame:Yj en=Yj a)by reflexivity.
pose proof(proj1 Aligned)as Se;pose proof(proj2 Aligned)as Al.
assert(Low:lower<=clock u)by lia.
rename Run into Iter;pose proof Call as Run.
assert(Head:Y5I start en ev rec).
{ destruct Fields as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&H).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,aa,ak;split;[|rewrite Frame;exact H].
exact(Ynt a en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)L). }
pose proof(YhzZ input ctxt s0 k en u ev rec lower D U P Site Run Low Se Fr Head)as Cache.
pose proof(YhzY input ctxt s0 k en u ev rec lower D U P Site Run Low Se Cache)as Frames.
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&_).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k en D Site)as(block&kb&Lo&Kal&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k en bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
unfold w2w in*;rewrite Byte in*.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YQK _ _ en u _ _ _ sload_route Fn(reached_root _ _)Fetch Ms Run)as Body.
set(h:=set_locals FEMPTY(dec_clock(Ya2 en(n2w 84))))in*.
assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p v Here;pose proof(reached_trans _ _ _ _ _ _ Body Here)as R.
destruct(Ykt input ctxt s0 k en p v D Site R)as(block&B&K).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)ProofBatch0145.QGn.load_keeps_bs R))in B.
pose proof(eq_trans(eq_sym Bs)B)as B2;injection B2 as<-;exact K. }
assert(Sites:YQT h rec bs pl rows n bo arr tx log builder msg fence first ev).
{ refine(Frames h Body eq_refl _ _ _ _ _ _ _ _ _ _ _ _ aa ak _).
exact(Ynt en h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl L). }
split.
- exact(proj1(YgEf en u ev rec bs pl rows n bo arr tx log builder msg fence first kb aa ak Ms Fr Gap(conj Se Al)L Key ltac:(lazymatch type of Lo with(?b<= ?c)%N=>change(2701131776<=c)in Lo end;lia)Space Order All Sites Fetch Run)).
- intros z rv Disp;refine(Ykel en z _ _ _ rv ev sload_route Fn Ms _ Disp);intros v w Handler.
exact(Ykeh h bs pl rows n bo arr tx log builder msg fence first ev rec kb aa ak Ms(Ynt en h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl L) (proj1(proj1 Se))Fr Gap Key ltac:(lazymatch type of Lo with(?b<= ?c)%N=>change(2701131776<=c)in Lo end;lia)Space All Order Sites(conj Se Al)v w Handler).
Qed.
Theorem Yken input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaE s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec ->YdX s t ev rec/\ forall z rv,evaluate(dispatcher,Ya2 s(n2w 85))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable s ev.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yi0P input ctxt s0 k s D Site)as(bs&kb&Bs&Key&Fit&Fits).
assert(Route:exists cost,Ygr(n2w 85)dispatcher=Some(cost,Some(Ykv(strlit "op_sstore"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_sstore")=Some([],(Yh guestFn_op_sstore,One)))by(vm_compute;reflexivity).
pose proof(YQK _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch Ms Run)as At.
set(h:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 85))))in*.
pose proof(Yho s s h ev rec eq_refl(conj(conj St(fun _ _=>eq_refl))Buf))as Live.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(Ykt input ctxt s0 k s p u D Site Path)as(b&B&Sk).
rewrite(Yvm s u _(proj1 Ms)Path),Bs in B;injection B as<-;exact Sk. }
split.
- refine(Y7D s t ev rec _ Fetch Ms Fr Gap _ Run);intros z r Step Good.
refine(YAT(Ya2 s(n2w 85))z _ _ _(fun x=>YdX s x ev rec)r Route(Yx4 _ _ Fn)eq_refl Ms _ _ Step Good).
+intros x y Eq B;exact(YsT s x y ev rec Eq B).
+intros y o Body Flow.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
exact(proj1(proj1(YidS s h y ev rec kb bs lower o Ms Fr Gap Key Fit Fits All(Frames h At eq_refl)Live Body Flow ltac:(lia)))).
- intros z rv Disp;refine(Ykel s z _ _ _ rv ev Route Fn Ms _ Disp);intros v y Body.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
exact(Ykej s h ev rec kb bs lower Ms Fr Gap Key Fit Fits All(Frames h At eq_refl)Live v y Body ltac:(lia)).
Qed.
Theorem Ykeo input ctxt s0 k lower head x y j pc b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ynp start lower ->dispatch_ready 85(Yxx lower)start lower ->Ykem start lower 85 head x y j pc b ->charged_call start x y pc b.
Proof.
intros D start Warm Ready(At&Past&On&Run&Next&Time&Bank&Meter&W&NC&Byte&Pc&Fetch&NE&NS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
intros u ev rec Site Call Tu Men Live Aligned Pe Fr Gap.
assert(Buf:Yad x ev)by exact Pe.
pose(a:=en);pose proof Call as Call';clear Call;rename Call' into Call.
assert(TimeU:clock y<=clock u)by exact Tu.
pose proof(YWc input ctxt s0 k lower 85(Yxx lower)D ltac:(unfold Yf2;cbn[List.In];tauto)Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Memory.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)as(e&r&aa&ak&_&_&_& (Act&_) &L).
pose proof(YeG x a ev rec eq_refl Live)as Sa.
pose proof Sa as((Act2&_) &_).
unfold YF in Act,Act2;rewrite Act2 in Act;injection Act as<-.
unfold w2w in*;rewrite Byte in*.
exact(Yken input ctxt s0 k a u ev rec lower D Site Fetch Call ltac:(lia)Sa(Yem x a ev eq_refl Buf)Fr Gap(Yi0X input ctxt s0 k a ev rec lower bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 aa ak D Site Sa Fr L Memory)).
Qed.
  Theorem Ykep input ctxt s0 k cut(x y:S)n j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWC start cut ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<clock y ->Yb4 start x ->YlF x ->Yfx x n ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->List.In(w2n b) [84;85] ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> (exists m,Yfx y m/\m+100<=n) \/YLl x.
Proof.
intros D start(Layout&U&P&Warm&Light&_)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(YPY start x(proj1 M)At)as(head&Top&Past).
refine(charged_round input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;destruct In as[H|[H|[]]];rewrite<-H;discriminate. }
destruct(classic(Ytg(dec_clock x)b \/Ys1(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Case':Ytg en b \/Ys1 en b)by exact Short.
destruct(YgEl en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B&_&_).
split;[exact B|intros z rv Body;exfalso].
refine(YjUc en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In|- *;tauto. }
pose proof Light as(_&_&_&_&Ld&St&_).
cbn[List.In]in In;destruct In as[H|[H|[]]].
- refine(load_round input ctxt s0 k(cut+1)head x y j pc b D U P Ld _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Ykeo input ctxt s0 k(cut+1)head x y j pc b D Warm St _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End QrP.
Module QHg.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem QSF.
Import words.
Import Qww QAw Qao QJ QaP Qf0 Qiu.
Import Qa2 Qa3 QaH Qay QbM FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma same_some {A} (a b:A):Some a=Some b ->a=b.
Proof. congruence. Qed.
  Definition Ykeq unit cheap dear cap room:=4+(4+cheap)*cap+dear*(room/unit+2).
Definition Yker {F} (s:state 64 F):=forall r t k,evaluate(Yce,s)=(r,t) ->r<>Some TimeOut ->source_work YA Yce s=Some k ->k<=4.
Lemma Ykes {F} (s:state 64 F):~Ym1 s ->Yker s.
Proof.
intros Off r t k E NT W;unfold Yce in*;rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
destruct(eval s Yap)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;reflexivity].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in W;[injection W as<-;reflexivity|].
exfalso;apply Off;exists v;split;[exact G|intro e;apply(proj2(bool_decide_spec _))in e;congruence].
Qed.
    End QHg.
Module QsJ.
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
Import Qky QuZ Qjv QBv Qwa QfY Qiq QT Qkz QU Qmp Qvr QaF QeG Qiu Qcm FrameIterationWork Qa3 QbS Qam Qah QaQ QAa QoL Qb6 QaP QQ QdH QFO QFT QHl QEG QHm QE7 QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QEy QfW Qac Qay QqR QJ QyS QN Qgs QG Qao Qa2.
Import Qee.
Import QkV QCY.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QY QN QEG QE7 QEy QGh QGT Qpx QGr QxI Qyf Qaz QBS Qa2 QaH.
Import Qao Qay QJ Qbc QfQ QaC QbS FrameIterationWork Qcm QlP.
Import Qcy Qb6 QbL QGX QGY QqR QaP Qzk QHU Qfz Qfl Qcl Qsf QwT QrP.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Lemma Yket {F} ck(s t:state 64 F)j j2:panSem.code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some j ->YbS(more ck s)(more ck t)j2 ->YbS s t j.
Proof.
intros C E W(mid2&u2&q&Sel&Done&_).
destruct(Yahs _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YMn _ _ _ _ _ Body B)as(mid&i&h&Select&J&Finish&H& ->).
pose proof(YOY ck _ _ _ _ Select ltac:(discriminate))as Again.
pose proof(f_equal snd(eq_trans(eq_sym Again)Sel))as Same;cbn[snd]in Same;subst mid2.
change(Ya mid(strlit "done")(n2w 1))in Done.
destruct(Yaht _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change(j=2+(1+i+h))in K;lia.
- exfalso;destruct(YVI _ _ Call)as(byte&Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yahy(Ybp(YaZ s)pc)u n C Call N).
unfold Ybp,YaZ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcX,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold Ya in Done,Dl;rewrite Done in Dl;injection Dl as Dl;discriminate Dl.
Qed.
  Definition YQZ v:=match Ygr(n2w v:word 64)dispatcher with Some(c,_)=>c|None=>0 end.
Definition storage_cheap:=Eval vm_compute in N.max(YQZ 84+(4+load_early)) (YQZ 85+(4+store_early)).
Lemma load_route_steps:Ygr(n2w 84:word 64)dispatcher=Some(YQZ 84,Some(Ykv(strlit "op_sload"))).
Proof. vm_compute;reflexivity. Qed.
Lemma store_route_steps:Ygr(n2w 85:word 64)dispatcher=Some(YQZ 85,Some(Ykv(strlit "op_sstore"))).
Proof. vm_compute;reflexivity. Qed.
Lemma load_steps_bound:YQZ 84+(4+load_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Lemma store_steps_bound:YQZ 85+(4+store_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Theorem poor_round input ctxt s0 k(x y:S)i j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR x ->evaluate(YR,x)=(None,y) ->source_work YA YR x=Some i ->~YbS x y i ->List.In(w2n b) [84;85] ->eval x(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ x)pc in eval en Yar=Some(ValWord(w2w b)) ->source_work YA dispatcher(Ya2 en(w2w b))=Some j ->YLl x ->j<=storage_cheap.
Proof.
intros D start Iter Run W NC In Pc en Fetch J(ev&rec&Al&Fr&Gap&Poor).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yk6 _ start x y i pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(Ym9 x y i(proj1 Mx)Run W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Yaov x y i(proj1 Mx)Run W)as[Clean|(p&b' &z&j2&P1&F1&J2&Ends)];[contradiction|].
rewrite Pc in P1;injection P1 as<-.
pose proof(YiD x pc pc b' b Pc Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b'.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(Yi0P input ctxt s0 k en D Site)as(bs&kb&Bs&Key&Fit&Fits).
change(w2n Qad.Yy)with 2952790016 in Fit,Fits.
assert(Ran:exists r,evaluate(dispatcher,Ya2 en(w2w b))=(r,z) /\r<>Some TimeOut).
{ destruct Ends as[(rv&E&_)|(exn&h&E&_)];eexists;(split;[exact E|discriminate]). }
destruct Ran as(r&Ran&Nt).
assert(One:forall v f body n,w2n b=v ->Ygr(n2w v:word 64)dispatcher=Some(YQZ v,Some(Ykv f)) ->FLOOKUP Yi f=Some([],(Yh body,One)) ->List.In body[guestFn_op_sload;guestFn_op_sstore] ->before Yqe 100 early_table Ykef[] (Yh body)=Some n ->j<=YQZ v+(4+n)).
{ intros v f body n Byte Route Fn Member Quote.
assert(Word:(w2w b:word 64)=n2w v)by(unfold w2w;now rewrite Byte).
rewrite Word in*.
pose proof(YQK _ _ en u _ _ _(ex_intro _ _ Route)Fn(reached_root _ _)Fetch Me Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(Ya2 en(n2w v))))in*.
assert(All:forall p u0,reached(Yh body)h p u0 ->FLOOKUP(globals u0)Qbz.sk_key=Some(ValWord(YE bs))).
{ intros p u0 Here;pose proof(reached_trans _ _ _ _ _ _ Body Here)as Path.
destruct(Ykt input ctxt s0 k en p u0 D Site Path)as(b1&B1&Sk).
rewrite(Yvm en u0 _(proj1 Me)Path),Bs in B1;injection B1 as<-;exact Sk. }
pose proof(Yl2 _ _ _ Route(Ya2 en(n2w v))eq_refl)as(_&Eq&Price).
rewrite Eq in Ran.
destruct(Yaz YA(Ykv f)(Ya2 en(n2w v)))as(l&L);rewrite L,J in Price.
assert(j=YQZ v+l)by exact(Ykde _ _ Price);subst j.
destruct(Ykdi f _ _ z r l(Me:mapped(Ya2 en(n2w v)))Fn Ran Nt L)as(r' &u' &h' &E' &Nt' &H' &Le).
pose proof(poor_handler body h u' ev rec kb(YE bs)n r' h' Member(Me:mapped h)Fr Gap Key Fit Fits All(YrJ x h ev rec eq_refl Al)Poor Quote E' Nt' H');lia. }
cbn[List.In]in In;destruct In as[H|[H|[]]].
- refine(N.le_trans _ _ _(One 84 _ _ _(eq_sym H)load_route_steps _(or_introl eq_refl)load_early_checked)load_steps_bound).
vm_compute;reflexivity.
- refine(N.le_trans _ _ _(One 85 _ _ _(eq_sym H)store_route_steps _(or_intror(or_introl eq_refl))store_early_checked)store_steps_bound).
vm_compute;reflexivity.
Qed.
  Theorem Ykeu input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YoL start ->Yhl start ->YjWS start 1.
Proof.
intros D start(T&Full)Checked.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(Yfa start M(Qaw.Yaa _ _ _ D)(Yfb _(proj1 M)Checked))as(U0&P0).
destruct(Ycd _ _ _ U0 P0)as(U&P).
destruct(Ycd _ _ _ U P)as(U2&P2).
destruct(Full 0 U P)as((_&Inside) &_).
pose proof(proj1(proj2(proj2(Full 1 U2 P2))))as Roll.
destruct(Inside(N.le_0_l _))as((Seeds&_) &Ready&Au&Inflight&Heads&Debits&Steps&Warm&Light&Paid&Create&Clean).
refine(conj Roll(conj U2(conj P2(conj Warm(conj Light(conj Paid(conj Create(conj Clean(conj _ _))))))))).
- exact(YjWW input ctxt s0 k 1 D Roll U P Seeds Inflight).
- exact(YjWX input ctxt s0 k 0 D U P Ready Au(T 1 U P)Heads Debits Steps).
Qed.
  Definition storage_rounds root(start:S):=forall s t credit j b i,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->Yfx s credit ->evaluate(YR,dec_clock s)=(None,t) ->Ym1 t ->source_work YA YR(dec_clock s)=Some j ->List.In(w2n b) [84;85] ->~YbS(dec_clock s)t j ->YvB(dec_clock s)t b i ->j<=139+i ->j<=139+storage_cheap \/exists m,Yfx t m/\m+100<=credit.
Theorem storage_from_raised input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWS(set_clock(k+3)s0)1 ->storage_rounds QG.entry_call start.
Proof.
intros D start Prem s t credit j b i At M Act Tick Pot Run Act' W In NC(pc&Pc&Fetch&I)Le.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YjTV 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YjTS).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YOY;[exact Run|discriminate]).
assert(On:Yam Yap x=true)by(apply YS7;[exists v;auto|lia]).
assert(On':Yam Yap y=true)by(apply YS7;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yce x)by(rewrite Up;exact(YjTZ 3 _ _ _ _ At)).
destruct(YPY _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
destruct(Yaz YA YR(dec_clock x))as(j2&W2).
assert(NC2:~YbS(dec_clock x)y j2).
{ intro Clean;apply NC;rewrite Dx in Clean;exact(Yket 3(dec_clock s)t j j2(proj1 M)Run W Clean). }
assert(Pc2:eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc)by(rewrite Dx,YLh;exact Pc).
assert(Fetch2:eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b))).
{ rewrite Dx;change(Ybp(YaZ(more 3(dec_clock s)))pc)with(more 3(Ybp(YaZ(dec_clock s))pc));rewrite YLh;exact Fetch. }
destruct(Ykep input ctxt s0(k+3)1 x y credit j2 pc b D(YjWT _ _ Prem)Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s credit Pot)W2 NC2 In Pc2 Fetch2)as[(m&Pm&Deep)|Poor].
- right;exists m;split;[exact(YkP 3 t m Pm)|exact Deep].
- left.
assert(Poor':YLl(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(YrJ x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC In Pc Fetch I Poor')as Small.
lia.
Qed.
  Lemma Ykev P c:covered_starts P ->covered_starts(fun input ctxt s0 k=>P input ctxt s0(k+c)).
Proof.
intros H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
pose proof(evaluate_add_clock_eq _ _ _ _ c(conj Run(YikI res out Good)))as Lift.
exact(H input Gas out events Beh Cover Req Payload Raw Len ctxt s0(k+c)res(set_clock(clock t+c)t)Decls D Lift Good).
Qed.
  End QsJ.
Module QFR.
Import QE7 QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX QcLU QbTZ QbT6 QbT7 QbT5 QxL QxN Qxo QiZ QcNp QcoB QhA QnI Qae2 Qnj Qha QgV Qkb QiP QgM Qwt Qlc QpE QV0 Qmv QEx QR7 Qwz Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu QVW Qkz Qa9G QF7 Qa3C QPT Qgr QmN Qot Qgk Qcs Qef Q1E QbCq QbCu QbCt QbCl QbD0 Qqf QbD6 Qjy Qarr Qe0 Qr7 QbDl Qqb QbDp QXc QdH QoT Qf0 Q4G QAw QeG Qww QP5 QnC QiN QE1 QtL QiF QgI QaQ QYL Qbe Qadc QwK Qvj Qgp QbCT QbDO QbCW QfF Qg2 Qil QiK Qar5 QiB Qdx QjF QBh Qj5 Qdc.
Import ProtectedGlobal.
Import QaX QhI QgP QbY QfS Qa9 Qpy QMs QKr Q1c QK4 QCO QkO QbX QtK QmZ.
Import MessageFields QIY.
Import Qa7 QaM QbM QSF QbAR QoL QaT Qhl QR6 Qby QrE QC0 Qdl QWL Qw7 QcoA Qd0Q QwW QpI QbOy Qyf Qdf QbIr Qag.
Import Q1K QbIl SiteTracker.
Import QKZ QD2 QKm FirstDirectRows Qzk Qbz QbSb QcKB.
Import QcNy QcNo QcKA QcKS QcK7 QYd QQz QcPg QcPv QdN Qqn Qsm Qgv QiV QoX QgQ QYG QxI QmM Qbu Qge Qzs QdU Qaj.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat Qad.
Import lemmas.
Import asm.
Import alignment.
Import Qap QbF QhV QaI Qaz Qov QT Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QaH QJ FrameIterationWork Qbc Qa3 QbD Qar Qcj QY.
Import Qiq QmW QgA QdJ QaG Qb1 Qkh QaF Qab Qac Qhq QfW Qfp Ql5 QfY Qa2 Qbp Qb7 Qcm Qao Qay QaP QbS Qam Qf4 Qee Qjv QhH Qah QQ Qai.
Import QcE BBCopy QgZ Qeb.
Import SourceSemantics.
Import Qga QeJ BBPc Q5Q QlP Qus.
Import Qb4 Qr6 QmT Qfw Qgd QUa QXY Q6c QbTa QcYw Q4V Qs8 Q4T Qco9 QEG QDn Qd0R QHm QHn QHl QG8 QGn QGW QF6.
Import QEG QDn Qd0R QHm QHn QHl QG8 QGn QGW QF6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation scratchStart:=2952790016%N.
  Definition Ykew {F}(s y:state 64 F):=forall ev rec,YaE s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdX s y ev rec.
Definition Ykex(start:S)lower(Kind:S->S->N->Prop):=forall head x y,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Yb4 start x ->YZ x ->YlF x ->forall credit,Yfx x credit ->forall j,source_work YA YR(dec_clock x)=Some j ->Kind(dec_clock x)y j ->forall e,Ytx(dec_clock x)y e ->YRX e ->YSa e=false ->YRJ e=false ->Ykew(dec_clock x)y.
Theorem Ykey input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte<>253 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ(dec_clock x))pc in eval en Yar=Some(ValWord(w2w byte)) ->Yb4 start x ->YZ x ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yfx x credit ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j -> (forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YaE x ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdX en u ev rec) -> (forall u z rv ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YaE x ev rec ->YH ev ->w2n rec+104<=w2n ev ->evaluate(dispatcher,Ya2 en(w2w byte))=(Some(panSem.Return rv),z) ->spendable z ev<spendable en ev) ->forall e,Ytx(dec_clock x)y e ->YRX e ->YSa e=false ->YRJ e=false ->Ykew(dec_clock x)y.
Proof.
intros D start NR Pc en Fetch Bank Arena Loop On Run Pot W NC Keep Pay e _ _ _ _ ev rec Live Fr Gap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(Yk6 _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(Ym9(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yk6 _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya7 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
exact(YsT en u y ev rec(f_equal(@Yx _)End)(Keep u ev rec Site Call Time Live Fr Gap)).
Qed.
Theorem Ykez input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ(dec_clock x))pc in eval en Yar=Some(ValWord(w2w byte)) ->Yb4 start x ->YZ x ->YlF x ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yfx x credit ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j -> (forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->mapped en ->YaE x ev rec ->Yiq en ev rec ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev ->YdX en u ev rec/\spendable u ev<=spendable en ev/\ forall z rv,evaluate(dispatcher,Ya2 en(w2w byte))=(Some(panSem.Return rv),z) ->spendable z ev<spendable en ev \/YjUd z) ->forall e,Ytx(dec_clock x)y e ->YRX e ->YSa e=false ->YRJ e=false ->Ykew(dec_clock x)y.
Proof.
intros D start Pc en Fetch Bank Arena Meter Loop On Run Pot W NC Rule e _ _ _ _ ev rec Live Fr Gap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(Yk6 _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(Ym9(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yk6 _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya7 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
assert(Live':YaE x ev rec)by exact Live.
pose proof(proj1(proj1 Live'))as Ev.
assert(Al:Yiq en ev rec).
{ refine(YrJ x en ev rec eq_refl(conj Live' _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_).
unfold YF in Ev,A;rewrite Ev in A;injection A as<-;exact L. }
assert(Buf:Yad en ev).
{ refine(Yem x en ev eq_refl _).
destruct Bank as(a&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;unfold YF in*;rewrite E in Ev;injection Ev as<-;exact B. }
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live' Al Buf Fr Gap)as(B&_).
exact(YsT en u y ev rec(f_equal(@Yx _)End)B).
Qed.
Theorem Ykf0 input ctxt s0 k lower byte precondition:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in List.In byte Yf2 ->byte<>253 ->dispatch_ready byte precondition start lower -> (forall a en u(b:word 8)ev rec,Yj en=Yj a ->reached QG.entry_call start Yz en ->w2n b=byte ->eval en Yar=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->lower<=clock u ->YaE a ev rec ->YaE en ev rec ->Yad a ev ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev ->precondition a ev rec ->YdU en ev ->YeD en ->YdX en u ev rec/\ forall z rv,evaluate(dispatcher,Ya2 en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev<spendable en ev) ->Ykex start lower(Yw8 byte).
Proof.
intros D start Writer NR Ready Step head x y At Past On Run Next Time Bank Arena Meter credit Pot j W(NC&pc&b&Byte&Pc&Fetch&NE&NS).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Al:forall ev rec,YaE x ev rec ->YdU en ev).
{ intros ev rec((Ev&_) &_);destruct Meter as(base&c& (_&a&r&A&_&L&_) &_).
unfold YF in Ev,A;rewrite Ev in A;injection A as<-;exact L. }
pose proof(proj1(Ysc x en Meter eq_refl))as Copy.
assert(Buf:forall ev rec,YaE x ev rec ->Yad x ev).
{ intros ev rec((Ev&_) &_);destruct Bank as(a&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;unfold YF in*;rewrite E in Ev;injection Ev as<-;exact B. }
assert(Facts:forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YaE x ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdX en u ev rec/\ forall z rv,evaluate(dispatcher,Ya2 en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev<spendable en ev).
{ intros u ev rec Site Call Tu Live Fr Gap.
pose proof(YWc input ctxt s0 k lower byte precondition D Writer Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
exact(Step en en u b ev rec eq_refl Site Byte Fetch Call ltac:(lia)(YeG x en ev rec eq_refl Live) (YeG x en ev rec eq_refl Live)(Yem x en ev eq_refl(Buf ev rec Live)) (Yem x en ev eq_refl(Buf ev rec Live))Fr Gap Fields(Al ev rec Live)Copy). }
refine(Ykey input ctxt s0 k b x y credit j pc D _ Pc Fetch Bank Arena Loop On Run Pot W NC _ _).
- now rewrite Byte.
- intros u ev rec Site Call Tu Live Fr Gap;exact(proj1(Facts u ev rec Site Call Tu Live Fr Gap)).
- intros u z rv ev rec Site Call Tu Live Fr Gap Body;exact(proj2(Facts u ev rec Site Call Tu Live Fr Gap)z rv Body).
Qed.
Theorem Ykf1 input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in List.In(w2n byte)Yg4w -> (Ytg(dec_clock x)byte \/Ys1(dec_clock x)byte) ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w byte)) ->Yb4 start x ->YZ x ->YlF x ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yfx x credit ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->forall e,Ytx(dec_clock x)y e ->YRX e ->YSa e=false ->YRJ e=false ->Ykew(dec_clock x)y.
Proof.
intros D start In Case Pc Fetch Bank Arena Meter Loop On Run Pot W NC.
refine(Ykez input ctxt s0 k byte x y credit j pc D Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Case':Ytg en byte \/Ys1 en byte)by exact Case.
destruct(YgEl en u ev rec byte Case' Fetch Me Fr Gap Al Call)as(B&_&Pay).
split;[exact B|split;[exact Pay|]].
intros z rv Body;exfalso;exact(YjUc en z ev rec byte rv In Case' Me Fr(proj1(proj1 Al))Body).
Qed.
Theorem Ykf2 input ctxt s0 k(rev:bool)(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte=YN4 rev ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w byte)) ->Yb4 start x ->YZ x ->YlF x ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yfx x credit ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->forall e,Ytx(dec_clock x)y e ->YRX e ->YSa e=false ->YRJ e=false ->Ykew(dec_clock x)y.
Proof.
intros D start Byte Pc Fetch Bank Arena Meter Loop On Run Pot W NC.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
refine(Ykez input ctxt s0 k byte x y credit j pc D Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
unfold w2w in*;rewrite Byte in*.
destruct(YgCf input ctxt s0 k rev D M _ u ev rec Site Fetch Me Fr Gap Al Buf Arena x Meter eq_refl Call)as(B&_&Pay).
split;[exact B|split;[exact Pay|]].
intros z rv Body;right.
refine(YjUm _ z _ _ _ rv(output_nullary rev)(output_code rev)_ Me Body).
destruct rev;[exact(proj1(proj2 halting_bodies))|exact(proj1 halting_bodies)].
Qed.
Theorem Ykf3 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->dispatch_ready 255 Yt9 start lower ->Ykex start lower(Yw8 255).
Proof.
intros D start U P Ready head x y At Past On Run Next Time Bank Arena Meter credit Pot j W(NC&pc&b&Byte&Pc&Fetch&NE&NS).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
refine(Ykez input ctxt s0 k b x y credit j pc D Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Site Call Tu Me Live Al Buf Fr Gap.
pose proof(YWc input ctxt s0 k lower 255 Yt9 D ltac:(unfold Yf2;cbn[List.In];tauto)Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
unfold w2w in*;rewrite Byte in*.
destruct(YidZ input ctxt s0 k en u ev rec lower D U P Site Fetch Call ltac:(lia)Fields Buf)as((_&_&Pay) &_&_).
split;[exact(proj1(Yi3p input ctxt s0 k en u ev rec lower D U P Site Fetch Call ltac:(lia)Fields Buf))|split;[exact Pay|]].
intros z rv Body;right.
refine(YjUm en z(n2w 255)(strlit "op_selfdestruct")(Yh guestFn_op_selfdestruct)rv _ _(proj2(proj2 halting_bodies))Me Body);vm_compute;[eexists|];reflexivity.
Qed.
Theorem Ykf4 input ctxt s0 k(b:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgCe start(w2n b) ->YjVQ start(w2n b) ->w2n b<>253 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->Yb4 start x ->YZ x ->YlF x ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yfx x credit ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->forall e,Ytx(dec_clock x)y e ->YRX e ->YSa e=false ->YRJ e=false ->Ykew(dec_clock x)y.
Proof.
intros D start Stay Strict NR Pc Fetch Bank Arena Meter Loop On Run Pot W NC.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Al:forall ev rec,YaE x ev rec ->Yiq en ev rec).
{ intros ev rec Live;refine(YrJ x en ev rec eq_refl(conj Live _)).
destruct Live as((Ev&_) &_);destruct Meter as(base&c& (_&a&r&A&_&L&_) &_).
unfold YF in Ev,A;rewrite Ev in A;injection A as<-;exact L. }
assert(Buf:forall ev rec,YaE x ev rec ->Yad en ev).
{ intros ev rec((Ev&_) &_);refine(Yem x en ev eq_refl _).
destruct Bank as(a&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;unfold YF in*;rewrite E in Ev;injection Ev as<-;exact B. }
refine(Ykey input ctxt s0 k b x y credit j pc D NR Pc Fetch Bank Arena Loop On Run Pot W NC _ _).
- intros u ev rec Site Call Tu Live Fr Gap.
exact(proj1(Stay en u ev rec Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap(Al ev rec Live)(Buf ev rec Live)Arena x Meter eq_refl Call)).
- intros u z rv ev rec Site Call Tu Live Fr Gap Body.
exact(Strict en u ev rec Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap(Al ev rec Live)(Buf ev rec Live)Arena x Meter eq_refl Call z rv Body).
Qed.
Theorem Ykf5 input ctxt s0 k(b:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in List.In(w2n b)YjVW ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->Yb4 start x ->YZ x ->YlF x ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yfx x credit ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->forall e,Ytx(dec_clock x)y e ->YRX e ->YSa e=false ->YRJ e=false ->Ykew(dec_clock x)y.
Proof.
intros D start In.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
apply(Ykf4 input ctxt s0 k b x y credit j pc D);cbn[YjVW List.In]in In.
- destruct In as[E|[E|[E|[E|[E|[]]]]]];rewrite<-E.
+exact(YgCp input ctxt s0 k D M).
+exact(YgD4 input ctxt s0 k true D M).
+exact(YgD4 input ctxt s0 k false D M).
+exact(YgCv input ctxt s0 k D M).
+exact(YgCx input ctxt s0 k D M).
- destruct In as[E|[E|[E|[E|[E|[]]]]]];rewrite<-E.
+exact(YjVU input ctxt s0 k D M).
+exact(YjVV start true M).
+exact(YjVV start false M).
+exact(YjVS start M).
+exact(YjVT start M).
- lia.
Qed.
Theorem Ykf6 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall byte,List.In byte Yoi ->dispatch_ready byte YiCL start lower) ->forall byte,List.In byte Yoi ->Ykex start lower(Yw8 byte).
Proof.
intros D start Logs byte In.
assert(Range:160<=byte<=164)by(unfold Yoi in In;cbn[List.In]in In;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(W:List.In byte Yf2)by(unfold Yoi in In;unfold Yf2;cbn[List.In]in*;tauto).
intros head x y At Past On Run Next Time Bank Arena Meter credit Pot j Wk(NC&pc&b&Byte&Pc&Fetch&NE&NS).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Facts:forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YaE x ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdX en u ev rec/\ forall z rv,evaluate(dispatcher,Ya2 en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev<spendable en ev).
{ intros u ev rec Site Call Tu Live Fr Gap.
assert(Buf:Yad x ev).
{ pose proof Live as((Ev&_) &_);destruct Bank as(a&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;unfold YF in*;rewrite E in Ev;injection Ev as<-;exact B. }
pose proof(proj1(Ysc x en Meter eq_refl))as Copy.
pose proof(YWc input ctxt s0 k lower byte YiCL D W(Logs byte In)head x y j pc b At Past On Run Next ltac:(lia)Bank Wk NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
destruct(Fields Copy)as(l&W0);change(YOq en ev rec l)in W0.
assert(ArenaE:YZ en)by exact Arena.
pose proof(path_mapped _ _ _ _ M Site)as Men.
pose proof(YeG x en ev rec eq_refl Live)as Se.
pose proof(Yem x en ev eq_refl Buf)as Be.
unfold w2w in*;rewrite Byte in*.
split.
- exact(proj1(Yj0k start en u ev rec l byte M Site Range Fetch Men Fr Gap Se W0 Be ArenaE Copy Call)).
- exact(YjVh start en u ev rec l byte M Site Range Fetch Men Fr Gap Se W0 Be ArenaE Copy Call). }
refine(Ykey input ctxt s0 k b x y credit j pc D _ Pc Fetch Bank Arena Loop On Run Pot Wk NC _ _).
- rewrite Byte;lia.
- intros u ev rec Site Call Tu Live Fr Gap;exact(proj1(Facts u ev rec Site Call Tu Live Fr Gap)).
- intros u z rv ev rec Site Call Tu Live Fr Gap Body;exact(proj2(Facts u ev rec Site Call Tu Live Fr Gap)z rv Body).
Qed.
Theorem Ykf7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YVE[60;59]start lower ->Ykex start lower(Yw8 49) /\Ykex start lower(Yw8 63) /\Ykex start lower(Yw8 59).
Proof.
intros D start U P Warm Core.
assert(Go:forall op,(op=ReadBalance \/op=ReadHash) ->forall byte,(byte=49 \/byte=63) ->List.In byte Yf2 ->n2w byte=YVa op ->Ykex start lower(Yw8 byte)).
{ intros op Which byte Acc In Code.
refine(Ykf0 input ctxt s0 k lower byte YU9 D In ltac:(lia) (YiBu _ _ _ Warm(YiBv _ _ _ Core)Acc)_).
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in*;rewrite Byte,Code in*.
pose proof(Yj0i a en ev rec Frame Sa Pa Fr Gap Head)as He.
split.
- exact(proj1(Yies op input ctxt s0 k lower en u ev rec D U P Site Which Fetch Run Low Se Pe Fr Gap He Al)).
- intros z rv Disp;exact(YjVk op input ctxt s0 k lower en u ev rec z rv D U P Site Which Fetch Run Low Se Pe Fr Gap He Al Disp). }
split;[apply(Go ReadBalance);first[reflexivity|now left|now right|cbn;tauto]|split;[apply(Go ReadHash);first[reflexivity|now left|now right|cbn;tauto]|]].
refine(Ykf0 input ctxt s0 k lower 59 YU9 D _ ltac:(lia) (YiBw[60;59]_ _ 59 Warm Core(or_intror(or_introl eq_refl)))_);[unfold Yf2;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in*;rewrite Byte in*.
pose proof(Yj0i a en ev rec Frame Sa Pa Fr Gap Head)as He.
split.
- exact(proj1(Yj0s input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap He Al)).
- intros z rv Disp;exact(YjVl input ctxt s0 k lower en u ev rec z rv D U P Site Fetch Run Low Se Pe Fr Gap He Al Disp).
Qed.
Theorem Ykf8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YVE[60;59]start lower ->Ykex start lower(Yw8 60).
Proof.
intros D start U P Warm Core.
refine(Ykf0 input ctxt s0 k lower 60 YU9 D _ _(YiBw[60;59]_ _ 60 Warm Core(or_introl eq_refl))_);[unfold Yf2;cbn[List.In];tauto|lia|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al Ready.
unfold w2w in*;rewrite Byte in*.
split.
- exact(proj1(Yj13 input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap Ready(Yj0i a en ev rec Frame Sa Pa Fr Gap Head)Al)).
- exact(YjVZ input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap Ready(Yj0i a en ev rec Frame Sa Pa Fr Gap Head)Al).
Qed.
Theorem Ykf9 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->dispatch_ready 71 YiBZ start lower ->Ykex start lower(Yw8 71).
Proof.
intros D start U P Ready.
refine(Ykf0 input ctxt s0 k lower 71 YiBZ D _ _ Ready _);[unfold Yf2;cbn[List.In];tauto|lia|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in*;rewrite Byte in*.
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&T).
split.
- exact(proj1(Yj0r input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Low Se Pe Fr Gap(Yfg a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix) (Yfh bs tx msg fence first a en ev Frame T)Al)).
- exact(YjVo input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Low Se Pe Fr Gap(Yfg a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix) (Yfh bs tx msg fence first a en ev Frame T)Al).
Qed.
Theorem YkfA input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in dispatch_ready 93 Yi2m start lower ->Ykex start lower(Yw8 93).
Proof.
intros D start Ready.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(Ykf0 input ctxt s0 k lower 93 Yi2m D _ ltac:(lia)Ready _);[unfold Yf2;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Fields Al _.
assert(Tab:Yi2m en ev rec).
{ destruct Fields as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&J).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;split.
- exact(YTt a en _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
- rewrite(f_equal(@globals 64 _)Frame:globals en=globals a);exact J. }
destruct(Yi2n input ctxt s0 k en ev rec D Site Tab)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&Before&After&J&Cap).
pose proof R as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k en D Site)as(block&kb&Lo&Kal&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Ykt input ctxt s0 k en _ _ D Site(reached_root _ _))as(b' &B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k en bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in*;rewrite Byte in*.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- exact(proj1(YgF8 en u ev rec bs pl rows n bo arr tx log builder msg fence first kb(path_mapped _ _ _ _ M Site)Fr Gap(conj Se Al)R Key ltac:(lazymatch type of Lo with(?b<= ?c)%N=>change(2701131776<=c)in Lo end;lia)Space Before After J Cap Sk Order Fetch Run)).
- intros z rv Disp.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
refine(YjUV en z _ _ _ rv ev tstore_route Fn Ms _ Disp);intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(Ya2 en(n2w 93))))in*.
pose proof(YgW en h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
assert(Lo8:88<=w2n kb)by(lazymatch type of Lo with(?b<= ?c)%N=>change(2701131776<=c)in Lo end;lia).
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Lo8 Space)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Good.
change(w2n Yy)with scratchStart in Lim.
exact(tstore_body_drop h y bs pl rows n bo arr tx log builder msg fence first ev rec kb v Ms Good(proj1(proj1 Se))Fr Gap Key ltac:(lazymatch goal with|- (?a<= ?b)%N=>change(a<=2952790016)end;lia)Before After J Cap Sk Order(conj Se Al)Body).
Qed.
Theorem YkfB input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->dispatch_ready 84(Y5I start)start lower ->Ykex start lower(Yw8 84).
Proof.
intros D start U P Ready.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(Ykf0 input ctxt s0 k lower 84(Y5I start)D _ ltac:(lia)Ready _);[unfold Yf2;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Fields Al _.
assert(Head:Y5I start en ev rec).
{ destruct Fields as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&H).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,aa,ak;split;[|rewrite Frame;exact H].
exact(Ynt a en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)L). }
pose proof(YhzZ input ctxt s0 k en u ev rec lower D U P Site Run Low Se Fr Head)as Cache.
pose proof(YhzY input ctxt s0 k en u ev rec lower D U P Site Run Low Se Cache)as Frames.
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&_).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k en D Site)as(block&kb&Lo&Kal&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k en bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
unfold w2w in*;rewrite Byte in*.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YQK _ _ en u _ _ _ sload_route Fn(reached_root _ _)Fetch Ms Run)as Body.
set(h:=set_locals FEMPTY(dec_clock(Ya2 en(n2w 84))))in*.
assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p v At;pose proof(reached_trans _ _ _ _ _ _ Body At)as R.
destruct(Ykt input ctxt s0 k en p v D Site R)as(block&B&K).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)ProofBatch0145.QGn.load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(Sites:YQT h rec bs pl rows n bo arr tx log builder msg fence first ev).
{ refine(Frames h Body eq_refl _ _ _ _ _ _ _ _ _ _ _ _ aa ak _).
exact(Ynt en h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl L). }
split.
- exact(proj1(YgEf en u ev rec bs pl rows n bo arr tx log builder msg fence first kb aa ak Ms Fr Gap(conj Se Al)L Key ltac:(lazymatch type of Lo with(?b<= ?c)%N=>change(2701131776<=c)in Lo end;lia)Space Order All Sites Fetch Run)).
- intros z rv Disp;refine(YjUV en z _ _ _ rv ev sload_route Fn Ms _ Disp);intros v y Handler.
exact(YjVp h y bs pl rows n bo arr tx log builder msg fence first ev rec kb aa ak v Ms(Ynt en h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl L) (proj1(proj1 Se))Fr Gap Key ltac:(lazymatch type of Lo with(?b<= ?c)%N=>change(2701131776<=c)in Lo end;lia)Space All Order Sites(conj Se Al)Handler).
Qed.
Theorem YkfC input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ynp start lower ->dispatch_ready 85(Yxx lower)start lower ->Ykex start lower(Yw8 85).
Proof.
intros D start Warm Ready head x y At Past On Run Next Time Bank Arena Meter credit Pot j W(NC&pc&b&Byte&Pc&Fetch&NE&NS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Facts:forall u ev rec,reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->clock y<=clock u ->YaE x ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdX a u ev rec/\ forall z rv,evaluate(dispatcher,Ya2 a(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev<spendable a ev).
{ intros u ev rec Site Call TimeU Live Fr Gap.
assert(Buf:Yad x ev).
{ destruct Bank as(e&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;pose proof(proj1(proj1 Live))as Ev;unfold YF in*;rewrite E in Ev;injection Ev as<-;exact B. }
pose proof(YWc input ctxt s0 k lower 85(Yxx lower)D ltac:(unfold Yf2;cbn[List.In];tauto)Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Memory.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)as(e&r&aa&ak&_&_&_& (Act&_) &L).
pose proof(YeG x a ev rec eq_refl Live)as Sa.
pose proof Sa as((Act2&_) &_).
unfold YF in Act,Act2;rewrite Act2 in Act;injection Act as<-.
unfold w2w in*;rewrite Byte in*.
exact(YjVt input ctxt s0 k a u ev rec lower D Site Fetch Call ltac:(lia)Sa(Yem x a ev eq_refl Buf)Fr Gap(Yi0X input ctxt s0 k a ev rec lower bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 aa ak D Site Sa Fr L Memory)). }
refine(Ykey input ctxt s0 k b x y credit j pc D _ Pc Fetch Bank Arena Loop On Run Pot W NC _ _).
- rewrite Byte;lia.
- intros u ev rec Site Call Tu Live Fr Gap;exact(proj1(Facts u ev rec Site Call Tu Live Fr Gap)).
- intros u z rv ev rec Site Call Tu Live Fr Gap Body;exact(proj2(Facts u ev rec Site Call Tu Live Fr Gap)z rv Body).
Qed.
End QFR.
Module QGU.
Import QNA QbtU QbtY QcYx QcYz QH3 Qbs9 QoL Qi4 QcYy QcZ0 Qq7 QrQ QbgK QkC QTa QSU QWj QrH QcZ8 QcZ9 Qgs QkK QpS Qbti Qbu1 Qbtw QbgS Qbth QcOJ QgV QcZ7 QuM Q3c QbtB QbuT QzG Qji QFJ QCM QRF QcZ1 QcZ2 QcZ6 Qlk QnK QhK QcJ QbSb Qhx QcOx QpF QcNH Qsm QiV QDh QoX QgQ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QgY.
Import lemmas.
Import asm.
Import alignment.
Import QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq QmW QgA Ql5 QfY QoP Qjv.
Import BBCopy.
Import SourceSemantics.
Import BBPc Qr6 QmT Qfw QdL.
Import Qgd QUa QXY QcoD Qs8 QbtI QBv QXZ Qbuh Qbv4 QbvA QLV QbFY QcMG QcMP QbFL QcB Q6b QcZD QcZF QcVs QbcU QbcX QbcT Qbv0 Qbgd QbuP Q0f QcZI Qbuz QbcY QcNU Q7n Q4t QcNR Qbcb Qbuk QFf Qql QSI QFY QcM1 QcNQ QcNZ QrE QcZO QbfW Qbun Qbuq Qbuo QHw QC0 QC1 QHr QbF Qbfn Qbus QcZB QWa Qbuv QGk Qyi Qbup Qbuw QGl Qzv Qbux Qbgn QbgU Qas QfZ QyV QcZJ QcZL QcZM QcZN QcZP QcZQ QcZR QcZC QcZS QcZH Qc8 QbJ Qo2 QjK Qih Qft QlE QuZ Qgm QE7 QeJ QbSw QlL QgZ Qeb Qzk QcE Qee QlP QWw QaQ Qby Qcm QEx Qkz QPT Qj5 Qcj QR7 Qvr Qdx Qkh Qfp QwK Qss Qa7 Qhh Qvj Qb1 Qea Qa2 Qarr Qgr QmN Qot Qgk QaH Qa3 Qb7 Qao Qay QaP Qap.
Import FrameIterationWork QkJ Qbc.
Import Qbp Qcs QbS Qef Q1E QbCq QbCu QbCt QbCW QbCl QdU QbD0 Qqb QBh Qdc QaS.
Import ProtectedGlobal.
Import QgW Qhy QaX QaT Qaw QU Qam Qaj QhI QaI QcA Qar QbY Qat QfS Qa9 Qbe Qgp Qge QbZR Qbsa Qbvz Qbvx QbZQ QblR QbYi QbiV QbiX Qdl QZ QT Qan QaF QaG QbD QaM QQ Qbu Qac Qai Qaq QJ.
Import Qab QY QN SiteTracker QcLU Qzs QbFM.
Import Qah QG Qaa QA8 Q4T QxL QxN Qxo Qhb QeG QbTZ QfW Q5Q QbsD QbsE QcoE QcZG QEG QDn QFK QFP QFQ QFT QFO QFR.
Import QEG QDn QFK QFP QFQ QFT QFO QFR.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition frames {F}(s:state 64 F)(l:nat):=exists ev rec chain,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\spill_chain s ev rec chain/\l=List.length chain.
Definition YkfD {F}(s y:state 64 F):=forall ev rec,YaE s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YF y ev/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Yeu s y ev rec.
Lemma YkfE {F}(s y:state 64 F):Ykew s y ->YkfD s y.
Proof. intros K ev rec L Fr Gap;destruct(K ev rec L Fr Gap)as(((E&R&_) &_) &O);exact(conj E(conj R O)). Qed.
Definition YkfF {F}(x y:state 64 F)n:=YkfD(dec_clock x)y \/exists m l,frames x l/\frames y(Datatypes.S l) /\Yfx y m/\m+98<=n.
Definition YkfG {F}(s:state 64 F)ev:=N.min 98(Ybw s ev 64).
Definition less98 {F}(s:state 64 F)ev:=set_memory(fun a=>if w2n a=?w2n(ev+n2w 64)%w then panSem.Word(n2w(Ybw s ev 64-YkfG s ev))else if w2n a=?w2n(ev+n2w 192)%w then panSem.Word(n2w(Ybw s ev 192-(98-YkfG s ev)))else memory s a)s.
Lemma YkfH {F}(s:state 64 F)ev i:Ybw s ev i<dimword 64.
Proof. unfold Ybw;destruct(Yl s ev _);apply w2n_lt. Qed.
Lemma YkfI {F}(s:state 64 F)ev:YH ev ->98<=spendable s ev ->spendable(less98 s ev)ev+98=spendable s ev.
Proof.
intros Fr Pos.
pose proof(YkfH s ev 64)as B1;pose proof(YkfH s ev 192)as B2.
assert(A:Ybw(less98 s ev)ev 64=Ybw s ev 64-YkfG s ev).
{ unfold Ybw at 1,Yl,less98;cbn[memory set_memory];rewrite N.eqb_refl,w2n_n2w;apply N.mod_small;lia. }
assert(B:Ybw(less98 s ev)ev 192=Ybw s ev 192-(98-YkfG s ev)).
{ unfold Ybw at 1,Yl,less98;cbn[memory set_memory].
rewrite(proj2(N.eqb_neq _ _)(slot_apart ev 192 64 Fr ltac:(lia)ltac:(lia)ltac:(lia))),N.eqb_refl,w2n_n2w;apply N.mod_small;lia. }
unfold spendable in*;rewrite A,B;unfold YkfG in*;lia.
Qed.
Lemma YkfJ {F}(s x:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (Yeu(less98 s ev)x ev rec<->Yeu s x ev rec).
Proof.
intros Fr Gap.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Same:forall a,YPS ev rec a ->memory(less98 s ev)a=memory s a).
{ intros a(Hit&_);unfold less98;cbn[memory set_memory].
assert(Ne:forall i,i=64 \/i=192 ->a<>(ev+n2w i)%w)by(intros i I;apply YWr;[exact(YdzQ ev rec a Gap Hit)|exact Top|destruct I as[->| ->];lia]).
destruct(w2n a=?w2n(ev+n2w 64)%w)eqn:Q;[apply N.eqb_eq in Q;exfalso;apply(Ne 64(or_introl eq_refl));apply(proj1(w2n_11 _ _));exact Q|].
destruct(w2n a=?w2n(ev+n2w 192)%w)eqn:R;[apply N.eqb_eq in R;exfalso;apply(Ne 192(or_intror eq_refl));apply(proj1(w2n_11 _ _));exact R|reflexivity]. }
split;intros H a Hit;[rewrite<-(Same a Hit)|rewrite(Same a Hit)];exact(H a Hit).
Qed.
Definition YkfK {F}(a:state 64 F)ev rec z:=98<=spendable a ev/\YmV(less98 a ev)z ev rec.
Definition YkfL {F}(s t:state 64 F)ev rec:Prop:=Yeu s t ev rec/\YdU t ev/\ ((YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<spendable s ev) \/exists child fresh kind msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\ YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\ kind<>n2w 0/\Yju t fresh ev rec kind msg/\YdU t child/\ spendable t ev+spendable t child+100<=spendable s ev).
Theorem YkfM {F}(s t:state 64 F)ev rec tail origin stack base n child fresh kind msg:nested_frames origin stack((ev,rec)::tail) ->YaC s ev rec tail ->YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->YH child ->w2n fresh+104<=w2n child ->w2n child+280<=w2n rec ->kind<>n2w 0 ->Yju t fresh ev rec kind msg ->YdU t ev ->YdU t child ->Yeu s t ev rec ->YgL s ev rec=1 ->spendable t ev+spendable t child+100<=spendable s ev ->YEA s base n ->YDk t base/\(exists next,Yfx t next/\next+98<=n) /\exists l,frames s l/\frames t(Datatypes.S l).
Proof.
intros Nest(Es&Rs&Spill)Et Rt Frame Room Below NZ Link Parent Child Obs On Drop(Input&e&r&A&C&Al&Ch&Kind).
unfold YF in A;change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))in Es.
rewrite Es in A;injection A as<-;rewrite Rs in C;injection C as<-.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
split.
- destruct(YgC1 s t base ev rec Gap Ch Kind Obs)as(Old&Root).
exists child,fresh;refine(conj Et(conj Rt(conj Child(conj _ Root)))).
refine(al_link t base fresh child ev rec Room Frame Below Gap Fr _(proj1(proj2 Link))Parent Old).
unfold Yl;rewrite(proj1 WORD_ADD_0);exact(proj1 Link).
- assert(High:YYy tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaK _ _ _ Old)as(G&_);exact(YbUa parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Yhk t tail=Yhk s tail).
{ apply(Y83 s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YqU s t ev rec _ _ Spill(proj1(Yra _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Yhk s((ev,rec)::tail)).
{ apply(YHY s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(New:spill_chain t child fresh((child,fresh)::(ev,rec)::tail)).
{ exact(spill_child t child fresh ev rec kind msg _ NZ Link End). }
split.
+exists(Yhk t((child,fresh)::(ev,rec)::tail));split;[exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8|].
rewrite N.
change(spendable t child+1+YgL t child fresh+ (spendable t ev+1+YgL t ev rec+Yhk t tail)+98<=spendable s ev+1+YgL s ev rec+Yhk s tail).
assert(Bit:forall f q,YgL t f q<=1)by(intros;unfold YgL;destruct(_&&_)%bool;lia).
pose proof(Bit ev rec)as B;specialize(Bit child fresh);lia.
+exists(List.length((ev,rec)::tail));split.
*exists ev,rec,((ev,rec)::tail);auto 8.
*exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8.
Qed.
Lemma YkfN {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->98<=spendable s ev ->YmV(less98 s ev)t ev rec ->YkfL s t ev rec.
Proof.
intros Fr Gap Pos(Obs&Len&Cases);pose proof(YkfI s ev Fr Pos)as Eq.
split;[exact(proj1(YkfJ s t ev rec Fr Gap)Obs)|split;[exact Len|]].
destruct Cases as[(A&B&C)|(child&fresh&kind&msg&A&B&C&D&E&G&H&I&J)].
- left;split;[exact A|split;[exact B|lia]].
- right;exists child,fresh,kind,msg.
refine(conj A(conj B(conj C(conj D(conj E(conj G(conj H(conj I _))))))));lia.
Qed.
Theorem YkfO input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ(dec_clock x))pc in eval en Yar=Some(ValWord(w2w byte)) ->Yb4 start x ->YZ x ->YlF x ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yfx x credit ->source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j -> (forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->mapped en ->YaE x ev rec ->Yiq en ev rec ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev -> (forall z rv,evaluate(dispatcher,Ya2 en(w2w byte))=(Some(panSem.Return rv),z) ->YkfK en ev rec z) /\ (forall z exn,evaluate(dispatcher,Ya2 en(w2w byte))=(Some(Exception(strlit "EvmErr")exn),z) ->YjUv en u ev rec)) ->forall e,Ytx(dec_clock x)y e ->YRX e ->YSa e=false ->YRJ e=false ->YkfF x y credit.
Proof.
intros D start Pc en Fetch Bank Arena Meter Loop On Run Pot W NC Rule e Event _ _ _.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
destruct(proj1(Y2b _ _)Pot)as(d&Input).
pose proof Bank as(ev&rec&tail&origin&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(Yk6 _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(Ym9(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yk6 _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya7 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Yiq en ev rec).
{ refine(YrJ x en ev rec eq_refl(conj Live _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yem x en ev eq_refl Buf)Fr Gap)as(Success&Failure).
destruct(YEO(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
assert(Chain:YaC(dec_clock x)ev rec tail)by exact(conj E(conj R(Qhb.Yhj x(dec_clock x)ev rec _ eq_refl Spill))).
assert(Stay:YjUv en(Yj y)ev rec ->YkfF x y credit).
{ intros(Obs&_&Et&Rt&_);left;intros e2 r2 Live2 _ _.
pose proof(proj1(proj1 Live2))as E2;pose proof(proj1(proj2(proj1 Live2)))as R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e2))in E2;change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r2))in R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in E;rewrite E in E2;injection E2 as<-;rewrite R in R2;injection R2 as<-.
exact(conj Et(conj Rt Obs)). }
destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YCC(dec_clock x)y j q(proj1 Mx)Run W Event).
- pose proof Event as(p1&z&rv&P1&F1&_&Body&Ez).
pose proof(YiD(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
destruct(Success z rv Body)as(Rich&Res);change(YmV(less98 en ev)(Yj z)ev rec)in Res;rewrite<-Ez in Res.
destruct(YkfN en(Yj y)ev rec Fr Gap Rich Res)as(Obs&Len& [(Et&Rt&Pay)|(child&fresh&kind&msg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay)]).
+apply Stay;exact(conj Obs(conj Len(conj Et(conj Rt(N.lt_le_incl _ _ Pay))))).
+right;destruct Meter as(base&c&Mt&_).
assert(c=credit)as ->by(exact(YHY x c credit(proj1 Mt)Pot)).
destruct(proj2(YkfM x y ev rec tail origin stack base credit child fresh kind msg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Mt))as((m&Pm&Le) &n0&Fx&Fy).
exists m,n0;exact(conj Fx(conj Fy(conj Pm Le))).
- pose proof Event as(p1&z&exn&P1&F1&_&Body&_).
pose proof(YiD(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
pose proof(Failure z exn Body)as Put;change(YjUv en(Yj u)ev rec)in Put.
assert(End':Yj u=Yj y)by(rewrite End;reflexivity);rewrite End' in Put.
exact(Stay Put).
Qed.
Definition YkfP(start:S)lower(Kind:S->S->N->Prop):=forall head x y,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Yb4 start x ->YZ x ->YlF x ->forall credit,Yfx x credit ->forall j,source_work YA YR(dec_clock x)=Some j ->Kind(dec_clock x)y j ->forall e,Ytx(dec_clock x)y e ->YRX e ->YSa e=false ->YRJ e=false ->YkfF x y credit.
Lemma YkfQ(s x:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->Ynn s ev rec x ->Ynn(less98 s ev)ev rec x.
Proof.
intros Fr Gap(((Ex&Obs) &Rest) &Len);exact(conj(conj(conj Ex(proj2(YkfJ s x ev rec Fr Gap)Obs))Rest)Len).
Qed.
Theorem YkfR input ctxt s0 k sys lower(s h:S)op t ret ev rec:let f0:=Yax op in let body:=Yh f0 in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->(op=244 \/op=250) ->Yj h=Yj s ->evaluate(body,h)=(ret,t) ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidd h f0 ev rec ->YdU s ev ->forall value,ret=Some(panSem.Return value) ->YkfK s ev rec t.
Proof.
intros f0 body D start main Sys Hit U P Time Op H Run Buf Arena Mx Fr Gap St W Len value ->.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Fees:forall x,caller_path Yu8(request_site(YQW body))x body h ->Ynn s ev rec x/\spendable x ev+100<=spendable s ev)by(intros x Path;exact(Yidh s h op ev rec x Op H Buf Arena Mx Fr Gap St W Len Path)).
assert(Pos:98<=spendable s ev).
{ destruct(Yhh _ _ _ _(YjV4 op Op)_ _ _ _ _(reached_root _ h)Run)as(x&last&Path&_).
destruct(Fees x Path)as(_&Fee);lia. }
split;[exact Pos|].
pose proof(YkfI s ev Fr Pos)as Less.
assert(Price:forall x,caller_path Yu8(request_site(YQW body))x body h ->Ynn(less98 s ev)ev rec x/\spendable x ev+2<=spendable(less98 s ev)ev).
{ intros x Path;destruct(Fees x Path)as(View&Fee);split;[exact(YkfQ s x ev rec Fr Gap View)|lia]. }
refine(Yh9A start(less98 s ev)h t op ev rec value Op M(reached_trans _ _ _ _ _ _ Sys Hit)Fr Gap Run Price _).
intros en mid gas Path Quiet Arg Stack Obs Align Credit Body.
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as At.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Reach.
pose proof(YwF input ctxt s0 k lower en D U P Reach(N.le_trans _ _ _ Time(Yxt _ _ _ _ At)))as Ga.
destruct(Yh9X(less98 s ev)en mid ev rec gas(proj1(path_mapped _ _ _ _ M Reach))Fr Gap Ga Stack Obs Align Arg Credit Body)as(u&fin&rv&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor&Fits&Below&Gas&Bank&Transfer&_&_&_&Seen&Al&Paid).
change(YmV(less98 s ev)(Yj mid)ev rec);rewrite Same.
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(reached_trans _ _ _ _ _ _ Sys R)as Ru.
pose proof(Yh9a input ctxt s0 k lower u D U P Ru(N.le_trans _ _ _ Time(Yxt _ _ _ _ R)))as Gu.
exact(YhAC input ctxt s0 k(less98 s ev)u fin rv ev rec m fp bank gas D M Fr Gap Gu Ru Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank(or_introl(Transfer Quiet))Seen Al Paid).
Qed.
Theorem YkfS input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YVE[60;59]start lower ->forall byte,(byte=244 \/byte=250) ->YkfP start lower(Yw8 byte).
Proof.
intros D start U P Warm Core byte Which head x y At Past On Run Next Time Bank Arena Meter credit Pot j W(NC&pc&b&Byte&Pc&Fetch&NE&NS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
assert(Writer:List.In byte Yf2)by(unfold Yf2;destruct Which as[->| ->];cbn[List.In];auto 24).
assert(Kind:w2n b=244 \/w2n b=250)by(rewrite Byte;exact Which).
refine(YkfO input ctxt s0 k b x y credit j pc D Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Frame:Yj en=Yj x)by reflexivity.
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(proj2 Al)as Aligned.
pose proof Fetch as Fe.
pose proof(YWc input ctxt s0 k lower byte _ D Writer(Yj16 start lower byte Core Which)head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as CoreA;cbv beta in CoreA.
assert(CoreE:YkS en).
{ exact(Ykf(Ybp(YaZ(dec_clock x))pc)en Frame CoreA). }
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs pl rows n bo arr tx log builder msg fence first head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Yoz bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame AW)as(child&cur&aa&ak&_&_&_&St&L).
pose proof(proj1 L)as T.
pose proof(Ygw _ _ _ _ _ _ _ _ _ _ _ _ _ T CoreE)as Ix.
assert(Ex:YaE en ev rec)by(change(YaE(Yj en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YyV en fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(Yi2 input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D Caller Ix)as Layout.
assert(Ga:YZ en)by(change(YZ(Yj en));now rewrite Frame).
unfold w2w in Fe.
assert(Kinds:List.In(w2n b)[240;241;242;244;245;250])by(destruct Kind as[->| ->];cbn[List.In];auto 10).
assert(Writes:forall h,reached Yz en(Yh(Yax(w2n b)))h ->Yj h=Yj en ->Yidd h(Yax(w2n b))ev rec).
{ intros h Hit H;exact(Yidg input ctxt s0 k lower en u(w2n b)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Caller Call ltac:(lia)Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H). }
split.
- refine(YjV1(w2n b)en u _ Kinds Fe Men _ _ Call).
{ intros a z Same(Pos&Res);split;[exact Pos|change(YmV(less98 en ev)(Yj z)ev rec);rewrite Same;exact Res]. }
intros h z r Hit H Body.
exact(YkfR input ctxt s0 k en lower en h(w2n b)z _ ev rec D Caller Hit U P ltac:(rewrite Call;cbn[snd];lia)Kind H Body Buf Ga Men Fr Gap Ex(Writes h Hit H)Aligned r eq_refl).
- refine(YjV0(w2n b)en u ev rec Kinds Fe Men Fr Gap _ Call).
intros h z r Hit H Body.
exact(Yj15 input ctxt s0 k en lower en h(w2n b)z _ ev rec D Caller Hit U P ltac:(rewrite Call;cbn[snd];lia)Kind H Body Buf Ga Men Fr Gap Ex(Writes h Hit H)Aligned eq_refl).
Qed.
Definition dispatch_low {F}(a u:state 64 F)op ev rec:Prop:= (forall z rv,evaluate(dispatcher,Ya2 a(n2w op))=(Some(panSem.Return rv),z) ->YkfK a ev rec z) /\ (forall z exn,evaluate(dispatcher,Ya2 a(n2w op))=(Some(Exception(strlit "EvmErr")exn),z) ->YjUv a u ev rec).
Lemma YkfT {F}(a u:state 64 F)op ev rec:List.In op[240;241;242;244;245;250] ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->YkfK a ev rec y) -> (forall h y exn,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->Ysx a y ev rec) ->evaluate(Yz,a)=(None,u) ->dispatch_low a u op ev rec.
Proof.
intros Kind Fe M Fr Gap Good Bad Call;split.
- refine(YjV1 op a u _ Kind Fe M _ Good Call).
intros x z Same(Pos&Res);split;[exact Pos|change(YmV(less98 a ev)(Yj z)ev rec);rewrite Same;exact Res].
- exact(YjV0 op a u ev rec Kind Fe M Fr Gap Bad Call).
Qed.
Definition YkfU lower byte(a:S)ev rec:=forall u,evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yad a ev ->YZ a ->YdU a ev ->dispatch_low a u byte ev rec.
Theorem YkfV input ctxt s0 k lower byte:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in List.In byte Yf2 ->dispatch_ready byte(YkfU lower byte)start lower ->YkfP start lower(Yw8 byte).
Proof.
intros D start Writer Ready head x y At Past On Run Next Time Bank Arena Meter credit Pot j W(NC&pc&b&Byte&Pc&Fetch&NE&NS).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
refine(YkfO input ctxt s0 k b x y credit j pc D Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(YWc input ctxt s0 k lower byte _ D Writer Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
rewrite<-Byte in Fields.
exact(Fields u Call ltac:(lia)Buf Arena(proj2 Al)).
Qed.
Theorem YkfW(s h start:S)op ev rec t r:let f0:=Yax op in let body:=Yh f0 in(op=241 \/op=242) ->Yj h=Yj s ->Yad s ev ->YZ s ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidm h f0 ev rec -> (forall x node args,YJ node(strlit "get_account")args ->YiVW(YeM op)h x ev rec node(strlit "get_account")args) ->YdU s ev ->evaluate(body,h)=(r,t) ->forall ret,r=Some(panSem.Return ret) ->98<=spendable s ev/\(YmV(less98 s ev)t ev rec \/exists u target a b c d gas en mid,caller_path Yb8 target u body h/\ FLOOKUP(locals u)(strlit "value")=Some(YjS a b c d) /\ eval u YJO=Some(ValWord gas) /\ reached body h Ybn en/\Yx en=Yx u/\ YFe u en/\Ya en(strlit "gas")gas/\Ynn(less98 s ev)ev rec en/\ spendable en ev+w2n gas+2<=spendable(less98 s ev)ev/\ evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yj t=Yj mid/\(exists v,r=Some(panSem.Return v))).
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Run ret ->.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(C:exists target,prefix_target Yb8[]body=Some target).
{ unfold body;destruct Kind as[->| ->];[exists YLX;exact(proj1 Y41)|exists YL0;exact(proj1 cc_cut)]. }
destruct C as(target&Cut).
destruct(Yhh _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yidv s h start op ev rec u target Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path)as(View&a&b&c&d&gas&Val&Field&Budget).
assert(Pos:98<=spendable s ev)by lia.
pose proof(YkfI s ev Fr Pos)as Less.
split;[exact Pos|].
  set(rich:=less98 s ev)in*.
destruct(YhBO rich h u last f0 target _ ev rec gas Kind Cut Mh Fr Gap(YkfQ s u ev rec Fr Gap View)Field ltac:(lia)Site Bind(or_introl(ex_intro _ ret eq_refl)))as[Done|(en&mid&Reach&Data&Addr&Amount&V&_&Gen&Frame&Ret)].
- left;change(YmV rich(Yj t)ev rec);rewrite Exit;exact Done.
- right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj(eq_trans Exit Frame)Ret))))))))))).
assert(Eq:spendable en ev=spendable u ev)by(unfold spendable,Ybw,Yl;rewrite(f_equal fst Data:memory en=memory u);reflexivity).
rewrite Eq;lia.
Qed.
Theorem YkfX input ctxt s0 k sys lower(s h:S)op ev rec t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) -> (op=241 \/op=242) ->Yj h=Yj s ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidm h f0 ev rec -> (forall x node args,YJ node(strlit "get_account")args ->YiVW(YeM op)h x ev rec node(strlit "get_account")args) ->QcOJ.paid_ready h f0 ->YdU s ev ->let body:=Yh f0 in evaluate(body,h)=(r,t) ->forall ret,r=Some(panSem.Return ret) ->YkfK s ev rec t.
Proof.
intros D start main f0 Sys Handler U P Time Op H Buffer Arena Fr Gap Stack Writers Getter Ready Len body Run res0 Er.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex))by(left;exists res0;exact Er).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YkfW s h start op ev rec t r Op H Buffer Arena M(reached_trans _ _ _ _ _ _ Sys Handler)Fr Gap Stack Writers Getter Len Run res0 Er)as(Pos&Out).
split;[exact Pos|].
destruct Out as[Done|(u&target&a&b&c&d&gas&en&mid&Path&_&_&Hit&Data&Addr&Arg& (((StackEn&Obs) &_&Ga) &Align) &Credit&Body&Frame&v& ->)];[exact Done|].
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Mg).
pose proof(Y3o _ _ _ _ _ _ Exec Hit Mg(eq_trans Data(eq_sym Mg))Addr(Ready pre u target Exec Path Mg))as Rows.
pose proof(reached_trans _ _ _ _ _ _ Handler Hit)as At.
destruct(Yh9X(less98 s ev)en mid ev rec gas(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))Fr Gap Ga StackEn Obs Align Arg ltac:(lia)Body)as(u0&fin&value&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor0&Fits&Below&Gas&Bank&_&Transfer&Globals&Old&Seen&Al&Paid).
pose proof(YhA2 en u0 m Ga Site Transfer Globals Old Rows)as Rows0.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Reach.
pose proof(N.le_trans _ _ _ Time(Yxt _ _ _ _ Entry))as Bound.
pose proof(Yh9a input ctxt s0 k lower u0 D U P Reach Bound)as G0.
assert(EndTime:lower<=clock fin).
{ destruct(evaluate(main,sys))as[ret last]eqn:Whole;cbn[snd]in Time.
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Entry Whole Child)). }
change(YmV(less98 s ev)(Yj t)ev rec);rewrite Frame,Same.
exact(YhAC input ctxt s0 k(less98 s ev)u0 fin value ev rec m fp bank gas D M Fr Gap G0 Reach Child Cm Kind Keys Ev Cur Sp Fp Floor0 Fits Below Gas Bank(or_intror(conj Rows0(ex_intro _ lower(conj U(conj P EndTime)))))Seen Al Paid).
Qed.
Lemma YkfY input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->Yqx start lower ->YA0 start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->YdU a ev ->dispatch_low a u(w2n op)ev rec.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Lookup)GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena Align.
pose proof(YiBt _ _(YiBv _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower<=clock u)in Cut;lia).
assert(High:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi8i a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Ygw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycu a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:YcA bs tx msg fence first a ev)by exact(Yfh bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached Yz a(Yh(Yax(w2n op)))h ->Yj h=Yj(Ya2 a(n2w(w2n op))) ->paid_ready h(Yax(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mhandler.
refine(Y0B h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YLy 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycu a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Lop as[->| ->];cbn[List.In];auto).
assert(Good:forall h z r,reached Yz a(Yh(Yax(w2n op)))h ->Yj h=Yj a ->evaluate(Yh(Yax(w2n op)),h)=(r,z) ->forall ret,r=Some(panSem.Return ret) ->YkfK a ev rec z).
{ intros h z r Hit H Eval ret Er.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Hit))as Mhit.
refine(YkfX input ctxt s0 k a lower a h(w2n op)ev rec z r D Site Hit U P ltac:(rewrite Body;exact Low)Lop H Pb Arena Fr Gap Ex _ _(Ready h Hit H)Align Eval ret Er).
- exact(Yidy input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA).
- intros o node args Here.
exact(YiVc o input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")args D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here). }
assert(Bad:forall h z r,reached Yz a(Yh(Yax(w2n op)))h ->Yj h=Yj a ->evaluate(Yh(Yax(w2n op)),h)=(r,z) ->forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ysx a z ev rec).
{ intros h z r Hit H Eval ex ->.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Hit))as Mhit.
refine(Yj18 input ctxt s0 k a lower a h(w2n op)ev rec z _ D Site Hit U P ltac:(rewrite Body;exact Low)Lop H Pb Arena Fr Gap Ex _ _(Ready h Hit H)Align Eval(or_intror(ex_intro _ ex eq_refl))).
- exact(Yidy input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA).
- intros o node args Here.
exact(YiVc o input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")args D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here). }
exact(YkfT a u(w2n op)ev rec Kind Fa(path_mapped _ _ _ _ M Site)Fr Gap(fun h z r Hit H Eval=>Good h z _ Hit H Eval r eq_refl)(fun h z r Hit H Eval=>Bad h z _ Hit H Eval r eq_refl)Body).
Qed.
Theorem YkfZ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->Yqx start lower ->YA0 start lower ->forall byte,(byte=241 \/byte=242) ->YkfP start lower(Yw8 byte).
Proof.
intros D start U P Warm Sites Paid byte Which.
apply(YkfV input ctxt s0 k lower byte D).
{ unfold Yf2;destruct Which as[->| ->];cbn[List.In];auto 24. }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap u' Body' Low' Buf Arena Len.
assert(Same:u'=u)by(pose proof(eq_trans(eq_sym Body')Body)as Q;injection Q as Q;exact Q).
rewrite Same,<-E.
exact(YkfY input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(rewrite E;exact Which)ev rec Ex Buf Fr Gap Arena Len).
Qed.
Theorem Ykfa input ctxt s0 k lower(s d result h t:S)second r ev rec bs pl rows n bo arr tx log msg fence first builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yj d=Yj s ->Yj h=Yj s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,d)=(None,result) ->lower<=clock result ->YaJ(w2n YG)(globals d) ->YaE s ev rec ->YrA r ->YH ev ->w2n rec+104<=w2n ev ->Ynn s ev rec s -> (second=false ->sender_scan h ev rec bs pl rows n bo arr tx log msg fence first builder h) ->Yie5(less98 s ev)h t second ev rec r ->evaluate(creation_body second,h)=(r,t) ->forall ret,r=Some(panSem.Return ret) ->YkfK s ev rec t.
Proof.
intros D start Dispatch Via State E U P DRun Low Alloc Stack Fl Fr Gap View Seed Tail Run res0 Er.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Dispatch Via))as M.
destruct(YRt h t second r M Fl Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&_&Path&Entry&At&Out)].
- destruct Fl as[(v& ->)|(e& ->)].
+assert(Cut:prefix_target YjM[] (creation_body second)=Some(YEp second))by(destruct second;[exact create2_cut|exact create_cut]).
destruct(Yhh _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x&last&Path&_).
destruct(YBE _ _ _ _ _ Path)as(z&Normal&_).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+discriminate Er.
- destruct(YBE _ _ _ _ _ Path)as(z&Normal&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
assert(Act:YF h ev)by(change(YF(Yj h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(Qbuh.creation_charge_site h u second ev M Fr Path Act)as(next&AfterCharge&Early&Visit&V&Pay).
pose proof(YhCd s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w 2701131776).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start _ Yz M0 Base ltac:(vm_compute;reflexivity)Dispatch)as Scratch.
assert(ScratchH:Yb5 h YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(reached_trans _ _ _ _ _ _ Dispatch Via)as AtH.
assert(Middle:YhCr s h second ev rec).
{ destruct second;[exact(YhCs start s h ev rec M0 AtH Fr Gap)|].
refine(Yie2 start s h ev rec M0 AtH Fr Gap _).
intros o node args Here.
refine(YiVZ input ctxt s0 k lower d result h o ev rec YjM(Yh guestFn_op_create)node args D U P Dispatch Via DRun Low Fr Gap Here _).
intros y q vs ret Hit CallE.
destruct(Seed eq_refl)as(Ix& (Idx&Target) &_).
exact(Yi6P start h y ev rec bs pl rows n bo arr tx log builder msg fence first node args q vs ret(proj1 M0)AtH M Fr Gap Ix Idx Target Hit Here CallE). }
destruct(Yie4 start s d h u next pre second ev rec M0 AtH ScratchH(proj1(path_mapped _ _ _ _ M0 Dispatch))Alloc Via Fr Gap Stack Path Early Start Exec Middle)as(Seen&Len&Cost).
change(spendable next ev+12000<=spendable(Yj h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Pos:98<=spendable s ev)by lia.
pose proof(YkfI s ev Fr Pos)as Less.
assert(Budget:spendable pre ev+2<=spendable(less98 s ev)ev)by lia.
split;[exact Pos|].
pose proof(Tail pre u ls rt mid Exec Eq Path Entry At Out(proj2(YkfJ s pre ev rec Fr Gap)Seen)Len Budget)as Res.
rewrite Er in Res;exact Res.
Qed.
Lemma Ykfb input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YAe start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->YdU a ev ->Yie7 a(w2n op)ev rec ->YjTh(less98 a ev)a(w2n op)ev rec ->dispatch_low a u(w2n op)ev rec.
Proof.
intros D start U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Pb Fr Gap Arena Align Tail Strict.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower<=clock u)in Cut;lia).
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9n a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Alloc:YaJ(w2n YG)(globals a))by(exists hp;split;[exact Ptr|split;[clear -Floor Fit Thp Fm Size First;lia|exact Lim]]).
assert(Targ:YcA bs tx msg fence first a ev)by exact(Yfh bs tx msg fence first x a ev eq_refl Target).
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Eop as[->| ->];cbn[List.In];auto 8).
assert(Good:forall e t r,reached Yz a(Yh(Yax(w2n op)))e ->Yj e=Yj a ->evaluate(Yh(Yax(w2n op)),e)=(r,t) ->YrA r ->forall ret,r=Some(panSem.Return ret) ->YkfK a ev rec t).
{ intros e t r Handler Ea Eval Flow ret Er.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:Yh(Yax(w2n op))=YfB d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(YiEV input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix&Sender).
refine(Ykfa input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)_(Strict d e t r Op Handler Ea Eval Flow bs tx msg fence first(fun p B=>Prefix p None B Logic.I)Sender)Eval ret Er).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
assert(Bad:forall e t r,reached Yz a(Yh(Yax(w2n op)))e ->Yj e=Yj a ->evaluate(Yh(Yax(w2n op)),e)=(r,t) ->YrA r ->YYd a t ev rec r).
{ intros e t r Handler Ea Eval Flow.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:Yh(Yax(w2n op))=YfB d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(YiEV input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix&Sender).
refine(Yie6 input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)_(Tail d e t r Op Handler Ea Eval Flow bs tx msg fence first(fun p B=>Prefix p None B Logic.I)Sender)Eval).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
refine(YkfT a u(w2n op)ev rec Kind _(path_mapped _ _ _ _ M Site)Fr Gap _ _ Body).
- rewrite Fetch;reflexivity.
- intros h z r Hit H Eval;exact(Good h z _ Hit H Eval(or_introl(ex_intro _ r eq_refl))r eq_refl).
- intros h z r Hit H Eval;exact(Bad h z _ Hit H Eval(or_intror(ex_intro _ r eq_refl))).
Qed.
Theorem Ykfc input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YAe start lower ->forall byte,(byte=240 \/byte=245) ->YkfP start lower(Yw8 byte).
Proof.
intros D start U P Warm Creates byte Which.
apply(YkfV input ctxt s0 k lower byte D).
{ unfold Yf2;destruct Which as[->| ->];cbn[List.In];auto 24. }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap u' Body' Low Buf Arena Len.
assert(Same:u'=u)by(pose proof(eq_trans(eq_sym Body')Body)as Q;injection Q as Q;exact Q).
rewrite Same in*;rewrite<-E.
refine(Ykfb input ctxt s0 k lower D U P Warm Creates head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(rewrite E;exact Which)ev rec Ex Buf Fr Gap Arena Len _ _).
1:exact(YieB input ctxt s0 k lower a u(w2n op)ev rec D U P Site Body Low Gap(YieF a ev rec Gap(YieH input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap(YieK a ev rec Fr Gap(YieO input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap(YieQ input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap(YieS a ev rec Gap(YieT input ctxt s0 k a u lower ev rec D Site U P Body Low Fr Gap)))))))).
exact(YjTj input ctxt s0 k lower(less98 a ev)a u(w2n op)ev rec D U P Site Body Low Gap(YjTm(less98 a ev)a ev rec Gap(YjTo input ctxt s0 k lower(less98 a ev)a u ev rec D U P Site Body Low Fr Gap(YjTq(less98 a ev)a ev rec Fr Gap(YjTs input ctxt s0 k lower(less98 a ev)a u ev rec D U P Site Body Low Fr Gap(YjTu input ctxt s0 k lower(less98 a ev)a u ev rec D U P Site Body Low Fr Gap(YjTw(less98 a ev)a ev rec Gap(YjTy input ctxt s0 k(less98 a ev)a u lower ev rec D Site U P Body Low Fr Gap)))))))).
Qed.
End QGU.
Module QHQ.
Import Qby QEx Qvj QwK QPT QoT QPW QAJ Qpy Qa9 QMs QKr QCO Qgk QKN QPP QQh Qow QCu QtL QVW QF7 QmN Qsx Qhj QbY Qem QSF Qww QAw Qf0 Qj5 QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields QIY QG2 QHj.
Import Qbe Qa7 Qum QbM QiZ QJA Q8y QR7 QbR8 QFC QGp QZj QMC Qsm QiV QDh QoX QgQ Qat QbF QhV Qas Qbc QbD Qkh Qku Qfp Ql5 Qmw.
Import BBCopy QgZ BBPc Q5Q.
Import QUa QXY QhD Qgp Qcs QzL Qap QaG QaX Qbp QaH Qbu Qb7 Qab QHs Qjc.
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
Import QdN QuZ Qjv QBv Qwa QfY Qeb Qiq QcE QT Qkz QaF QeG.
Import Qcm FrameIterationWork Qa3 QbS Qus Qam Qah QaQ QAa.
Import QoL QaP QQ QdH QFO QFT QHl QHm QGW QFK QFP QHn QG8 QGn QFQ Qs8 QAv QAZ QfW Qac Qay Qb4 QqR QJ QyS QN Qgs Qf4 QG Qao Qa2 Qar Qee QbR9 QGh QEG QDn QE7 QFR QGU.
Import QbR9 QGh QEG QDn QE7 QFR QGU.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yso:=[240;241;242;244;245;250].
Definition Ykfd {F}(s:state 64 F)pc(b:word 8):=eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)).
Definition Ykfe {F}(x y:state 64 F)n:=(exists pc b,Ykfd(dec_clock x)pc b/\List.In(w2n b)Yso) /\ exists m l,frames x l/\frames y(Datatypes.S l) /\Yfx y m/\m+98<=n.
  Theorem Ykff input ctxt s0 k(x y:S)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR(dec_clock x) ->mapped(dec_clock x) ->Yb4 start(dec_clock x) ->YZ(dec_clock x) ->evaluate(YR,dec_clock x)=(None,y) ->source_work YA YR(dec_clock x)=Some j -> ~Ysv(dec_clock x)y j ->Ykew(dec_clock x)y.
Proof.
intros D start Iter M Bh Arena Run W Res ev rec L Fr Gap.
set(s:=dec_clock x)in*.
destruct(YfEX s y ev rec j M Fr Gap L Arena Run W)as[Un|B];[|exact B].
destruct(classic(YfKD s y j))as[AJ|NJ].
2:{ destruct(YfKE s y ev rec j M Fr Gap L Run W Un)as[A|B];[contradiction|exact B]. }
destruct(classic(YbS s y j))as[Cl|NC];[exfalso;exact(Res(Yg5J s y j Cl))|].
destruct(classic(YfTG s))as[Af|NAf].
{ destruct(YfTI input ctxt s0 k s y ev rec j D Iter M Fr Gap L Run W Af)as[C|B];[contradiction|exact B]. }
assert(A1:YfTH s y j)by(right;exact(conj AJ NAf)).
destruct(classic(YfTK s))as[PM|NPM];[exact(YfTL s y ev rec j M Fr Gap L Run W NC Arena PM)|].
assert(NMF:~YfTJ s).
{ intro MF;apply NPM;apply(YfU3 s);[|exact MF].
exact(Ydcw(dec_clock s)s eq_refl(proj2(Yfzo start s Bh))). }
destruct(classic(YfUB s))as[PB|NPB];[exact(YfUA false s y ev rec j M Fr Gap L Run W NC Arena PB)|].
destruct(classic(YfU5 true s))as[PW|NPW];[exact(YfUA true s y ev rec j M Fr Gap L Run W NC Arena PW)|].
destruct(classic(Yg2m s))as[SF|NSF];[exact(Yg2n s y ev rec j M Fr Gap L Run W NC Arena SF)|].
exfalso;apply Res;split;[split;[split;[split;[exact A1|right;exact NMF]|right;exact NPB]|right;exact NPW]|right;exact NSF].
Qed.
Theorem Ykfg input ctxt s0 k cut(x y:S)n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWC start cut ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<clock y ->Yb4 start x ->YZ x ->YlF x ->Yfx x n ->forall j,source_work YA YR(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->YkfD(dec_clock x)y \/Ykfe x y n.
Proof.
intros D start(Layout&U&P&Warm&Light&Paid&Made&Clean&Wide&Above&Flags)At On Run Next Time Bank Arena Meter Pot j W NC.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
assert(C:panSem.code(dec_clock x)=Yi)by exact(proj1(path_mapped _ _ _ _ M At)).
destruct(YPY start x(proj1 M)At)as(head&Top&Past).
destruct(Yaox(dec_clock x)y j C Run W)as(e&Event&_&_).
destruct(classic(Ysv(dec_clock x)y j))as[AS|NAS].
2:{ destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ w G Pos Tick)]).
left;exact(YkfE _ _(Ykff input ctxt s0 k x y j D Iter(path_mapped _ _ _ _ M Iter)(Yg5H start x Bank)Arena Run W NAS)). }
pose proof AS as(((AL&NB) &NW) &_).
destruct(Yg4z(dec_clock x)y j AL)as[C0|(pc&b&Pc&Fetch&In)];[exfalso;exact(NC C0)|].
assert(Check:forall ev,YF(dec_clock x)ev ->Yad(dec_clock x)ev/\YMF(memory(dec_clock x))ev=true).
{ intros a A;split;[|exact(proj1(proj2(Ysc x(dec_clock x)Meter eq_refl))a A)].
destruct Bank as(ev&rec&tail&root&stack&Live&_&_&_&_&B&_).
pose proof(proj1(proj1 Live))as E;unfold YF in A;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord a))in A;rewrite E in A;injection A as<-;exact B. }
assert(N82:w2n b<>82).
{ intro Byte;destruct NW as[C0|NW];[exact(NC C0)|apply NW;split;[|exact Check]].
exists pc;split;[exact Pc|];rewrite Fetch;unfold w2w;rewrite Byte;reflexivity. }
assert(N83:w2n b<>83).
{ intro Byte;destruct NB as[C0|NB];[exact(NC C0)|apply NB;split;[|exact Check]].
exists pc;split;[exact Pc|];rewrite Fetch;unfold w2w;rewrite Byte;reflexivity. }
pose proof(YjWF(dec_clock x)y e b pc j C Run W NC Event Pc Fetch)as Kind.
destruct(YjWE b In N82 N83 e Kind)as(Need&Push&Imm).
destruct(classic(Ytg(dec_clock x)b \/Ys1(dec_clock x)b))as[Short|Long].
{ left;apply YkfE;exact(Ykf1 input ctxt s0 k b x y n j pc D In Short Pc Fetch Bank Arena Meter At On Run Pot W NC e Event Need Push Imm). }
assert(Writer:forall v,w2n b=v ->Yw8 v(dec_clock x)y j).
{ intros v Eq;split;[exact NC|exists pc,b;split;[exact Eq|split;[exact Pc|split;[exact Fetch|split;intro H;apply Long;[left;exact H|right;exact H]]]]]. }
assert(Use:forall v,Ykex start(cut+1)(Yw8 v) ->w2n b=v ->YkfD(dec_clock x)y \/Ykfe x y n).
{ intros v Rule Eq;left;apply YkfE;exact(Rule head x y Top Past On Run Next Time Bank Arena Meter n Pot j W(Writer v Eq)e Event Need Push Imm). }
assert(Start:forall v,YkfP start(cut+1)(Yw8 v) ->List.In v Yso ->w2n b=v ->YkfD(dec_clock x)y \/Ykfe x y n).
{ intros v Rule Mem Eq;destruct(Rule head x y Top Past On Run Next Time Bank Arena Meter n Pot j W(Writer v Eq)e Event Need Push Imm)as[K|L];[left;exact K|right;split;[exists pc,b;split;[split;[exact Pc|exact Fetch]|rewrite Eq;exact Mem]|exact L]]. }
pose proof Light as(L71&Logs&L255&Tr&Ld&St&Look).
destruct(Ykf7 input ctxt s0 k(cut+1)D U P Warm Look)as(R49&R63&R59).
rewrite funded_residual_bytes_checked in In;cbn[List.In]in In.
assert(Move:List.In(w2n b)YjVW ->YkfD(dec_clock x)y \/Ykfe x y n).
{ intro I;left;apply YkfE;exact(Ykf5 input ctxt s0 k b x y n j pc D I Pc Fetch Bank Arena Meter At On Run Pot W NC e Event Need Push Imm). }
assert(Log:List.In(w2n b)Yoi ->YkfD(dec_clock x)y \/Ykfe x y n).
{ intro I;exact(Use _(Ykf6 input ctxt s0 k(cut+1)D Logs _ I)eq_refl). }
assert(Out:forall rev,w2n b=YN4 rev ->YkfD(dec_clock x)y \/Ykfe x y n).
{ intros rev I;left;apply YkfE;exact(Ykf2 input ctxt s0 k rev b x y n j pc D I Pc Fetch Bank Arena Meter At On Run Pot W NC e Event Need Push Imm). }
assert(Quiet:forall v,(v=244 \/v=250) ->w2n b=v ->YkfD(dec_clock x)y \/Ykfe x y n)by(intros v I;refine(Start v(YkfS input ctxt s0 k(cut+1)D U P Warm Look v I)_);unfold Yso;cbn[List.In];destruct I as[->| ->];tauto).
assert(Value:forall v,(v=241 \/v=242) ->w2n b=v ->YkfD(dec_clock x)y \/Ykfe x y n)by(intros v I;refine(Start v(YkfZ input ctxt s0 k(cut+1)D U P Warm Light Paid v I)_);unfold Yso;cbn[List.In];destruct I as[->| ->];tauto).
assert(Create:forall v,(v=240 \/v=245) ->w2n b=v ->YkfD(dec_clock x)y \/Ykfe x y n)by(intros v I;refine(Start v(Ykfc input ctxt s0 k(cut+1)D U P Warm Made v I)_);unfold Yso;cbn[List.In];destruct I as[->| ->];tauto).
pose proof(Use 60(Ykf8 input ctxt s0 k(cut+1)D U P Warm Look))as R60.
pose proof(Use 71(Ykf9 input ctxt s0 k(cut+1)D U P L71))as R71.
pose proof(Use 93(YkfA input ctxt s0 k(cut+1)D Tr))as R93.
pose proof(Use 84(YkfB input ctxt s0 k(cut+1)D U P Ld))as R84.
pose proof(Use 85(YkfC input ctxt s0 k(cut+1)D Warm St))as R85.
pose proof(Use 255(Ykf3 input ctxt s0 k(cut+1)D U P L255))as R255.
do 29(destruct In as[In|In];[symmetry in In;first[exact(Use _ R49 In)|exact(Use _ R59 In)|exact(Use _ R63 In)|exact(R60 In)|exact(R71 In)|exact(R93 In)|exact(R84 In)|exact(R85 In)|exact(R255 In) |contradiction(N82 In)|contradiction(N83 In) |solve[apply Move;rewrite In;unfold YjVW;cbn[List.In];repeat(first[left;reflexivity|right])] |solve[apply Log;rewrite In;unfold Yoi;cbn[List.In];repeat(first[left;reflexivity|right])] |exact(Out false In)|exact(Out true In) |exact(Quiet _(or_introl eq_refl)In)|exact(Quiet _(or_intror eq_refl)In) |exact(Value _(or_introl eq_refl)In)|exact(Value _(or_intror eq_refl)In) |exact(Create _(or_introl eq_refl)In)|exact(Create _(or_intror eq_refl)In)]|]).
contradiction In.
Qed.
End QHQ.
Module QHI.
Import QuE QhD Qgp Qcs QzL Qap QaX Qbp Qbu QAK Qab QtW QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qaw Qem QeN Qso Qwq QsZ Qgm Qd9.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QlE Qky Qjv QBv Qwa QfY Qiq QcE QT Qkz Qmp QeG Qa3 Qah QaQ QAa QoL QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW Qhb QyS Qgs Qee.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAk QBO Qgr QeW QcJ QoX Qsm QzJ QN QEG QE7 QGh QaH Qao Qay.
Import QJ FrameIterationWork Qcm QbL.
Import QGY QaP Qzk Qfl Qcl Qcn QcR Qej QrP QE2 QqR QEy QAj Qb6 Qcy Qih Qhh Qa2 QG4 Qfy QHg QsJ QFR QGU QHQ Qjq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Ykfh {F}(s:state 64 F)q:=exists n l,Yfx s n/\frames s l/\q=n+98*N.of_nat l.
Lemma YCd {F}(s:state 64 F)a b:frames s a ->frames s b ->a=b.
Proof.
intros(e&r&c&E&R0&C& ->)(e2&r2&c2&E2&R2&C2& ->).
rewrite E in E2;injection E2 as<-;rewrite R0 in R2;injection R2 as<-.
now rewrite(YmQ s e r c C c2 C2).
Qed.
Lemma YQE {F}(s t:state 64 F)l:memory t=memory s ->globals t=globals s ->frames s l ->frames t l.
Proof.
intros Me G(e&r&c&E&R0&C&L);exists e,r,c;rewrite !G.
exact(conj E(conj R0(conj(Qhb.Yhj s t e r c Me C)L))).
Qed.
Lemma Ykfi {F}(s t:state 64 F)q:memory t=memory s ->globals t=globals s ->Ykfh s q ->Ykfh t q.
Proof. intros Me G(n&l&P&L&Q);exists n,l;exact(conj(YMr s t n G Me P)(conj(YQE s t l Me G L)Q)). Qed.
  Lemma YjE(start x y:S)l:Yb4 start x ->YkfD(dec_clock x)y ->frames x l ->frames y l.
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&_)Stay Fx.
pose proof(proj1(proj1 Live))as E;pose proof(proj1(proj2(proj1 Live)))as R0.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Stay ev rec Live Fr Gap)as(Et&Rt&Obs).
assert(Old:frames x(List.length((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
rewrite(YCd x l _ Fx Old).
exists ev,rec,((ev,rec)::tail);split;[exact Et|split;[exact Rt|split;[|reflexivity]]].
exact(YqU x y ev rec _ _ Spill(proj1(Yra _ _ _ _ _ Nest))Obs).
Qed.
  Theorem Ykfj input ctxt s0 k cut(x y:S)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWC start cut ->reached QG.entry_call start Yce x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->Yb4 start x ->YbS(dec_clock x)y j ->exists l,frames x(Datatypes.S l) /\frames y l.
Proof.
intros D start(Layout&U&P&Warm&Light&Paid&Made&Clean&Wide&Above&Flags)At On Run Next Time Bank Step.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(YPY start x(proj1 M)At)as(head&Top&Past).
destruct(YjWA input ctxt s0 k cut D Layout U P Clean Wide Above Flags head x y j Top Past On Run Next Time Bank Step)as(child&rec&parent&prev&rest&root&stack& (Es&Rs&Stack) &Nest&A&C&Obs&_).
assert(Spill:spill_chain x parent prev((parent,prev)::rest)).
{ inversion Stack;subst.
match goal with H:spill_chain x ?p ?r((parent,prev)::rest) |- _=>destruct(QuE.spill_head x p r _ H)as(q&E);injection E as A1 B1 C1;subst;exact H end. }
assert(Old:exists o st,nested_frames o st((parent,prev)::rest))by(inversion Nest;subst;eexists _,_;eassumption).
destruct Old as(o&st&Old).
exists(List.length((parent,prev)::rest));split.
- exists child,rec,((child,rec)::(parent,prev)::rest);auto 8.
- exists parent,prev,((parent,prev)::rest);split;[exact A|split;[exact C|split;[|reflexivity]]].
exact(YqU x y parent prev _ _ Spill(proj1(Yra _ _ _ _ _ Old))Obs).
Qed.
  Lemma Ykfk {F} ck(s t:state 64 F)x j j2:panSem.code s=Yi ->evaluate(YR,s)=(None,t) ->YbS s t j ->source_work YA YR x=Some j2 ->x=more ck s ->YbS(more ck s)(more ck t)j2.
Proof.
intros C E(mid&u&i&Sel&Done&Frame&Fin&_&End&_)W ->.
assert(E':evaluate(YR,more ck s)=(None,more ck t))by(apply YOY;[exact E|discriminate]).
destruct(Yaz YA Ybo(more ck mid))as(i' &I').
apply(YCC(more ck s)(more ck t)j2(12+i')C E' W).
exists(more ck mid),(more ck u),i'.
split;[change(YaZ(more ck s))with(more ck(YaZ s));apply YOY;[exact Sel|discriminate]|].
split;[exact Done|split;[exact Frame|split;[apply YOY;[exact Fin|discriminate]|split;[exact I'|split;[exact End|left;reflexivity]]]]].
Qed.
    Theorem Ykfl:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall h,reached QG.entry_call start(Yh guestFn_run_frames)h ->mapped h ->exists n q,Yfx h n/\n<=YFk/\Ykfh h q/\q<=YFk+98).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros h At _.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Late) &_).
destruct(Late(N.le_0_l _))as(_&_&_&_&Grants&_).
destruct(Yj1g input ctxt s0 k(0+1)D Grants U1 P1 h ltac:(lia)At)as(n&Pot&Max).
assert(Gas:Yfx h n)by(apply Y2b;exists 1%nat;exact Pot).
destruct(YdYU h n Pot)as(e&r&E&R0&Tag).
exists n,(n+98);split;[exact Gas|split;[exact Max|split;[|lia]]].
exists n,1%nat;split;[exact Gas|split;[|reflexivity]].
exists e,r,[(e,r)];exact(conj E(conj R0(conj(spill_root h e r Tag)eq_refl))).
Qed.
  Import Qjq.
Open Scope N_scope.
  Definition Ykfm:=5+Ykeq 98(N.max YkeM(139+storage_cheap))YkeO YFk(YFk+98).
End QHI.
Module QdKq.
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
Import QN QT QJ Qem QeN Qfl.
Import Qbx Qmd QdJI QdJG QdJb QHI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Record frame_values(driver:N):={frame_message:N;frame_system:N;frame_checked:N;frame_requests:N;frame_transaction:N;YbrZ:N;frame_message_is:YaI(YbrW driver)(strlit "process_message_call")=Some frame_message;frame_system_is:YkQ5 frame_message=Some frame_system;frame_checked_is:checked_quote frame_system=Some frame_checked;frame_requests_is:YkPd frame_checked=Some frame_requests;frame_transaction_is:YkVO frame_message=Some frame_transaction;frame_iteration_is:Yb4Y frame_transaction=Some YbrZ}.
Definition the(o:option N):=match o with Some n=>n|None=>0 end.
Definition Ykfn:=Eval vm_compute in Ykfm.
Definition Ykfo:=Eval vm_compute in the(YaI(YbrW Ykfn)(strlit "process_message_call")).
Definition Ykfp:=Eval vm_compute in the(YkQ5 Ykfo).
Definition open_checked:=Eval vm_compute in the(checked_quote Ykfp).
Definition Ykfq:=Eval vm_compute in the(YkPd open_checked).
Definition Ykfr:=Eval vm_compute in the(YkVO Ykfo).
Definition Ykfs:=Eval vm_compute in the(Yb4Y Ykfr).
Definition Ykft:frame_values Ykfn.
Proof.
refine {|frame_message:=Ykfo;frame_system:=Ykfp;frame_checked:=open_checked;frame_requests:=Ykfq;frame_transaction:=Ykfr;YbrZ:=Ykfs|};vm_compute;reflexivity.
Defined.
End QdKq.
Module Qoq.
Import QdJI QdJG QdJb QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QAa QoL QdH QFO QAv QfW QyS Qee.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr QeW QcJ QN QaH.
Import FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn Qa2 QJ QjS Qjq QdKq.
Import QJ QjS Qjq QdKq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition YkR P:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YR s ->List.Forall(YaW YR s)P).
Theorem Ykfu:YkR Yfd ->YjL YR YkeO.
Proof.
intro G;refine(Ya8 _ _ _ G);intros input ctxt s0 k H s r t j At M E Nt W.
exact(Ykdr YR s Yfd YkeO(H s At) (proj1(proj2(proj2 totals)))s r t j(reached_root _ _)M E Nt W).
Qed.
End Qoq.
Module QdKr.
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
Import QaP QeQ QU Qay QbM Qao QT QN Qlm QaN QJ Qa8 Qds Qg3 QeC Qm0 Qbx Qpk QGO QFy Qhc QGt Qbn QQ Qnt Qfo QmP.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition strided(p:prog 64):option(mlstring*mlstring*mlstring):=match p with|Seq(If(Cmp _(panLang.Load One(Op asm.Add[Var Local x;Panop Mul[Var Local i;Var Local z]]))_)_ _)_=>Some(x,i,z)|_=>None end.
Definition stride_quote(price:renv ->prog 64 ->option N) (l:renv) (e:exp 64)p:option N:=match e,strided p with|Cmp _(Var Local i)_,Some(x,i',z)=>let a:=flat(range l(Var Local z))in let w:=fst a in if andb(andb(Ydc i i') (w=?snd a)) (andb(andb(framed x p) (framed z p)) (andb(0<?w) (andb(w<=?2^62) (YJ6 w<?dimword 64))))then match framed_stride i p,price[(z,a)]p with Some 1,Some n=>Some(YA(While e p)+(YA(While e p)+n)*(YJ6 w+1))|_,_=>None end else None|_,_=>None end.
Section Stride.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition Ykfv s(x:mlstring) (j:word 64)w:Prop:=exists c,Ya s x c/\YkTk(c+j*n2w w)%w.
Lemma Ykfw p x i z:strided p=Some(x,i,z) ->exists c b A B q,p=Seq(If(Cmp c(panLang.Load One(Op asm.Add[Var Local x;Panop Mul[Var Local i;Var Local z]]))b)A B)q.
Proof.
intro Q;unfold strided in Q;repeat match type of Q with context[match ?e with _=>_ end]=>is_var e;destruct e;try discriminate Q end.
injection Q as -> -> ->;repeat eexists.
Qed.
Lemma Ykfx p x i z s t j w:strided p=Some(x,i,z) ->mapped s ->Ya s i j ->(forall v,FLOOKUP(locals s)z=Some(ValWord v) ->w2n v=w) ->evaluate(p,s)=(None,t) ->Ykfv s x j w.
Proof.
intros Q M I Z E;destruct(Ykfw p x i z Q)as(c0&b&A&B&q& ->).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(If _ _ _,s))as[[r|]u]eqn:E1;[discriminate E|].
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1.
destruct(eval s(panLang.Load One(Op asm.Add[Var Local x;Panop Mul[Var Local i;Var Local z]])))as[v|]eqn:V.
2:{ cbn[eval]in E1,V;rewrite V in E1;discriminate E1. }
clear E E1;cbn[eval extra.OPT_MMAP]in V;unfold Ya in I;rewrite I in V;unfold Ykfv,Ya.
destruct(FLOOKUP(locals s)x)as[[[c]|?|? ?]|]eqn:Xw;destruct(FLOOKUP(locals s)z)as[[[d]|?|? ?]|]eqn:Zw;cbn in V;try discriminate V.
exists c;split;[reflexivity|].
replace(n2w w:word 64)with d by(rewrite<-(Z d eq_refl);symmetry;apply n2w_w2n).
set(qq:=(c+j*d)%w).
assert(Y:ordinaryDomain qq);[|exact(YkUL _ Y)].
rewrite ?(proj1 WORD_ADD_0),?n2w_w2n in V;rewrite(proj2 M)in V;unfold mem_load in V;cbn[mem_load_f]in V.
match type of V with context[classical_dec ?D]=>destruct(classical_dec D)as[Y|];[|discriminate V]end.
first[exact Y|unfold qq;revert Y;rewrite<-?word_mul_n2w,?n2w_w2n;exact(fun y=>y)].
Qed.
Theorem Ykfy c e p x i z a price(s:state 64 F):let g:=Cmp c(Var Local i)e in let w:=fst a in strided p=Some(x,i,z) ->framed x p=true ->framed z p=true ->framed_stride i p=Some 1 ->fst a=snd a ->0<w ->w<=2^62 ->YJ6 w<dimword 64 -> (forall st,mapped st ->knows st[(z,a)] ->forall r t k,evaluate(p,st)=(r,t) ->r<>Some TimeOut ->source_work YA p st=Some k ->k<=price) ->mapped s ->(forall v,FLOOKUP(locals s)z=Some(ValWord v) ->w2n v=w) ->forall r t n,evaluate(While g p,s)=(r,t) ->r<>Some TimeOut ->source_work YA(While g p)s=Some n ->n<=YA(While g p)+(YA(While g p)+price)*(YJ6 w+1).
Proof.
intros g w Sd Fixed Fz Step One_ Pos Small Cap Pay M Zv r t n E Nt W.
assert(Q:(exists j,Ya s i j) \/eval s g=None).
{ unfold Ya,g;cbn[eval];destruct(FLOOKUP(locals s)i)as[[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as[(j0&I0)|Q].
2:{ rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W;rewrite Q in W;injection W as<-;lia. }
set(near:=fun j:N=>Ykfv s x(j0+n2w j)%w w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<YJ6 w).
{ intros m All;destruct(All 0 ltac:(lia))as(b&A&_).
refine(record_room(b+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J)as(b' &A' &N);unfold Ya in A,A';rewrite A in A';injection A' as<-.
replace(b+j0*n2w w+n2w(j*w))%w with(b+(j0+n2w j)*n2w w)%w;[exact N|exact(YkU3 b j0 j w)]. }
set(inv:=fun(st:state 64 F) (m:N)=>exists v,Ya st i(j0+n2w v)%w/\v<=YJ6 w/\(forall j,j<v ->near j) /\mapped st/\ (FLOOKUP(locals st)x=FLOOKUP(locals s)x/\FLOOKUP(locals st)z=FLOOKUP(locals s)z) /\m=YJ6 w+1-v).
refine(Yos YA g p inv price _(YJ6 w+1)s r t _ E Nt n W).
2:{ exists 0;split;[rewrite(proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|split;[exact M|split;[split;reflexivity|lia]]]]]. }
intros st m y res u(v&Idx&Le&Done&Map& (Dt&Dz) & ->)Test NZ Fuel Run OK.
assert(Zs:forall v0,FLOOKUP(locals(dec_clock st))z=Some(ValWord v0) ->w2n v0=w)by(intros v0 H;apply Zv;rewrite<-Dz;exact H).
split.
{ intros k0 K0;refine(Pay(dec_clock st)Map _ _ _ _ Run OK K0);intros y0 b0 u0 A H;cbn[rassoc]in A.
destruct(Yc8 y0 z)as[->|_];[injection A as<-|discriminate A].
destruct u0 as[[v0]|?|? ?];try exact I;unfold ranged;apply inside_of;rewrite(Zs v0 H);unfold w in*;lia. }
pose proof(YasS _ _ _ Step(dec_clock st)_ Idx)as Next;rewrite Run in Next.
destruct res as[res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v).
{ destruct(Ykfx p x i z(dec_clock st)u _ w Sd Map Idx Zs Run)as(b&Hb&N);exists b;split;[unfold Ya in*;rewrite<-Dt;exact Hb|exact N]. }
assert(Lt:v<YJ6 w)by(apply Enough;intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]).
exists(YJ6 w+1-(v+1));split;[lia|];exists(v+1);split;[rewrite YkU4;exact Next|].
split;[lia|split;[intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]|]].
split;[exact(YI _ _ _ _ Run Map)|split;[|reflexivity]].
split;[rewrite<-Dt;exact(Ybg _ _ Fixed(dec_clock st)u None Run ltac:(cbn;auto))|rewrite<-Dz;exact(Ybg _ _ Fz(dec_clock st)u None Run ltac:(cbn;auto))].
Qed.
End Stride.
Definition Ykfz(L:list text)m T n(l:renv)e q:option N:=lower(stride_quote(fun l0 b=>option_map rc(cost(known m T) (all_loops L m T n)n b l0))l e q) (all_loops L m T n l e q).
Lemma Ykg0 F L n m T:texts_ok F L ->@Ydq F(YaI m) ->List.Forall(row_fine F)T ->YkUh(Ykfz L m T n)F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold Ykfz,lower in Q.
pose proof(all_loops_ok F L n m T Ls Env All)as Old.
assert(Sq:forall c0,stride_quote(fun l0 b=>option_map rc(cost(known m T) (all_loops L m T n)n b l0))l e q=Some c0 ->k<=c0).
{ intros c0 Q0;unfold stride_quote in Q0;destruct e as[ | | | | | | | | | | |f a y| | | |];try discriminate Q0;destruct a as[ |[]i| | | | | | | | | | | | | |];try discriminate Q0.
destruct(strided q)as[[[x i']z]|]eqn:Sd;[|discriminate Q0];cbv zeta in Q0.
set(a:=flat(range l(Var Local z)))in*;destruct(andb _ _)eqn:Ok in Q0;[|discriminate Q0].
apply andb_true_iff in Ok as[O1 O2];apply andb_true_iff in O1 as[Ni Ew];apply andb_true_iff in O2 as[O3 O4];apply andb_true_iff in O3 as[Fx Fz];apply andb_true_iff in O4 as[P0 O5];apply andb_true_iff in O5 as[P1 P2].
apply N.ltb_lt in P0,P2;apply N.leb_le in P1;apply N.eqb_eq in Ew;destruct(Yc8 i i')as[<-|];[|discriminate Ni].
destruct(framed_stride i q)as[[|[]]|]eqn:St;try discriminate Q0;destruct(cost _ _ _ _ _)as[o|]eqn:B in Q0;[|discriminate Q0];cbn[option_map]in Q0;injection Q0 as<-.
refine(Ykfy f y q x i z a(rc o)s Sd Fx Fz St Ew P0 P1 P2 _ M _ r t k E Nt W).
- intros st Mt Kt r0 t0 k0 E0 N0 W0;exact(proj1(cost_sound _ _ n q st _ o(known_ok F m T Env All)Old Mt Kt B r0 t0 k0 E0 N0 W0)).
- intros v H;pose proof(range_sound s l K(Var Local z) (ValWord v)H)as R;unfold ranged in R;apply flat_inside in R;fold a in R;lia. }
destruct(stride_quote _ l e q)as[a|];destruct(all_loops L m T n l e q)as[b|]eqn:R;try discriminate Q;injection Q as<-.
- apply N.min_glb;[exact(Sq a eq_refl)|exact(Old l e q b R s r t k K M E Nt W)].
- exact(Sq a eq_refl).
- exact(Old l e q b R s r t k K M E Nt W).
Qed.
  Definition YHv(L:list text) (a:state2)n p l:=cost(known(fst a) (snd a)) (Ykfz L(fst a) (snd a)n)n p l.
Definition Ykg1(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match YHv L a n p[]with None=>a|Some o=>match YaI(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match YHv L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma Ykg2 a x:good F a ->good F(Ykg1 L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[Ykg1];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(YHv _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydq F(YaI(fst a|+ (strlit f,rc o)))).
{ refine(YlX(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(cost_sound(known(fst a) (snd a))_ n p s[]o(known_ok F(fst a) (snd a)Env All) (Ykg0 F L n(fst a) (snd a)Ls Env All)M(knows_none F s)B r t k E Nt W)). }
destruct(YaI(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound(known(fst a) (snd a))_ n p s _ o(known_ok F(fst a) (snd a)Env All) (Ykg0 F L n(fst a) (snd a)Ls Env All)M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
Theorem Ykg3 xs a:good F a ->good F(List.fold_left(Ykg1 L)xs a).
Proof. revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(Ykg2 a x G))]. Qed.
End Sound.
End QdKr.
Module QdKs.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbn Qao QT QU Qds QeC Qhc Qfo QmY Qkw QmX QdKr.
Open Scope N_scope.
Import QNZ Qay QbM Qao QT Qbn Qsy Qni QKR Qaso QaM QU Qgc QJ QeN Qu6 QyL.
Open Scope N_scope.
  Definition account_plan:list step:=[Row 40 "u256_byte_length" [top];Sink 300 "htab_item";Sink 300 "lst_new";Sink 300 "lst_push";Sink 300 "bal_ensure_account";Row 40 "memcpy" [top;top;(40,40)];Row 40 "memcpy" [top;top;(24,24)];Row 40 "memcpy" [top;top;(16,16)];Row 60 "lst_upsert_idx" [top;(40,40);top];Row 60 "lst_upsert_idx" [top;(24,24);top];Row 60 "bal_list_remove_idx" [top;(40,40);top];Row 60 "bal_list_remove_idx" [top;(16,16);top];Row 60 "bal_list_remove_idx" [top;(24,24);top];Row 60 "bal_remove_change" [top;(16,16);(40,40);top];Row 60 "bal_remove_change" [top;(24,24);(16,16);top];Row 60 "bal_remove_change" [top;(32,32);(24,24);top];Sink 300 "add_balance_change";Sink 300 "add_nonce_change";Sink 300 "add_code_change";Sink 300 "bal_remove_change";Sink 300 "get_pre_tx_account";Sink 300 "idx_start_account"].
Definition accounted:state2:=List.fold_left(Ykg1 trial_text)account_plan(YoX,sharp_rows).
Definition row_price:option N:=option_map rc(cost(known(fst accounted) (snd accounted)) (Ykfz trial_text(fst accounted) (snd accounted)60)60 YbX[]).
Definition account_row_price:N:=2185711910178500.
Lemma row_price_checked:match row_price with Some n=>n=?account_row_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque account_plan YoX sharp_rows cost known Ykfz YbX.
Lemma row_price_eq:row_price=Some account_row_price.
Proof. pose proof row_price_checked as H;destruct row_price as[n|];[|discriminate H];apply N.eqb_eq in H;rewrite H;reflexivity. Qed.
Lemma accounted_good F:good F accounted.
Proof. unfold accounted;apply(Ykg3 F _(trial_text_ok F));split;[exact YHQ|exact(YSl F)]. Qed.
Theorem account_row_work F:@Yb1 F YA YbX account_row_price.
Proof.
intros s r t k M E Nt W;pose proof row_price_eq as Q;unfold row_price in Q;destruct(cost _ _ _ _ _)as[o|]eqn:C;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
destruct(accounted_good F)as[Env All].
exact(proj1(cost_sound _ _ 60%nat _ s[]o(known_ok F _ _ Env All) (Ykg0 F _ 60%nat _ _(trial_text_ok F)Env All)M(knows_none F s)C r t k E Nt W)).
Qed.
Local Opaque evaluate source_work Ybf.
  Definition account_region_price tail:N:=YA YLS+(YA Y08+(1+(Ye6H account_row_price(YDs 24)YbX+tail))).
Theorem account_region_at {F} root(start:state 64 F)tail:builder_counts root start ->YDP(YPZ root start)Ybf tail ->YDP(YPZ root start)YLS(account_region_price tail).
Proof.
intros Tables Tail;intros s r t k[R A]M;destruct(account_count_bound _ _ Tables _ R M A)as(tab&pos&Aw&Slot&Count).
unfold account_region_price;rewrite account_scan_shape in R|-*.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterCap u res j.
pose proof(YLq _ _ _ _ _ Aw Slot V)as ->.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ AfterCap);intros z Z BeforeLoop finish exit_ h.
cbn[eval]in Z;injection Z as<-.
apply(@Ye6I F root start _ YbX Ybf pos account_row_price tail(YDs 24)).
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
Definition builder_price tail:N:=YA YhQ+(YA YKn+account_region_price tail).
Theorem builder_at {F} root(start:state 64 F)tail:builder_counts root start ->YDP(YPZ root start)Ybf tail ->YDP(YPZ root start)YhQ(builder_price tail).
Proof.
intros Tables Tail s r t k[R A]M;unfold builder_price;rewrite builder_entry_shape in R|-*.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterIdx u res j.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ AfterIdx);intros z Z AtAccount finish exit_ h.
exact(account_region_at _ _ tail Tables Tail _ exit_ finish h(conj AtAccount A)M).
Qed.
End QdKs.
Module QdKt.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qbx Qds QeC Qv8 Qhc Qfo QmY Qkw QmX QdKr QjS QdKs QbA.
Open Scope N_scope.
Import QbM QbA QT QN Qbx Qsy Qaso QaM Qgc QJ QeN.
Open Scope N_scope.
Import Qgc Qfl.
  Definition Ykg4:list string:=["bal_ensure_account";"lst_push";"htab_item";"add_storage_write";"remove_storage_write";"get_pre_tx_account";"idx_start_account"].
Definition changed:state2:=List.fold_left(Ykg1 trial_text) [Sink 300 "add_storage_write";Sink 300 "remove_storage_write"]accounted.
Definition Ykg5:list N:=Eval vm_compute in List.map(fun f=>match YaI(fst changed) (strlit f)with Some n=>n|None=>0 end)Ykg4.
Definition Ykg6:list(mlstring*N):=List.combine(List.map strlit Ykg4)Ykg5.
Lemma Ykg7:List.forallb(YkXy(YaI(fst changed)))Ykg6=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque accounted.
Lemma Ykg8 F:good F changed.
Proof. unfold changed;exact(Ykg3 F _(trial_text_ok F)_ _(accounted_good F)). Qed.
Theorem Ykg9 F:List.Forall(@YN9 F)Ykg6.
Proof.
pose proof(proj1(Ykg8 F))as Env;apply List.Forall_forall;intros a Ia;pose proof(proj1(List.forallb_forall _ _)Ykg7 a Ia)as C;unfold YkXy in C.
destruct(YaI(fst changed) (fst a))as[n|]eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(Env _ _ _ _ _ D Q).
Qed.
Definition YkgA(m:YoP):YoP:=List.fold_left(fun m a=>m|+ (fst a,snd a))Ykg6 m.
Definition YkgB P:YoP:=List.fold_left(YkUl Yea sharp_rows 40) (List.map strlit["stor_lookup";"record_pre_state_read";"get_pre_tx_storage";"idx_start_storage"]) (YkgA(YbL P)).
Definition entry_price P:option N:=option_map rc(cost(known(YkgB P)sharp_rows)Yea 40 Yg6[]).
Local Opaque YoX sharp_rows Yea Yi YaI.
Section Entry.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma YkgC m:Yhi root start(YaI m) ->Yhi root start(YaI(YkgA m)).
Proof.
unfold YkgA;generalize(Ykg9 F);generalize Ykg6 as l;intros l G;revert m;induction l as[|a l IH];intros m E;[exact E|inversion G as[|? ? Ga Gl];subst;cbn[List.fold_left]].
apply(IH Gl);refine(put_given root start m a E _);intros ps p sh D;apply Ydr;exact(Ga ps p sh D).
Qed.
Lemma YkgD P:List.Forall(YaW root start)P ->Yhi root start(YaI(YkgB P)).
Proof.
intro G;unfold YkgB.
exact(YkUo root start YoX Yea YHQ Ykdq sharp_rows 40 _ _(YSl F) (YkgC _(YDH root start P G))).
Qed.
End Entry.
Definition fact0 f n:mlstring*N:=(strlit f,n).
Definition entry_total:N:=8612012019493600307814.
Lemma YkgE:match entry_price[fact0 "decode_witness_to_mpt" 8612008928130364014798]with Some n=>n=?entry_total|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  End QdKt.
Module QDY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QcQ QbA Qdo.
Import SourceSemantics.
Import Qfj QhC.
Import QJP Qao Qay.
Import string.
Import mlstring.
Import Ast.
Import Qao Qay QT.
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
Import Qao Qay Qbx QbA FrameIterationWork QJ QbM.
Import Qa5i QdKn QaM QU QkT Qfj QhC QJP Qdo Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qxm Qjq Qcg Qvu.
Open Scope N_scope.
  Local Opaque evaluate source_work.
Section Loop.
Context {F:Type}.
Variable C:N.
Lemma YkgF root(start:state 64 F)price:Ybt C root start YAf price ->Ybt C root start YMS(YA YMS+(YA YMS+price)*Yko 120).
Proof.
intros Price s Re M H.
set(rank:=fun st:state 64 F=>1+match eval st Yauk with Some(Val(Word w))=>Yye w 120|_=>0 end).
set(g:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
change(reached root start(While g YAf)s)in Re.
assert(P:YdR C s(While g YAf) (YA(While g YAf)+(YA(While g YAf)+price)*rank s)).
{ refine(paid_rounds C root start g YAf(fun st n=>n=rank st)price Price _(rank s)s Re M H eq_refl).
intros st n v res u _ Map ->G NZ Cl Run Ok.
destruct(Ya0T _ _ _ _ G NZ)as(i&I&Rng).
pose proof(YhI(strlit "i")YAf 1 eq_refl(dec_clock st)i I)as Delta;rewrite Run in Delta.
destruct res as[rr|];[destruct rr|];try solve[unfold rank;lia|contradiction].
destruct(Yaul(dec_clock st)u Map Run)as(w&A&Room).
destruct(Ya7G(dec_clock st) (strlit "auths") (strlit "i")120 _ A)as(p&idx&P&Ix&Eq);injection Eq as ->.
change(Ya st(strlit "i")idx)in Ix;unfold Ya in Ix;rewrite I in Ix;injection Ix as<-.
pose proof(YhI(strlit "auths")YAf 0 eq_refl(dec_clock st)p P)as Same;rewrite Run,(proj1 WORD_ADD_0)in Same.
exists(rank u);split;[|reflexivity].
unfold rank,Yauk;rewrite(Yvy u _ _ _ _ 120 Same Delta),Ya9f.
change(1*120)with 120;unfold dec_clock in A;rewrite eval_set_clock in A;unfold Yauk in A;rewrite A;apply N.add_lt_mono_l,Yaum,Room. }
change(YdR C s(While g YAf) (YA(While g YAf)+(YA(While g YAf)+price)*Yko 120)).
assert(Le:rank s<=Yko 120).
{ unfold rank,Yko;destruct(eval s _)as[[[w]| |]|];try lia;unfold Yye;apply N.add_le_mono_l,N.Div0.div_le_mono;lia. }
intros r t k E Nt W;destruct(P r t k E Nt W)as[X Y];split;[|exact Y].
eapply N.le_trans;[exact X|apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,Le].
Qed.
End Loop.
Definition loop_mark n(p:prog 64):option N:=match p with While _ _=>Some n|_=>None end.
Example loop_regions n:marked_regions(loop_mark n)YZK=[(YMS,n)].
Proof. reflexivity. Qed.
Definition no_mark(_:prog 64):option N:=None.
Definition no_rate(_:mlstring):option N:=None.
Definition Yrk m p:option N:=option_map rc(cost(known m sharp_rows)Yea 40 p[]).
Definition YkgG C m p:option N:=paid_quote C(Yrk m) (YaI m)no_rate no_mark 60 p.
Definition YkgH C m f:option N:=if bool_decide(f=strlit "set_code")then YkgG C m(Yh guestFn_set_code)else if bool_decide(f=strlit "increment_nonce")then YkgG C m(Yh guestFn_increment_nonce)else None.
Definition item_rate C m:option N:=paid_quote C(Yrk m) (YaI m) (YkgH C m)no_mark 60 YAf.
Definition YkgI C m:option N:=match item_rate C m with None=>None|Some n=>paid_quote C(Yrk m) (YaI m) (YkgH C m) (loop_mark(YA YMS+(YA YMS+n)*Yko 120))60 YZK end.
Local Opaque YoX sharp_rows Yea Yi paid_quote.
Section Delegation.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable C:N.
Variable m:YoP.
Hypothesis Env:Yhi root start(YaI m).
Lemma YTh p n:Yrk m p=Some n ->YbZ root start p n.
Proof.
intro Q;unfold Yrk in Q;destruct(cost _ _ _ _ _)as[o|]eqn:B;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
exact(YakE root start YoX Yea YHQ Ykdq sharp_rows _ 40 _ o(YSl F)Env B).
Qed.
Lemma YkgJ:forall p,marked_regions no_mark p=[].
Proof.
fix IH 1;intro p;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[marked_regions no_mark];try reflexivity;try exact(IH p);try(rewrite(IH p1),(IH p2);reflexivity).
destruct kind as[[dst[[tag[key hd]]|]]|];[exact(IH hd)|reflexivity|reflexivity].
Qed.
Lemma no_regions p q n:List.In(q,n) (marked_regions no_mark p) ->False.
Proof. rewrite YkgJ;exact(fun H=>H). Qed.
Lemma YkgK p n:YkgG C m p=Some n ->Ybt C root start p n.
Proof.
intro Q;unfold YkgG in Q.
assert(R:forall f ps b rt n0,FLOOKUP Yi f=Some(ps,(b,rt)) ->no_rate f=Some n0 ->Ybt C root start b n0)by(intros ? ? ? ? ? _ Bad;discriminate Bad).
assert(N0:forall q k,List.In(q,k) (marked_regions no_mark p) ->Ybt C root start q k)by(intros q k In;destruct(no_regions _ _ _ In)).
exact(paid_quote_ok C(Yrk m) (YaI m)no_rate no_mark root start YTh Env R 60%nat p n N0 Q).
Qed.
Lemma YkgL:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "set_code"))=Some(Yh guestFn_set_code).
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_decl:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "increment_nonce"))=Some(Yh guestFn_increment_nonce).
Proof. vm_compute;reflexivity. Qed.
Lemma YkgM f ps body rt n:FLOOKUP Yi f=Some(ps,(body,rt)) ->YkgH C m f=Some n ->Ybt C root start body n.
Proof.
intros D Q;unfold YkgH in Q;destruct(bool_decide(f=strlit "set_code"))eqn:E1.
- apply bool_decide_spec in E1;subst f;pose proof YkgL as X;rewrite D in X;cbn[option_map fst snd]in X;injection X as ->;exact(YkgK _ _ Q).
- destruct(bool_decide(f=strlit "increment_nonce"))eqn:E2;[|discriminate Q].
apply bool_decide_spec in E2;subst f;pose proof nonce_decl as X;rewrite D in X;cbn[option_map fst snd]in X;injection X as ->;exact(YkgK _ _ Q).
Qed.
Local Opaque paid_quote YZK YMS YAf.
Theorem YkgN n:YkgI C m=Some n ->Ybt C root start(Yh guestFn_set_delegation)n.
Proof.
intro Q;unfold YkgI in Q;destruct(item_rate C m)as[k|]eqn:I;[|discriminate Q].
assert(Item:Ybt C root start YAf k).
{ assert(N0:forall q j,List.In(q,j) (marked_regions no_mark YAf) ->Ybt C root start q j)by(intros q j In;destruct(no_regions _ _ _ In)).
unfold item_rate in I;exact(paid_quote_ok C(Yrk m) (YaI m) (YkgH C m)no_mark root start YTh Env YkgM 60%nat YAf k N0 I). }
set(l:=YA YMS+(YA YMS+k)*Yko 120)in Q.
assert(N1:forall q j,List.In(q,j) (marked_regions(loop_mark l)YZK) ->Ybt C root start q j).
{ intros q j In;rewrite loop_regions in In;destruct In as[In|[]];apply pair_equal_spec in In as[<- <-];exact(YkgF C root start k Item). }
exact(paid_quote_ok C(Yrk m) (YaI m) (YkgH C m) (loop_mark l)root start YTh Env YkgM 60%nat YZK n N1 Q).
Qed.
End Delegation.
Definition YkgO:N:=200000000000000000000.
Definition YkgP:N:=2656835289917417610171770.
Lemma rate_checked:YdF(YkgI YkgO(Yke8 Yfd))YkgP=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YkgI Yke8.
  End QDY.
Module QhT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Import SourceSemantics.
Import QaN Qao Qay.
Import string.
Import mlstring.
Import Ast.
Import Qao Qay QT.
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
Import QQ Qao Qay Qbx FrameIterationWork QY QJ QbM.
Import QaM QkT Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qcl Qcn Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcz Qcg Qvu.
Open Scope N_scope.
Import QbM QdKt Qgc QDY QBP QAf.
Import QpK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section From.
Context {F:Type}(C:N).
Definition YkgQ R(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k+owed C r t<=b+C*R/\(resumes r=true ->has_heap t).
Lemma YkgR R key sh f args q(s:state 64 F)a b:mapped s ->has_heap s ->room s<=R -> (forall body ls rt,entry_call s f args body ls rt ->floor_ok body=true/\ forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YA body(set_locals ls(dec_clock s))=Some k ->k<=a) -> (forall body ls rt v z,entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=sh ->shape_of v=rt ->mapped z ->has_heap z ->room z<=room s ->YkgQ R(set_var key v(set_locals(locals s)z))q b) ->YkgQ R s(DecCall key sh f args q)(YA(DecCall key sh f args q)+(a+b)).
Proof.
intros M H LR P Q r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(P _ _ _ En)as(Fl&Bd).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ eq_refl Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
assert(Y:resumes o=true ->room z<=room s/\has_heap z)by exact(YdS body _ z o Fl(M:mapped(set_locals ls(dec_clock s)))H B).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);try(pose proof(proj1(Y eq_refl)));nia|try discriminate;intros _;exact(proj2(Y eq_refl))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q body ls rt v z En B ltac:(congruence)ltac:(congruence)Mz(proj2(Y eq_refl)) (proj1(Y eq_refl))o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|]end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma YkgS R(s:state 64 F)p n b c:mapped s ->has_heap s ->floor_ok p=true ->room s+c<=R -> (forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k<=n) ->n<=b+c*C ->YkgQ R s p b.
Proof.
intros M H Fl LR P Le r t k E good W;pose proof(P r t k E good W)as X.
split;[|intro G;exact(proj2(YdS p s t r Fl M H E G))].
unfold owed;destruct(resumes r)eqn:G;[pose proof(proj1(YdS p s t r Fl M H E G));nia|nia].
Qed.
Lemma YkgT R(s:state 64 F)g e q w v:has_heap s ->room s<=R ->eval s g=Some(ValWord w) ->w<>n2w 0 ->eval s e=Some v ->size_of_sh_with_ctxt(structs s)(shape_of v)<=?32=true ->YkgQ R s(Seq(If g(panLang.Return e)(@panLang.Skip 64))q)(YA(Seq(If g(panLang.Return e)(@panLang.Skip 64))q)+(YA(If g(panLang.Return e)(@panLang.Skip 64))+YA(panLang.Return e:prog 64))).
Proof.
intros H LR G Nz Ev Sz r t k E _ W.
assert(B:evaluate(If g(panLang.Return e)(@panLang.Skip 64),s)=(Some(panSem.Return v),empty_locals s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbv beta iota delta[ValWord];match goal with|-context[negb ?b]=>destruct b eqn:Z end;[apply bool_decide_spec in Z;contradiction|cbn[negb];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Ev,Sz;reflexivity]. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,B in E;injection E as<- <-.
rewrite YaO in W;cbn[work_layer]in W;rewrite B,G in W;cbv beta iota delta[ValWord]in W;match type of W with context[negb ?b]=>destruct b eqn:Z end;[apply bool_decide_spec in Z;contradiction|].
split;[|intros _;exact H].
change(owed C(Some(panSem.Return v))(empty_locals s))with(C*room s);cbn[negb Yix option_map]in W.
assert(X:forall a b:N,Some a=Some b ->a=b)by(intros ? ? [=];assumption);apply X in W;clear X;nia.
Qed.
End From.
Definition YQS:=Yh guestFn_ws_get_storage.
Definition read_rest:=match YQS with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_same:=match read_rest with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_tail:=match read_same with Seq _ q=>q|_=>panLang.Skip end.
Section Read.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Theorem read_paid a n m b:YbZ root start(Yh guestFn_ws_storage_root_of)a ->YbZ root start(Yh guestFn_memeq)n ->YbZ root start read_rest m ->m<=b+56*C ->YA read_rest+(n+100)<=b ->Ybt C root start YQS(YA YQS+(a+b)).
Proof.
intros A N0 Rest Le Small s Re M H.
change(YkgQ C(room s)s(DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]read_rest)(YA YQS+(a+b))).
refine(YkgR C(room s)_ _ _ _ _ s a b M H(N.le_refl _)_ _).
{ intros body ls rt En;pose proof(Yte _ _ _ _ _ _ _ M En root_code)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(A _ r t k(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ _ _ _ _ En))M E good W)]. }
intros body ls rt v z En B S1 S2 Mz Hz Rz;pose proof(Yte _ _ _ _ _ _ _ M En root_code)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(continuation_run _ _ _ _ _ _ _ _ _ _ _ En B S1 S2):reached root start read_rest _)as Ru.
set(u:=set_var(strlit "root")v(set_locals(locals s)z))in*.
assert(Mu:mapped u)by exact Mz;assert(Hu:has_heap u)by exact Hz;change(room z)with(room u)in Rz.
destruct(root_keeps(set_locals ls(dec_clock s))z v M H B)as[Em|Kept].
2:{ change(room z)with(room u)in Kept;change(room(set_locals ls(dec_clock s)))with(room s)in Kept.
refine(YkgS C(room s)u read_rest m b 56 Mu Hu _ Kept _ Le);[vm_compute;reflexivity|intros r t k E good W;exact(Rest u r t k Ru Mu E good W)]. }
assert(Vr:FLOOKUP(locals u)(strlit "root")=Some v)by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
change(FLOOKUP(globals u)(strlit "empty_trie_root")=Some v)in Em.
assert(V:exists w,v=ValWord w)by(destruct v as[[w]| |];try discriminate S1;exists w;reflexivity);destruct V as(w& ->).
assert(Args:forall vs,extra.OPT_MMAP(eval u)[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]=Some vs ->vs=[ValWord w;ValWord w;ValWord(n2w 32)]).
{ intros vs X;cbn[extra.OPT_MMAP eval]in X;rewrite Vr,Em in X;now injection X. }
assert(Small':b=YA read_rest+(n+(b-(YA read_rest+n))))by lia;rewrite Small'.
change(YkgQ C(room s)u(DecCall(strlit "eq")One(strlit "memeq")[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]read_same)(YA read_rest+(n+(b-(YA read_rest+n))))).
refine(YkgR C(room s)_ _ _ _ _ u n _ Mu Hu Rz _ _).
{ intros body ls1 rt1 En1;pose proof(Yte _ _ _ _ _ _ _ Mu En1 Ykbo)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(N0 _ r t k(reached_child _ _ _ _ _ _ Ru(bound_run _ _ _ _ _ _ _ _ _ En1))Mu E good W)]. }
intros body ls1 rt1 v1 z1 En1 B1 _ _ Mz1 Hz1 Rz1;pose proof(Yte _ _ _ _ _ _ _ Mu En1 Ykbo)as ->.
assert(Pt:pointers(set_locals ls1(dec_clock u))w).
{ destruct En1 as(vs&X&L&_);apply Args in X;subst vs;unfold lookup_code in L;rewrite(proj1 Mu),QrN.YhwR in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- _.
split;reflexivity. }
pose proof(Ykbm _ z1 w v1 Pt B1)as ->.
set(u2:=set_var(strlit "eq")(ValWord(n2w 1))(set_locals(locals u)z1)).
assert(Hu2:has_heap u2)by exact Hz1;change(room z1)with(room u2)in Rz1.
assert(G2:eval u2(Cmp NotEqual(Var Local(strlit "eq"))(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ assert(Q:FLOOKUP(locals u2)(strlit "eq")=Some(ValWord(n2w 1)))by(unfold u2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
cbn[eval];rewrite Q;vm_compute;reflexivity. }
assert(Nz:n2w 1<>(n2w 0:word 64)).
{ intro X;pose proof(eq_refl:w2n(n2w 1:word 64)=1)as W1;rewrite X in W1;assert(W0:w2n(n2w 0:word 64)=0)by reflexivity;rewrite W0 in W1;lia. }
set(zero:=panLang.Const(n2w 0):exp 64).
pose proof(YkgT C(room s)u2(Cmp NotEqual(Var Local(strlit "eq"))zero)(panLang.RStruct[zero;zero;zero;zero])read_tail(n2w 1) (panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)])Hu2(N.le_trans _ _ _ Rz1 Rz)G2 Nz eq_refl eq_refl)as X.
intros r t k E good W;destruct(X r t k E good W)as(X1&X2);split;[|exact X2].
eapply N.le_trans;[exact X1|apply N.add_le_mono_r].
match goal with|-?l<=_=>assert(Lc:l<=100)by(apply N.leb_le;vm_compute;reflexivity)end;lia.
Qed.
End Read.
  Definition YYI:=fact0 "decode_witness_to_mpt" 8612008928130364014798.
Definition Yma:=YkgB[YYI].
Definition read_flat:=(Yrk Yma(Yh guestFn_ws_storage_root_of),YaI Yma(strlit "memeq"),Yrk Yma read_rest).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(YA read_rest+(n+100))(m-56*C)in Some(YA YQS+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name)then read_price C else None.
Definition pre_price C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(low_rate C)no_mark 60(Yh guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name)then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(top_rate C)no_mark 60(Yh guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name)then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(full_rate C)no_mark 60 Yg6.
Local Opaque YoX sharp_rows Yea paid_quote YaI Yma.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Dec:YaW root start YYI.
Lemma entry_env:Yhi root start(YaI Yma).
Proof. exact(YkgD root start[YYI](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->Ybt C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. intros[=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->Ybt C root start YQS n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl&Q3);apply pair_equal_spec in Fl as(Q1&Q2).
refine(read_paid root start C a m r _(YTh root start Yma entry_env _ _ Q1)_(YTh root start Yma entry_env _ _ Q3)_(N.le_max_l _ _));[|match goal with|-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ QrN.YhwR Q2).
Qed.
Lemma code_paid(f:string)p n:code_of f p ->Ybt C root start p n ->forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->Ybt C root start body n.
Proof. intros D P ps body rt L;unfold code_of in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:code_of "ws_get_storage"YQS. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:code_of "get_pre_tx_storage"(Yh guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:code_of "idx_start_storage"(Yh guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ybt C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(Yrk Yma)(YaI Yma)rate no_mark 60 p=Some n ->Ybt C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(Yrk Yma)(YaI Yma)rate no_mark root start(YTh root start Yma entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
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
Theorem entry_rate_ok n:entry_rate C=Some n ->Ybt C root start Yg6 n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
Definition storage_rate:N:=154000000000000000000.
Definition YkgU:N:=2058489716136612.
Lemma storage_row_checked:match entry_rate storage_rate with Some n=>n=?YkgU|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlS {F} C root(start:state 64 F)q z p n:reached root start q z ->Ybt C root start p n ->Ybt C q z p n.
Proof. intros At P s Re M H;exact(P s(reached_trans _ _ _ _ _ _ At Re)M H). Qed.
  Theorem YkgV:covered_starts(fun _ _ s0 k=>Ybt storage_rate QG.entry_call(set_clock k s0)Yg6 YkgU).
Proof.
refine(Ya8 _ _ _ YkOD);intros input ctxt s0 k D.
pose proof storage_row_checked as X;destruct(entry_rate _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(entry_rate_ok QG.entry_call(set_clock k s0)storage_rate _ _ Q).
intros ps p sh E;change(fst YYI)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QhS.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End QhT.
Module QBB.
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
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwb QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QvJ QzQ Qzt Qzw Qff.
Import Qwc QjS Qjq QlB QeC FrameIterationWork.
Import QAt.
Import Qhf Qkw.
Definition hot_rows:list YbJ:=[(strlit "op_sstore",([],13661053299522928));(strlit "op_sload",([],5844696147918335))].
Import Qcg.
Local Abbreviation dispatch:=(Yh guestFn_op_dispatch).
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybt witness_rate root start p n ->Ybt round_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=round_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YdS p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):YcM witness_rate root start(Qff.Ybh hot_layers) ->List.Forall(Yb2 round_rate root start)hot_rows.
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
Lemma YkgW:walk round_rate(known(YbL Yfd)sharp_rows)Yea hot_rows 200[]dispatch=Some dispatch_price.
Proof. vm_cast_no_check(eq_refl(Some dispatch_price)). Qed.
Local Opaque walk known YbL Yea.
Theorem dispatch_paid {F} root(start:state 64 F):List.Forall(YaW root start)Yfd ->YcM witness_rate root start(Qff.Ybh hot_layers) ->Ybt round_rate root start dispatch dispatch_price.
Proof.
intros G E s Site M H.
refine(walk_ok round_rate _ Yea _ root start(Yhp root start _ G) (YiE root start) (hot_valid root start E)200%nat dispatch[]_ s YkgW Site M H _).
intros x a v D;discriminate D.
Qed.
End QBB.
Module QdKu.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT Qsx.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem QSF.
Import words.
Import Qww QAw Qao QJ QaP Qf0 Qiu QgB Qa2 Qa3.
Import QaH Qay QbM QQ FrameIterationWork.
Import QHg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition paid_rounds {F} root(start:state 64 F) (Q:state 64 F->N->Prop)cheap:=forall s u n q k,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->Yfx s n ->Q s q ->evaluate(YR,dec_clock s)=(None,u) ->Ym1 u ->source_work YA YR(dec_clock s)=Some k ->exists q',Q u q' /\k+q'<=cheap+q.
Definition YkgX {F} root(start:state 64 F) (Q:state 64 F->N->Prop)last:=forall s r u q k,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->Q s q ->evaluate(YR,dec_clock s)=(r,u) ->r<>Some TimeOut ->source_work YA YR(dec_clock s)=Some k ->k<=last+q.
Lemma paid_step cheap n m q q' j h last:m<n ->j+q'<=cheap+q ->h<=4+(4+cheap)*m+last+q' ->4+(j+h)<=4+(4+cheap)*n+last+q.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem Yhx6 {F} root(start:state 64 F)Q cheap last:Y0Q root start ->paid_rounds root start Q cheap ->YkgX root start Q last ->forall n q s r t k,Yfx s n ->Q s q ->reached root start Yce s ->mapped s ->evaluate(Yce,s)=(r,t) ->r<>Some TimeOut ->source_work YA Yce s=Some k ->k<=4+(4+cheap)*n+last+q.
Proof.
intros Pay Light Row n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros q s r t k Pot Second Site M E NT W.
pose proof(Yaxy s n Pot)as Positive.
destruct(classical_dec(Ym1 s))as[On|Off];[|pose proof(Ykes s Off _ _ _ E NT W);lia].
pose proof On as(v&G&NZ).
unfold Yce in E,W;rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C.
{ assert(k<=4)by(injection W as<-;reflexivity);lia. }
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
pose proof(Row _ _ _ _ _ Site M On C Second B nt J)as Full.
rewrite<-YaO,J in W;change(YA(While Yap YR))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite<-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)<=4+(4+cheap)*n+last+q)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YA Yce u=Some h ->evaluate(Yce,u)=(r,t) ->4+(j+h)<=4+(4+cheap)*n+last+q).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Yai2 _ _ _ B)]).
assert(Next:reached root start Yce u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
destruct(classical_dec(Ym1 u))as[Active|Off].
- destruct(Pay _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Light _ _ _ _ _ Site M On C Pot Second B Active J)as(q' &Q' &Sum).
exact(paid_step _ _ _ _ _ _ _ _ Less Sum(IH m Less q' u _ _ _ Pm Q' Next Mu Rest NT H)).
- pose proof(Ykes u Off _ _ _ Rest NT H)as Idle;lia. }
destruct(Yaz YA Yce u)as[h H].
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[apply same_some in W;subst k;exact Stop|contradiction nt;reflexivity];change(While Yap YR)with Yce in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
Definition paid_total cheap last cap room:=4+(4+cheap)*cap+last+room.
  End QdKu.
Module QsL.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT Qsx.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem QSF.
Import words.
Import Qww QAw Qao QJ QaP Qf0 Qiu QE2 QgB Qa2 Qa3.
Import QaH Qay QbM QQ FrameIterationWork QHg.
Import Qcz Qcg.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Lemma dec_at {F} C(s:state 64 F)key sh e v q n:eval s e=Some v ->YdR C(set_var key v s)q n ->YdR C s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros V Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E,W.
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YA(Dec key sh e q)+j+owed C o z<=YA(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma seq_at {F} C(s:state 64 F)p q a b:YdR C s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->YdR C u q b) ->YdR C s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(P _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
destruct(P _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma return_at {F} C(s:state 64 F):has_heap s ->YdR C s(panLang.Return(panLang.Const(n2w 0)))2.
Proof.
intros H r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
match type of E with context[if ?c then _ else _]=>destruct c end;injection E as<- <-.
- split;[change(2+C*room s<=2+C*room s);lia|intros _;exact H].
- split;[change(2+0<=2+C*room s);lia|discriminate].
Qed.
Lemma idle_loop_end {F}(s:state 64 F)r t:~Ym1 s ->evaluate(Yce,s)=(r,t) ->(r=None/\t=s) \/r=Some Error.
Proof.
intros Off E;unfold Yce in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Yap)as[[[w]| |]|]eqn:G;try solve[injection E as<- _;now right].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;[injection E as<- <-;left;auto|].
exfalso;apply Off;exists w;split;[exact G|intro H;apply(proj2(bool_decide_spec _))in H;congruence].
Qed.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (unit cheap dear rate:N).
Definition ledger_rounds:=forall s u n p k,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->Yfx s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->Ym1 u ->source_work YA YR(dec_clock s)=Some k ->exists p',P u p' /\((p'<=p/\k+rate*room u<=cheap+rate*room s) \/p'+unit<=p).
Hypothesis U:0<unit.
Hypothesis Steps:Y0Q root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:Ybt rate root start YR dear.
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
Theorem ledger_loop:forall n p s r t k,Yfx s n ->P s p ->has_heap s ->reached root start Yce s ->mapped s ->evaluate(Yce,s)=(r,t) ->r<>Some TimeOut ->source_work YA Yce s=Some k ->k+owed rate r t<=4+(4+cheap)*n+dear+dear*(p/unit)+rate*room s/\(resumes r=true ->has_heap t).
Proof using U Steps Rounds Dear.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(Yaxy s n Pot)as Positive.
assert(Idle:forall x h,~Ym1 x ->has_heap x ->evaluate(Yce,x)=(r,t) ->source_work YA Yce x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(Ykes x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(Ym1 s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A&B);split;[lia|exact B]].
pose proof On as(v&G&NZ).
unfold Yce in E,W;rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaO,J in W;change(YA(While Yap YR))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite<-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+dear+dear*(p/unit)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YA Yce u=Some h ->evaluate(Yce,u)=(r,t) ->4+(j+h)+owed rate r t<=4+(4+cheap)*n+dear+dear*(p/unit)+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Yai2 _ _ _ B)]).
assert(Next:reached root start Yce u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(Ym1 u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &Pp&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum&Ha);split;[|exact Ha].
apply(ledger_step n m(dear*(p'/unit)) (dear*(p/unit))j(rate*room s) (rate*room u) (owed rate r t)h dear Less);[|exact Sum].
destruct Pay as[(Le&K)|Le].
+assert(dear*(p'/unit)<=dear*(p/unit))by(apply N.mul_le_mono_l,N.div_le_mono;lia);lia.
+pose proof(unit_paid p' p Le);lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[lia|exact Ha]. }
destruct(Yaz YA Yce u)as[h H].
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Yai2 _ _ _ B)];change(While Yap YR)with Yce in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+dear+dear*(tokens/unit)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens: (forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,Yfx s n/\n<=cap/\P s p/\p<=tokens) ->Ybt rate root start(Yh guestFn_run_frames)(ledger_total cap tokens).
Proof using U Steps Rounds Dear SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n&p&Pot&Hn&Pp&Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p/unit)<=dear*(tokens/unit))by(apply N.mul_le_mono_l,N.div_le_mono;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+dear+dear*(tokens/unit))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Yce(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yce _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Rx:reached root start(Seq Yce(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i(YMr s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap(reached_child _ _ _ _ _ _ Rx(seq_left_run Yce _ x))M L Good I)as(A&G).
split;[lia|exact G].
Qed.
End Ledger.
End QsL.
Module QIf.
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
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw Qff.
Import Qwc QjS QeC FrameIterationWork.
Import QAt.
Import Qhf Qcg QBB.
Local Opaque paid_quote YaI YbL.
End QIf.
Module Qtm.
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
Import Qbe QT QU Qap QaC QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qay Qa7 Qum Qbc QbM.
Import QcO Qab QbS.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys Qcz QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw Qff.
Import Qwc QjS Qjq QeC FrameIterationWork Qa8.
Import QAt.
Import Qhf Qcg QBB.
Import QU QaC QbS QcO QIf Qfo.
Lemma YkgY {F} r(s t:state 64 F)k:Ya s(strlit "done")(n2w 0) ->evaluate(Ybo,s)=(r,t) ->source_work YA Ybo s=Some k ->r=None/\ t=s/\ k=5.
Proof.
intros D E W;cbv[Ybo YR Yh guestFn_run_frames body]in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W.
lazymatch type of E with context[eval s ?g]=>assert(Off:eval s g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite D;reflexivity);rewrite Off in E,W end.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;split;[reflexivity|];split;[reflexivity|injection W as<-;reflexivity].
Qed.
Lemma YkgZ {F} (s u:state 64 F)j:panSem.code s=Yi ->evaluate(Yex,YaZ s)=(None,u) ->source_work YA Yex(YaZ s)=Some j ->j<=28 \/Ya u(strlit "done")(n2w 0).
Proof.
intros C Select J.
destruct(Yaht _ _ _ Select J)as[(_&_&L)|(pc&y&n&Pc&Call&N& -> & ->)];[left;lia|right].
assert(D:Ya y(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yahy(Ybp(YaZ s)pc)y n C Call N).
unfold Ybp,YaZ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcX,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
Lemma YPI {F} C(s:state 64 F)a b n:panSem.code s=Yi ->mapped s ->has_heap s ->a+5<=n ->28+b<=n ->YdR C(YaZ s)Yex a -> (forall u,evaluate(Yex,YaZ s)=(None,u) ->has_heap u ->YdR C u Ybo b) ->YdR C(YaZ s) (Seq Yex Ybo) (1+n).
Proof.
intros Code M H A B P Q r t k E Nt W.
rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yex,YaZ s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA Yex(YaZ s))as[j J];rewrite J in W.
- injection E as<- <-;destruct(P _ _ _ L Nt J)as(X&Y);injection W as<-.
split;[change(1+j+owed C(Some z)u<=1+n+C*room(YaZ s));lia|exact Y].
- destruct(Yaz YA Ybo u)as[h Hw];rewrite Hw in W.
destruct(P _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+n+C*room(YaZ s))|exact Y2].
destruct(YkgZ s u j Code L J)as[Small|Off].
+assert(Fl:floor_ok Yex=true)by(vm_compute;reflexivity).
pose proof(N.mul_le_mono_l _ _ C(proj1(YdS _(YaZ s)u None Fl M H L eq_refl)));lia.
+destruct(YkgY r u t h Off E Hw)as(-> & -> & ->);cbn[owed resumes];lia.
Qed.
Definition select_quote:=paid_quote(YaI(YbL Yfd)) [(dispatch_name,dispatch_price)]Yex.
Definition select_flat:N:=5618953139587921605532.
Local Transparent Yi guestAst.
Lemma select_computed:select_quote=Some select_flat.
Proof. vm_cast_no_check(eq_refl(Some select_flat)). Qed.
Local Opaque normal_quote_using YbL YaI Ybo.
End Qtm.
Module QdKv.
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
Import Qwa Qbh4 QA1 Q3q QbjZ Qas Qcs Qaa Qap QaG Qa2 Qae QbjV QFo QY Qby Qup Qmv Qwr Qad QJs QU Qab QZ QT QQ Qac QJ QaU Qaj QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT Qdv QQ QJ QcQc QN QG QaT.
Import words alignment.
Import Qae QcQb QfZ Qdv Qac QZ QT QU Qcs Qaa Qap QaG QQ QJ QaU QcQl QY QN QG Qby Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QfZ Qdl QbF Qbe QiN QaU Qai QN QT QJ QaM Qdc QQ QY QaX Qae Qad Qah QG QU Qaa Qaj QhI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap Qac QjI QaT QZ.
Import panSem.
Import Qas QT QU QQ Qac QJ Qab QN QaT Qad QjI Qap QG Qai Qa9 Qaa Qat QbaY QaU QY Qah.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Q8L Qbsw Qbh4 Q2k QbjV Q3q Qup Qas QZ QT QU Q7l QPO Qdv Q5Z QD7 QWF QjO Qcs QBm Qaa Qap Qym QbJ QaG Qtb Qou QnT QQ QjI Qbr QJ Qab Qaj QcX3 Q9o Q5F QcX2 QFo QcR2 QcR6 QN QG Qa2 Qae Qby Qad QY Qac QjJ Qia QsN Qcp4 Qcp2.
Import QfZ QaU SiteTracker QbRb Qwa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcp2 Qcp6.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition Ykga(off:N):Prop:=off=136.
Lemma Ykgb off(child:word 64):Ykga off ->YH child ->w2n(child+n2w off)%w=w2n child+off.
Proof. intros ->Fr;exact(child_slot child 136 Fr ltac:(lia)). Qed.
Lemma Ykgc off(child:word 64)i:Ykga off ->YH child ->i+8<=280 ->i<>off ->(child+n2w off)%w<>(child+n2w i)%w.
Proof. intros K Fr I Ne E;apply(f_equal w2n)in E;rewrite(Ykgb off child K Fr),(child_slot child i Fr ltac:(lia))in E;lia. Qed.
Section Finish.
Variables(fin ready mid:T)(child rec message:word 64)(tail:list(word 64*word 64)).
Hypotheses(M:mapped ready)(Fr:YH child)(Chain:YaC ready child rec tail)(Geo:Ykn child rec tail) (Empty:exists empty,FLOOKUP(globals ready)(strlit "evm_empty")=Some(ValWord empty))(LowRec:scratchStart<=w2n rec) (Data:Y74 ready child)(Seed:YBh ready child).
Lemma Ykgd en z h last err slt:Ykga slt ->Yj en=Yj ready ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf27,h)=(None,last) ->Yj mid=Yj last ->memory mid(child+n2w slt)%w=memory ready(child+n2w slt)%w.
Proof using All.
intros Koff Pre Run Caught Err Handler End.
destruct Empty as(empty&Em).
pose proof Data as(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Bounds&Live&_&Ml).
pose proof Live as(_&_&_&_&_&_&_&Tables&_).
destruct(Ygkr ready en z h child err M(proj1 Chain)Pre Run Caught)as(_&Fee).
destruct(YiK1 ready h child bs tx msg fence first _ Fr Fee Tables)as(_&_&Lh&Chh).
destruct(YiK8 ready h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor Fr Fee Bounds Live)as(L&_).
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
assert(Dh:Y74 h child).
{ exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj(Lh Links)(conj Bounds(conj L(conj Fr(Chh Ml))))). }
assert(Slot:forall x y:T,YNo x y child ->forall off,off=168 \/off=176 ->Yl y child off=Yl x child off).
{ intros x y(_&_&_&K)off O;unfold Yl;apply K;intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite !Yq in Eq by lia;lia. }
assert(Below:forall x y:T,YNo x y child ->Y74 x child ->forall hp,Yn x hp ->forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros x y C(bs1&pl1&rows1&n1&bo1&arr1&tx1&log1&buf1&address1&msg1&fence1&first1&floor1&_&_&L1&_&_)hp Ptr a Up.
pose proof L1 as(_&_&_&_&_&_&_& (hq&_&_&_&Pq&_&Lim&_) &_).
unfold Yn in Ptr,Pq;rewrite Ptr in Pq;injection Pq as<-.
change(w2n Yy)with scratchStart in Lim;apply(Ygkq x y child Fr C);lia. }
assert(Rh:YBh h child).
{ pose proof Fee as(_&Dm&Bm&_).
exact(Yj3J ready h child Data Seed Dm Bm(Below ready h Fee Data)(Slot ready h Fee)). }
rewrite deposit_exception_shape in Handler.
destruct(YNv _ _ _ _ Handler)as(u&Restore&Tail).
pose proof(Ygks h u Mh Restore)as Path.
destruct(YiYl h u bs pl rows n bo arr tx log buf msg fence first floor address Mh(Lh Links)Bounds L Path)as(_&High&_).
destruct Path as(e&w&Fe&W&Fw).
assert(Me:mapped e)by(change(mapped(Yj e));rewrite Fe;exact Mh).
destruct(Yf2r e w child Me(Yf2q h e child Fe Dh) (YV1 h e child(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)Rh)W)as(Rw&_&Dw).
pose proof(YV1 w u child(f_equal(@memory _ _)Fw)(f_equal(@memaddrs _ _)Fw)(f_equal(@be _ _)Fw)Rw)as Ru.
pose proof(Yf2q w u child Fw Dw)as Du.
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);rewrite Keys;exact(proj1 Chain)).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Yl4 _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygkp u last child err empty Mu Fr Au Erru Eu Tail)as(G0&_&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YNo u mid child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory mid=memory last);exact(Keep a A). }
apply(proj1(Ygky ready h u mid child Fee High Change)).
- rewrite(Ykgb slt child Koff Fr);destruct Fr as(Lf&_);lia.
- intros i I;apply(Ykgc slt child i Koff Fr);unfold Ykga in Koff;cbn in I;lia.
Qed.
End Finish.
Theorem Ykge input ctxt s0 k cut slt:Ykga slt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->Yj3q start cut ->forall fin ready mid child rec,reached QG.entry_call start Qcs.finish_body fin ->YF fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->reached Qcs.finish_body fin YcH ready ->Yj ready=Yj fin ->Ya ready(strlit "child")child ->Ya ready(strlit "kind")(n2w 2) ->Yl ready child 160=panSem.Word(n2w 0) ->YBh ready child ->evaluate(YcH,ready)=(None,mid) ->cut<=clock mid ->memory mid(child+n2w slt)%w=memory ready(child+n2w slt)%w.
Proof.
intros Koff D start U P Need fin ready mid child rec Fin Active Cur Stage Frame Ch Kind Clean Seed Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
pose proof(path_mapped _ _ _ _ Mf Stage)as Mr.
pose proof(f_equal(@memory 64 _)Frame:memory ready=memory fin)as MemR.
destruct(Yl fin rec 16)as[kd]eqn:G16;destruct(Yl fin rec 40)as[message]eqn:G40.
destruct(Qug.Yifd fin ready rec kd message Cur G16 G40(QAv.YifF fin ready _(proj1 Mf)Stage(proj2(proj2 QAv.YifG))))as(Kd&Msg).
unfold Ya in Kd,Kind;rewrite Kd in Kind;injection Kind as ->.
destruct(Need fin ready mid child rec Fin Active Cur G16 ltac:(unfold Yl in Clean|-*;rewrite<-MemR;exact Clean)Stage Frame Ch Kd Run Time)as(LowRec&Data& (tail&Chain&Geo) & (empty&Empty)).
pose proof(Yj3k fin ready child rec Frame Data)as Dl.
pose proof(Yj3j ready child rec Dl)as Dr.
assert(Eq:Yx ready=Yx fin)by(change(Yx(Yj ready)=Yx(Yj fin));now rewrite Frame).
pose proof(proj1(YtL fin ready child rec tail Eq Chain))as Cr.
assert(Er:exists empty,FLOOKUP(globals ready)(strlit "evm_empty")=Some(ValWord empty))by(exists empty;rewrite(f_equal snd Eq:globals ready=globals fin);exact Empty).
pose proof(proj1 Geo)as Fr.
assert(Ord:w2n rec+104<=w2n child)by(destruct Geo as(_&Gap&_);lia).
destruct(Ygl0 YcH ready ready mid child message(reached_root _ _)(proj1 Mr)Kd Ch Msg Clean Run)as(d&done&Site&C&N&Same& [(rv&Body&End)|(err&h&last&Body&_&Err&H&Handler&End)]).
2:exact(Ykgd fin ready mid child rec message tail Mr Fr Cr Geo Er LowRec Dr Seed d done h last err slt Koff Same Body H Err Handler End).
pose proof(YaP _ _ _ _ Site)as T0;rewrite Run,Body in T0;cbn[snd]in T0.
pose proof Dl as(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Bounds&Live&_&Ml& (sp&Sp&Le) &Saved).
pose proof Live as(_&_&_&_&_&_&_&Tables&_).
pose proof Tables as(hp&_&_&_&Ptr&_&Cap&_).
destruct(Yj3p d done ready mid child message hp rv Fr Mr(proj1 Cr)Ptr Cap C N Same Body End)as(c&x&y&rx&len&key&At&Debit&Mc&Mx&Fee&Code&Len&Addr&Cell&Heap&Gl&High&Pub&MG&Dm&B).
pose proof(YaP _ _ _ _ At)as T1;rewrite Body,Pub in T1;cbn[snd]in T1.
pose proof(YW6 ready c x child _ _ Fr Fee Heap)as Step.
destruct(YgqJ ready c x child _ Fee Gl High)as(Safe&W).
destruct(YgqI ready x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ _ Step Tables)as(Pass&_&_).
assert(Slot:forall off,off=160 \/off=168 \/off=176 ->Yl x child off=Yl ready child off).
{ intros off O;unfold Yl;apply W.
all:destruct Fr as(L&Roof&_);assert(Us:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq0;apply(f_equal w2n)in Eq0;cbn in I;rewrite !Yq in Eq0 by lia;lia. }
assert(Low:forall h,Yn ready h ->forall a,w2n a+8<=w2n h ->memory x a=memory ready a).
{ intros h Ph a Up;unfold Yn in Ph,Ptr;rewrite Ptr in Ph;injection Ph as<-;exact(table_older_words _ _ _ _ Step a Up). }
assert(Rx:YBh x child).
{ exact(Yj3J ready x child Dr Seed(table_memory_domain _ _ _ _ Step)(table_byte_order _ _ _ _ Step)Low(fun off O=>Slot off(or_intror O))). }
assert(KeyG:forall q,q<>strlit "heap_ptr" ->FLOOKUP(globals x)q=FLOOKUP(globals ready)q).
{ intros q Ne;rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=q));[congruence|reflexivity]. }
assert(Dx:Yj3l x child rec).
{ exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
split;[exact(YtH ready x bs tx msg fence first _ _ _ Tables Step Links)|].
split;[exact Bounds|split;[|split;[exact Fr|split;[|split]]]].
- unfold YbW in Bounds.
apply(YeYY ready x hp _ bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Live Step).
1-3:apply KeyG;unfold journal_key;discriminate.
all:lia.
- destruct Seed as(fl&a&b&_&Rows).
exact(proj2(YfZd ready x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child fl a b hp Tables Ptr Rows Ml(table_memory_domain _ _ _ _ Step)(table_byte_order _ _ _ _ Step)(fun q _=>Low hp Ptr q) (fun off O=>Slot off(or_intror O)))).
- exists sp;split;[rewrite KeyG by discriminate;exact Sp|exact Le].
- destruct(Saved ltac:(unfold Yl in G16|-*;rewrite MemR;exact G16)message ltac:(unfold Yl in G40|-*;rewrite MemR;exact G40))as(key' &Cell' &Up&Made).
assert(Same':Yl x message 32=Yl ready message 32).
{ unfold Yl;pose proof Fr as(L&Roof&_);assert(Us:scratchEnd<dimword 64)by(vm_compute;reflexivity).
apply W;[lia|].
intros i I Eq0;apply(f_equal w2n)in Eq0;rewrite(child_slot child i Fr)in Eq0 by(cbn in I;lia);cbn in I;lia. }
rewrite Same',Cell' in Cell;injection Cell as ->.
exists key;exact(conj Addr(or_intror(Yca ready x bs tx msg fence first key Pass Made))). }
destruct Dx as(bs1&pl1&rows1&n1&bo1&arr1&tx1&log1&buf1&address1&msg1&fence1&first1&floor1&Links1&Bounds1&Live1&Fc1&Ml1& (sp1&Sp1&Le1) & (key1&Addr1&Rd1)).
pose proof(reached_trans _ _ _ _ _ _ Fin(reached_trans _ _ _ _ _ _ Stage(reached_trans _ _ _ _ _ _ Site At)))as Root.
destruct(Yj3m input ctxt s0 k x _ _ _ _ _ _ _ _ _ _ _ _ _ _ D Root Bounds1 Live1)as(R1&Names1&A1&A2&A3&A4).
destruct(Yj3g input ctxt s0 k(cut+1)x y bs1 pl1 rows1 n1 bo1 arr1 tx1 log1(BuilderKeyBuffer buf1)msg1 fence1 first1 child sp1 hp len key1 rx D U P Root R1 Links1 Names1 A1 A2 A3 A4 Fc1 Sp1 ltac:(lia)Code Len Addr1 Rd1 Pub ltac:(lia)Rx Ml1)as((_&HighY&_) &_&_).
destruct(HighY sp1 Sp1)as(Wy&_).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(Ykgb slt child Koff Fr)as Slot0.
rewrite Mem,Wy by lia;apply(proj1 Safe);[lia|].
intros i I;apply(Ykgc slt child i Koff Fr);unfold Ykga in Koff;cbn in I;lia.
Qed.
End QdKv.
Module QdKw.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qaa Qap QaG Qa2 Qby Qup Qmv Qwr Qad QJs QU Qab QZ QT QQ QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QN QaT.
Import words alignment.
Import QcQb QZ QT QU Qcs Qaa Qap QaG QQ QJ QcQl QN Qby Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc Qav QQ QaX Qad Qaq QU Qam Qaa QaW QhI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal Qag.
Import Qap QaT QZ Qaf.
Import panSem.
Import Qas QT QU QQ QJ Qab QN QaT Qad Qnu Qap Qa9 Qaq Qaa Qat QbaY.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QZ QT QU Q7l Qcs Qaa Qap QaG QQ QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN Qa2 Qby Qad QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcp2 Qcp6 QbAp Q8e Qny SiteTracker QcT Qav QaW Qmt QaN QaO QZ Qam QaQ QN QU Qaf QaG Qap Qaa QQ Que Qab Qag Qcu QJ QRk Q3y QCn QfB.
Open Scope N_scope.
  Lemma Ykgf {F}(start en:state 64 F)parent child:mapped start ->YF start parent ->Ya start(strlit "child")child ->w2n child+280<=w2n parent ->YH parent ->reached Ydt start(Yh guestFn_htab_union_into)en ->exists s mid caller src,reached Ydt start(Seq YoK Yu2)s/\ evaluate(YoK,s)=(None,mid) /\evaluate(Yf8W,mid)=(None,caller) /\YF mid parent/\ Ya en(strlit "src")src/\memory en=memory caller/\Yl caller child 136=panSem.Word src.
Proof.
intros Mp Ev Kid Gap Fr R;pose proof(proj1 Mp)as Code. destruct deletion_checks as(Decl&Parents&Closed&Sites&Check&Fn).
destruct(Ygm union_header(fun _=>false)named_union Decl Parents Ydt start en(Yh guestFn_htab_union_into)Code eq_refl eq_refl R eq_refl)as(site&caller&At&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:Yf8T site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YaR _ _ Closed Ydt start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(Yc7 _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
destruct(Yf8a start caller Code At)as(s&mid&As&Loop&Count).
destruct(YfR1 start s parent child _ Code Ev Kid(YfR3 _ _ Gap Fr)As eq_refl)as(_&Gs&Ks&Cs).
pose proof(Ybg(strlit "child")YoK eq_refl _ _ _ Loop Logic.I)as Km.
destruct(Ybr _ _ _ _ Count)as(Lc&_).
assert(Kc:Ya caller(strlit "child")child)by(unfold Ya;rewrite Lc,Km;exact Ks).
assert(Em:YF mid parent).
{ pose proof(reached_child _ _ _ _ _ _ As(seq_right_run _ _ _ _ Loop))as Am.
exact(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _ Code Check Am))Ev). }
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals&Args&Lookup&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybc(strlit "ev")136))as[tab|]eqn:T;[|discriminate Args].
destruct(eval caller(YlN 136))as[srv|]eqn:Sr;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ At),Fn in Lookup.
destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as<- <-|discriminate Lookup].
assert(W:exists src,srv=ValWord src).
{ change(YlN 136)with(panLang.Load One(increment(strlit "child")(n2w 136)))in Sr;cbn[eval]in Sr.
rewrite(QU.Ybj caller _ _(n2w 136)Kc)in Sr;cbn[mem_load mem_load_f ValWord is_wf_shape]in Sr.
lazymatch type of Sr with context[classical_dec ?q]=>destruct(classical_dec q);[|discriminate Sr]end.
destruct(memory caller(child+n2w 136)%w)as[w];exists w;injection Sr as<-;reflexivity. }
destruct W as(src& ->).
exists s,mid,caller,src;split;[exact As|split;[exact Loop|split;[exact Count|split;[exact Em|split;[reflexivity|split;[reflexivity|]]]]]].
exact(YlY _ _ _ _(QU.Ybj caller _ _(n2w 136)Kc)Sr).
Qed.
Definition Ykgg(parent child tab a:word 64):Prop:=a=(parent+n2w 88)%w \/a=(child+n2w 136)%w \/a=(tab+n2w 24)%w.
Lemma Ykgh {F}(s:state 64 F)parent prev child tab:YcG s parent prev ->YH parent ->YH child ->w2n child+280<=w2n prev ->scratchStart<=w2n tab ->w2n tab+88<=w2n child ->YjJ s parent(Ykgg parent child tab).
Proof.
intros(tp&keys&nodes&ord&cap&size&stride&P136&_&Order&Own&Gap&Low&Clear)Fp Fc Below T0 T1.
destruct Own as(l&data&count&vc&P88&Vec&L0&L1&C0&C1&D1&_).
exists l,data,count,vc;repeat(split;[assumption|]).
pose proof(Low l P88)as Lt.
destruct Order as(O1&O2&O3&O4&O5).
assert(Bd:forall a,Ykgg parent child tab a ->scratchStart<=w2n a/\(w2n a+8<=w2n tp \/a=(parent+n2w 88)%w)).
{ pose proof Fp as(_&Up&_);change(w2n parent+280<=2965299200)in Up;assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
intros a[->|[->| ->]];rewrite ?Yq by lia;(split;[|first[right;reflexivity|left]]);destruct Fp,Fc;lia. }
pose proof Fp as(_&Up&_);change(w2n parent+280<=2965299200)in Up;assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Pp:w2n(parent+n2w 88)%w=w2n parent+88)by(rewrite Yq by lia;reflexivity).
assert(Dt:(w2n tp+88<=w2n data) \/w2n data+8*vc<=scratchStart).
{ destruct(N.lt_ge_cases(w2n data)scratchStart)as[Lo|Hi0].
- right;destruct(proj2(Clear l data vc P88(proj1 Vec)(proj2(proj2 Vec))ltac:(lia))Lo(vc-1)ltac:(lia))as((hp&_&A&Z) &_).
change(w2n Yy)with scratchStart in Z;lia.
- left;exact(proj1(Clear l data vc P88(proj1 Vec)(proj2(proj2 Vec))ltac:(lia))Hi0). }
intros a Pa[(i&I&Eq)|(A1&A2)];destruct(Bd a Pa)as(Ba&Bb).
- apply(f_equal w2n)in Eq;assert(i<=16)by(destruct I as[<-|[<-|[<-|[]]]];lia);rewrite Yq in Eq by lia.
destruct Bb as[Bb|Bb];[lia|apply(f_equal w2n)in Bb;lia].
- destruct Bb as[Bb|Bb];[|apply(f_equal w2n)in Bb];lia.
Qed.
End QdKw.
Module QdKx.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ Qaw Qcy Qb6 Qem QbL QeN Qcl Qcn Qfl Qa2 QcR Qej.
Import Qbp Qa3 FrameIterationWork QaH QaP.
Import Qsu QtX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Theorem Ykgi:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in Yj3x start 2).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros head At Time Open.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((_&_&Later) &Late) &_).
destruct(Late(N.le_0_l _))as((Seeds&_) &Replay).
destruct Replay as(_&_&Heads&_).
exact(Yj49 input ctxt s0 k(0+1)D U1 P1 Seeds Heads Later head At Time Open).
Qed.
End QdKx.
Module QdKy.
Import NArith Lia.
Import QE1.
Open Scope N_scope.
  Lemma Ykgj cap:Yf6K cap ->cap<4194304 ->cap<=2097152.
Proof.
intros(k& ->)L;destruct(N.le_gt_cases k 19)as[Le|Gt].
- pose proof(N.pow_le_mono_r 2 k 19 ltac:(discriminate)Le)as P;change(2^19)with 524288 in P;lia.
- pose proof(N.pow_le_mono_r 2 20 k ltac:(discriminate)ltac:(lia))as P;change(2^20)with 1048576 in P;lia.
Qed.
End QdKy.
Module QWI.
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
Import QU QZ Qab QaZp QaM QaX QaQ Qad Qat QaCs ProtectedGlobal Qay.
Import QN QT QQ QJ Qem QeN Qfl QMv.
Open Scope N_scope.
Import QN QT QQ QJ Qem QeN QMv QdJG QdJH Qfl.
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
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QZ QaQ.
Import QcU Qpa Qks.
Import QbX QaM.
Import QbT.
Open Scope N_scope.
Import QtX.
Import SourceAllocation NatE.
Import QBh QE1 Q4b Qbp QhK QfI Qad QDa.
Import Qa3 Qap FrameIterationWork QaH QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QwX QcU QBA Qks QRM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition inner_limit:N:=3145727.
Lemma Ykgk {F}(s:state 64 F)hp r:YaT s hp r ->exists c,Yl s(Yo r)24=panSem.Word c/\w2n c<=inner_limit.
Proof.
intros((Base&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_&_&Balance& (_&Next) &_) &_).
destruct Layout as((A1&A2&A3) &_&_&_&_&_&_&_&_& (_&Cell) &_).
exists pos;split;[exact Cell|unfold inner_limit].
change(w2n Yy)with 2952790016 in A3;change(2701131776<=w2n(Yo r))in Base.
set(c:=Yde(table_arrays_at r))in*.
assert(Half:2*w2n pos<=c).
{ unfold YuK in Balance;destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z;rewrite Z;clear;lia|clear -Balance Next;lia]. }
clear -Base A1 A2 A3 Half;lia.
Qed.
Theorem Ykgl {F}(s:state 64 F)tx hp log key outer prior addr:YnR s tx hp log key outer prior ->Ya s(strlit "addr")addr ->YkTV s inner_limit.
Proof.
intros Dir Addr;pose proof Dir as(Ts&Slot&_&_&_&_&_&_& (Row&_&Rows&_) &Owned).
exists tx,(Yo outer),addr;split;[exact Ts|split;[exact(proj2 Slot)|split;[exact Addr|]]].
assert(Weak:Yhr s(Yo outer)(n2w(Yaw outer)*n2w 8)%w(YkTU s inner_limit)).
{ refine(YeHv _ _ _ _ _ _ Owned);intros v(r&In& <- &_);exact(Ykgk s hp r(proj1(Rows r In))). }
exact(YXk s hp outer _ _ eq_refl Row Weak).
Qed.
Definition Ykgm:N:=YkTQ inner_limit.
Theorem Ykgn {F}(s:state 64 F)tx hp log key outer prior addr:mapped s ->YnR s tx hp log key outer prior ->Ya s(strlit "addr")addr ->QbT.Ybq s YEn Ykgm.
Proof. intros M Dir Addr;exact(YkTc s inner_limit M(Ykgl s tx hp log key outer prior addr Dir Addr)eq_refl). Qed.
Import QdKy.
  Definition Ykgo:N:=1048576.
Lemma Ykgp {F}(s:state 64 F)ev tab keys nodes ord cap size stride:YnX s tab keys nodes ord cap size stride ->YsR tab keys nodes ord ev stride cap ->w2n ev<=2965299200 ->exists count,Yl s tab 24=panSem.Word count/\w2n count<=Ykgo.
Proof.
intros(ks&ns&od&pos&next&root&tag&c& (_&_&Lay&_) &_&_&Shape&Next&Capacity&_&_&_&_&Sizes&_&_&_&Place)Order Top.
destruct Lay as(_&_&_&Wide&_&_&_&_&_&_& (_&Cell) &_).
exists pos;split;[exact Cell|unfold Ykgo].
assert(Half:2*w2n pos<=c)by(clear -Shape Next;destruct Shape as[(_&_&Z)|(_&E)];[rewrite Z;lia|rewrite<-E;exact Next]).
assert(S20:20<=stride)by(clear -Sizes Wide;destruct Sizes as[-> | ->];lia).
assert(Mul:(c+1)*20<=(c+1)*stride)by(apply N.mul_le_mono_l;exact S20).
enough(Low:c<4194304)by(pose proof(Ykgj c Capacity Low);lia).
destruct Place as[(-> & -> & -> & -> &Low&_)|(Src&KN&NO& (h&_&Up&Hi))].
- destruct Order as(O1&O2&O3&O4&O5);change(2952790016<=w2n ord)in O1;lia.
- change(w2n Yy)with 2952790016 in Hi;change(2701131776<=w2n ks)in Src;clear -Src Mul KN NO Up Hi;lia.
Qed.
End QWI.
Module QD3.
Import QblL QcVY QcVa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qju QblG QblK Qdl Qas QZ QT QUm QbMl QU Qvo QaE QQ Qba Qac QJ Qab Qaj QY QN QG Qaz QbMq Qbz QaT QzM QmG QlS.
Open Scope N_scope.
Import QJX QVM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbf QYN Qju QbZi QfZ QCp Qbfd Qdl QFa QDl QZ QT QJs QbMm QU Qvo QaE QQ Qba Qac QEa QJ Qec Qab Qaj QbMs QbMr QaJ QOB QN Qat QG Qaz Qbz QaT Qae QdB Qkg Qa0 QFq QzM QmG QlS QblF.
Open Scope N_scope.
Import QcK QaV Qaq QSs Qcxy Qoj QblL Qas QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader.
  Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ykgq(start en:S)bs pl rows n bo arr tx log buf address msg fence first lo L ws item kb ca:let builder:=BuilderKeyBuffer buf in let floor:=first in let kbuf:=n2w 0:word 64 in let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in let Cache:=fun x:S=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached QG.entry_call start commit en ->88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->YpC log L item ->w2n(YE bs)+64<=w2n log ->Rows en ->Cache en ->mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya en(strlit "addr")ca ->(Ycv bs ca \/YgS en bs tx msg fence first ca) ->forall e,reached commit en clear_storage e ->Rows e.
Proof.
intros builder floor kbuf R Rows Cache M At Low Base Span Gap HighKey R0 C0 Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK.
pose proof(proj1 Map)as Code.
set(P:=fun st:S=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec) /\ (Ycv bs ca \/YgS st bs tx msg fence first ca) /\Rows st/\Cache st).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Read&Ru&Cu);split.
- exact(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(YmF u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(Yrx u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YxN u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Leaves:forall a f xs x b ls rt o v,Y9F f=true ->reached commit en a x ->YJ a f xs ->QJ.entry_call x f xs b ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(b,call)=(o,v) ->Yah o ->0<=clock v ->P call ->P v).
{ intros a f xs x body ls rt o v Check Ax Here Enter u Eval0 Flow _ Inv.
pose proof(Ybz _ en a x _ xs body ls rt Ax Here Enter)as Visit.
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
pose proof Inv as(Tables&Indexes&Ordered&Linked&Read&Ru&Cu).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold Y9F in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f.
pose proof(Qca.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=jset)in Id;subst body;destruct(YjOx(jset)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value& ->);rename Eval0 into Eval.
destruct(Ygt7 start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv&Cv&_).
destruct Read as[Sep|Created].
+assert(Supported:forall z hp row key,Ya u(strlit "key")key ->reached jset u(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yo row) ->Ybl z hp row ->Ya z(strlit "key")key ->Yaw row=20 ->w2n tx+72<=w2n(Yo row) ->YO7 z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yzb en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(YftQ en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv Cv)))))).
+destruct(YgtJ en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(YmF u v _ _ _ _ _ _ Own Created))(conj Rv Cv)))))).
- apply bool_decide_spec in Destroy;subst f.
pose proof(Qca.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=clear_storage)in Id;subst body;destruct(YjOx(clear_storage)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value& ->);rename Eval0 into Eval.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y4e u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
pose proof(YgtT bs pl rows n bo arr tx log buf address msg fence first lo start u v value L ws item kb M(reached_trans _ _ _ _ _ _ At Visit)Base Span Gap Order HighKey After(conj Tables(conj Indexes(conj Ordered Linked)))K Ru Cu Eval)as Layout.
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split;[|exact Layout].
destruct Read as[Sep|Created];[now left|right].
refine(YmF u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YgTM u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
intros e To.
assert(Pe:P en)by exact(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 C0)))))).
destruct(YjOH Yz6 YjOO YjOP commit en P 0(fun _=>false)Y9F Map(fun u v _=>Same u v) (fun a x r z Bad=>ltac:(discriminate))Leaves 4 clear_storage e ltac:(vm_compute;reflexivity)commit_tree_checked Pe To ltac:(apply N.le_0_l)ltac:(vm_compute;reflexivity))as[Done|[(a&x&Bad&_)|(a&x&f&xs&b&ls&rt&Leaf&Ax&Here&Enter&_&Px&In)]];[exact(proj1(proj2(proj2(proj2(proj2(proj2 Done)))))) |discriminate Bad|].
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
unfold Y9F in Leaf;apply orb_true_iff in Leaf as[Leaf|Leaf];apply bool_decide_spec in Leaf;subst f.
- pose proof(Qca.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=jset)in Id;subst b.
destruct(YjOv(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_& ->).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Px)))))).
- pose proof(Qca.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=clear_storage)in Id;subst b.
destruct(YjOw(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_& ->).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Px)))))).
Qed.
End QD3.
Module Qf1.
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
Import Qaf QU Qab QaZp QaM QaX QaE QaQ Qat Qav Qaq QaCs ProtectedGlobal Qay Qac.
Import QN QT QG QQ QJ Qem QeN Qfl.
Open Scope N_scope.
Import QN QT QG QQ QJ Qem QeN QdJG QdJH Qfl.
Open Scope N_scope.
Import QbY QdJG QdJI Qhj FrameIterationWork QG.
Import QU QQ QaE ProtectedGlobal Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT Qaq QJ Qaf.
Import Qef QEH.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaE QaQ.
Import Qac.
Import Qav QG QbX QaM.
Import QbT.
Open Scope N_scope.
Import QtX.
Import SourceAllocation NatE.
Import QBh QE1 Q4b Qbp QhK QfI.
Import Qa3 Qap FrameIterationWork QaH QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QJ Qav Qaq QcK QSs Qoj Qvo QWI QRM QT QN Qaf QQ.
Import Ast.
Import extra.
Import finite_map alist.
Import QblL QcVY QcVa Qju QblG QblK Qdl Qas QT QUm QbMl QU Qvo QaE QQ Qba Qac QJ Qab QN Qc5 QG Qaz QbMq Qbz QaT QzM QmG QlS Qbt QD3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Through.
Variable names:list funname.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Definition named f:=existsb(fun g=>bool_decide(f=g))names.
Definition YqG(it:funname*(list(varname*shape)*(prog 64*shape))):bool:=named(fst it) ||YaD mark allow it.
Hypothesis closed:forallb YqG(functions guestAst)=true.
Lemma Ykgr f ps b sh:FLOOKUP Yi f=Some(ps,(b,sh)) ->allow f=true ->named f=true \/excludes_site mark allow b=true.
Proof.
assert(X:forall fs,forallb YqG fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->allow f=true ->named f=true \/excludes_site mark allow b=true).
{ intros fs All D A;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H;pose proof(proj1(forallb_forall _ _)All _ H)as K.
unfold YqG,YaD in K;cbn[fst snd]in K;rewrite A in K;cbn[negb orb]in K;apply orb_true_iff in K;exact K. }
exact(X _ closed).
Qed.
Theorem YmO {F} root(s:state 64 F)q u:code s=Yi ->excludes_site mark allow root=true ->reached root s q u ->mark q=true ->exists f c x args b ls rt,named f=true/\reached root s c x/\YJ c f args/\QJ.entry_call x f args b ls rt/\ reached b(set_locals ls(dec_clock x))q u.
Proof.
intros C Ok At Want.
assert(Or:excludes_site mark allow q=true \/exists f c x args b ls rt,named f=true/\reached root s c x/\YJ c f args/\QJ.entry_call x f args b ls rt/\ reached b(set_locals ls(dec_clock x))q u).
{ clear Want;induction At as[|p v q u At IH Edge];[now left|].
destruct IH as[Ex|(f&c&x&args&b&ls&rt&N&Ac&Here&En&In)].
2:{ right;exists f,c,x,args,b,ls,rt;repeat split;auto;exact(reached_child _ _ _ _ _ _ In Edge). }
assert(Call:forall f args b ls rt,YJ p f args ->QJ.entry_call v f args b ls rt ->allow f=true ->q=b ->u=set_locals ls(dec_clock v) ->excludes_site mark allow q=true \/exists f c x args b ls rt,named f=true/\reached root s c x/\YJ c f args/\QJ.entry_call x f args b ls rt/\ reached b(set_locals ls(dec_clock x))q u).
{ intros f args b ls rt Here En A -> ->;pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite(YN _ _ C _ _ At)in L.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct(Ykgr f ps body sh D A)as[N|X];[right|left;exact X].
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
Definition YiV(p:prog 64):bool:=Yj2 p(Yh guestFn_destroy_storage).
Definition cheap_destroys {F}(root:prog 64)(s:state 64 F):=forall e,reached root s clear_storage e ->QbT.Ybq e YEn Ykgm.
Theorem cheap_through {F} names allow root(s:state 64 F):forallb(YqG names YiV allow)(functions guestAst)=true ->excludes_site YiV allow root=true ->code s=Yi -> (forall f c x args b ls rt,named names f=true ->reached root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->cheap_destroys root s.
Proof.
intros Closed Ok C All e At.
destruct(YmO names YiV allow Closed root s clear_storage e C Ok At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.
Lemma Ykgs {F}(x:state 64 F)args b ls rt:code x=Yi ->QJ.entry_call x(strlit "destroy_storage")args b ls rt ->b=clear_storage/\exists a,Ya(set_locals ls(dec_clock x))(strlit "addr")a.
Proof.
intros C(vs&_&Look&_).
rewrite C in Look.
destruct(Yed(strlit "destroy_storage")(strlit "addr")vs b ls rt clear_storage One ltac:(vm_compute;reflexivity)Look)as(a&_&A& ->).
split;[reflexivity|exists a;exact A].
Qed.
Definition Ykgt:=Eval vm_compute in YjQ(Yh guestFn_modify_state_commit).
Lemma Ykgu {F}(s:state 64 F)e:code s=Yi ->reached(Yh guestFn_modify_state_commit)s clear_storage e ->exists a,Ya e(strlit "addr")a.
Proof.
intros C At.
destruct(YmO[strlit "destroy_storage"]YiV(in_list Ykgt)ltac:(vm_compute;reflexivity)(Yh guestFn_modify_state_commit)s clear_storage e C ltac:(vm_compute;reflexivity)At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(YN _ _ C _ _ Ac)as Cx.
destruct(Ykgs x args b ls rt Cx En)as(-> &a&A).
destruct(YjOw(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_& ->).
exists a;exact A.
Qed.
Theorem Ykgv {F}(e:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L a:mapped e ->YbN e bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ya e(strlit "addr")a ->QbT.Ybq e YEn Ykgm.
Proof.
intros M(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_)A.
exact(Ykgn e tx hp log kbuf outer registry a M Dir A).
Qed.
Theorem commit_cheap_destroys(start en:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo L ws item kb ca:let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start(Yh guestFn_modify_state_commit)en ->88<=w2n ws ->w2n ws+40<=w2n bs ->YpC log L item ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->YbN en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbV en ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")ca ->(Ycv bs ca \/YgS en bs tx msg fence first ca) ->cheap_destroys(Yh guestFn_modify_state_commit)en.
Proof.
intros builder M At Base Span Gap Order High After(RM&Index&Floor&All)Key Ru Cu Arg Read e To.
pose proof Ru as(_& (_&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Ykgu en e(proj1 Me)To)as(a&A).
refine(Ykgv e bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L a(path_mapped _ _ _ _ Me To)_ A).
exact(Ykgq start en bs pl rows n bo arr tx log buf address msg fence first lo L ws item kb ca M At ltac:(lia)Base Span Gap High Ru Cu Me RM Index Floor All Order Key Before After J Cap Arg Read e To).
Qed.
End Qf1.
Module QrL.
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
Import Qbe Qap Qa7 Qum Qab QY QbM QaP Qf0 Qbn Qao QT.
Import FrameIterationWork QJ.
Import Qds QeC Qhc Qfo QmY QjS Qcl Qcn Qfl.
Open Scope N_scope.
Import Qbn QJ Qcl Qcn Qfl Qvu Qcg QjS Qjq Qxm Q6L Q49 QpK QDY.
  Definition Ykgw(region:prog 64)(P:list(mlstring*N)):Prop:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)region s ->List.Forall(YaW region s)P).
  Definition Ykgx:Prop:=Ykgw YR Yfd.
Definition Ykgy:Prop:=Ykgw(Yh guestFn_set_delegation)Yfd.
Definition YmP(region p:prog 64)n:Prop:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)region s ->YbZ region s p n).
Lemma Ykgz region p n:YjL p n ->YmP region p n.
Proof.
refine(Ya8 _ _ _);intros input ctxt s0 k H s At x r t j R;exact(H x r t j(reached_trans _ _ _ _ _ _ At R)).
Qed.
  Theorem Ykh0 region:YmP region(Yh guestFn_destroy_storage)YE1 ->YmP region(Yh guestFn_htab_union_into)YkeK -> (forall F,@Yb1 F YA(Yh guestFn_calculate_blob_gas_price)6000000000000100) ->Ykgw region Yfd.
Proof.
intros A B C.
refine(Ya8 _ _ _(Yab _ _ A(Yab _ _ B(Yab _ _(Ykgz region _ _ YkeJ) (Yab _ _(Ykgz region _ _ state_restore_covered) (Ykgz region _ _ YkOD)))))).
intros input ctxt s0 k(Ha&Hb&Hd&He&Hf)s At;cbv beta in*.
refine(List.Forall_cons _(YdK _ _ "destroy_storage" _ _ _(Ha s At)) (List.Forall_cons _(YdK _ _ "htab_union_into" _ _ _(Hb s At)) (List.Forall_cons _(YdK _ _ "htab_truncate" _ _ _(Hd s At)) (List.Forall_cons _(YdK _ _ "state_restore" _ _ _(He s At)) (List.Forall_cons _(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(C _))) (List.Forall_cons _(YdK _ _ "decode_witness_to_mpt" _ _ _(Hf s At)) (List.Forall_nil _)))))));vm_compute;reflexivity.
Qed.
  Theorem Ykh1:Ykgy ->covered_starts(fun _ _ s0 k=>Ybt YkgO QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)YkgP).
Proof.
refine(Ya8 _ _ _);intros input ctxt s0 k G s At.
refine(YkgN(Yh guestFn_set_delegation)s YkgO(Yke8 Yfd)_ YkgP(YdT _ _ rate_checked)s(reached_root _ _)).
exact(YkeB _ _ _(YDH(Yh guestFn_set_delegation)s Yfd(G s At))).
Qed.
End QrL.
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
Import Qwa Qbh4 Qbsv QA1 QbjZ Qas Qcs Qaa Qap QaG Qa2 Qae Qbjn QkM QY Qby Qup Qmv Qwr Qad QJs QU Qab QZ QT QQ Qac QJ QcQb QcQa QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QcQa QN QG QaT.
Import words alignment.
Import QkM Qae QcQb Qac QZ QT QU Qcs Qaa Qap QaG QQ QJ QcQl QcQa QY QN QG Qby Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN Qai QN QT QJ QaM Qdc QaS QQ QY QaX Qae Qad Qaq Qah QG QU Qam Qaa QhI QaI Qbw QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap Qac QjI QaT QZ.
Import panSem.
Import Qas QT QU QQ QO5 Qac QJ Qab QN QaT Qad Qnu QjI Qap QG Qai Qc7 Qa9 Qaq Qaa Qat QbaY QY Qah.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup QcE Qas QZ QT QU Q7l QjO Qcs Qaa Qap QbJ QaG Qtb QQ QjI QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN QG Qa2 Qae Qby Qad QY Qac QjJ Qia Qcp4 Qcp2.
Import SiteTracker QbRb Qwa QcQa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcp2 Qcp6 QbAp Q8e Q8g Qac QaQ Qap QQ Qae QRk Q3y QbAq QCn QF4 Qe0.
Import SiteTracker QFr QeS QtL QZ Qaq QT QU.
Import QaG Qab QJ.
Import QP2 QjO Qmt Qtb Que Qam QN QhD QAJ QaS Qup Qad Qaa.
Import Qsu QkE Qia QfH QdKv QdKw QWI Qgw Qb0 Qbu QjX QCW QcE Qcj Qa3 QaP QaH Qbp Quh Qug Qua Qrm Qyz Qts Qgf QeY Qit QlR QcKa Q9b QjI Qai Qbw FrameIterationWork QbJ Qb7.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma assigned_value {F} key e(s t:state 64 F):evaluate(Assign Global key e,s)=(None,t) ->exists v,eval s e=Some v/\t=set_global key v s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run|-*;[|discriminate Run];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-;exists v;split;reflexivity|discriminate Run].
Qed.
Lemma Ykh2 {F}(e u:state 64 F)rec kind child parent:Yl e rec 0=panSem.Word parent ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->YF e child ->lreach(Yh guestFn_finish_child)e Ydt u ->Yl u child 160=panSem.Word(n2w 0) /\Ya u(strlit "child")child/\YF u parent/\ exists sn mid v w,lreach(Yh guestFn_finish_child)e YcH sn/\Yj sn=Yj e/\ Ya sn(strlit "child")child/\evaluate(YcH,sn)=(None,mid) /\(kind<>n2w 2 ->mid=sn) /\ Yj u=Yj(set_global(strlit "cur_cont")w(set_global(strlit "ev")v mid)).
Proof.
intros Par Cur Tag Active R.
assert(Here:YJ Ydt(strlit "incorporate_child_on_success")[Var Local(strlit "child")])by(split;reflexivity).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
remember Ydt as q eqn:Hq in R,Here;clear Hq.
do 11 adv P R Here.
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;unfold YF in Active;rewrite Active in Ev0;injection Ev0 as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YGJ sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
subst v2.
lazymatch type of Ev1 with eval ?sn _=Some ?a=>assert(T1:a=ValWord parent)by(apply(YGJ sn rec 0 parent a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Par|exact Ev1])end.
subst v1.
lazymatch type of P with lreach _ _ _ ?s0=>set(sn:=s0)in*end.
assert(K:Ya sn(strlit "kind")kind/\Ya sn(strlit "child")child/\Ya sn(strlit "parent")parent)by(unfold sn,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct K as(K&Ch&Pn).
assert(Psn:lreach(Yh guestFn_finish_child)e YcH sn)by exact(lrs _ _ _ _ _ _ P(l_seql _ _ _)).
keepseq P R Here Create.
lazymatch type of Create with evaluate(_,_)=(None,?m)=>rename m into mid end.
keepseq P R Here SetEv. keepseq P R Here SetRec.
pose proof(Yl4(strlit "child")YcH eq_refl _ _ None Create Logic.I)as Km.
pose proof(Yl4(strlit "parent")YcH eq_refl _ _ None Create Logic.I)as Kp.
destruct(assigned_value _ _ _ _ SetEv)as(ve&Ve& ->);change(FLOOKUP(locals mid)(strlit "parent")=Some ve)in Ve;rewrite Kp in Ve;unfold Ya in Pn;rewrite Pn in Ve;injection Ve as<-;destruct(Yifa _ _ _ _ SetRec)as(vr& ->).
lazymatch type of P with lreach _ _ _ ?s0=>set(ds:=s0)in*end.
assert(Kds:Ya ds(strlit "child")child)by(unfold Ya;change(FLOOKUP(locals mid)(strlit "child")=Some(ValWord child));rewrite Km;exact Ch).
assert(Eds:YF ds parent)by(change(FLOOKUP((globals mid|+ (strlit "ev",ValWord parent)) |+ (strlit "cur_cont",vr))(strlit "ev")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Main:Yl u child 160=panSem.Word(n2w 0) /\Yj u=Yj ds/\Ya u(strlit "child")child).
2:{ destruct Main as(Flag&Eq&Ku);split;[exact Flag|split;[exact Ku|split;[change(YF(Yj u)parent);rewrite Eq;exact Eds|exists sn,mid,(ValWord parent),vr]]].
split;[exact Psn|split;[reflexivity|split;[exact Ch|split;[exact Create|split;[|exact Eq]]]]].
intros Ne;refine(YdDa sn mid _ Create).
unfold Ya in K|-*;rewrite K;intros X;apply Ne;now injection X. }
clearbody ds;clear -P R Here Kds.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&_&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0))).
- adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(k&Test2&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
{ exfalso;pose proof(Ygi _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rc|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
destruct(YGb _ _ _ _ _ _ Rc)as(_& ->);split;[|split;[reflexivity|]].
1:refine(YifZ _ child k _ Test2 Br2).
all:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kds.
- destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&_&_&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pc.
destruct(tif _ _ _ _ _ _ _ _ Pc Rl2)as[(-> &_)|(k&Test2&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
{ exfalso;pose proof(Ygi _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rc|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
destruct(YGb _ _ _ _ _ _ Rc)as(_& ->);split;[|split;[reflexivity|exact Kds]].
exact(YifZ _ child k Kds Test2 Br2).
Qed.
Lemma Ykh3 {F}(s t:state 64 F)parent P: (forall a,scratchStart<=w2n a ->w2n a+8<=w2n parent ->(exists l,Yl s parent 88=panSem.Word l/\w2n l<=w2n a) ->memory t a=memory s a) ->Yl t parent 88=Yl s parent 88 ->w2n parent+280<=2965299200 ->YjJ s parent P ->YjJ t parent P.
Proof.
intros Keep Pub0 Roof(l&data&count&cap&Pub& (B&N&C) &Floor&Head&Rest).
assert(Big:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Fields:forall i,List.In i[0;8;16] ->Yl t l i=Yl s l i).
{ intros i In;assert(i<=16)by(destruct In as[<-|[<-|[<-|[]]]];lia);apply Keep;rewrite ?Yq by lia;[lia|lia|].
exists l;split;[exact Pub|rewrite ?Yq by lia;lia]. }
exists l,data,count,cap;split;[now rewrite Pub0|].
split;[unfold YeR;rewrite !Fields by(cbn;auto);auto|tauto].
Qed.
Theorem Ykh4 {F}(start en:state 64 F)parent child tab count hp:mapped start ->YF start parent ->Ya start(strlit "child")child ->YjJ start parent(Ykgg parent child tab) ->Yn start hp ->w2n hp<=w2n Yy ->YH parent ->YH child ->w2n child+280<=w2n parent ->scratchStart<=w2n tab ->w2n tab+88<=w2n child ->Yl start child 136=panSem.Word tab ->Yl start tab 24=panSem.Word count ->reached Ydt start(Yh guestFn_htab_union_into)en ->Ya en(strlit "src")tab/\Yl en tab 24=panSem.Word count.
Proof.
intros Mp Ev Kid Own Ptr Lim Fp Fc Below T0 T1 H136 H24 R.
destruct(Ykgf start en parent child Mp Ev Kid ltac:(lia)Fp R)as(s&mid&caller&src&As&Loop&Count&Em&Src&Mem&Cell).
pose proof Fp as(_&Up&_);change(w2n parent+280<=2965299200)in Up;assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(YfR4 start parent child Mp Ev Kid ltac:(lia)Fp s As)as Pre.
pose proof(Yf7F start s parent _ Fp Pre Own)as Owns.
destruct(Yf8c start s mid parent hp(Ykgg parent child tab)Mp Fp Ev Ptr Lim)as(_&Keep).
- intros a Pa;right;destruct Pa as[->|[->| ->]];rewrite Yq by lia;destruct Fp,Fc;lia.
- left;reflexivity.
- exact(reached_child _ _ _ _ _ _ As(seq_left_run _ _ _)).
- exact Owns.
- exact Loop.
- pose proof(YaL1 _ _ _ _ _ _(YdQ mid _ parent 96 Em)Count)as Other.
assert(Same:forall b off,off<280 ->w2n b+off+8<=w2n parent ->Ykgg parent child tab(b+n2w off)%w ->memory caller(b+n2w off)%w=memory start(b+n2w off)%w).
{ intros b off O Lo Pa;rewrite Other,(Keep _ Pa),Pre;try reflexivity.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(cbn in I;lia);cbn in I;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
pose proof(Same child 136 ltac:(lia)ltac:(lia)(or_intror(or_introl eq_refl)))as S1.
pose proof(Same tab 24 ltac:(lia)ltac:(lia)(or_intror(or_intror eq_refl)))as S2.
unfold Yl in*;rewrite S1,H136 in Cell;injection Cell as<-.
split;[exact Src|now rewrite Mem,S2].
Qed.
  Definition Ykh5(start:T):Prop:=forall head pre,reached QG.entry_call start driver head ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->2<=clock pre ->~Yl3 head ->Yb4 start pre/\Yv2 start pre.
Definition Ykh6(start:T):Prop:=forall head pre,reached QG.entry_call start driver head ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->2<=clock pre ->Yl3 head ->Yoy head/\pre=Ydf head.
Theorem Ykh7 input ctxt s0 k(fin u en:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start 1 ->Yj3q start 0 ->Yf2m start 0 ->YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->Ykh5 start ->Ykh6 start ->reached QG.entry_call start Qcs.finish_body fin ->2<=clock fin ->reached Qcs.finish_body fin Ydt u ->reached Ydt u(Yh guestFn_htab_union_into)en ->exists src count,Ya en(strlit "src")src/\Yl en src 24=panSem.Word count/\w2n count<=Ykgo.
Proof.
intros D start Heads Facts Clean U P Live Stop Fin Fclk Vu Ven.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdDM start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(Yfo pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(Yas _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiFH input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ydyd _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(YdyO _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(Yl3 head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Y9W input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YZc start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yl in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yq by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaK _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YF fin child)by(unfold YF;rewrite Ke;exact Ev).
destruct(YZc start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yl pre rec 16=panSem.Word kd).
{ unfold Yl in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yq by lia;lia. }
assert(K:Yl pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg7e pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaC pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(Full _ _ _ Chain)as((l& (_& (PackC&Tail&_) &_)) &_).
pose proof(Tail parent prev(or_introl eq_refl))as PackP.
destruct PackC as(tab&keys&nodes&ord&tcap&size&stride&P136&Ready&Order&_&Rord&_).
destruct(Ykgp pre child tab keys nodes ord tcap size stride Ready Order ltac:(lia))as(count&P24&Small).
assert(Tabs:scratchStart<=w2n tab/\w2n tab+88<=w2n child)by(destruct Order as(O1&O2&O3&O4&O5);lia).
destruct Tabs as(T0&T1).
assert(RecTab:w2n rec<=w2n tab)by(destruct Order as(O1&O2&O3&O4&O5);lia).
pose proof(Ykgh pre parent prev child tab PackP Fp Fc Gp0 T0 T1)as OwnP.
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yl fin rec 0=panSem.Word parent).
{ unfold Yl in G0|-*;rewrite Hi;[exact G0|change(w2n Yy)with scratchStart;rewrite Yq by lia;lia]. }
pose proof(QAv.YifF fin u _(proj1 Mf)Vu(proj1 QAv.YifG))as Lu.
destruct(Ykh2 fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag&Kid&ActU&sn&m&v&ww&Psn&Fsn&Ks&Pre&Skip&Eq).
pose proof(f_equal(@memory 64 _)Eq)as Mu;change(memory u=memory m)in Mu.
pose proof(f_equal(@memory 64 _)Fsn)as Msn;change(memory sn=memory fin)in Msn.
pose proof(Y8 _ _ _ _ Psn)as Stage.
pose proof(path_mapped _ _ _ _ Mf Stage)as Mrs.
destruct(YgNb input ctxt s0 k 1 fin child D Heads Fin ltac:(lia)ActF)as(Rows&Data).
pose proof(YV1 fin sn child(f_equal(@memory _ _)Fsn)(f_equal(@memaddrs _ _)Fsn)(f_equal(@be _ _)Fsn)Rows)as Seed.
assert(FlagS:Yl sn child 160=panSem.Word(n2w 0)).
{ destruct(classic(kd=n2w 2))as[Two|Other];[|rewrite<-(Skip Other);unfold Yl in Flag|-*;rewrite<-Mu;exact Flag].
destruct(classic(Yl sn child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact Z|exfalso].
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yl fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yifd fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
apply NZ;unfold Yl in NZ,Flag|-*;rewrite Mu in Flag.
rewrite(proj2(YgNc fin sn m child Mrs Fsn Kn Ks NZ Seed Data Pre)(child+n2w 160)%w)in Flag;[exact Flag|].
change(w2n Yy)with scratchStart;rewrite Yq by lia;lia. }
destruct(YdDY _ site Ci Route)as(mid&ep&_&Mid&Epi&End).
assert(Same:Yj fin=Yj pre).
{ change(Yj mid=Yj pre)in Mid;rewrite Fs,End,<-Mid;apply(Yi0s mid ep child).
- change(code(Yj mid)=Yi);rewrite Mid;exact Ci.
- unfold YF;rewrite(f_equal(@globals 64 _)Mid:globals mid=globals pre);exact Ev.
- unfold Yl in FlagS|-*;rewrite(f_equal(@memory 64 _)Mid:memory mid=memory pre),<-Hi,<-Msn;[exact FlagS|].
change(w2n Yy)with scratchStart;rewrite Yq by lia;lia.
- exact Epi. }
pose proof(f_equal(@memory 64 _)Same)as Mfp;change(memory fin=memory pre)in Mfp.
pose proof(f_equal(@globals 64 _)Same)as Gfp;change(globals fin=globals pre)in Gfp.
  assert(Keep:(forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory m a=memory pre a) /\memory m(child+n2w 136)%w=memory pre(child+n2w 136)%w).
{ destruct(classic(kd=n2w 2))as[Two|Other].
2:{ rewrite(Skip Other),Msn,Mfp;split;reflexivity. }
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yl fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yifd fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
rewrite<-Mfp,<-Msn;split.
- exact(proj1(proj2(Clean fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)))).
- exact(Ykge input ctxt s0 k 0 136 eq_refl D U P Facts fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)). }
destruct Keep as(Keep&Keep136).
destruct(YiJY fin sn m Mf Fsn Pre)as(_&Grow).
assert(Alloc:YaJ sourceBase(globals u)).
{ apply(Yifb m u v ww _ Eq),Grow;rewrite Gfp;destruct Ready as(ks&ns&od&pos&next&rt&tg&c&_&_&_&_&_&_&_&_&_&_&_&_&_&A&_);exact A. }
destruct Alloc as(hp&Ptr&_&Lim).
pose proof Fp as(_&FpHi&_);change(w2n parent+280<=2965299200)in FpHi.
assert(OwnU:YjJ u parent(Ykgg parent child tab)).
{ apply(Ykh3 pre u parent _);[| |exact FpHi|exact OwnP].
- intros a A0 A1(lg&Lg&La);rewrite Mu;apply Keep;[|right];destruct PackP as(tp&kp&np&op&cp&zp&dp&_&_&Op&_&Gpp&Low&_);pose proof(Low lg Lg);destruct Op as(Q1&Q2&Q3&Q4&Q5);lia.
- unfold Yl;rewrite Mu;apply Keep;rewrite Yq by lia;lia. }
pose proof(path_mapped _ _ _ _ Mf Vu)as Muu.
destruct(Ykh4 u en parent child tab count hp Muu ActU Kid OwnU Ptr Lim Fp Fc ltac:(lia)T0 T1)as(Src&Cell).
- unfold Yl in P136|-*;rewrite Mu,Keep136;exact P136.
- unfold Yl in P24|-*;rewrite Mu,Keep;[exact P24|rewrite Yq by lia;lia|left;rewrite Yq by lia;lia].
- exact Ven.
- exists tab,count;exact(conj Src(conj Cell Small)).
Qed.
End QdKz.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qaa Qap QaG Qa2 Qae Qbjn QY Qby Qup Qmv Qwr Qad QJs QU Qab QZ QT QQ Qac QJ QcQb QcQa QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QcQa QN QG QaT.
Import words alignment.
Import Qae QcQb Qac QZ QT QU Qcs Qaa Qap QaG QQ QJ QcQl QcQa QY QN QG Qby Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN Qai QN QT QJ QaM Qdc QaS QQ QY QaX Qae Qad Qah QG QU Qaa QhI QaI Qbw QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap Qac QjI QaT QZ.
Import panSem.
Import Qas QT QU QQ QO5 Qac QJ Qab QN QaT Qad Qnu QjI Qap QG Qai Qc7 Qa9 Qaa Qat QbaY QY Qah.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QZ QT QU Q7l Qcs Qaa Qap QbJ QaG QQ QjI QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN QG Qa2 Qae Qby Qad QY Qac QjJ Qia Qcp4 Qcp2.
Import SiteTracker QbRb Qwa QcQa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcp2 Qcp6 QbAp Q8e Qac QaQ Qap QQ Qae QRk Q3y QCn QF4 Qe0.
Import SiteTracker QtL QZ QT QU.
Import QaG Qab QJ.
Import QP2 Qmt QN QhD QAJ QaS Qup Qad Qaa.
Import Qsu QkE Qia QfH QdKv QdKw QWI Qbu QjX Qcj Qa3 QaP QaH Qbp Quh Qug Qua Qrm Qyz Qts Qgf QeY Qit QlR QcKa Q9b QjI Qai Qbw FrameIterationWork QbJ Qb7.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QdKz.
Definition Ykh8(u:T):Prop:=exists parent child tab hp,YF u parent/\Ya u(strlit "child")child/\YjJ u parent(Ykgg parent child tab) /\ Yn u hp/\w2n hp<=w2n Yy/\YH parent/\YH child/\w2n child+280<=w2n parent/\ scratchStart<=w2n tab/\w2n tab+88<=w2n child.
Theorem Ykh9 input ctxt s0 k(fin u:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start 1 ->Yj3q start 0 ->Yf2m start 0 ->YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->Ykh5 start ->Ykh6 start ->reached QG.entry_call start Qcs.finish_body fin ->2<=clock fin ->reached Qcs.finish_body fin Ydt u ->Ykh8 u.
Proof.
intros D start Heads Facts Clean U P Live Stop Fin Fclk Vu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdDM start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(Yfo pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(Yas _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiFH input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ydyd _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(YdyO _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(Yl3 head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Y9W input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YZc start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yl in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yq by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaK _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YF fin child)by(unfold YF;rewrite Ke;exact Ev).
destruct(YZc start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yl pre rec 16=panSem.Word kd).
{ unfold Yl in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yq by lia;lia. }
assert(K:Yl pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg7e pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaC pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(Full _ _ _ Chain)as((l& (_& (PackC&Tail&_) &_)) &_).
pose proof(Tail parent prev(or_introl eq_refl))as PackP.
destruct PackC as(tab&keys&nodes&ord&tcap&size&stride&P136&Ready&Order&_&Rord&_).
destruct(Ykgp pre child tab keys nodes ord tcap size stride Ready Order ltac:(lia))as(count&P24&Small).
assert(Tabs:scratchStart<=w2n tab/\w2n tab+88<=w2n child)by(destruct Order as(O1&O2&O3&O4&O5);lia).
destruct Tabs as(T0&T1).
assert(RecTab:w2n rec<=w2n tab)by(destruct Order as(O1&O2&O3&O4&O5);lia).
pose proof(Ykgh pre parent prev child tab PackP Fp Fc Gp0 T0 T1)as OwnP.
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yl fin rec 0=panSem.Word parent).
{ unfold Yl in G0|-*;rewrite Hi;[exact G0|change(w2n Yy)with scratchStart;rewrite Yq by lia;lia]. }
pose proof(QAv.YifF fin u _(proj1 Mf)Vu(proj1 QAv.YifG))as Lu.
destruct(Ykh2 fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag&Kid&ActU&sn&m&v&ww&Psn&Fsn&Ks&Pre&Skip&Eq).
pose proof(f_equal(@memory 64 _)Eq)as Mu;change(memory u=memory m)in Mu.
pose proof(f_equal(@memory 64 _)Fsn)as Msn;change(memory sn=memory fin)in Msn.
pose proof(Y8 _ _ _ _ Psn)as Stage.
pose proof(path_mapped _ _ _ _ Mf Stage)as Mrs.
destruct(YgNb input ctxt s0 k 1 fin child D Heads Fin ltac:(lia)ActF)as(Rows&Data).
pose proof(YV1 fin sn child(f_equal(@memory _ _)Fsn)(f_equal(@memaddrs _ _)Fsn)(f_equal(@be _ _)Fsn)Rows)as Seed.
assert(FlagS:Yl sn child 160=panSem.Word(n2w 0)).
{ destruct(classic(kd=n2w 2))as[Two|Other];[|rewrite<-(Skip Other);unfold Yl in Flag|-*;rewrite<-Mu;exact Flag].
destruct(classic(Yl sn child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact Z|exfalso].
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yl fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yifd fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
apply NZ;unfold Yl in NZ,Flag|-*;rewrite Mu in Flag.
rewrite(proj2(YgNc fin sn m child Mrs Fsn Kn Ks NZ Seed Data Pre)(child+n2w 160)%w)in Flag;[exact Flag|].
change(w2n Yy)with scratchStart;rewrite Yq by lia;lia. }
destruct(YdDY _ site Ci Route)as(mid&ep&_&Mid&Epi&End).
assert(Same:Yj fin=Yj pre).
{ change(Yj mid=Yj pre)in Mid;rewrite Fs,End,<-Mid;apply(Yi0s mid ep child).
- change(code(Yj mid)=Yi);rewrite Mid;exact Ci.
- unfold YF;rewrite(f_equal(@globals 64 _)Mid:globals mid=globals pre);exact Ev.
- unfold Yl in FlagS|-*;rewrite(f_equal(@memory 64 _)Mid:memory mid=memory pre),<-Hi,<-Msn;[exact FlagS|].
change(w2n Yy)with scratchStart;rewrite Yq by lia;lia.
- exact Epi. }
pose proof(f_equal(@memory 64 _)Same)as Mfp;change(memory fin=memory pre)in Mfp.
pose proof(f_equal(@globals 64 _)Same)as Gfp;change(globals fin=globals pre)in Gfp.
  assert(Keep:(forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory m a=memory pre a) /\memory m(child+n2w 136)%w=memory pre(child+n2w 136)%w).
{ destruct(classic(kd=n2w 2))as[Two|Other].
2:{ rewrite(Skip Other),Msn,Mfp;split;reflexivity. }
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yl fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yifd fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
rewrite<-Mfp,<-Msn;split.
- exact(proj1(proj2(Clean fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)))).
- exact(Ykge input ctxt s0 k 0 136 eq_refl D U P Facts fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)). }
destruct Keep as(Keep&Keep136).
destruct(YiJY fin sn m Mf Fsn Pre)as(_&Grow).
assert(Alloc:YaJ sourceBase(globals u)).
{ apply(Yifb m u v ww _ Eq),Grow;rewrite Gfp;destruct Ready as(ks&ns&od&pos&next&rt&tg&c&_&_&_&_&_&_&_&_&_&_&_&_&_&A&_);exact A. }
destruct Alloc as(hp&Ptr&_&Lim).
pose proof Fp as(_&FpHi&_);change(w2n parent+280<=2965299200)in FpHi.
assert(OwnU:YjJ u parent(Ykgg parent child tab)).
{ apply(Ykh3 pre u parent _);[| |exact FpHi|exact OwnP].
- intros a A0 A1(lg&Lg&La);rewrite Mu;apply Keep;[|right];destruct PackP as(tp&kp&np&op&cp&zp&dp&_&_&Op&_&Gpp&Low&_);pose proof(Low lg Lg);destruct Op as(Q1&Q2&Q3&Q4&Q5);lia.
- unfold Yl;rewrite Mu;apply Keep;rewrite Yq by lia;lia. }
assert(Space:w2n child+280<=w2n parent)by lia.
exists parent,child,tab,hp;exact(conj ActU(conj Kid(conj OwnU(conj Ptr(conj Lim(conj Fp(conj Fc(conj Space(conj T0 T1))))))))).
Qed.
End QdL0.
Module QdL1.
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
Import QN QT QU QZ Qny Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QvO QQ Qbe Qr7 Qgw QaQ.
Import Qao Qay QbM Qy1 QBQ QBT.
Definition append_tail:=match Yh guestFn_log_append with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YkhA {F}(s t:state 64 F)l data n cap rv k:mapped s ->Ya s(strlit "l")l ->Yl s l 0=panSem.Word data ->Yl s l 8=panSem.Word n ->Yl s l 16=panSem.Word cap ->w2n n<w2n cap ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->source_work YA(Yh guestFn_lst_push)s=Some k ->k<=100.
Proof.
intros M List Data N Cap Room Run Work.
destruct(YXL _ _ _ _ _ _ _ _ Run Work)as(v&z&j&Read&B&W& ->).
pose proof(YsQ s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(YXL _ _ _ _ _ _ _ _ B W)as(v&last&h&ReadCap&SeqRun&SeqWork& ->).
pose proof(YsQ one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Bind:Ya entry(strlit "n")n/\Ya entry(strlit "cap")cap).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Ne&Ce).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
rewrite YaO in SeqWork;cbn[work_layer]in SeqWork.
rewrite evaluate_eqn in SeqWork;cbn[evaluate_body eval]in SeqWork;rewrite Ne,Ce in SeqWork;cbn[ValWord word_cmp]in SeqWork;rewrite Low in SeqWork;cbn iota in SeqWork.
rewrite(evaluate_eqn panLang.Skip)in SeqWork;cbn[evaluate_body]in SeqWork.
cbn[eval ValWord word_cmp negb]in SeqWork;rewrite ?Ne,?Ce in SeqWork;cbn[eval ValWord word_cmp]in SeqWork;rewrite ?Low in SeqWork.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in SeqWork.
cbn[negb]in SeqWork.
repeat match type of SeqWork with context[evaluate ?x]=>destruct(evaluate x)as[[?|]?]end;vm_compute in SeqWork;injection SeqWork as<-;vm_compute;discriminate.
Qed.
Import QJ.
Lemma YkhB {F}(s t:state 64 F)ev l data count cap rv k:mapped s ->Ya s(strlit "e")ev ->Yl s ev 88=panSem.Word l ->YeR s l data count cap ->count<cap ->cap<dimword 64 ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->source_work YA(Yh guestFn_log_append)s=Some k ->k<=128.
Proof.
intros M E List(Base&N&C)Fit Size Run W.
destruct(YaZ8 _ _ _ _ _ _ _ _ _ Run W)as(args&b&ls&sh&slot&z&last&j&h&Args&Look&Call&Work&Body&Hw& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YsQ s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(evaluate(Yh guestFn_lst_push,YN1 s l)=(Some(panSem.Return slot),z))in Call.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
pose proof(YkhA(YN1 s l)z l data(n2w count)(n2w cap)slot j M eq_refl Base N C Lt Call Work)as J.
assert(Q:YaEB YA 3 append_tail=Some 6)by(vm_compute;reflexivity).
pose proof(YI _ _ _ _ Call(M:mapped(YN1 s l)))as Mz.
pose proof(YMb YA 3 append_tail 6 Q(set_var(strlit "slot")slot(set_locals(locals s)z))h(proj1 Mz)Hw)as H.
change(YA(Yh guestFn_log_append)+ (j+h)<=128).
assert(D:YA(Yh guestFn_log_append)<=20)by(vm_compute;discriminate).
lia.
Qed.
End QdL1.
Module QdL2.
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
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QaQ Qakx Qap QazI QUO Q74 Qad QNj QbAY.
Import QCn QdL1 Qwb Qao Qay.
Open Scope N_scope.
Definition YkhC:N:=3825909825795.
Definition YkhD cap:=64-N.log2 cap.
Definition YkhE {F}(s:state 64 F)parent:=match Yl s parent 88 with|panSem.Word l=>match Yl s l 16 with|panSem.Word c=>YkhD(w2n c)*YkhC end end.
Lemma YkhF {F}(s t:state 64 F)r k:mapped s ->evaluate(Yh guestFn_log_append,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh guestFn_log_append)s=Some k ->k<=YkhC.
Proof.
refine(sharp_sound F(strlit "log_append") [(strlit "e",One);(strlit "log",One)] (Yh guestFn_log_append)One YkhC _ _ s r t k);vm_compute;reflexivity.
Qed.
Theorem YkhG {F}(s t:state 64 F)parent entry cursor rv(P:footprint)k:mapped s ->YH parent ->Yn s cursor ->w2n cursor<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n cursor \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->YjJ s parent P ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->source_work YA(Yh guestFn_log_append)s=Some k ->YjJ t parent P/\k+YkhE t parent<=128+YkhE s parent.
Proof.
intros M Fr H Hi Band PubP Own E Log Run W.
destruct(Yf78 s t parent entry cursor rv P M Fr H Hi Band PubP Own E Log Run)as(Post&Keep).
split;[exact Post|].
destruct Own as(l&data&count&cap&Pub&Words&Floor&Head&Pos&Fit&Top&Sep).
pose proof Fr as(Parent&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf77 s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log Pub Words Run)as(Header&Count&End&Stored&Grew).
assert(PubT:Yl t parent 88=panSem.Word l)by(unfold Yl;rewrite Keep by exact PubP;exact Pub).
unfold YkhE;rewrite Pub,PubT,(proj2(proj2 Words)),(proj2(proj2 Header)).
destruct(count<?cap)eqn:Spare;rewrite !w2n_n2w,!N.mod_small by lia.
- apply N.ltb_lt in Spare;pose proof(YkhB s t parent l data count cap rv k M E Pub Words Spare ltac:(lia)Run W);lia.
- pose proof(YkhF _ _ _ _ M Run ltac:(discriminate)W).
assert(B:N.log2 cap<64)by(apply N.log2_lt_pow2;[lia|change(2^64)with(dimword 64);lia]).
unfold YkhD;rewrite N.log2_double by lia;nia.
Qed.
End QdL2.
Module QdL3.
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
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 Qac QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QaG QaQ Qakx Qap QazI QUO QaMn Qmt Q74 Qad QNj.
Import QCn QbAZ Qny Qag Qcu ProtectedGlobal.
Import Q1g QdL2 FrameIterationWork QkZ Qgz QeS Qay Qao QbM.
Open Scope N_scope.
Theorem YkhH {F}(start x t:state 64 F)parent hp(P:footprint)k:mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->reached Ydt start YMi x ->YjJ x parent P ->evaluate(YMi,x)=(None,t) ->source_work YA YMi x=Some k ->YjJ t parent P/\k+YkhE t parent<=150+YkhE x parent.
Proof.
intros M Fr Ev Hp Limit Band Pub At Owned Run W.
destruct(YMn _ _ _ _ _ Run W)as(y&i&h&Go&Iw&Step&Hw& ->).
destruct(YCb _ _ _ _ _ Go Iw)as(vs&body&ls&rt&rv&z&j&Args&Look&Body&Work& -> & ->).
lazymatch type of Go with evaluate(panLang.Call _ ?f ?args,x)=_=>assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;exact(conj Args(conj Look(Yerq _ _ _ _ _ Go))))end.
assert(Site:=reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Check:keeps_key(strlit "ev")YnL Ydt=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydt start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf7A start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YkhG en z parent entry cursor rv P j Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body Work)as(Post&Price).
destruct(YF2 _ _ _ _ Step)as(v&_& ->).
split;[exact Post|].
rewrite YaO in Hw;cbn[work_layer]in Hw;injection Hw as<-.
change(1+(8+j)+4+YkhE z parent<=150+YkhE en parent).
lia.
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
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qbn Qao Qa8 Qa7 QmZ.
Local Opaque evaluate.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import QtL QSF Qjc Qbn.
Import Qap Qny QJ QaQ.
Local Opaque Yda.
Lemma YkhI F:@Yb1 F YA YMi 3825909825808.
Proof.
refine(@YdY F _ YaOQ _ _ _).
change(fst Yaai=Some 3825909825808);rewrite checked_log_copy_prices;reflexivity.
Qed.
End QdL4.
Module QdL5.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qlm QaN QJ Qds QeC Qm0 QGO QFy Qhc.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qac QaN.
Import QtL QSF Qjc QbT.
Import Qap QaG Qmt Qae Qad Qny QdL3 QdL2 QdKU QCn QJ QaQ.
Import QGt QdL4 QZ.
Local Abbreviation i:=(strlit "i").
Local Abbreviation x:=(strlit "p").
Local Abbreviation b:=(@Var 64 Local x).
Local Abbreviation w:=(8%N).
Local Abbreviation body:=YMi.
Local Abbreviation g:=Yaah.
Definition YkhJ:=4+3825909825808+155*YJ6 8+64*YkhC.
Theorem credit_scan {F}(start s:state 64 F)parent hp(P:footprint):mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->reached Ydt start YoK s ->YjJ s parent P ->QbT.Ybq s YoK YkhJ.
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
2:{ unfold YoK in W;rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W;rewrite Q in W;injection W as<-;unfold YkhJ;change(YA(While g body))with 4;lia. }
set(near:=fun j:N=>YkUF b=Some x/\YkUJ s b(j0+n2w j)%w w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<YJ6 w).
{ intros m All;destruct(All 0 ltac:(lia))as(_&a&A&_).
refine(record_room(a+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J)as(_&a' &A' &N);rewrite A in A';injection A' as<-.
replace(a+j0*n2w w+n2w(j*w))%w with(a+(j0+n2w j)*n2w w)%w;[exact N|exact(YkU3 a j0 j w)]. }
set(rank:=fun(st:state 64 F) (v:N)=>155*(YJ6 w-v)+YkhE st parent).
set(inv:=fun(st:state 64 F) (m:N)=>exists v,Ya st i(j0+n2w v)%w/\v<=YJ6 w/\(forall j,j<v ->near j) /\mapped st/\FLOOKUP(locals st)x=FLOOKUP(locals s)x/\reached Ydt start YoK st/\YjJ st parent P/\m=rank st v).
assert(Init:inv s(rank s 0)).
{ exists 0;split;[rewrite(proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|auto 8]]]. }
eapply N.le_trans;[refine(Ykbu YA g body inv 3825909825808 _ _ s r t Init E Nt n W)|].
2:{ assert(Max:YkhE s parent<=64*YkhC).
{ unfold YkhE;destruct(Yl _ _ _)as[l];destruct(Yl _ _ _)as[c];apply N.mul_le_mono_r;unfold YkhD;lia. }
unfold rank,YkhJ;change(YA(While g body))with 4;lia. }
intros st m z res u(v&Idx&Le&Done&Map&Dt&At&Owned& ->)Test NZ Fuel Run OK j J.
pose proof(YkhI F(dec_clock st)res u j Map Run OK J)as Stop.
pose proof(YasS _ _ _ Step(dec_clock st)_ Idx)as Next;rewrite Run in Next.
destruct res as[res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v).
{ destruct(YkUR i _ body(dec_clock st)u x b w Map Idx Must Run)as[Bn N];split;[exact Bn|exact(YkUQ(dec_clock st)s b x _ w Bn Dt N)]. }
assert(Lt:v<YJ6 w)by(apply Enough;intros jj JJ;destruct(N.eq_dec jj v)as[->|D];[exact Rv|apply Done;lia]).
assert(Here:reached Ydt start body(dec_clock st))by exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ Test NZ ltac:(lia))).
destruct(YkhH _ _ _ _ _ _ j M0 Fr Ev Hp Lim Band Pub Here Owned Run J)as(NextOwn&Pay).
change(YkhE(dec_clock st)parent)with(YkhE st parent)in Pay.
exists(rank u(v+1));split;[unfold rank;lia|split].
2:{ change(YA(While g body))with 4;unfold rank;lia. }
exists(v+1);split;[rewrite YkU4;exact Next|].
split;[lia|split;[intros j0' J0;destruct(N.eq_dec j0' v)as[->|D];[exact Rv|apply Done;lia]|]].
split;[exact(YI _ _ _ _ Run Map)|split].
- rewrite<-Dt;exact(Ybg _ _ Fixed(dec_clock st)u None Run ltac:(cbn;auto)).
- split;[exact(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ Test NZ ltac:(lia)Run(or_introl eq_refl)))|auto].
Qed.
Example scan_limit:YkhJ=249286797236702. Proof. vm_compute;reflexivity. Qed.
End QdL5.
Module QdL6.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qaa Qap Qa2 Qby Qup Qmv Qwr QJs Qab QT QQ QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QN QaT.
Import words alignment.
Import QcQb QT Qcs Qaa Qap QQ QJ QcQl QN Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc QQ QaX Qaa QhI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT.
Import panSem.
Import Qas QT QQ QJ Qab QN QaT Qap Qa9 Qaa Qat QbaY.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qaa Qap QQ QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN Qa2 Qby QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcp2 Qcp6 Qny Q8g QaQ Qap QQ QRk Q3y QF4 Qe0.
Import SiteTracker QtL QT.
Import Qab QJ.
Import QP2 Qmt QN QhD QAJ Qup Qaa.
Import Qsu QdKv Qbu Qa3 QaP QaH Qbp Qug FrameIterationWork.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QcZZ QdL0 QdL5 QdKz.
Theorem YkhK(u s:T):mapped u ->Ykh8 u ->reached Ydt u(Seq YoK Yu2)s ->QbT.Ybq s YoK YkhJ.
Proof.
intros Mp(parent&child&tab&hp&Ev&Kid&Own&Ptr&Lim&Fp&Fc&Below&T0&T1)As.
pose proof Fp as(_&Up&_);change(w2n parent+280<=2965299200)in Up;assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(YfR4 u parent child Mp Ev Kid ltac:(lia)Fp s As)as Pre.
pose proof(Yf7F u s parent _ Fp Pre Own)as Owns.
refine(credit_scan _ _ parent hp(fun a=>a=(parent+n2w 88)%w)Mp Fp Ev Ptr Lim _ eq_refl(reached_child _ _ _ _ _ _ As(seq_left_run _ _ _))_).
- intros a ->;right;rewrite Yq by lia;lia.
- exact(YifN _ _ _ _(fun a Read=>or_introl Read)Owns).
Qed.
End QdL6.
Module Qsp.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 QY Qby Qup Qmv Qwr QJs Qab QT QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQc QN QaT.
Import words alignment.
Import QcQb QT Qcs Qap QJ QcQl QY QN Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc Qav QY QaX Qaq Qaw QaW Qak QhI QaI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT Qaf.
Import panSem.
Import Qas QT QO5 QJ Qab QN QaT Qnu Qap Qc7 Qa9 Qaq Qat QbaY QY Qaw.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN Qa2 Qby QY QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcp2 QaQ Qap QRk QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp Qug.
Import Qf1 QrC QWI Qjq QrL QdKz Qcn QcR Qej Qfl Qsu QCY QN QT QJ Qcj Qbn QRM Qao Qcp6 Qaf QY QbX Qaq Qcy Qaw QdKx Qb6 QeW QhQ QsG QbL Ql1 Q8e Qmt QaW Qav Qak SiteTracker FrameIterationWork.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Local Definition round_names:list funname:=Eval vm_compute in grow_preparation 30(source_callees YR).
Local Definition in_round(f:funname):bool:=existsb(fun g=>bool_decide(f=g))round_names.
Local Definition YkhL(f:funname):bool:=in_round f&&negb(bool_decide(f=strlit "htab_union_into")).
Local Definition merge_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "incorporate_child_on_success")|_=>false end.
Example round_routes:forallb(YqG[strlit "incorporate_child_on_success"]union_header YkhL)(functions guestAst)=true/\ excludes_site union_header YkhL YR=true/\ forallb(YqG[strlit "finish_child"]merge_call in_round)(functions guestAst)=true/\ excludes_site merge_call in_round YR=true/\ Ye1 merge_call Qcs.finish_body=List.repeat Ydt 4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Lemma one_name(f g:funname):named[g]f=true ->f=g.
Proof. unfold named;cbn[existsb];rewrite Bool.orb_false_r;intro H;now apply bool_decide_spec in H. Qed.
Theorem YkhM {F}(s en:state 64 F):code s=Yi ->reached YR s(Yh guestFn_htab_union_into)en ->exists fin u,reached YR s Qcs.finish_body fin/\reached Qcs.finish_body fin Ydt u/\ reached Ydt u(Yh guestFn_htab_union_into)en.
Proof.
intros C At;destruct round_routes as(R1&R2&R3&R4&Sites).
destruct(YmO _ _ _ R1 YR s _ en C R2 At eq_refl)as(f&c&x&args&b&ls&rt&Nm&Ac&Here&Enter&In).
apply one_name in Nm;subst f.
assert(Mc:merge_call c=true).
{ destruct c;cbn[YJ]in Here;try contradiction;destruct Here as[->_];apply bool_decide_spec;reflexivity. }
destruct(YmO _ _ _ R3 YR s _ x C R4 Ac Mc)as(f&c2&x2&args2&b2&ls2&rt2&Nm2&Ac2&Here2&Enter2&In2).
apply one_name in Nm2;subst f.
assert(Fn2:FLOOKUP Yi(strlit "finish_child")=Some([],(Qcs.finish_body,One)))by(vm_compute;reflexivity).
pose proof Enter2 as(vs2&_&Look2&_).
pose proof(Yal x2 _ _ _ _ _ _ _ _(YN _ _ C _ _ Ac2)Fn2 Look2)as ->.
assert(Afin:reached YR s Qcs.finish_body(set_locals ls2(dec_clock x2))).
{ eapply reached_child;[exact Ac2|].
destruct c2;cbn[YJ]in Here2;try contradiction;destruct Here2 as[-> ->];[eapply called_run|eapply bound_run];exact Enter2. }
pose proof(Yc7 merge_call _ _ _ _(YN _ _ C _ _ Afin)In2 Mc)as Found.
rewrite Sites in Found.
assert(Ec:c=Ydt)by exact(List.repeat_spec _ _ _ Found);subst c.
exists(set_locals ls2(dec_clock x2)),x;split;[exact Afin|split;[exact In2|]].
eapply reached_trans;[|exact In].
eapply reached_child;[apply reached_root|].
destruct Here as[_ E];rewrite<-E in Enter;eapply called_run;exact Enter.
Qed.
  Theorem YkhN:YmP YR(Yh guestFn_htab_union_into)YkeK.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ykgi)(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei))))).
intros input ctxt s0 k(D&Open&Facts&Meter&_)s At en r t j Inside Men Run Good Work.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Bs.
destruct(Yfa(set_clock(k+2)s0)M Bs(Yfb _(proj1 M)Sites))as(U&P).
set(start:=set_clock(k+2)s0)in*.
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YM1 start(0+1))by(intros q Late R;exact(YGG input ctxt s0(k+2)(0+1)D(YiC _ _ Setters) (proj1(Ym0 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YM1 start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Yj43 input ctxt s0(k+2)1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(Yj3u input ctxt s0(k+2)0 D Heads1 Made)as Facts0.
assert(Lv:Ykh5 start).
{ intros head pre Hd Px On Late Op.
pose proof(Yas _ _ _ _(Qcj.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykh6 start).
{ intros head pre Hd Px On Late Dn;exact(Yj41 input ctxt s0(k+2)0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(YkhM s en(YN _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin&u&Fin&Vu&Ven).
pose proof(Yg3 2 _ _ _ _(reached_trans _ _ _ _ _ _ At Fin))as LF.
destruct(Ykh7 input ctxt s0(k+2)(Ycw 2 fin)(Ycw 2 u)(Ycw 2 en)D Heads1 Facts0 Clean0 U1 P1 Lv St LF(N.le_add_l _ _) (Yg3 2 _ _ _ _ Vu)(Yg3 2 _ _ _ _ Ven))as(src&count&Src&Cell&Small).
refine(N.le_trans _ _ _(counted_union_work en src count Ykgo Men Src Cell Small eq_refl r t j Run Good Work)_).
vm_compute;discriminate.
Qed.
  Local Definition YkhO:list funname:=Eval vm_compute in grow_preparation 30(source_callees(Yh guestFn_set_delegation)).
Local Definition YkhP(f:funname):bool:=existsb(fun g=>bool_decide(f=g))YkhO.
Example signing_routes:forallb(YaD union_header YkhP)(functions guestAst)=true/\excludes_site union_header YkhP(Yh guestFn_set_delegation)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YkhQ:YmP(Yh guestFn_set_delegation)(Yh guestFn_htab_union_into)YkeK.
Proof.
refine(Ya8 _ _ _ Ycn).
intros input ctxt s0 k Facts s At en r t j Inside;exfalso.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct signing_routes as(R1&R2).
pose proof(YaR _ _ R1 _ _ _ _(YN _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)R2 Inside)as No;discriminate No.
Qed.
  Theorem YkhR:YmP YR(Yh guestFn_destroy_storage)YE1 -> (forall F,@Yb1 F YA(Yh guestFn_calculate_blob_gas_price)6000000000000100) ->Ykgx.
Proof. intros A C;exact(Ykh0 YR A YkhN C). Qed.
Theorem YkhS:YmP(Yh guestFn_set_delegation)(Yh guestFn_destroy_storage)YE1 -> (forall F,@Yb1 F YA(Yh guestFn_calculate_blob_gas_price)6000000000000100) ->Ykgy.
Proof. intros A C;exact(Ykh0(Yh guestFn_set_delegation)A YkhQ C). Qed.
End Qsp.
Module QdL7.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 QY Qby Qup Qmv Qwr QJs Qab QT QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQc QN QaT.
Import words alignment.
Import QcQb QT Qcs Qap QJ QcQl QY QN Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc Qav QY QaX Qaq QaW Qak QhI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT Qaf.
Import panSem.
Import Qas QT QJ Qab QN QaT Qap Qa9 Qaq Qat QbaY QY.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN Qa2 Qby QY QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcp2 Qny QaQ Qap QRk QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp Qug.
Import Qf1 QdKz Qfl Qsu QCY QN QT QJ Qcp6 Qaf QY QbX Qaq QeW QsG Qmt QaW Qav Qak SiteTracker FrameIterationWork.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qny Qsp.
Local Abbreviation merge_site:=(Seq YoK Yu2).
Local Definition log_site(p:prog 64):bool:=match p with|Seq(While _(Seq(panLang.Call _ f _)_))_=>bool_decide(f=strlit "log_append") |_=>false end.
Local Abbreviation in_round:=Qsp.in_round.
Local Abbreviation merge_call:=Qsp.merge_call.
Example log_routes:forallb(YqG[strlit "incorporate_child_on_success"]log_site in_round)(functions guestAst)=true/\ excludes_site log_site in_round YR=true/\ forallb(YqG[strlit "finish_child"]merge_call in_round)(functions guestAst)=true/\ excludes_site merge_call in_round YR=true/\ Ye1 merge_call Qcs.finish_body=List.repeat Ydt 4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YkhT {F}(s en:state 64 F):code s=Yi ->reached YR s merge_site en ->exists fin u,reached YR s Qcs.finish_body fin/\reached Qcs.finish_body fin Ydt u/\ reached Ydt u merge_site en.
Proof.
intros C At;destruct log_routes as(R1&R2&R3&R4&Sites).
destruct(YmO _ _ _ R1 YR s _ en C R2 At eq_refl)as(f&c&x&args&b&ls&rt&Nm&Ac&Here&Enter&In).
apply one_name in Nm;subst f.
assert(Mc:merge_call c=true).
{ destruct c;cbn[YJ]in Here;try contradiction;destruct Here as[->_];apply bool_decide_spec;reflexivity. }
destruct(YmO _ _ _ R3 YR s _ x C R4 Ac Mc)as(f&c2&x2&args2&b2&ls2&rt2&Nm2&Ac2&Here2&Enter2&In2).
apply one_name in Nm2;subst f.
assert(Fn2:FLOOKUP Yi(strlit "finish_child")=Some([],(Qcs.finish_body,One)))by(vm_compute;reflexivity).
pose proof Enter2 as(vs2&_&Look2&_).
pose proof(Yal x2 _ _ _ _ _ _ _ _(YN _ _ C _ _ Ac2)Fn2 Look2)as ->.
assert(Afin:reached YR s Qcs.finish_body(set_locals ls2(dec_clock x2))).
{ eapply reached_child;[exact Ac2|].
destruct c2;cbn[YJ]in Here2;try contradiction;destruct Here2 as[-> ->];[eapply called_run|eapply bound_run];exact Enter2. }
pose proof(Yc7 merge_call _ _ _ _(YN _ _ C _ _ Afin)In2 Mc)as Found.
rewrite Sites in Found.
assert(Ec:c=Ydt)by exact(List.repeat_spec _ _ _ Found);subst c.
exists(set_locals ls2(dec_clock x2)),x;split;[exact Afin|split;[exact In2|]].
eapply reached_trans;[|exact In].
eapply reached_child;[apply reached_root|].
destruct Here as[_ E];rewrite<-E in Enter;eapply called_run;exact Enter.
Qed.
End QdL7.
Module QIm.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 QY Qby Qup Qmv Qwr QJs Qab QT QQ Qac QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QN QG QaT.
Import words alignment.
Import QcQb Qac QT Qcs Qap QQ QJ QcQl QY QN QG Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc QQ QY QaX QG Qaw QhI QaI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap Qac QaT Qaf.
Import panSem.
Import Qas QT QQ QO5 Qac QJ Qab QN QaT Qnu Qap QG Qc7 Qa9 Qat QbaY QY Qaw.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QQ QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN QG Qa2 Qby QY Qac QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcp2 Qny Qac QaQ Qap QRk QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp Qug.
Import QrC QdKz Qcl Qcn QcR Qej Qfl Qsu QCY QN QT QJ QQ Qcj Qay Qcp6 Qaf QY QbX Qcy Qaw QdKx Qb6 QeW QhQ QsG QbL SiteTracker FrameIterationWork.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QdL6 QdL0 QdL7 QdL5 Qny.
Theorem YQL:covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YR s ->forall en,reached YR s(Seq YoK Yu2)en ->QbT.Ybq en YoK YkhJ).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ykgi)(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei))))).
intros input ctxt s0 k(D&Open&Facts&Meter&_)s At en Inside.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Bs.
destruct(Yfa(set_clock(k+2)s0)M Bs(Yfb _(proj1 M)Sites))as(U&P).
set(start:=set_clock(k+2)s0)in*.
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YM1 start(0+1))by(intros q Late R;exact(YGG input ctxt s0(k+2)(0+1)D(YiC _ _ Setters) (proj1(Ym0 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YM1 start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Yj43 input ctxt s0(k+2)1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(Yj3u input ctxt s0(k+2)0 D Heads1 Made)as Facts0.
assert(Lv:Ykh5 start).
{ intros head pre Hd Px On Late Op.
pose proof(Yas _ _ _ _(Qcj.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykh6 start).
{ intros head pre Hd Px On Late Dn;exact(Yj41 input ctxt s0(k+2)0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(YkhT s en(YN _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin&u&Fin&Vu&Ven).
pose proof(Yg3 2 _ _ _ _(reached_trans _ _ _ _ _ _ At Fin))as LF.
pose proof(Ykh9 input ctxt s0(k+2)(Ycw 2 fin)(Ycw 2 u)D Heads1 Facts0 Clean0 U1 P1 Lv St LF(N.le_add_l _ _) (Yg3 2 _ _ _ _ Vu))as Ready.
exact(YkhK u en(path_mapped _ _ _ _(M:mapped(set_clock k s0)) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Fin Vu)))Ready Ven).
Qed.
End QIm.
Module QH2.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbT QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys Qcz QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QjS Qjq QeC FrameIterationWork Qa8.
Import QAt.
Import Qhf Qcg QBB.
Import QkT Qny QdL5.
Definition YIw:=Yh guestFn_incorporate_child_on_success.
Definition YkhU:=Seq YoK Yu2.
Definition YkhV n(p:prog 64):option N:=match p with|Seq(While _ _)_=>Some(1+(YkhJ+n)) |_=>None end.
Lemma YkhW n:marked_regions(YkhV n)YIw=[(YkhU,1+(YkhJ+n))].
Proof. reflexivity. Qed.
Definition YkhX:N:=108292931407104013113.
Definition YkhY:N:=108293180693901249945.
Definition YkhZ m:=Yda(YaI m)Yu2.
Definition Ykha m:=region_quote(YkhV YkhX) (fun _ _=>None) (YaI m)YIw.
Lemma YkQ7:let m:=YbL Yfd in andb(Qjq.YdF(YkhZ m)YkhX) (Qjq.YdF(Ykha m)YkhY)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque region_quote YaI YbL normal_quote_using Yu2.
Lemma Ykhb {F} p q a b(s:state 64 F) :mapped s ->QbT.Ybq s p a -> (forall u,evaluate(p,s)=(None,u) ->QbT.Ybq u q b) ->QbT.Ybq s(Seq p q) (1+(a+b)).
Proof.
intros M left right r t k E good W.
rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(left _ _ _ L good J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(Yaz YA q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J).
pose proof(right u eq_refl _ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Theorem Ykhc {F} root(start:state 64 F):List.Forall(YaW root start)Yfd -> (forall s,reached root start YkhU s ->QbT.Ybq s YoK YkhJ) ->YbZ root start YIw YkhY.
Proof.
intros G Log.
pose proof(YDH _ _ _ G)as Env.
destruct(proj1(andb_true_iff _ _)YkQ7)as[H1 H2].
pose proof(Qjq.YdT _ _ H1)as Tail;unfold YkhZ in Tail.
pose proof(Qjq.YdT _ _ H2)as Quote;unfold Ykha in Quote.
refine(Y2d(YkhV YkhX) (fun _ _=>None)_(reached root start) (fun _=>true) (fun p s q u _ _ R B=>reached_child _ _ _ _ _ _ R B)Env _ _ _ _ Quote).
- apply YS4;rewrite YkhW;intros q a[E|[]];injection E as<- <-.
intros s r t k At M.
refine(Ykhb YoK Yu2 YkhJ YkhX s M(Log s At)_ r t k).
intros u L rr tt jj.
refine(YMu root start _ _ Env Yu2 YkhX(YSG _)_ u rr tt jj _ _).
+change(Yda(YaI(YbL Yfd))Yu2=Some YkhX);exact Tail.
+exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L)).
+exact(YI _ _ _ _ L M).
- unfold YIw;cbv[Yh guestFn_incorporate_child_on_success body];cbn[context_checks];repeat split;intros;discriminate.
Qed.
End QH2.
Module QBL.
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
Import Qgr Qj3 QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys Qcz QzH Qwb QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QvJ QzQ Qzt Qzw Qff.
Import Qwc QjS Qjq QlB QeC FrameIterationWork.
Import QAt.
Import Qhf Qkw Qds QBB Qfo Qcg.
Import words.
Definition split_all:list rng:=[(0,31);(32,63);(64,83);(84,84);(85,85);(86,95);(96,159);(160,164);(165,239);(240,240);(241,241);(242,242);(243,243);(244,244);(245,245);(246,253);(254,2^64-1)].
Definition Yyi:list(mlstring*list rng):=Eval vm_compute in[(strlit "start_child",[top;(2,2);top;top;top;top;top;top])]++List.map(fun f=>(strlit f,tops f)) ["generic_create";"op_create";"op_create2"].
Definition split_rows m:=Yel round_rate(known m sharp_rows)Yea 200 Yyi(hot_rows++Y8I round_rate m).
Definition Ykhd:N:=190449326950711034165.
Lemma split_checked:let m:=YbL Yfd in YuJ round_rate m(split_rows m)split_all=Some Ykhd.
Proof. vm_cast_no_check(eq_refl(Some Ykhd)). Qed.
Lemma Y5E {F} (s:state 64 F)x l:covers 0 l=true ->exists a,List.In a l/\knows s[(x,a)].
Proof.
intros Cv.
assert(Kn:exists a,List.In a l/\knows s[(x,a)]).
{ destruct(FLOOKUP(locals s)x)as[v|]eqn:V.
- assert(In0:exists a,List.In a l/\ranged a v).
{ destruct v as[[w0]|?|? ?];[|exists(List.hd top l);destruct l;[discriminate Cv|split;[left;reflexivity|exact I]]|exists(List.hd top l);destruct l;[discriminate Cv|split;[left;reflexivity|exact I]]].
destruct(YkUj l 0(w2n w0)Cv ltac:(lia)ltac:(pose proof(w2n_lt w0)as Lt;change(dimword 64)with 18446744073709551616 in Lt;lia))as(a&Ia&Ha);exists a;split;[exact Ia|exact Ha]. }
destruct In0 as(a&Ia&Ra);exists a;split;[exact Ia|];intros y b u A L;cbn[rassoc]in A;destruct(Yc8 y x)as[->|];[|discriminate A].
injection A as<-;rewrite V in L;injection L as<-;exact Ra.
- exists(List.hd top l);split;[destruct l;[discriminate Cv|left;reflexivity]|].
intros y b u A L;cbn[rassoc]in A;destruct(Yc8 y x)as[->|];[rewrite V in L;discriminate L|discriminate A]. }
exact Kn.
Qed.
Local Opaque walk known YbL Yea.
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->YtU root start f args out) ->List.Forall(Yb2 round_rate root start)R ->YuJ round_rate m R split_all=Some n ->Ybt round_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Y5E s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YD4(YED round_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YED in Q.
destruct(walk_ok round_rate _ Yea R root start A(YiE root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Theorem Ykhe {F} root(start:state 64 F):List.Forall(YaW root start)Yfd ->YcM witness_rate root start(Qff.Ybh hot_layers) ->Ybt round_rate root start(Yh guestFn_op_dispatch)Ykhd.
Proof.
intros G E.
refine(split_cost root start _ _ _(Yhp _ _ _ G)_ split_checked).
unfold split_rows;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(YkeT _ _ _ _ G)].
Qed.
End QBL.
Module QtF.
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
Import Qbe QT Qap QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7 Qum QbM.
Import QcO Qab.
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
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcn Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QvJ QzQ Qzt Qzw Qff.
Import Qwc QjS Qjq QlB QeC FrameIterationWork Qa8.
Import QAt.
Import Qhf Qoq Qcg QhT QBB.
Import QcO QsL QIf Qfo.
Import Qtm QIm QH2 QBL.
Definition Ykhf:=(strlit "incorporate_child_on_success",YkhY)::Yfd.
Definition Ykhg:N:=348951820471369690961.
Lemma Ykhh:Yda(YaI(YbL Ykhf))Ybo=Some Ykhg.
Proof. vm_cast_no_check(eq_refl(Some Ykhg)). Qed.
Definition select_quote:=paid_quote(YaI(YbL Yfd)) [(dispatch_name,Ykhd)]Yex.
Definition select_flat:N:=190449326950711034296.
Local Transparent Yi guestAst.
Lemma select_computed:select_quote=Some select_flat.
Proof. vm_cast_no_check(eq_refl(Some select_flat)). Qed.
Definition Ykhi:=2+(1+(28+Ykhg)).
Local Opaque normal_quote_using YbL YaI Ybo.
Theorem Ykhj:YkR Yfd ->Yyx round_rate YR Ykhi.
Proof.
intro Given;refine(Ya8 _ _ _(Yab _ _ Given(Yab _ _ hot_environment YQL))).
intros input ctxt s0 k(G&E&Logs)s At M H.
specialize(G s At).
assert(B:YcM witness_rate YR s(Qff.Ybh hot_layers)).
{ intros f ps body rt n D Q;exact(YlS _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:YcM round_rate YR s(Qff.Ybh[(dispatch_name,Ykhd)])).
{ apply Ywp.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YQB in D;injection D as _<- _;exact(Ykhe _ _ G B). }
pose proof(YDH _ _ _ G)as Env.
assert(G2:List.Forall(YaW YR s)Ykhf).
{ constructor;[|exact G].
refine(YdK _ _ "incorporate_child_on_success" YIw YkhY _(Ykhc _ _ G(Logs s At))).
vm_compute;reflexivity. }
pose proof(YDH _ _ _ G2)as Env2.
assert(Sq:reached YR s(Seq Yex Ybo) (YaZ s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Yex Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at round_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Yex Ybo) (1+(28+Ykhg))eq_refl _).
refine(YPI _ s select_flat Ykhg _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P select_computed _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
assert(Fl:floor_ok Ybo=true)by(vm_compute;reflexivity).
refine(Yri round_rate YR s _ _ Fl _ u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaZ s)))Hu).
refine(YMu YR s _ _ Env2 Ybo Ykhg(YSG _)_).
change(Yda(YaI(YbL Ykhf))Ybo=Some Ykhg).
exact Ykhh.
Qed.
End QtF.
Module QtH.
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
Import Qbe QT Qap QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7 Qum QbM.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwb QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QjS QlB QeC FrameIterationWork Qa8.
Import QAt.
Import Qhf Qkw Qcg QBB.
Import QIf Qfo.
Import Qtm QH2 QBL QtF.
Definition YE2:=List.map(fun f=>(strlit f,tops f)) ["set_code";"create_finish";"finish_child"].
Definition exit_rows m:=Yel round_rate(known m sharp_rows)Yea 200 YE2[].
Definition exit_cost m:=walk round_rate(known m sharp_rows)Yea(exit_rows m)200[]Ybo.
Definition exit_flat:N:=162441735324450576226.
Local Opaque normal_quote_using YbL YaI Ybo walk known Yea.
Definition exit_price:=2+(1+(select_flat+5)).
End QtH.
Module QdL8.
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
Import QaP QeQ Qay QbM Qao QT QN Qds QrN Qrl QnR QjE Qem Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
  Import QcJq.
Lemma key_budget F:@Yb1 F YA(Yh guestFn_sk_make)1700.
Proof.
refine(Yhy1[(strlit "memcpy",_)]20 _[strlit "addr";strlit "key"]_ _ _);[tables;exact(Y78 F)|].
intros[|a[|b[|? ?]]]w kx L Hx;try discriminate L;clear L.
destruct a as[[?]|?|? ?],b as[[?]|?|? ?];unfold guestFn_sk_make;walk.
all:apply Hx;unfold after,Yi0 in*;change(w2n(n2w(a:=64)20))with 20 in*;change(w2n(n2w(a:=64)32))with 32 in*;lia.
Qed.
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
Import QT QN QaA QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAa Qkl Qef QVb.
Import Parameters.
Import Qdi QdK6 QnC Qat Qcz Qcg QbM Qao Qay QJ.
Open Scope N_scope.
Import QdK7 QdL8 QRM.
Definition Ykhk:=match YYD with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition Ykhl:=match Ykhk with Seq p _=>p|_=>Skip end.
Definition Ykhm:=match Ykhl with If e _ _=>e|_=>Const(n2w 0)end.
Definition mark_bind:=match Ykhl with If _ p _=>p|_=>Skip end.
Definition mark_args:=match mark_bind with DecCall _ _ _ _(Call _ _ xs)=>xs|_=>[]end.
Definition Ykhn:prog 64:=Call(Some(None,None))(strlit "htab_set")mark_args.
Lemma mark_shape:mark_bind=DecCall(strlit "k")One(strlit "sk_make")[Var Local(strlit "addr");RField 1(Var Local(strlit "s"))]Ykhn.
Proof. reflexivity. Qed.
Theorem Ykho {F} root(start s t:state 64 F)k rate:YkZa root start ->reached root start Ykhn s ->mapped s ->12<=rate ->evaluate(Ykhn,s)=(None,t) ->source_work YA Ykhn s=Some k ->k+rate*room t<=60728+rate*room s.
Proof.
intros P At M Rate Run Work.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")mark_args(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(YkD _ _ _ _ Run))]. }
destruct(P _(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Entry)))as(hp&row&Ready).
destruct(Y2u _ _ _ Look)as(tab&key&val&_&T&K&V).
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yaz YA(Yh guestFn_htab_set)en)as(j&J).
pose proof(YkZY en z hp row(Word val)rv j rate Ready V Rate Exec J)as Cost.
pose proof(YkZZ _(proj1(proj2(proj2(proj2(proj2(proj2 Ready)))))))as Flat.
unfold Ykhn in Work;rewrite YaO in Work;cbn[work_layer]in Work;unfold YgK in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(YkD _ _ _ _ Run)),Exec,J in Work;injection Work as<-.
change(7+(j+0)+rate*room z<=60728+rate*room en);lia.
Qed.
Theorem Ykhp {F} root(start s t:state 64 F)k rate:YkZa root start ->reached root start mark_bind s ->mapped s ->has_heap s ->12<=rate ->evaluate(mark_bind,s)=(None,t) ->source_work YA mark_bind s=Some k ->k+rate*room t<=62432+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite mark_shape in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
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
lazymatch type of E with context[evaluate(Ykhn,?st)]=>set(cont:=st)in*end.
destruct(evaluate(Ykhn,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(Yaz YA(Yh guestFn_sk_make)entry)as(j&J);rewrite J in W.
destruct(Yaz YA Ykhn cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start Ykhn cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(Ykho root start cont u h rate P C(YI _ _ _ _ B M)Rate Q H).
pose proof(key_budget F entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YdS(Yh guestFn_sk_make)entry z _ eq_refl M Heap B eq_refl)))).
change(4+(j+h)+rate*room u<=62432+rate*room s);lia.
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
Import QT QN QQ Qk9.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDz QaZ QbAa Qef QVb QLZ.
Import Parameters.
Import QnC Qat Qcz Qcg QbM Qao Qay QJ.
Open Scope N_scope.
Import QdK7 Qa8.
Import QdL9 QRM.
Lemma Ykhq:Ykhk=Seq Ykhl YblR.
Proof. reflexivity. Qed.
Lemma Ykhr:Ykhl=If Ykhm mark_bind Skip.
Proof. reflexivity. Qed.
Lemma Ykhs:YYD=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item") [Var Local(strlit "inner");Var Local(strlit "i")]Ykhk.
Proof. reflexivity. Qed.
Lemma select_credit {F} root(start s t:state 64 F)k rate:YkZa root start ->reached root start Ykhl s ->mapped s ->has_heap s ->12<=rate ->evaluate(Ykhl,s)=(None,t) ->source_work YA Ykhl s=Some k ->k+rate*room t<=62437+rate*room s.
Proof.
intros P A M Heap Rate E W;rewrite Ykhr in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W.
destruct(eval s Ykhm)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ mark_bind Skip s w G))as At.
destruct(negb _).
- rewrite<-YaO in W.
destruct(Yaz YA mark_bind s)as(j&J);rewrite J in W;injection W as<-.
pose proof(Ykhp root start s t j rate P At M Heap Rate E J).
change(5+j+rate*room t<=62437+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as<-;injection W as<-.
change(6+rate*room s<=62437+rate*room s);lia.
Qed.
Lemma Ykht {F} root(start s t:state 64 F)k rate:YkZa root start ->reached root start Ykhk s ->mapped s ->has_heap s ->12<=rate ->evaluate(Ykhk,s)=(None,t) ->source_work YA Ykhk s=Some k ->k+rate*room t<=62442+rate*room s.
Proof.
intros P A M Heap Rate E W;rewrite Ykhq in A,E,W.
destruct(Ya5 _ _ _ _ E)as(u&L&R).
rewrite YaO in W;cbn[work_layer]in W;rewrite L,<- !YaO in W.
destruct(Yaz YA Ykhl s)as(j&J).
destruct(Yaz YA YblR u)as(h&H).
rewrite J,H in W;injection W as<-.
pose proof(select_credit root start s u j rate P(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M Heap Rate L J).
pose proof(YdY Ytj Ywd YblR 4 eq_refl u _ _ h(YI _ _ _ _ L M)R ltac:(discriminate)H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(Yb8z YblR eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=62442+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root(start s t:state 64 F)k rate:YkZa root start ->reached root start YYD s ->mapped s ->has_heap s ->12<=rate ->evaluate(YYD,s)=(None,t) ->source_work YA YYD s=Some k ->k+rate*room t<=62498+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite Ykhs in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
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
lazymatch type of E with context[evaluate(Ykhk,?st)]=>set(cont:=st)in*end.
destruct(evaluate(Ykhk,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(Yaz YA(Yh guestFn_htab_item)entry)as(j&J);rewrite J in W.
destruct(Yaz YA Ykhk cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start Ykhk cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(Ykht root start cont u h rate P C(YI _ _ _ _ B M) (proj2(YdS(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl))Rate Q H).
pose proof(YdY Ytj Ywd(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YdS(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=62498+rate*room s);lia.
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
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QQ QN QbM Qay QaP QJ Qcz Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem paid_early_exit {F} C root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price terminal:Ybt C root start body terminal -> (forall s r t k,reached root start body s ->mapped s ->has_heap s ->evaluate(body,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->source_work YA body s=Some k ->k+C*room t<=price+C*room s) -> (forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->YdR C s(While g body) (terminal+YA(While g body)+(YA(While g body)+price)*n).
Proof.
intros Pay Back step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia)B nt)as next.
destruct(Yaz YA body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Back(dec_clock s)_ u j(reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H B ltac:(auto)J)as Stay;change(room(dec_clock s))with(room s)in Stay;destruct next as(m&smaller&next);destruct(Yaz YA(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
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
Import QT QN QU Qny QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qdo QaN QbAa Qef QVb.
Import Parameters.
Import QnC Qat Qcg QbM QJ.
Open Scope N_scope.
Import QdK7 Qa8 QcQ QcL QdLA QdLB QdJO QRM.
Import lemmas.
Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition Ykhu:=While scan_guard YYD.
Theorem scan_credit {F} root(start s:state 64 F)count rate:YkZa root start ->reached root start Ykhu s ->mapped s ->has_heap s ->12<=rate ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->YdR rate s Ykhu(YkTN+4+62502*YD3 count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YYD).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\ exists i,Ya st index_key i/\ fuel=YeS count-YeS i).
refine(paid_early_exit rate root start scan_guard body Inv 62498 YkTN _ _ _(YD3 count)s A M H _).
- apply Yri;[vm_compute;reflexivity|].
intros x r t k _;exact(@YdY F _ YFD _ _ YkTO x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(YiM body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:YeS i<YeS count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiM body Falls _ _ _ B)|].
pose proof(YhI index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YO9 i 1(YeS count)Lt ltac:(rewrite N.add_0_r;unfold YeS;apply N.mod_lt;discriminate))as Step.
exists(YeS count-YeS(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybg bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdLC.
Module QdLD.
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
Import QU QZ Qab QaZp QaM QaX QaQ Qad Qat QaCs ProtectedGlobal Qay.
Import QN QT QQ QJ Qem QeN Qfl.
Open Scope N_scope.
Import QN QT QQ QJ Qem QeN QdJG QdJH Qfl.
Open Scope N_scope.
Import QbY QdJG QdJI QdJO Qhj Qa8 FrameIterationWork.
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
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QZ QaQ.
Import QbX QaM.
Import QbT Qny QnS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK7 QdLC QRM Qcg Qad.
Theorem Ykhv {F} root(start s:state 64 F)inner count n:reached root start YVz s ->YkZa root start ->has_heap s ->mapped s ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord inner]) ->Yl s inner 24=panSem.Word count ->w2n count<=n ->n<2^63 ->QbT.Ybq s YVz(30+YkTN+12*(1+w2n Yy)+62502*n+YPC).
Proof.
intros At P Heap M Name Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))YYD).
set(work:=YkTN+4+62502*YD3 count+12*(1+w2n Yy)).
pose proof(YkTR count n Le Small)as V.
assert(Exact:QbT.Ybq s YVz(declaration_work YVz(1+(work+YPC)))).
{ apply(YWZ YVz s(1+(work+YPC)));intros v In.
pose proof In as Iv;cbn[eval]in In;rewrite Name in In;injection In as<-.
intros cap A.
assert(T:Ya(set_var(strlit "inner")(ValWord inner)s)(strlit "inner")inner)by(unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YsQ _ _ _ _ _ _ T Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)(set_var(strlit "inner")(ValWord inner)s))).
apply(YGO loop YkTM work YPC entry M);[|exact(@YdY F _ YFD _ _ YkTP)].
assert(R:reached root start Ykhu entry).
{ unfold entry;eapply reached_child;[|apply seq_left_run with(q:=YkTM)].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
eapply reached_child;[exact At|exact(dec_run _ One _ _ _ _ Iv eq_refl)]. }
assert(Q:YdR 12 entry Ykhu(YkTN+4+62502*YD3 count)).
{ apply(scan_credit root start entry count 12 P R M Heap ltac:(lia));unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Q r t k E Ok W)as(B&_).
destruct Heap as(low&Floor);pose proof(YkUq low entry Floor);unfold work;lia. }
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
first[change(declaration_work YVz(1+(work+YPC)))with(2+(5+(2+(1+(work+YPC)))))in B|change(declaration_work YVz(1+(work+YPC)))with(3+(5+(2+(1+(work+YPC)))))in B|change(declaration_work YVz(1+(work+YPC)))with(4+(5+(2+(1+(work+YPC)))))in B|change(declaration_work YVz(1+(work+YPC)))with(5+(5+(2+(1+(work+YPC)))))in B|change(declaration_work YVz(1+(work+YPC)))with(6+(5+(2+(1+(work+YPC)))))in B].
unfold work in*;lia.
Qed.
End QdLD.
Module QdLE.
Import Qc59.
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
Import Qkv Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QaQ Qb6v QEZ Qc54 QeN Qas Qc55 Qc5A Qc57 Qc58.
Import Qc5G QbaI SiteTracker Qef.
Lemma Ykhw {F} g p(s:state 64 F)(Inv:state 64 F->Prop)(q:prog 64)(u:state 64 F):Inv s -> (forall x y r w,Inv x ->eval x g=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(p,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->Inv y) ->lreach(While g p)s q u ->(q=While g p/\Inv u) \/exists x w,Inv x/\eval x g=Some(ValWord w) /\w<>n2w 0/\clock x<>0/\lreach p(dec_clock x)q u.
Proof.
intros I0 Step R;induction R as[|p0 s0 q u R IH L];[left;split;[reflexivity|exact I0]|].
destruct IH as[(-> &I1)|(x&w&Ix&G&Nz&Ck&Rp)].
- inversion L;subst;[right;exists s0,w;split;[exact I1|split;[assumption|split;[assumption|split;[assumption|apply lr0]]]]|left;split;[reflexivity|eapply Step;eassumption]].
- right;exists x,w;split;[exact Ix|split;[exact G|split;[exact Nz|split;[exact Ck|exact(lrs _ _ _ _ _ _ Rp L)]]]].
Qed.
End QdLE.
Module QdLF.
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
Import QU QZ Qab QaM QaX QaQ Qat QaCs ProtectedGlobal Qao Qay.
Import QN QT QQ QJ Qem QeN Qfl Qv6.
Open Scope N_scope.
Import QN QT QQ QJ Qem QeN Qv6 QdJ6 QdJG QdJH Qfl.
Open Scope N_scope.
Import QbY QdJG QdJI QdJO Qhj Qa8 FrameIterationWork.
Import QU QQ QdIz ProtectedGlobal Qao Qay QbM.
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
Import QiN QZ QaQ.
Import QbX QaM.
Import QbT QnS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation listing:=(listed(YkRo++YkRm)).
Import QkT Qaso QRM Qj2.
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
Definition union_sites(n:N):Prop:=forall u,reached merge_program s YxV u ->exists src c,Ya u(strlit "src")src/\Yl u src 24=panSem.Word c/\w2n c<=n.
Lemma merge_env:n<2^63 ->union_sites n ->@Yhi F merge_program s(merge_callee(union_counted n)).
Proof.
intros Small Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as<-|contradiction].
assert(E:p=YxV).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(YxV,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _<- _;reflexivity. }
subst p;intros u r t k At M;destruct(Sites u At)as(src&c&Src&C&Le).
exact(counted_union_work u src c n M Src C Le Small r t k).
- exact(Ydr _ _ _ _(YFD _ _ _ _ _ D(merge_listing f k _ P N))).
Qed.
Definition outer_entries(M:N):Prop:=forall u v,reached merge_program s merge_stage u ->eval u(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))=Some v ->exists c,v=ValWord c/\w2n c<=M.
Lemma round_quote x:exists k,region_quote no_marks no_loops(merge_callee x)merge_round=Some k/\k+4<=merge_step+x.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|unfold merge_step;lia].
Qed.
Lemma round_budget:n<2^63 ->union_sites n ->YbZ merge_program s merge_round(merge_step+union_counted n-4).
Proof.
intros Small Sites;destruct(round_quote(union_counted n))as(k&Q&Le).
intros u r t j At M E Good W.
pose proof(YP2 merge_program s no_marks _ _ _(merge_env Small Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma stage_budget M:n<2^63 ->union_sites n ->outer_entries M ->YbZ merge_program s merge_stage(20+(merge_step+union_counted n)*M).
Proof.
intros Small Sites Outer u r t k At Map;revert r t k.
assert(Go:QbT.Ybq u merge_stage(20+(merge_step+union_counted n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+union_counted n)in*.
assert(Exact:QbT.Ybq u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)])) (Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish))) ((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+ (1+((YA(While merge_guard merge_round)+(YA(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply YkTS;intros v V.
destruct(Outer u v At V)as(c& -> &Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply YkTS;intros z Z;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in*.
assert(Mx:mapped x)by exact Map.
apply(YGO _ finish _ 2 x Mx);[|exact(@YdY F _ YFD finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye63 c)Le)].
refine(@Ye64 F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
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
assert(S3:YA(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Definition stage_mark(k:N)(p:prog 64):option N:=if cap_stage p then Some k else None.
Lemma program_quote k x:exists m,region_quote(stage_mark k)no_loops(merge_callee x)merge_program=Some m/\m<=80+5*x+k.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|lia].
Qed.
  Theorem merge_counted_work M:mapped s ->n<2^63 ->union_sites n ->outer_entries M ->QbT.Ybq s merge_program(merge_counted n M).
Proof.
intros Map Small Sites Outer r t j E Good W.
set(k:=20+(merge_step+union_counted n)*M).
destruct(program_quote k(union_counted n))as(m&Q&Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply YS4;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as<- <-;exact(stage_budget M Small Sites Outer). }
pose proof(YP2 merge_program s(stage_mark k)_ _ _(merge_env Small Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold merge_counted,k in*;lia.
Qed.
End Count.
End QdLF.
Module QdLG.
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
Import QT QN QQ Qk9.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDz QaZ QbAa Qef QVb QLZ.
Import Parameters.
Import QnC Qat Qcz Qcg QbM Qao Qay QJ.
Open Scope N_scope.
Import QdK7 Qa8.
Lemma select_credit {F} root(start s t:state 64 F)k rate:YkZa root start ->reached root start item_if s ->mapped s ->12<=rate ->evaluate(item_if,s)=(None,t) ->source_work YA item_if s=Some k ->k+rate*room t<=60733+rate*room s.
Proof.
intros P A M Rate E W;rewrite guard_shape in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W.
destruct(eval s item_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ YJA Skip s w G))as At.
destruct(negb _).
- rewrite<-YaO in W.
destruct(Yaz YA YJA s)as(j&J);rewrite J in W;injection W as<-.
pose proof(union_write_credit root start s t j rate P At M Rate E J).
change(5+j+rate*room t<=60733+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as<-;injection W as<-.
change(6+rate*room s<=60733+rate*room s);lia.
Qed.
Lemma item_seq_credit {F} root(start s t:state 64 F)k rate:YkZa root start ->reached root start YNY s ->mapped s ->12<=rate ->evaluate(YNY,s)=(None,t) ->source_work YA YNY s=Some k ->k+rate*room t<=60738+rate*room s.
Proof.
intros P A M Rate E W;rewrite YblT in A,E,W.
destruct(Ya5 _ _ _ _ E)as(u&L&R).
rewrite YaO in W;cbn[work_layer]in W;rewrite L,<- !YaO in W.
destruct(Yaz YA item_if s)as(j&J).
destruct(Yaz YA YblR u)as(h&H).
rewrite J,H in W;injection W as<-.
pose proof(select_credit root start s u j rate P(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M Rate L J).
pose proof(YdY Ytj Ywd YblR 4 eq_refl u _ _ h(YI _ _ _ _ L M)R ltac:(discriminate)H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(Yb8z YblR eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=60738+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root(start s t:state 64 F)k rate:YkZa root start ->reached root start YCg s ->mapped s ->has_heap s ->12<=rate ->evaluate(YCg,s)=(None,t) ->source_work YA YCg s=Some k ->k+rate*room t<=60794+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite YblS in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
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
lazymatch type of E with context[evaluate(YNY,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YNY,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(Yaz YA(Yh guestFn_htab_item)entry)as(j&J);rewrite J in W.
destruct(Yaz YA YNY cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start YNY cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(item_seq_credit root start cont u h rate P C(YI _ _ _ _ B M)Rate Q H).
pose proof(YdY Ytj Ywd(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YdS(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=60794+rate*room s);lia.
Qed.
End QdLG.
Module QdLH.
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
Import QT QN QU Qny QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDz Qdo QaN QbAa Qef QVb.
Import Parameters.
Import QnC Qat Qcg QbM QJ.
Open Scope N_scope.
Import QdK7 Qa8 QcQ QcL QdLG QdLB QdJO QRM.
Import lemmas.
Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YCg.
Theorem scan_credit {F} root(start s:state 64 F)count rate:YkZa root start ->reached root start union_scan s ->mapped s ->has_heap s ->12<=rate ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->YdR rate s union_scan(union_step+4+60798*YD3 count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YCg).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\ exists i,Ya st index_key i/\ fuel=YeS count-YeS i).
refine(paid_early_exit rate root start scan_guard body Inv 60794 union_step _ _ _(YD3 count)s A M H _).
- apply Yri;[vm_compute;reflexivity|].
intros x r t k _;exact(@YdY F _ YFD _ _ union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(YiM body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:YeS i<YeS count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiM body Falls _ _ _ B)|].
pose proof(YhI index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YO9 i 1(YeS count)Lt ltac:(rewrite N.add_0_r;unfold YeS;apply N.mod_lt;discriminate))as Step.
exists(YeS count-YeS(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybg bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdLH.
Module QdLI.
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
Import Q2U Qat QmI Qa9 QQ QG QJ Qaf QY Qab Qac QU Qad Qae QT QN QaJ QEH QVb Qav QnC Qap Qkl QcT Qef.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section UnionReady.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial(Yh guestFn_htab_union_into)start.
Hypothesis Src:Ya start(strlit "src")(Yo src).
Hypothesis Dst:Ya start(strlit "dst")(Yo dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:Yaw src=Yaw dst.
Hypothesis Unique:forall q,List.In q rows ->Yo dst<>Yo q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Theorem Ykhx:Yn start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaB start hp dst ->Ydn start hp owns(dst::rows) ->forall u,reached(Yh guestFn_htab_union_into)start(Yh guestFn_htab_set)u ->exists h r,YGP u h r.
Proof.
intros H A Hi Strong G u R.
assert(Code:code start=Yi)by exact(YN _ _(proj1 M)_ _ Root).
assert(Seed:YeGP start hp owns dst rows(Yj start)).
{ exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(YWk start(Yj start)hp owns _ eq_refl G). }
destruct(Ygm YGh(fun _=>false)YJi(proj1 setter_incoming_checked) (proj2 setter_incoming_checked)(Yh guestFn_htab_union_into)start u(Yh guestFn_htab_set)Code eq_refl eq_refl R eq_refl)as(site&caller&At&Edge& [Bad|(fn&args&ls&rt&Name&Here&Enter&Eu)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
destruct(YblM site args Here(YaR _ _(proj1 union_set_arguments_checked)_ _ _ _ Code(proj2 union_set_arguments_checked)At))as[-> ->].
pose proof(YblG start(YeGP start hp owns dst rows)Code(YeGQ initial start hp owns dst rows src M Root Src Dst Peer Width Unique Bounds)YJA caller Seed At eq_refl)as(h&a&Hc&Ac& (Lo&Hh) &_&_&Group&_).
assert(Fr:Yj u=Yj(Yj caller))by(rewrite Eu;reflexivity).
pose proof(YWk(Yj caller)u h owns _ Fr Group)as Gu.
destruct(YblN start u(Yo dst)Code Dst R)as(cl&key&val&_&T&_).
exists h,(Yd7 dst a);split;[exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root R))|split;[destruct dst;exact T|split;[|split;[exact Hh|exact(proj1(proj1 Gu _(or_introl eq_refl)))]]]].
unfold Yn;change(FLOOKUP(globals(Yj u))(strlit "heap_ptr")=Some(ValWord h));rewrite Fr;exact Hc.
Qed.
End UnionReady.
  End QdLI.
Module QdLJ.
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
Import QT QN QU QZ Qny QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAa Qef QVb.
Import Parameters.
Import QnC Qat Qcg QbM Qay QJ.
Open Scope N_scope.
Import QdK7 Qa8 QdLG QdJO QRM QbT.
Import lemmas.
Import QdLH QnS Qad.
Definition union_allowance n:=union_step+14+60798*n+12*(1+w2n Yy).
Theorem union_credit_work {F}(s:state 64 F)src count n:mapped s ->has_heap s ->YkZa YxV s ->Ya s(strlit "src")src ->Yl s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->QbT.Ybq s YxV(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=union_step+4+60798*n+12*(1+w2n Yy)).
replace(union_allowance n)with(declaration_work YxV(1+(work+2)))by(unfold union_allowance;change(5+(2+(1+(work+2)))=union_step+14+60798*n+12*(1+w2n Yy));unfold work;lia).
apply(YWZ YxV s(1+(work+2)));intros cap A.
pose proof(YsQ _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGO union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@YdY F _ YFD(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached YxV s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:YdR 12 entry union_scan(union_step+4+60798*YD3 count)).
{ apply(scan_credit YxV s entry count 12 P At M H ltac:(lia));unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B&_).
pose proof(YkTR count n Le Small).
destruct H as(low&Floor);pose proof(YkUq low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import Q2U Qat Qek QoC QmI Qa9 QQ QG QJ Qab Qac QU Qad Qae QT QN QaJ QVb Qok QnC Qap Qef.
Import QdLI.
Theorem grouped_union_work {F} (initial s:state 64 F)hp owns dst rows src count n:mapped initial ->reached QG.entry_call initial YxV s ->Ya s(strlit "src")(Yo src) ->Ya s(strlit "dst")(Yo dst) ->List.In src rows ->Yaw src=Yaw dst -> (forall q,List.In q rows ->Yo dst<>Yo q) -> (forall b m,owns b m ->88<=w2n b/\24<=m/\w2n b+m<=w2n hp) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaB s hp dst ->Ydn s hp owns(dst::rows) ->Yl s(Yo src)24=panSem.Word count ->w2n count<=n ->n<2^63 ->QbT.Ybq s YxV(union_allowance n).
Proof.
intros M R Src Dst Peer Width Unique Bounds H A Hi Strong G.
refine(union_credit_work s(Yo src)count n(path_mapped _ _ _ _ M R)_(Ykhx initial s hp owns dst rows src M R Src Dst Peer Width Unique Bounds H A Hi Strong G)Src).
exists 0,hp;split;[exact H|lia].
Qed.
End QdLJ.
Module QdLK.
Import QaX QaCs.
Import Qem QeN QMv QdJH Qfl QbY QdJG QdJI Qhj.
Import ProtectedGlobal QbM.
Import Qa9 Qat QaJ QT QQ QN Qha Qab QaT Qaq Qa0 QJ Qaf QY Qef QEH.
Import SiteTracker.
Import QiN QZ QaQ.
Import Qav QG QbX QaM Qsu QtX QBh QE1 Q4b Qbp QhK QfI Qad.
Import Qa3 Qap FrameIterationWork QaH QaP.
Import QwX.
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
Import Qaf QZ Qab QaM QaX QaQ Qad Qat Qav Qaq QaCs.
Import QN QT QJ Qem QeN QMv QdJH Qfl.
Import QbY QdJG QdJI Qhj QY FrameIterationWork QG.
Import QQ ProtectedGlobal QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QaJ Qad QT QQ QN Qha Qab QaT Qaq Qa0 QJ Qaf QY.
Import Qef QEH.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QZ QaQ.
Import Qav QG QbX QaM.
  Import Qaso.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat QZ QJ Qaf QQ QY QbY Qab Qad Qh5 QJc QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qbm Qad QaT Qat QJ Qef.
Import alignment.
Import QaJ.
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
Import QN QT QQ QaQ Qad QiF Qef QJ Qaf Qnj QG Qha QgV QY Qkb Qab.
Import alignment.
Import QiP QZ.
Import QaZ Qkb QNJ QEH Qa0 Qa9 Qat Qbm QaT QaX QJ.
Import Qe0 QbF8 Qb9d Qwm QpZ Qok QatH Qoj QWI QdLF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Lemma Ykhy {F}(s:state 64 F)hp r:Ybl s hp r ->exists c,Yl s(Qat.Yo r)24=panSem.Word c/\w2n c<=inner_limit.
Proof.
intros(Base&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_&_&Balance& (_&Next) &_).
destruct Layout as((A1&A2&A3) &_&_&_&_&_&_&_&_& (_&Cell) &_).
exists pos;split;[exact Cell|unfold inner_limit].
change(w2n Yy)with 2952790016 in A3;change(2701131776<=w2n(Qat.Yo r))in Base.
set(c:=Yde(table_arrays_at r))in*.
assert(Half:2*w2n pos<=c).
{ unfold YuK in Balance;destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z;rewrite Z;clear;lia|clear -Balance Next;lia]. }
clear -Base A1 A2 A3 Half;lia.
Qed.
Lemma Ykhz {F}(s:state 64 F)h owns bs ts arr old others q:Yh7 s h owns bs ts arr old others ->List.In q others ->exists c,Yl s(Qat.Yo q)24=panSem.Word c/\w2n c<=inner_limit.
Proof.
intros(_&_&_&_&_&_&_&_& (Items&_) &_)I;exact(Ykhy s h q(proj1(Items q(List.in_or_app _ _ _(or_intror I))))).
Qed.
  Fixpoint calls_ok(chk:mlstring ->list(exp 64) ->bool)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>calls_ok chk a&&calls_ok chk b|Dec _ _ _ b|While _ b=>calls_ok chk b|DecCall _ _ f xs b=>chk f xs&&calls_ok chk b|panLang.Call(Some(_,Some(_,(_,b))))f xs=>chk f xs&&calls_ok chk b|panLang.Call _ f xs=>chk f xs|_=>true end.
Lemma Yki0 {F}chk p(s:state 64 F)q u:lchild p s q u ->calls_ok chk p=true ->calls_ok chk q=true.
Proof.
destruct 1;cbn[calls_ok];intros C;rewrite ?Bool.andb_true_iff in C;try tauto.
destruct(negb _);tauto.
Qed.
Lemma Yki1 {F}chk p(s:state 64 F)q u:lreach p s q u ->calls_ok chk p=true ->calls_ok chk q=true.
Proof. induction 1 as[|p0 s0 q u R IH L];intros C;[exact C|exact(Yki0 _ _ _ _ _ L(IH C))]. Qed.
Lemma Yki2 chk q f args:YJ q f args ->calls_ok chk q=true ->chk f args=true.
Proof.
destruct q;cbn;try contradiction.
- intros(-> & ->);rewrite ?Bool.andb_true_iff;repeat match goal with|-context[match ?o with _=>_ end]=>destruct o end;rewrite ?Bool.andb_true_iff;tauto.
- intros(-> & ->);rewrite ?Bool.andb_true_iff;tauto.
Qed.
  Definition Yki3:=Eval vm_compute in List.map strlit["htab_item";"htab_get";"htab_new";"htab_set"]++YjQ(Yh guestFn_htab_set)++YjQ(Yh guestFn_htab_item)++YjQ(Yh guestFn_htab_get)++YjQ(Yh guestFn_htab_new).
Definition Yki4(p:prog 64):bool:=match p with Dec k One(panLang.Load One(Op asm.Add[Var Local o;_]))_=>bool_decide(k=strlit "cap")&&bool_decide(o=strlit "outer")|_=>false end.
Definition Yki5(p:prog 64):bool:=union_header p||Yki4 p.
Definition Yki6 f:=in_list Yki3 f.
Example count_table:forallb(Qav.YaD Yki5 Yki6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition merge_name(f:mlstring)(_:list(exp 64)):=Yki6 f||bool_decide(f=strlit "htab_union_into").
Example merge_calls:calls_ok merge_name merge_program=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yki7:=match union_code with Dec _ _ _ q=>q|_=>Skip end.
Example union_shape:match union_code with Dec _ _ _ q=>q=Yki7|_=>False end/\Qav.excludes_site Yki5 Yki6 Yki7=true/\Yki5 union_code=true.
Proof. vm_compute;repeat split. Qed.
Lemma reached_step {F}p(s:state 64 F)q u:reached p s q u ->q=p/\u=s \/exists p1 s1,child_run p s p1 s1/\reached p1 s1 q u.
Proof.
intro R;induction R as[|a v q u R IH E];[now left|right].
destruct IH as[[-> ->]|(p1&s1&First&Later)];[exists q,u;split;[exact E|constructor]|].
exists p1,s1;split;[exact First|exact(reached_child _ _ _ _ _ _ Later E)].
Qed.
Lemma Yki8 {F}(s:state 64 F)q u:code s=Yi ->Yki5 q=true ->reached union_code s q u ->q=union_code/\u=s.
Proof.
intros C P R;destruct(reached_step _ _ _ _ R)as[[-> ->]|(p1&s1&E&Later)];[auto|exfalso].
assert(p1=Yki7)by(unfold union_code in E;inversion E;reflexivity);subst p1.
assert(C1:code s1=Yi)by exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)E)).
rewrite(Qav.YaR _ _ count_table Yki7 s1 q u C1(proj1(proj2 union_shape))Later)in P;discriminate P.
Qed.
  Lemma Yki9 {F}(x:state 64 F)q u:code x=Yi ->Yki5 q=true ->reached merge_program x q u ->lreach merge_program x q u \/exists site c args ls rt,lreach merge_program x site c/\YJ site(strlit "htab_union_into")args/\ QJ.entry_call c(strlit "htab_union_into")args union_code ls rt/\u=set_locals ls(dec_clock c) /\q=union_code.
Proof.
intros C P R;destruct(YfVk _ _ _ _ R)as[L|(p&c&f&args&b&ls&rt&L&Here&En&In)];[now left|right].
pose proof(Yki2 _ _ _ _ Here(Yki1 _ _ _ _ _ L merge_calls))as Name;unfold merge_name in Name;apply Bool.orb_true_iff in Name.
assert(Cc:code c=Yi)by exact(YN _ _ C _ _(Y8 _ _ _ _ L)).
destruct Name as[Help|Is].
- exfalso;pose proof(Qav.YeI _ _ count_table c _ _ _ _ _ Cc En Help)as X.
rewrite(Qav.YaR _ _ count_table b(set_locals ls(dec_clock c))q u Cc X In)in P;discriminate P.
- apply bool_decide_spec in Is;subst f.
assert(B:b=union_code)by exact(Qca.entry_body _ _ _ _ _ _ Cc En);subst b.
destruct(Yki8(set_locals ls(dec_clock c))q u Cc P In)as(-> & ->).
exists p,c,args,ls,rt;auto.
Qed.
Lemma YkiA {F}(x:state 64 F)e1 e2 body ls rt:code x=Yi ->QJ.entry_call x(strlit "htab_union_into")[e1;e2]body ls rt ->exists sw,eval x e2=Some(ValWord sw) /\FLOOKUP ls(strlit "src")=Some(ValWord sw).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x e1)as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x e2)as[k|]eqn:K in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,union_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of k|- _=>destruct(YfI k(eq_sym H))as[sw ->]end.
exists sw;split;[exact K|reflexivity].
Qed.
Fixpoint no_union(p:prog 64):bool:=negb(union_header p)&&match p with|Seq a b|If _ a b=>no_union a&&no_union b|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_union b|_=>true end.
Lemma YkiB {F}p(s:state 64 F)q u:lchild p s q u ->no_union p=true ->no_union q=true.
Proof.
destruct 1;intros C;try exact C;cbn[no_union]in C;repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end;try assumption.
match goal with|-_(if ?c then _ else _)=true=>destruct c end;assumption.
Qed.
Lemma YkiC {F}p(s:state 64 F)q u:lreach p s q u ->no_union p=true ->no_union q=true.
Proof. induction 1 as[|p0 s0 q u R IH L];intros C;[exact C|exact(YkiB _ _ _ _ L(IH C))]. Qed.
Lemma YkiD {F}(x:state 64 F)u:lreach merge_program x union_code u ->False.
Proof.
intros R;assert(Q:no_union union_code=true).
{ exact(YkiC _ _ _ _ R eq_refl). }
vm_compute in Q;discriminate Q.
Qed.
  Definition YkiE(q:prog 64):bool:=match q with Seq _ _=>false|_=>true end.
Section Direct.
Context {F:Type}(Good:state 64 F ->Prop)(initial:state 64 F).
Hypothesis step:forall off s t,List.In off YT1 ->reached QG.entry_call initial(Yy3 off)s ->Good s ->evaluate(Yy3 off,s)=(None,t) ->Good t.
Lemma YkiF tail:forall offs s q c,(forall off,List.In off offs ->List.In off YT1) ->reached QG.entry_call initial(fold_right(fun off tail=>Seq(Yy3 off)tail)tail offs)s ->Good s ->YkiE q=true ->lreach(fold_right(fun off tail=>Seq(Yy3 off)tail)tail offs)s q c -> (exists off,List.In off offs/\q=Yy3 off/\Good c) \/exists y,reached(fold_right(fun off tail=>Seq(Yy3 off)tail)tail offs)s tail y/\Good y/\lreach tail y q c.
Proof.
induction offs as[|off offs IH];intros s q c Sub At G N L.
- right;exists s;split;[apply reached_root|exact(conj G L)].
- cbn[fold_right]in At,L|-*.
destruct(Qe0.lreach_first _ _ _ _ L)as[(-> &_)|(p&u&Edge&Rest)];[discriminate N|].
inversion Edge;subst.
+left;exists off;split;[now left|].
destruct(Qe0.lreach_first _ _ _ _ Rest)as[(-> & ->)|(p5&u5&Edge5&_)];[exact(conj eq_refl G)|unfold Yy3 in Edge5;inversion Edge5].
+match goal with H:evaluate(Yy3 off,s)=(None,u)|-_=>rename H into Run end.
assert(Gu:Good u).
{ refine(step off s u(Sub off(or_introl eq_refl))_ G Run);eapply reached_child;[exact At|apply seq_left_run]. }
destruct(IH u q c(fun o I=>Sub o(or_intror I))(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Run))Gu N Rest)as[(o&I&E&Gc)|(y&Ry&Gy&Ly)].
*left;exists o;split;[now right|exact(conj E Gc)].
*right;exists y;split;[|exact(conj Gy Ly)].
refine(reached_trans _ _ _ _ _ _ _ Ry);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)].
Qed.
End Direct.
Lemma YkiG off:List.In off YT1 ->exists bspec tspec,List.In bspec(block_rows++[YaL]) /\record_offset bspec=off/\List.In tspec tx_rows/\record_offset tspec=off/\record_key_size tspec=record_key_size bspec/\off<>32.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exists(Build_record_table 24 52 56 128),(Build_record_table 24 52 56 32);cbn;repeat split;try tauto;discriminate.
- exists(Build_record_table 8 20 24 128),(Build_record_table 8 20 24 32);cbn;repeat split;try tauto;discriminate.
- exists(Build_record_table 40 52 56 32),(Build_record_table 40 52 56 8);cbn;repeat split;try tauto;discriminate.
- exists(Build_record_table 16 20 24 128),(Build_record_table 16 20 24 32);cbn;repeat split;try tauto;discriminate.
- exists(Build_record_table 48 32 32 32),(Build_record_table 48 32 32 8);cbn;repeat split;try tauto;discriminate.
Qed.
  Lemma YkiH {F}(c:state 64 F)h owns bs ts arr old others off args ls rt:code c=Yi ->Yh7 c h owns bs ts arr old others ->List.In off YT1 ->YJ(Yy3 off)(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->exists src n,FLOOKUP ls(strlit "src")=Some(ValWord src) /\Yl c src 24=panSem.Word n/\w2n n<=inner_limit.
Proof.
intros C T I(_& <-)En.
destruct(YkiG off I)as(bs0&tspec&_&_&It&Ot&_).
pose proof T as(_&_&_&_&Ts&_&Fresh&_).
destruct(Fresh tspec It)as(q&Iq& (Slot&_));rewrite Ot in Slot.
destruct(YkiA c _ _ _ _ _ C En)as(sw&Es&Ls).
rewrite(YZf c(strlit "ts")ts off _ Ts Slot)in Es;injection Es as<-.
destruct(Ykhz c h owns bs ts arr old others q T Iq)as(n&Cell&Le).
exists(Qat.Yo q),n;auto.
Qed.
Definition YkiI {F}owns bs ts arr others(s:state 64 F):Prop:=exists h old,Yh7 s h owns bs ts arr old others.
Lemma YkiJ {F}(initial:state 64 F)owns bs ts arr others:mapped initial ->forall off s t,List.In off YT1 ->reached QG.entry_call initial(Yy3 off)s ->YkiI owns bs ts arr others s ->evaluate(Yy3 off,s)=(None,t) ->YkiI owns bs ts arr others t.
Proof.
intros M off s t I At(h&old&T)Run;destruct(YkiG off I)as(b&x&Ib&Ob&Ix&Ox&Wd&_).
destruct(Yex5 initial s t h owns bs ts arr old others off b x M At Ib Ob Ix Ox Wd T Run)as(h2&old2&_&T2);exists h2,old2;exact T2.
Qed.
  Theorem YkiK {F}(initial x:state 64 F)hp owns bs ts arr old others q c:mapped initial ->reached QG.entry_call initial merge_program x ->Yh7 x hp owns bs ts arr old others ->YkiE q=true ->lreach merge_program x q c -> (exists off,List.In off YT1/\q=Yy3 off/\ forall args ls rt,YJ q(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->exists src n,FLOOKUP ls(strlit "src")=Some(ValWord src) /\Yl c src 24=panSem.Word n/\w2n n<=inner_limit) \/exists y,reached merge_program x Yuo y/\YkiI owns bs ts arr others y/\lreach Yuo y q c.
Proof.
intros M At T N L.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ L)))as Cc.
change merge_program with(Yh guestFn_merge_tx_into_block)in At,L|-*.
rewrite installed_union_order in At,L|-*.
destruct(YkiF(YkiI owns bs ts arr others)initial(YkiJ initial owns bs ts arr others M)Yuo YT1 x q c(fun _ I=>I)At(ex_intro _ hp(ex_intro _ old T))N L)as[(off&I& -> &h&old2&Tc)|R];[left|right;exact R].
exists off;split;[exact I|split;[reflexivity|]];intros args ls rt Here En.
exact(YkiH c h owns bs ts arr old2 others off args ls rt Cc Tc I Here En).
Qed.
  Example tail_shape:Yuo=Dec(strlit "outer")One Yf3A(Dec(strlit "bouter")One Yf3B merge_stage).
Proof. reflexivity. Qed.
Fixpoint no_stage(p:prog 64):bool:=negb(Yki4 p)&&match p with|Seq a b|If _ a b=>no_stage a&&no_stage b|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_stage b|_=>true end.
Lemma YkiL {F}p(s:state 64 F)q u:lchild p s q u ->no_stage p=true ->no_stage q=true.
Proof.
destruct 1;intros C;try exact C;cbn[no_stage]in C;repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end;try assumption.
match goal with|-_(if ?c then _ else _)=true=>destruct c end;assumption.
Qed.
Lemma YkiM {F}p(s:state 64 F)q u:lreach p s q u ->no_stage p=true ->Yki4 q=false.
Proof.
intros R C;assert(Q:no_stage q=true)by(induction R as[|p0 s0 q u R IH L];[exact C|exact(YkiL _ _ _ _ L IH)]).
destruct q;cbn[no_stage]in Q;apply andb_true_iff in Q as[Q _];apply negb_true_iff;exact Q.
Qed.
Definition YkiN:=match merge_stage with Dec _ _ _ q=>q|_=>Skip end.
Example stage_rest_clean:no_stage YkiN=true/\Yki4 merge_stage=true/\Yki4(Dec(strlit "bouter")One Yf3B merge_stage)=false/\Yki4 Yuo=false.
Proof. vm_compute;repeat split. Qed.
Definition YkiO:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]).
  Lemma tail_entry {F}(y:state 64 F)q c:YkiE q=true ->(q=merge_stage \/exists args,YJ q(strlit "htab_union_into")args) ->lreach Yuo y q c ->exists o b,eval y Yf3A=Some o/\One=shape_of o/\eval(set_var(strlit "outer")o y)Yf3B=Some b/\ let e:=set_var(strlit "bouter")b(set_var(strlit "outer")o y)in reached Yuo y merge_stage e/\((q=merge_stage/\c=e) \/exists v,eval e YkiO=Some v/\lreach(While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))merge_round) (set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")v e))q c).
Proof.
intros Ns Kind L;rewrite tail_shape in L|-*.
assert(Case:forall k sh e p,q=Dec k sh e p ->q=merge_stage)by(intros k sh e p ->;destruct Kind as[E|(a& [])];exact E).
destruct(Qe0.lreach_first _ _ _ _ L)as[(E&_)|(p1&u1&E1&L1)];[exfalso;pose proof(Case _ _ _ _ E)as X;rewrite E in X;discriminate X|].
inversion E1;subst;rename val into o.
destruct(Qe0.lreach_first _ _ _ _ L1)as[(E&_)|(p2&u2&E2&L2)];[exfalso;pose proof(Case _ _ _ _ E)as X;rewrite E in X;discriminate X|].
inversion E2;subst;rename val into b.
exists o,b;split;[assumption|split;[assumption|split;[assumption|]]].
split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(Ys6 _ _ _ _ E1)]|exact(Ys6 _ _ _ _ E2)]. }
rewrite merge_stage_shape in L2.
destruct(Qe0.lreach_first _ _ _ _ L2)as[(E&Ec)|(p3&u3&E3&L3)];[left;split;[exact E|exact Ec]|right].
inversion E3;subst;rename val into v;exists v;split;[assumption|].
assert(Nm:q<>merge_stage).
{ intros ->;pose proof(YkiM _ _ _ _ L3(proj1 stage_rest_clean))as X;rewrite(proj1(proj2 stage_rest_clean))in X;discriminate X. }
destruct Kind as[E|(args&Here)];[contradiction|].
destruct(Qe0.lreach_first _ _ _ _ L3)as[(-> &_)|(p4&u4&E4&L4)];[contradiction|].
inversion E4;subst.
match goal with H:eval _(Const(n2w 0))=Some ?z|-_=>cbn[eval]in H;injection H as<- end.
destruct(Qe0.lreach_first _ _ _ _ L4)as[(-> &_)|(p5&u5&E5&L5)];[contradiction|].
inversion E5;subst;[exact L5|exfalso].
destruct(Qe0.lreach_first _ _ _ _ L5)as[(-> &_)|(p6&u6&E6&_)];[contradiction|inversion E6].
Qed.
  Theorem YkiP {F}(initial x:state 64 F)hp owns bs ts arr old others:mapped initial ->reached QG.entry_call initial merge_program x ->Yh7 x hp owns bs ts arr old others ->outer_entries x 0 ->union_sites x inner_limit.
Proof.
intros M At T Empty u Ru.
pose proof(YN _ _(proj1 M)_ _ At)as Cx.
destruct(Yki9 x union_code u Cx(proj2(proj2 union_shape))Ru)as[L|(site&c&args&ls&rt&L&Here&En& -> &_)].
{ exfalso;exact(YkiD x u L). }
assert(Ns:YkiE site=true)by(destruct site;try reflexivity;contradiction).
assert(Goal1:exists src n,FLOOKUP ls(strlit "src")=Some(ValWord src) /\Yl c src 24=panSem.Word n/\w2n n<=inner_limit).
{ destruct(YkiK initial x hp owns bs ts arr old others site c M At T Ns L)as[(off&_&_&H)|(y&Ry&_&Ly)];[exact(H args ls rt Here En)|exfalso].
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&_&_&_&Re& [(-> &_)|(v&Ev&Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(Empty _ _(reached_trans _ _ _ _ _ _ Ry Re)Ev)as(n& -> &Le).
destruct(Qe0.lreach_first _ _ _ _ Lw)as[(-> &_)|(p6&u6&E6&_)];[contradiction|].
assert(Z:n=n2w 0)by(rewrite<-(n2w_w2n n);f_equal;lia);subst n.
inversion E6;subst;match goal with H:eval _(Cmp _ _ _)=Some(ValWord ?w),W:?w<>_|-_=>apply W;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;injection H as<-;reflexivity end. }
destruct Goal1 as(src&n&Ls&Cell&Le);exists src,n;split;[exact Ls|exact(conj Cell Le)].
Qed.
End QdLK.
Module QdLL.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QZ QJ QQ Qac QbY Qab Qh5 Qaz QhN QN QT QaX QvP.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qbm Qaz QaT Qat QhN QJ Qef.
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
Import QN QT QQ QaQ QiF Qef QJ Qnj Qha QgV Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ.
Import QrA QZ4 QZI QaNF Qok Qkb QNJ QpZ QbE Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qe0 Qc69 Qb9j Qb9g Qb9h Qwm QpZ Qok QatH QRM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Import SiteTracker QdLJ QdLK.
Import Qb0t QaR QnC QdK7.
Theorem mark_ready {F} (s u:state 64 F)bs tx msg fence first owns:mapped s ->reached YEn s(Yh guestFn_htab_set)u ->Y7 u bs tx msg fence first owns ->exists h q,YGP u h q.
Proof.
intros M A(h&old&fresh&warm&Ptr&_&Hi&_&_&_&_&_&_&Ts&_&Bind&_&Grp&_).
destruct(Y2V s u tx(proj1 M)A Ts)as(tab&key&_&Cell&T&_).
set(spec:=Build_record_table 24 52 56 32).
assert(In:List.In spec tx_rows)by(unfold spec,tx_rows;cbn;tauto).
destruct(Ybv u tx _ fresh spec Bind In)as(pre&q&post& -> & (_&Field) &_).
change(Yl u tx 24=Word(Yo q))in Field;rewrite Cell in Field;injection Field as ->.
exists h,q;split;[exact(path_mapped _ _ _ _ M A)|split;[exact T|split;[exact Ptr|split;[exact Hi|]]]].
refine(proj1(proj1 Grp q _)).
apply List.in_or_app;left;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity.
Qed.
End QdLL.
Module QDg.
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
Import Qam QFU QU QZ Qab QaM QaX QaQ Qad Qat QaCs ProtectedGlobal Qao Qay.
Import QN QT QG QQ QJ Qem QeN Qfl QMv.
Open Scope N_scope.
Import QN QT QG QQ QJ Qem QeN QMv QdJG QdJH Qfl.
Open Scope N_scope.
Import QbY QdJG QdJI QdJO Qhj Qa8 FrameIterationWork QG.
Import QU QQ ProtectedGlobal Qao Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat Qad QT QU QQ QN Qha Qab QaT QJ.
Import Qef QEH.
Import Qvg SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QZ QaQ.
Import QG QFU QbX Qvg QaM Qam.
Import Qn0 QbT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK7 QRM Qcg Qad QdLD.
Definition YkiQ n:=68000000000000+62502*n+12*(1+w2n Yy).
Theorem YkiR {F}(s:state 64 F)n:YkZa YEn s ->has_heap s ->mapped s ->YkTV s n ->n<2^63 ->QbT.Ybq s YEn(YkiQ n).
Proof.
intros P Heap M(tx&outer&addr&Ts&Slot&Addr&Values)Small.
set(scan:=30+YkTN+12*(1+w2n Yy)+62502*n+YPC).
assert(Exact:QbT.Ybq s YEn(5+(YA YkTK+(get_price+(1+(7+scan)))))).
{ apply(YkTS s(strlit "outer")One(Ybc(strlit "ts")32)YkTK);intros v V.
assert(v=ValWord outer)as ->.
{ cbn[Ybc YfP eval extra.OPT_MMAP]in V;rewrite Ts in V;change(mem_load One(tx+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in V.
rewrite(proj1 WORD_ADD_0)in V;cbn[mem_load mem_load_f]in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yl in Slot;rewrite Slot in V;injection V as<-;reflexivity. }
set(en:=set_var(strlit "outer")(ValWord outer)s).
assert(O:Ya en(strlit "outer")outer)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya en(strlit "addr")addr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
assert(Entry:forall body ls rt,QJ.entry_call en(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]body ls rt ->body=Yh guestFn_htab_get/\rt=Comb[One;One] /\FLOOKUP ls(strlit "t")=Some(ValWord outer) /\FLOOKUP ls(strlit "key")=Some(ValWord addr)).
{ intros body ls rt(vs&Args&Look&_);cbn[extra.OPT_MMAP eval]in Args;rewrite O,A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code en)with(code s)in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as<- <- <-;repeat split;reflexivity. }
change YkTK with(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]destroy_rest).
apply(YkTT _ _ _ _ _ get_price(1+(7+scan))en M).
- intros body ls rt E;destruct(Entry body ls rt E)as(-> &_).
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
intros r t k Run Ok W;exact(@YFD F _ _ _ _ _ Fn YkTZ(set_locals ls(dec_clock en))r t k M Run Ok W).
- intros body ls rt v u E Run Shape;destruct(Entry body ls rt E)as(-> & -> &Lt&Lk).
set(st:=set_locals ls(dec_clock en))in*.
pose proof(Ysl st u v(proj1 M)Run)as Fr;change(Yj st)with(Yj s)in Fr.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
set(af:=set_var(strlit "m")v(set_locals(locals en)u)).
assert(Name:FLOOKUP(locals af)(strlit "m")=Some v)by(unfold af;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change destroy_rest with(Seq destroy_guard YVz).
apply(Yr1 af destroy_guard YVz 7 scan).
+intros r t k Ru Ok W;exact(@YdY F _ YFD _ _ YkTa af r t k Mu Ru Ok W).
+intros w Go;destruct(YHP st u v Run)as[Miss|(x&val&_&_&Hit)].
*exfalso;rewrite Miss in Name;exact(YkTY af w Name Go).
*destruct(YIa v Shape)as(flag&value&Pair);pose proof Hit as Both;rewrite Pair in Both;injection Both as _ Value;subst val.
assert(Found:evaluate(Yh guestFn_htab_get,st)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),u))by(rewrite<-Hit;exact Run).
destruct(YkTb s af n value Fr(YJ0 st u outer addr value _(proj1 M)Lt Lk Values Found))as(c&G&Le).
rewrite Hit in Name;pose proof(YkTX af w value Name Go)as ->.
assert(R:reached YEn s YVz af).
{ eapply reached_child;[|exact(seq_right_run destroy_guard _ af af Go)].
eapply reached_child;[|exact(continuation_run(strlit "m")_ _ _ destroy_rest en _ _ _ _ _ E Run Shape Shape)].
eapply reached_child;[apply reached_root|exact(dec_run _ One _ _ _ _ V eq_refl)]. }
assert(Haf:has_heap af)by(change(has_heap(Yj u));rewrite Fr;exact Heap).
exact(Ykhv YEn s af value c n R P Haf Mu Name G Le Small). }
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B;unfold scan,YkiQ in*.
change(YA YkTK)with 3 in B||(let x:=eval vm_compute in(YA YkTK)in change(YA YkTK)with x in B).
unfold get_price,YPC,YkTN in*;lia.
Qed.
Import QdLL QWI QBA QaR.
Definition YiL:=YkiQ inner_limit.
Theorem YkiS {F}(s:state 64 F)tx hp log key outer prior addr:mapped s ->YnR s tx hp log key outer prior ->Ya s(strlit "addr")addr -> (forall u,reached YEn s(Yh guestFn_htab_set)u ->exists bs tx' msg fence first owns,Y7 u bs tx' msg fence first owns) ->QbT.Ybq s YEn YiL.
Proof.
intros M D A Sites.
refine(YkiR s inner_limit _ _ M(Ykgl s tx hp log key outer prior addr D A)eq_refl).
- intros u R;destruct(Sites u R)as(bs&tx' &msg&fence&first&owns&G).
exact(mark_ready s u bs tx' msg fence first owns M R G).
- destruct D as(_&_&_&_&H&Hi&_);exists 0,hp;split;[exact H|lia].
Qed.
End QDg.
Module QkQ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qem QaI QbL QeN Qcl Qcn Qfl Qso Qwq QsZ Qa2 QG9 Qdv QiV QfI Qts QcR Qej.
Import Qbp Qa3 FrameIterationWork QaP.
Import Qsu QtX QdO Qag QlT Qcoe Qby QaH Qaa.
Import words.
Import finite_map.
Import Ast.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal.
Import QG Qam QQ QY Qbw QaX Qad Qac Qah QaT.
Import lemmas.
Import Qaw QZ QhI QaI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI QgM QzZ Qww.
Import QUk Qaa Qam QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics.
Import Qas QZ Qbw Qat Qby QN QT QJ Qag QG QQ QY QaX Qac Qah QaT Qaw Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import QaI QNI Qb1F QZ QQ QaH Qgk Qac QJ Qab QfF QY QN Qby.
Import Base.
Import Qaw Qas QZ QaM Qgk QfF Qat Qad Qam Qby QiB QcYc QcYd QT Qaa Qah QQ QaH Qac QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qas Qb0 Qat QiB QT QZg Qcoi QNI Qap Qcos QZ.
Import Qaw Qgp Qj5 Qaa FrameIterationWork Qa3 Qam Qah Qcj Qbp QaP QQ QaH Qbu Qb7 Qac QJ Qab QgQ QcKu QY QN QG Qa2.
Import QcE.
Import BBCopy.
Import BBPc.
Import SourceSemantics.
Import Qas.
Import QmW Qkh QfW Qfp Ql5 Qee Qjv Qaw QcE QgZ.
Import BBCopy.
Import Qac Qbw Qb7 Qah Qag Qcu QY QaH Qbu Qa2.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qcs Qdz QJ QG QaX Qlx Qbe QT Qap QN QQ Qam QZ Qa7 Qum QbM Qab.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import QeG QZg Qbp QfD Qcot QfH Qia QjX Qaa Qad Qcj QaI.
Import SourceAllocation.
Import Classical.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import list rich_list.
Import QmW QtX QeW QJ QhQ QcTQ QsG QcJ QN QG QbL Qsu QjX Qia QaH Qbp Qa3 QaP Qcj QfD QcZf QfH QdKx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
    Lemma YkiT input ctxt s0 k lower(s site en:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(lower+1) ->reached QG.entry_call start driver s ->Yoy s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n Yy<=w2n(rec+n2w 16)%w ->Yam Yap(Ydf s)=true ->lower+1+1<=clock(Ydf s) ->follows_route YwE YR(dec_clock(Ydf s))YmH site ->child_run YmH site Qcs.finish_body en ->False.
Proof.
intros D start Layout At Root Cur High On Late Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(prefix_entry s)as Pre.
pose proof(reached_trans _ _ _ _ _ _ At(Yck s _ Pre))as Loop.
destruct(Yfo _ On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl))as Iter.
set(x:=dec_clock(Ydf s))in*.
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
destruct(Yifj x site(proj1 Mx)Route)as(mid&ep&Sel&Same&Epi&Kind&Frame).
pose proof(epilogue_high_from_heads input ctxt s0 k(lower+1)s(Ydf s)_ en(rec+n2w 16)%w D Layout At Pre On Late Iter Route Edge High)as Keep.
destruct Root as(ev&rec0&Ev&Cur0&Tag).
rewrite Cur in Cur0;injection Cur0 as<-.
assert(Fe:Yj en=Yj ep).
{ rewrite<-Frame;inversion Edge;subst;reflexivity. }
assert(Mid:mapped mid)by(change(mapped(Yj mid));rewrite Same;exact Mx).
assert(CurE:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(Yao _ _(proj2 active_writer_table)(Qdz.epilogue_call,mid)(proj1 Mid)eq_refl _ _ Epi).
change(FLOOKUP(globals(Yj mid))(strlit "cur_cont")=Some(ValWord rec));rewrite Same;exact Cur. }
assert(TagE:Yl ep rec 16=panSem.Word(n2w 0)).
{ unfold Yl;change(memory(Yj ep)(rec+n2w 16)%w=panSem.Word(n2w 0));rewrite<-Fe.
change(memory en(rec+n2w 16)%w=panSem.Word(n2w 0));rewrite Keep;exact Tag. }
unfold Yl5 in Kind;cbn[eval]in Kind.
destruct(eval ep(Ybc(strlit "cur_cont")16))as[[[v]| | ]|]eqn:Read;try discriminate Kind.
pose proof(YlY ep _ _ _(YdQ ep _ rec 16 CurE)Read)as Cell.
change(Yl ep rec 16=panSem.Word v)in Cell;rewrite TagE in Cell;injection Cell as<-.
vm_compute in Kind;discriminate Kind.
Qed.
  Definition YkL(start x:S)bs pl rows n bo arr tx log buf msg fence first floor:=YbW bs tx log bo arr floor/\Yb4 start x/\Yo4 bs tx msg fence first x/\ QoK.payment_packet start bs tx msg fence first x/\ Qpn.receipt_journal x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yim bs pl rows n bo arr tx log buf msg fence first x.
Lemma YkiU(start head x:S):Yj3w start head 2 ->Qbp.driver_prefix head x ->Yam Yap x=true ->2<=clock x ->exists bs pl rows n bo arr tx log buf msg fence first floor,YkL start x bs pl rows n bo arr tx log buf msg fence first floor.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&Bounds&Past&Paid&Chains)Pre On Time.
destruct(Past x Pre On Time)as(Hist&Here).
destruct(Paid x Hist On Time)as((Bank&Keys) &Packet&_&Journal).
exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first,floor.
exact(conj Bounds(conj Bank(conj Keys(conj Packet(conj(Journal Pre Here x eq_refl)(Chains x Hist On Time)))))).
Qed.
Definition YkiV(start en:S):=exists head x site bs pl rows n bo arr tx log buf msg fence first floor,reached QG.entry_call start driver head/\Qbp.driver_prefix head x/\Yam Yap x=true/\2<=clock x/\ follows_route YwE YR(dec_clock x)YmH site/\child_run YmH site Qcs.finish_body en/\ Yj en=Yj site/\YkL start x bs pl rows n bo arr tx log buf msg fence first floor.
Theorem YkiW:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start finish_code en ->2<=clock en ->YkiV start en).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ Yei Ykgi)))).
intros input ctxt s0 k(D&Facts& (Meter&_) &Heads);cbv zeta;intros en At Time.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
set(start:=set_clock k s0)in*.
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa start M B(Yfb _(proj1 M)Sites))as(U0&P0).
destruct(Ycd _ _ _ U0 P0)as(U&P).
destruct(YdDM start en(proj1 M)At)as(head&x&site&Hd&Pre&On&Route&Edge&Frame).
assert(Late:2<=clock x).
{ pose proof(Yas _ _ _ _(reached_child _ _ _ _ _ _(Qbw.YdD _ _ _ _ _ Route)Edge))as X.
change(clock en<=clock x-1)in X;lia. }
pose proof(Yas _ _ _ _(Qcj.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(classic(Yl3 head))as[Done|Open].
- exfalso.
destruct(proj2 Meter 0 U P)as((_&Inside) &_&Layout&_).
destruct(Inside(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots:YM1 start(0+1))by(intros s L R;exact(YGG input ctxt s0 k(0+1)D(YiC _ _ Setters) (proj1(Ym0 start 0(0+1)ltac:(lia)Auth)) (proj1 Meter _ U P)U P s ltac:(lia)R)).
destruct(Yj41 input ctxt s0 k 0 head x D U P Roots Layout Hd Done Pre On ltac:(lia))as(Root& ->).
pose proof Root as(ev0&rec0&_&Cur0&_).
destruct(Y9W input ctxt s0 k head(0+1)rec0 D U P Hd ltac:(lia)Cur0)as(Low0&High0).
refine(YkiT input ctxt s0 k 0 head site en rec0 D Layout Hd Root Cur0 _ On ltac:(lia)Route Edge).
change(w2n Yy)with scratchStart;change(2952790016<=w2n rec0)in Low0;change scratchStart with 2952790016;rewrite Yq by lia;lia.
- destruct(YkiU start head x(Heads head Hd ltac:(lia)Open)Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&H).
exists head,x,site,bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first,floor.
exact(conj Hd(conj Pre(conj On(conj Late(conj Route(conj Edge(conj Frame H))))))).
Qed.
End QkQ.
Module QFj.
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
Import QQ0 QblL Qbg4 QbfU Qdl Q06 Qas QT QbF QJ Qab QcRP QlZ Qfb QoQ QN.
Open Scope N_scope.
Import QkF QiM Qat QJ QG2 QHj QcK Qoj QD3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Section TrackCache.
Context(cacheTag:YfQ).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Definition no_destroy(l:list funname)f:=in_list l f&&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).
End TrackCache.
End QFj.
Module QAL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QajO QT Qab QJ QN Qby.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbMv Q6h QaM Q2T Qaq QJ QN.
Import QblN Qby QcK Qf2.
Import alignment.
Import Qab QcVb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import QblL QTg Q06 QblO Qas QT QbF Qf2 QJ Qll QN QFq QbMu Q1B QG2 QHj QcK QSs Qoj QD3 Qf1 QFj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Section Unique.
Variables(mark:prog 64->bool)(outside allow:funname->bool)(root:prog 64).
Hypothesis closed:forallb(Qav.YaD mark outside)(functions guestAst)=true.
Hypothesis table:forallb(Qav.YaD(fun a=>negb(separated mark outside a))allow)(functions guestAst)=true.
Hypothesis start_ok:Qav.excludes_site(fun a=>negb(separated mark outside a))allow root=true.
End Unique.
Section Receiver.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition receiver_add:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add") [panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit") [Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")] (Seq(Y7f(strlit "r")) (Seq receiver_add(Seq(YdbT(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)], (Yh guestFn_u256_add,fields)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
End Receiver.
Section Walk.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Definition move_reach:=Eval vm_compute in YjQ move.
Definition move_commit key account(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=key) &&bool_decide(v=account) |_=>false end.
Definition receiver_point:=move_commit(strlit "recipient")(strlit "r").
Definition invokes(f:funname)(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Definition other_point p:=invokes(strlit "modify_state_commit")p&&negb(YQc p||receiver_point p).
Definition commit_mark(p:prog 64):bool:=Yj2 p commit.
Example move_through_table:forallb(YqG[strlit "modify_state_commit"]commit_mark(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_through:Qav.excludes_site commit_mark(in_list move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Example commit_marked:commit_mark commit=true.
Proof. vm_compute;reflexivity. Qed.
Example receiver_point_table:forallb(Qav.YaD receiver_point(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example other_point_table:forallb(Qav.YaD other_point(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example other_point_move:Qav.excludes_site other_point(in_list move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Local Example recipient_suffix_checked:prefix_target YdbE[]move=Some receiver_balance_suffix/\ YdbE receiver_balance_suffix=true/\YJ receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example move_writer_decls:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\ YeU(strlit "acct_copy")=true/\YeU(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example move_destroy_table:forallb(YqG[strlit "modify_state_commit"]YiV(no_destroy move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_destroy_root:Qav.excludes_site YiV(no_destroy move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
End Walk.
End QAL.
Module QhE.
Import QPD QcVb Qra QcP QCp.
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
Import Qjr QfZ QQ0 QblL QzM Qbg4 QbfU QEb Qdl QD8 QbZ Q06 QEU QeA Qas QT QDz QU Qan QaF Qah Qtt QQ QbF QtJ Qnz Qac Qai QJ QbR Qab Qaj QcRP QP0 QlZ Qfb QoQ Qnu QY QN Qau Qc5 QG Qaz QcTn Qhr Qag Qa6 QnM Qd4 Qc1 QkH Qjp Qlh Qbd QaW Qaf.
Open Scope N_scope.
Import QkF QiM Qat QJ QG2 QHj QcK QSs Qoj QD3 Qf1.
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
Import QT QaM QQ Qac Qab Qaf QJ QY Qae Qby Qad QN.
Import QTg QaN QU Qaa QdT QFj QAL QajO QajP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation copy:=(Y7f(strlit "a")).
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
pose proof(QgV.YF5 _ _ _ _ E)as X;rewrite Run in X;cbn[snd]in X.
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
Record changed_copy {F}(hp:word 64)(s u:state 64 F):Prop:=Build_changed_copy { copy_names:globals u=globals s;copy_domain:memaddrs u=memaddrs s;copy_bytes:be u=be s;YaXE:FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr");copy_pointer:FLOOKUP(locals u)(strlit "a")=FLOOKUP(locals s)(strlit "a");copy_amount:FLOOKUP(locals u)(strlit "amount")=FLOOKUP(locals s)(strlit "amount");copy_hash:FLOOKUP(locals u)(strlit "h")=FLOOKUP(locals s)(strlit "h");copy_other:forall a,w2n a+8<=w2n hp \/w2n hp+56<=w2n a ->memory u a=memory s a }.
Definition writer_tail(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->Ya s(strlit "a")hp ->w2n hp+56<=2952790016 ->amount_shaped s ->reached T s writer_commit u ->changed_copy hp s u.
Definition point_reach:=Eval vm_compute in YjQ getter.
Local Example point_table:forallb(Qav.YaD writer_point(in_list point_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example point_getter:Qav.excludes_site writer_point(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_table:forallb(fun d=>negb(in_list point_reach(fst d))||keeps_key(strlit "empty_code_hash")(in_list point_reach)(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_getter:keeps_key(strlit "empty_code_hash")(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Lemma getter_no_point {F}(s:state 64 F)u:code s=Yi ->reached getter s writer_commit u ->False.
Proof. intros C R;pose proof(Qav.YaR _ _ point_table getter s writer_commit u C point_getter R)as X;vm_compute in X;discriminate X. Qed.
Local Example writer_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Lemma changed_copy_refl {F}hp(s:state 64 F):changed_copy hp s s.
Proof. constructor;reflexivity. Qed.
Lemma changed_copy_trans {F}hp(s t u:state 64 F):changed_copy hp s t ->changed_copy hp t u ->changed_copy hp s u.
Proof. intros[A1 A2 A3 A4 A5 A6 A7 A8][B1 B2 B3 B4 B5 B6 B7 B8];constructor;try congruence;intros a W;rewrite(B8 a W);exact(A8 a W). Qed.
Lemma changed_store {F}(s t:state 64 F)hp off e(W:N):off+W<=56 ->w2n hp+56<=2952790016 ->Ya s(strlit "a")hp -> (forall w,eval s e=Some w ->8*N.of_nat(length(flatten w))<=W) ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e,s)=(None,t) ->changed_copy hp s t.
Proof.
intros Fit Room Ptr Width Run.
assert(Off:w2n(hp+n2w off)%w=w2n hp+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Address:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w off)])=Some(ValWord(hp+n2w off)%w))by exact(Ybj s _ hp(n2w off)Ptr).
destruct(YMV _ e s t None(hp+n2w off)%w W Address ltac:(change(dimword 64)with 18446744073709551616;lia)Width Run)as(G&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
constructor;[exact G|exact D|exact B| | | | |].
1-4:exact(Ybg _(Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e)eq_refl _ _ _ Run Logic.I).
intros a H;apply Keep;unfold Ymy;rewrite Off;lia.
Qed.
Definition copy_reach:=Eval vm_compute in YjQ(Yh guestFn_acct_copy).
Definition copy_allow f:=in_list copy_reach f||bool_decide(f=strlit "acct_copy").
Local Example YMX:forallb(Qav.YaD writer_point copy_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example copy_root:Qav.excludes_site writer_point copy_allow copy=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_no_point {F}(s:state 64 F)u:code s=Yi ->reached copy s writer_commit u ->False.
Proof. intros C R;pose proof(Qav.YaR _ _ YMX copy s writer_commit u C copy_root R)as X;vm_compute in X;discriminate X. Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Theorem writer_to_commit {F}(s w:state 64 F)addr:mapped s ->Ya s(strlit "addr")addr ->amount_shaped s -> (forall en loaded value,reached body s getter en ->Yj en=Yj s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy) ->reached body s writer_commit w ->exists en loaded value hp next,reached body s getter en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(getter,en)=(Some(panSem.Return value),loaded) /\ Ya w(strlit "addr")addr/\Ya w(strlit "a")hp/\fresh_output loaded w hp next/\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Amount Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,QJ.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter/\Ya(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs&Args&Lookup&_);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
destruct(Qbt.Yed _ _ _ _ _ _ _ _(proj1 writer_callees)Lookup)as(x&E&Name& ->).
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
assert(Shaped:amount_shaped copied).
{ destruct Amount as(Am&Ha&Em).
split;[|split];intros x0 W.
- rewrite(Ybg(strlit "amount")copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Am x0 W).
- rewrite(Ybg(strlit "h")copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Ha x0 W).
- rewrite NamesCopy,FLOOKUP_UPDATE in W;cbn[set_var set_locals globals]in W.
apply(Em x0);rewrite<-W;symmetry.
exact(Yao(strlit "empty_code_hash")(in_list point_reach)empty_hash_table(getter,set_locals ls(dec_clock s))(proj1 Map)empty_hash_getter _ _ ReadRun). }
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Shaped Later)as[Names Dm By La Lp _ _ Other].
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
  Definition other_commit p:=invokes(strlit "modify_state_commit")p&&negb(writer_point p).
Section Pinned.
Context(cacheTag:YfQ).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variables(T:prog 64)(reach:list funname)(unique:prog 64->bool).
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Hypothesis through_table:forallb(YqG[strlit "modify_state_commit"]YiV(no_destroy reach))(functions guestAst)=true.
Hypothesis through_root:Qav.excludes_site YiV(no_destroy reach)body=true.
Hypothesis YjOO:forallb(Qav.YaD other_commit(in_list reach))(functions guestAst)=true.
Hypothesis site_root:Qav.excludes_site other_commit(in_list reach)body=true.
Theorem attempt_writer_destroys sel ws kb input ctxt initial k d(s:S)ca lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycp bs tx msg fence first u ca in reached QG.entry_call boot Yev d ->reached Yev d body s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->amount_shaped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->late_run lower body s ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->cheap_destroys body s.
Proof.
intros D boot builder Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(YN _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached Yev d p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC boot))YaF).
{ intros p u Route.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3s input ctxt initial k d D Root). }
pose proof Seed as(_&i0&a0&l0& (_& (h0&_&_&_&_& (Ws&_)) &_) &_).
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y7S input ctxt initial k d D Root)as(h_init&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
destruct(YiRq input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High&Order&_&Before&After&_).
pose proof(YiKx s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached body s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx).
{ intros g z val At E Arg Get.
pose proof(Yd0 s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(late_reached _ _ _ _ _ Late At _ _ Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yca s g _ _ _ _ _ _(Ya0 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Ycb g z bs tx msg fence first/\ (forall a,YD msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YP6 input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YZU input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yca g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
pose proof(YiKx g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca/\ Yfv g bs ca \/Yfp g tx 8 20 ca/\Yfp g bs 72 20 ca).
{ destruct(YwL bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(Ygo g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(Y8H input ctxt initial k lower Yev d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx cacheTag)items ca val ws item kb D Origin Map Root(reached_trans _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post&Next).
split;[split;[exact(Keep sel RT)|]|].
2:{ exact(Ych s g z bs tx(Yej s s g bs tx E(Yjc s bs tx)) (YVO input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Get ltac:(lia)Floor(proj1 Ig)ca Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
refine(cheap_through[strlit "modify_state_commit"](no_destroy reach)body s through_table through_root(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qca.entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit)in Id;subst b0.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qav.YaR _ _ YjOO body s x0 x(proj1 M)site_root Ac)as Not;unfold other_commit in Not.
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
unfold lookup_code in Lookup';rewrite(YN _ _(proj1 M)_ _ Ac),(proj2 writer_callees)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Snap).
pose proof(Yq1 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yv4 z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C StableJ Path)), <-(proj2(Yaf _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(YiRq input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)as(_&_&Buf&_&_&Cap).
assert(Su:account_snapshot s u bs tx).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(Ych s z u bs tx Snap(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z u hp Rz Ptr Dom Byte _)).
intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
assert(Bu:YcU cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YGn cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
assert(ReadTx:Ynu tx ca \/Yci u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm&Idx&Floors&All).
assert(Gap:YpC log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Yk9 u ws bs item(proj1 Cache)Placed)as(Base&Span).
pose proof(commit_cheap_destroys boot u bs pl rows n bo arr tx log buf address msg fence first(YpT tx cacheTag)inner ws item kb ca Map(reached_trans _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A(YBn _ _ _ _ _ _ _ Ku))as Cheap.
exact Cheap.
Qed.
Theorem indexed_writer_destroys sel ws kb input ctxt initial k d(s:S)ca lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in Ya1 boot ws ->w2n(YE bs)+64<=w2n log ->let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycp bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d body s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->amount_shaped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->late_run lower body s ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->cheap_destroys body s.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=Yi)as C.
destruct dispatch_after_init_checked as(Closed&Base&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad Root)as(q&st&Q&Init&From).
pose proof(Yc7 Yeg _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(attempt_writer_destroys sel ws kb input ctxt initial k st s ca lower bs pl rows n bo arr tx log buf msg fence first D Init(reached_trans _ _ _ _ _ _ From Rd)U P M Amount I Addr K J Floor Late Seed).
Qed.
End Pinned.
End QhE.
Module QDp.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QbF QJ Qab QlZ QoQ QN.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import SiteTracker.
  Fixpoint plain_calls(p:prog 64):bool:=match p with|Seq a b|If _ a b=>plain_calls a&&plain_calls b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>plain_calls b|Call(Some(_,Some _))_ _=>false|_=>true end.
  End QDp.
Module QdLM.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QbF QJ Qab QlZ QoQ Qnu QN QG Qaz.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK Qoj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qav Qoj QAL QFj QhE.
Import SiteTracker Qaq QN Qcs.
Open Scope N_scope.
Import lemmas.
Import Qab.
Open Scope N_scope.
  Lemma call_marked f c args:YJ c f args ->invokes f c=true.
Proof. intro H;destruct c;cbn in H;try contradiction;destruct H as[->_];apply bool_decide_spec;reflexivity. Qed.
Lemma run_code {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->code s=Yi ->code t=Yi.
Proof. intros E C;rewrite<-C;exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ E)))))))). Qed.
Section Down.
Variables(mark:prog 64->bool)(allowed:funname->bool).
Hypothesis closed:forallb(YaD mark allowed)(functions guestAst)=true.
Context {F:Type}.
Lemma outside_run p(s:state 64 F)q u:code s=Yi ->excludes_site mark allowed p=true ->mark q=true ->reached p s q u ->False.
Proof. intros C X Q R;pose proof(YaR mark allowed closed p s q u C X R);congruence. Qed.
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
- destruct(outside_run body(set_locals ls(dec_clock s))_ _ C(YeI mark allowed closed s f args body ls rt C En A)Q In).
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
Definition create_family:=Eval vm_compute in YjQ create_body.
Example create_family_checked:forallb(YaD code_call(in_list create_family))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example setter_allowed:in_list create_family(strlit "set_code")=true.
Proof. vm_compute;reflexivity. Qed.
End QdLM.
Module QdLN.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QU QbF QJ Qab QlZ QoQ Qnu QN.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK Qoj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qav Qoj QAL QFj QhE.
Import SiteTracker QN Qcs.
Open Scope N_scope.
Import lemmas.
Import QZ QU Qab.
Open Scope N_scope.
Import QdLM.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Lemma slot_here {F}k w(s:state 64 F):Ya(set_var k(ValWord w)s)k w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. Qed.
Lemma slot_next {F}k x v w(s:state 64 F):k<>x ->Ya s x w ->Ya(set_var k v s)x w.
Proof. intros N H;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]. Qed.
Ltac slot:=repeat first[eassumption|apply slot_here|apply slot_next;[discriminate|]].
  Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Definition finish_family:=Eval vm_compute in YjQ finish_code.
Definition no_create f:=in_list finish_family f&&negb(bool_decide(f=strlit "create_finish")).
Example no_create_checked:forallb(YaD code_call no_create)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma loaded_word {F}(s:state 64 F)x base off val:eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w off)]))=Some val ->Ya s x base ->exists w,val=ValWord w/\Yl s base off=panSem.Word w.
Proof.
intros E H.
assert(A:eval s(Op asm.Add[Var Local x;panLang.Const(n2w off)])=Some(ValWord(base+n2w off)%w)).
{ exact(QU.Ybj s x base(n2w off)H). }
assert(W:exists w,val=ValWord w).
{ cbn[eval]in E;change(match eval s(Op asm.Add[Var Local x;panLang.Const(n2w off)])with Some(Val(Word w0))=>mem_load One w0(memaddrs s)(memory s)|_=>None end=Some val)in E||idtac.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
cbn in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
injection E as<-;match goal with|-exists w,Val ?m=_=>let q:=fresh in destruct m as[q];exists q;reflexivity end. }
destruct W as(w& ->);exists w;split;[reflexivity|exact(YlY s _ _ _ A E)].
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
End QdLN.
Module QdLO.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QU QQ QbF Qac QJ Qab QlZ QoQ Qnu QY QN QG Qaz.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8M Qwa QZ QT QU Qap QaG Qtb QQ Qac QQr QJ QN.
Import extra.
Import words.
Import QZ QT Qr7 QU Qap QQ QQr QJ Qab QN Qby.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import Qwa Qbh4 QT Qac QJ QY Qby QbjW Qav QAL QFj QhE.
Import SiteTracker Qaq QQ QN Qcs QZ QaG QU Qab.
Import QdLM QdLN.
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
Lemma down_bound {F} mark allowed(closed:forallb(YaD mark allowed)(functions guestAst)=true)key sh f args b(s:state 64 F)q u:reached(DecCall key sh f args b)s q u ->code s=Yi ->mark(DecCall key sh f args b)=false ->mark q=true ->allowed f=true ->exists body ls rt val m,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),m) /\ reached b(set_var key val(set_locals(locals s)m))q u/\reached(DecCall key sh f args b)s b(set_var key val(set_locals(locals s)m)).
Proof.
intros R C N Q A;destruct(step_call _ _ _ _ _ _ mark _ _ N Q R)as[(body&ls&rt&En&In)|(body&ls&rt&val&m&En&Run&S1&S2&In)].
- destruct(outside_run mark allowed closed body(set_locals ls(dec_clock s))_ _ C(YeI mark allowed closed s f args body ls rt C En A)Q In).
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
Lemma down_seq_at {F} mark allowed(closed:forallb(YaD mark allowed)(functions guestAst)=true)a b(s:state 64 F)q u:reached(Seq a b)s q u ->code s=Yi ->mark(Seq a b)=false ->mark q=true ->excludes_site mark allowed a=true ->exists m,evaluate(a,s)=(None,m) /\reached b m q u/\reached(Seq a b)s b m.
Proof.
intros R C N Q X;destruct(down_seq mark allowed closed _ _ _ _ _ R C N Q X)as(m&E&In&_).
exists m;split;[exact E|split;[exact In|exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run a b s m E))]].
Qed.
Theorem create_tail_reached {F}(s u:state 64 F)c args child message:mapped s ->YF s child ->Ya s(strlit "child")child ->Ya s(strlit "msg")message ->reached create_body s c u ->YJ c(strlit "set_code")args ->exists n cc,reached create_body s YEq cc/\reached YEq cc c u/\ Ya cc(strlit "n")n/\w2n n<=65536/\Yl s child 128=panSem.Word n/\ Ya cc(strlit "msg")message/\YF cc child/\YNI s cc child.
Proof.
intros M A Kid Msg R Here.
pose proof(call_marked _ _ _ Here)as Q.
pose proof create_family_checked as T.
pose proof(proj1 M)as C.
destruct(down_dec code_call _ _ _ _ s c u eq_refl Q R)as(v1&_&R1&_&P1).
destruct(down_dec code_call _ _ _ _ _ c u eq_refl Q R1)as(v2&V2&R2&_&P2).
destruct(loaded_word _ _ child _ _ V2 ltac:(apply slot_next;[discriminate|exact Kid]))as(n& -> &Length).
change(Yl s child 128=panSem.Word n)in Length.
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
assert(Ps:YNI s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0100.Qwa.Move s child s x M eq_refl eq_refl eq_refl Ps)as Px.
destruct(down_bound code_call _ T _ _ _ _ _ _ c u R4 Cx eq_refl Q ltac:(vm_compute;reflexivity))as(p&ls&rt&val&z&En&Words&R5&P5).
destruct En as(vs&Args&Look&_).
rewrite Cx in Look.
pose proof(YbTT(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _ Cx Words)as Read.
match type of R5 with reached _ ?st _ _=>set(a:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx P5)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:YNI s a child)by(exact(ProofBatch0100.Qwa.Move s child x a Mx Read D B Px)).
assert(Aa:YF a child)by(unfold YF;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a;apply slot_next;[discriminate|exact Nx]).
destruct(down_seq_at code_call _ T _ _ _ c u R5(proj1 Ma)eq_refl Q ltac:(vm_compute;reflexivity))as(b&Reg&R6&P56).
pose proof(reached_trans _ _ _ _ _ _ P5 P56)as P6.
pose proof(YI _ _ _ _ Reg Ma)as Mb.
destruct(down_seq_at code_call _ T _ _ _ c u R6(proj1 Mb)eq_refl Q ltac:(vm_compute;reflexivity))as(cc&Bank&R7&P67).
pose proof(reached_trans _ _ _ _ _ _ P6 P67)as P7.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0100.Qwa.fee_fields s child q eq_refl a None b Ma(conj Pa Aa)Reg Logic.I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0100.Qwa.fee_fields s child q eq_refl b None cc Mb Pb Bank Logic.I)as Pc end.
exists n,cc;split;[exact(reached_trans _ _ _ _ _ _ Site P7)|split;[exact R7|]].
split;[|split;[exact Size|split;[exact Length|split;[|split;[exact(proj2 Pc)|exact(proj1 Pc)]]]]].
- unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Yl4(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Yl4(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na.
- unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Yl4(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Yl4(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
change(Ya a(strlit "msg")message);unfold a;apply slot_next;[discriminate|exact Hx].
Qed.
End QdLO.
Module Qu0.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QU QbF QJ Qab QlZ QoQ Qnu QN QG.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qwa QT QU Qap QJ QN.
Import extra.
Import words.
Import QT Qr7 QU Qap QJ Qab QN Qby.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import Qwa Qbh4 QT QJ Qby Qav QAL QFj QhE.
Import SiteTracker QN Qcs QU Qab.
Import QdLM QdLN.
Import FrameIterationWork QdLO.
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
Hypothesis closed:forallb(YaD mark allowed)(functions guestAst)=true.
Context {F:Type}.
Lemma aims_sound a(s:state 64 F)c x:aims mark allowed a=true ->code s=Yi ->mark c=true ->reached a s c x ->x=s.
Proof.
intros Ok C Q R;unfold aims in Ok;apply andb_true_iff in Ok as[N Ok];apply negb_true_iff in N;destruct a;try discriminate Ok.
destruct a1;try discriminate Ok;destruct o as[[[?|] [?|]]|];try discriminate Ok;apply andb_true_iff in Ok as[G Rest].
pose proof(down_left mark allowed closed _ _ s c x R C N Q Rest)as L.
destruct(reached_step _ _ _ _ L)as[[_ E]|(p1&s1&E&Later)];[exact E|exfalso].
inversion E;subst.
match goal with H:QJ.entry_call s _ _ _ _ _|-_=>pose proof(YeI mark allowed closed s _ _ _ _ _ C H G)as X end.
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
End Qu0.
Module Quv.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QU QaF QbF QJ Qab QlZ QoQ Qnu QY QN QG Qu0.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK Qoj.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qwa QT QU Qap QJ QN.
Import extra.
Import words.
Import QT Qr7 QU Qap QJ Qab QN Qby.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import Qwa Qbh4 QT QJ QY Qby Qav Qoj QAL QFj QhE.
Import SiteTracker Qaq QN Qcs QU Qab.
Import QdLM QdLN.
Import QaF QcO FrameIterationWork QbS QdLO.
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
Definition stop_test:exp 64:=match Yex with If e _ _=>e|_=>panLang.Const(n2w 0)end.
Definition round_check(f:funname)k:bool:=forallb(YaD(invokes f)no_dispatch)(functions guestAst)&&gated(invokes f)no_dispatch k dispatcher&&excludes_site(invokes f)no_dispatch Ybo&&excludes_site(invokes f)no_dispatch Yxl&&negb(bool_decide(f=strlit "op_dispatch")).
Theorem opcode_from_round {F} f k(h x:state 64 F)c args b ls rt:round_check f k=true ->code h=Yi ->reached YR h c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->exists pc,let s:=Ybp(YaZ h)pc in reached YR h Yz s/\eval h stop_test=Some(ValWord(n2w 0)) /\ eval s Yar=Some(ValWord(n2w k)) /\reached Yz s b(set_locals ls(dec_clock x)) /\ Yj(set_locals ls(dec_clock x))=Yj s.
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
change(reached Yz(Ybp(YaZ h)pc)c x)in I5.
set(s:=Ybp(YaZ h)pc)in*.
assert(Cs:code s=Yi)by exact C.
pose proof(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2(reached_trans _ _ _ _ _ _ P3(reached_trans _ _ _ _ _ _ P4(reached_trans _ _ _ _ _ _ P5 P6)))))as Site.
split;[exact Site|split;[exact G1|]].
assert(Nm:invokes f Yz=false).
{ change(bool_decide(strlit "op_dispatch"=f)=false);destruct(bool_decide(strlit "op_dispatch"=f))eqn:Z;[|reflexivity].
apply bool_decide_spec in Z;subst f;rewrite(proj2(bool_decide_spec _)eq_refl)in Nd;discriminate Nd. }
destruct(down_handled(invokes f)_ T _ _ _ _ _ _ s c x I5 Cs Nm Q Han)as(b0&l0&r0&E0&Hit&P7).
pose proof(Qca.entry_body _ _ _ _ _ _ Cs E0)as Bd.
assert(b0=dispatcher)as ->by(first[exact Bd|exact(eq_sym Bd)]).
destruct E0 as(vs&Args&Look&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s Yar)as[val|]eqn:Fetch;[|discriminate Args];injection Args as<-.
destruct(byte_word _ _ _ Fetch)as(w& ->).
assert(Op:Ya(set_locals l0(dec_clock s))(strlit "op")w).
{ assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(gated_sound(invokes f)_ T k dispatcher(set_locals l0(dec_clock s))c x w Gate Cs)as G9;destruct(G9 Op Q Hit)as(Wk&Xk);clear G9;subst w x.
split;[reflexivity|split;[exact(reached_trans _ _ _ _ _ _ P7(Ybz _ _ _ _ _ _ _ _ _ Hit Here En))|reflexivity]].
Qed.
End Quv.
Module QDO.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QbF QJ Qab QlZ QoQ QN QG.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK Qoj Qf1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import Qaq Qf1 QFj.
  Local Abbreviation destruct_body:=(Yh guestFn_op_selfdestruct).
Local Abbreviation finish_body:=(Yh guestFn_finish_child).
Definition destruct_reach:=Eval vm_compute in YjQ destruct_body.
Definition finish_reach:=Eval vm_compute in YjQ finish_body.
  Definition cut_before l f:=no_destroy l f&&negb(bool_decide(f=strlit "modify_state_commit")).
Lemma destruct_through {F}(s:state 64 F):code s=Yi -> (forall x args b ls rt c,reached destruct_body s c x ->YJ c(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->cheap_destroys destruct_body s.
Proof.
intros C All;refine(cheap_through[strlit "move_ether"](cut_before destruct_reach)destruct_body s ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C _).
intros f c x args b ls rt N Ac Here En;unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
exact(All x args b ls rt c Ac Here En).
Qed.
Lemma finish_through {F}(s:state 64 F):code s=Yi -> (forall x args b ls rt c,reached finish_body s c x ->YJ c(strlit "set_code")args ->QJ.entry_call x(strlit "set_code")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->cheap_destroys finish_body s.
Proof.
intros C All;refine(cheap_through[strlit "set_code"](cut_before finish_reach)finish_body s ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C _).
intros f c x args b ls rt N Ac Here En;unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
exact(All x args b ls rt c Ac Here En).
Qed.
End QDO.
Module QdLP.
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
Import Qzv QE4 Qdl Qas QT QJ Qll QDe QEp QN SiteTracker.
Import QCp Qab QAC QpG Qqv QpI Qdx QbF QAL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
End QdLP.
Module QdLQ.
Import QpG.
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
Import Qdl Qas Qpf QJ QcVU QcVW Qll QcVd QDe QN Qat QG.
Import Qab QpG QpI Qdx Qav Qaq QbF SiteTracker Qaf QT.
Import QAC Qap Qbu QcK Qqv Qoj QAL QDO QdLP.
Open Scope N_scope.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Definition move_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "move_ether")|_=>false end.
Example move_calls_table:forallb(YaD move_mark(in_list destruct_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example destruct_calls_known:forallb(YaD(fun _=>false)(in_list destruct_reach))(functions guestAst)=true/\excludes_site(fun _=>false)(in_list destruct_reach)opcode=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma move_marked c args:YJ c(strlit "move_ether")args ->move_mark c=true.
Proof. destruct c;cbn[YJ move_mark];try contradiction;intros[E _];try subst;try(apply bool_decide_spec;congruence). Qed.
Lemma excluded_inside {F} mark allow root(h:state 64 F)c x:forallb(YaD mark allow)(functions guestAst)=true ->code h=Yi ->excludes_site mark allow root=true ->reached root h c x ->excludes_site mark allow c=true.
Proof.
intros Table C Ok At;induction At as[|p s q u At IH Edge];[exact Ok|exact(Yy5 mark allow Table p s q u(YN _ _ C _ _ At)Edge IH)].
Qed.
Lemma call_allowed mark allow c f args:excludes_site mark allow c=true ->YJ c f args ->allow f=true.
Proof.
destruct c;cbn[YJ excludes_site];try contradiction;intros Ok[<- _];apply andb_true_iff in Ok as[_ Ok].
- destruct o as[[? [[? [? ?]]|]]|];try exact Ok;apply andb_true_iff in Ok;exact(proj1 Ok).
- apply andb_true_iff in Ok;exact(proj1 Ok).
Qed.
Lemma no_move_inside {F}(h:state 64 F)a v f xs b ls rt c x args:code h=Yi ->reached opcode h a v ->YJ a f xs ->QJ.entry_call v f xs b ls rt ->reached b(set_locals ls(dec_clock v))c x ->YJ c(strlit "move_ether")args ->False.
Proof.
intros C At Here En In Call.
pose proof(call_allowed _ _ _ _ _(excluded_inside _ _ _ _ _ _(proj1 destruct_calls_known)C(proj2 destruct_calls_known)At)Here)as A.
pose proof(YN _ _ C _ _ At)as Cv.
pose proof(YeI move_mark(in_list destruct_reach)move_calls_table v f xs b ls rt Cv En A)as Body.
pose proof(YaR move_mark(in_list destruct_reach)move_calls_table b(set_locals ls(dec_clock v))c x Cv Body In)as No.
rewrite(move_marked c args Call)in No;discriminate No.
Qed.
Lemma leaf_alone {F} a(v:state 64 F)c x:YI8 a=true ->reached a v c x ->c=a.
Proof.
intros Leaf At;induction At as[|p s q u At IH Edge];[reflexivity|subst p].
destruct a;try discriminate Leaf;inversion Edge.
Qed.
Lemma leaf_no_call a f args:YI8 a=true ->YJ a f args ->False.
Proof. destruct a;cbn[YJ];try contradiction;intros Leaf _;discriminate Leaf. Qed.
  End QdLQ.
Module QdLR.
Import QpG.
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
Import QiD QcD QzM Qdl QI8 Qas Qb2 QdM Qmj QaF QbJ QbD Qah QaE Qgv Qpf QQ Qbu Qac Qai QJ QbR QcVU QcVW Qll QcVd QDe Qey QN Qau Qc5 Qat QG Qae.
Open Scope N_scope.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YkiX input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->lower<=clock(snd(evaluate(Yz,s))) ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yt9 s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->Ya1 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcF s ev b len \/YoH ws item b len)q) -> (forall b len,YcF s ev b len ->forall c k,YV item c k ->YU b len c k) ->YiUl s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Yz s lower.
Proof.
intros builder D start U P Site Fetch Cut(Floor&Order&Handles)Links Target Journal(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Gap:YpC log inner item).
{ intros b0 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
assert(SepRows:forall q,List.In q inner ->Yau(YcF s ev)q).
{ intros q I d sz c size A;exact(Sep q I d sz c size(or_introl A)). }
refine(YiUv s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner input ctxt s0 k root stack ev rec tail l a b lower D Site U P Floor Before After Work Ms B Target Order _ _ _).
- exact(YiV9 input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YiUy input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YiUw input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
Qed.
End QdLR.
Module QFk.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QajO QfV QT QU Qtt QQ Qac Qab Qaj Qaf QJ Qbj QN Qc5 Qa2a Qae Qby Qak QajP Qad.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qagp QT QDz QU QbMv Q6h QaE QaM QQ Qba Qac QdF Qaj Q2T Qaf Qaq QJ QbK QY QN Qc5 Qaz Qbz Qak.
Import QblN QbMt QajR Qby Qae Qad QcK Qf2.
Import alignment.
Import Qab QPD QcVb QVM QJE QcP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjr QblL QblM QzM Qbg4 QTg QyT QbZh QD8 QbZ Q06 QWt QblO QDl QEU Qas QT QDz QU Qan Qah Qtt QmG QaE Qf8 QQ QbF Qba Qf2 QtJ Qnz Qac Qai Qaf QJ QbR Qll QP0 QcVc Qnu QY QN Qc5 QG QlS QcJ2 Qaz Qbz Qae Qak QFq QbMu Q1B QG2 QHj QdF QcK Qoj QD3 Qf1 QFj.
Open Scope N_scope.
Import QAL Q06 QEp QhE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Section Any.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition receiver_add:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add") [panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit") [Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")] (Seq(Y7f(strlit "r")) (Seq receiver_add(Seq(YdbT(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)], (Yh guestFn_u256_add,fields)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma callee_no_point {F}(s:state 64 F)f args b ls rt u:code s=Yi ->in_list move_reach f=true ->QJ.entry_call s f args b ls rt ->reached b(set_locals ls(dec_clock s))commit_receiver u ->False.
Proof.
intros C A En R;pose proof(Qav.YeI _ _ receiver_point_table s f args b ls rt C En A)as X.
pose proof(Qav.YaR _ _ receiver_point_table b(set_locals ls(dec_clock s))commit_receiver u C X R)as Y;vm_compute in Y;discriminate Y.
Qed.
Lemma part_no_point {F}p(s:state 64 F)u:code s=Yi ->Qav.excludes_site receiver_point(in_list move_reach)p=true ->reached p s commit_receiver u ->False.
Proof. intros C X R;pose proof(Qav.YaR _ _ receiver_point_table p s commit_receiver u C X R)as Y;vm_compute in Y;discriminate Y. Qed.
Theorem receiver_ready_any {F}(s w:state 64 F)(R:state 64 F->Prop): (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) -> (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->mapped s ->R s -> (forall ls rt last v,QJ.entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->reached receiver_balance_suffix s commit_receiver w ->R w.
Proof.
intros Same GetHeap Carry Map Ready Read Way.
unfold receiver_balance_suffix at 1 in Way.
destruct(step_call _ _ _ _ _ _ receiver_point commit_receiver w eq_refl eq_refl Way)as[(b&ls&rt&En&In)|(b&ls&shape&value&loaded&En&ReadRun&Shape&Ret&AtTail)].
{ exfalso;refine(callee_no_point _ _ _ _ _ _ _ _ _ En In);[exact(proj1 Map)|vm_compute;reflexivity]. }
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Map)En)as Id;change(b=getter)in Id;subst b.
assert(ToCopy:reached receiver_balance_suffix s _ _)by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
lazymatch type of ToCopy with reached _ _ _ ?pre=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ En ReadRun)).
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(step_seq _ _ _ receiver_point commit_receiver w eq_refl eq_refl AtTail)as[In|(copied&Copy&Later)].
{ exfalso;refine(part_no_point _ _ _ _ _ In);[exact(proj1 Mb)|vm_compute;reflexivity]. }
destruct(YdbW before copied(strlit "r")hp Mb Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ ToCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(step_seq _ _ _ receiver_point commit_receiver w eq_refl eq_refl Later)as[In|(sum&Add&Rest)].
{ exfalso;refine(part_no_point _ _ _ _ _ In);[exact(YN _ _(proj1 Map)_ _ AtAdd)|vm_compute;reflexivity]. }
destruct(Ydh copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YN _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@Yt3 F 8(strlit "u256_add")eq_refl vals fn ls' sh L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yx sum=Yx copied).
{ change(Yx(Yj sum)=Yx copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUD copied sum(strlit "nb")(strlit "u256_add")_ _ _ _ ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(step_seq _ _ _ receiver_point commit_receiver w eq_refl eq_refl Rest)as[In|(updated&Write&CommitTail)].
{ exfalso;refine(part_no_point _ _ _ _ _ In);[exact(YN _ _(proj1 Map)_ _(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add)))|vm_compute;reflexivity]. }
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yy)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(YdbY sum updated(strlit "r")hp word SumPtr Bound Width Room Write)as(Globals&Older).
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
{ intros a High;rewrite(YdbU sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yy);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map ToCopy) (YI _ _ _ _ Write(YI _ _ _ _ Add(YI _ _ _ _ Copy(path_mapped _ _ _ _ Map ToCopy))))Live Frame HighFrame);intros name Diff;rewrite Names,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(step_seq _ _ _ receiver_point commit_receiver w eq_refl eq_refl CommitTail)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1&s1&E&More)];[exact Updated|exfalso].
unfold commit_receiver in E;inversion E;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>refine(callee_no_point _ _ _ _ _ _ _ _ _ H More);[exact(YN _ _(proj1 Map)_ _ AtCommit)|vm_compute;reflexivity]end.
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
Local Example receiver_getter_site:YJ receiver_balance_suffix getting recipient_args.
Proof. split;reflexivity. Qed.
Lemma move_to_receiver {F}(en v:state 64 F):code en=Yi ->reached move en commit_receiver v ->exists s,reached move en receiver_balance_suffix s/\reached receiver_balance_suffix s commit_receiver v.
Proof.
intros C R.
assert(Go:forall p s,reached move en p s ->reached p s commit_receiver v -> (match p with|Seq a b=>Qav.excludes_site receiver_point(in_list move_reach)a=true/\(forall m,reached move en b m ->reached b m commit_receiver v ->exists s,reached move en receiver_balance_suffix s/\reached receiver_balance_suffix s commit_receiver v) |DecCall _ _ f _ b=>in_list move_reach f=true/\(forall m,reached move en b m ->reached b m commit_receiver v ->exists s,reached move en receiver_balance_suffix s/\reached receiver_balance_suffix s commit_receiver v) |_=>False end) ->exists s,reached move en receiver_balance_suffix s/\reached receiver_balance_suffix s commit_receiver v).
{ intros p s At Later Shape;pose proof(YN _ _ C _ _ At)as Cs;destruct p;try contradiction Shape;destruct Shape as[Ok Next].
- destruct(step_seq _ _ _ receiver_point commit_receiver v eq_refl eq_refl Later)as[In|(m&Run&In)].
+exfalso;exact(part_no_point _ _ _ Cs Ok In).
+exact(Next m(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Run))In).
- destruct(step_call _ _ _ _ _ _ receiver_point commit_receiver v eq_refl eq_refl Later)as[(bb&lsb&rtb&En&In)|(bb&lsb&rtb&valb&mb&En&Run&Sh&Rt&In)].
+exfalso;exact(callee_no_point _ _ _ _ _ _ _ Cs Ok En In).
+exact(Next _(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Run Sh Rt))In). }
refine(Go _ _(reached_root move en)R _);clear R;split;[vm_compute;reflexivity|intros s At R].
repeat(first[exists s;split;[exact At|exact R]|refine(Go _ _ At R _);split;[vm_compute;reflexivity|clear R At s;intros s At R]]).
Qed.
Theorem transfer_commits_any {F}(en:state 64 F)(R:state 64 F->Prop):mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) -> (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) -> (forall p args,YJ p getting args ->YcR move en R p getting args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->forall e,reached move en commit e ->R e.
Proof.
intros M Init Same Heap Carry Read Commit e At.
assert(Pre:forall site x,reached move en site x ->YQc site=true ->R x).
{ intros site x0 Vis Mk;refine(YdbM en x0 site R M Init Same _ _ Vis Mk).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ydbq en pre R M Init Same Read At)as Before.
destruct(Ydbr en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 QAL.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 QAL.move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yftd u y h v Mx Ptr Al Max Body)as Frame.
destruct(Y9k u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,2952790016<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 QAL.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 QAL.move_writer_decls))L)as ->.
exact(Commit _ y v(Ybz _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
destruct(YmO[strlit "modify_state_commit"]commit_mark(in_list move_reach)move_through_table move en commit e(proj1 M)move_through At commit_marked)as(f&c&v&args&b&ls&rt&Nm&Ac&Here&Enter&In).
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
pose proof(Qca.entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ Ac)Enter)as Id;change(b=commit)in Id;subst b.
pose proof(YjP2(set_locals ls(dec_clock v))e(YN _ _(proj1 M)_ _ Ac)In)as ->.
apply(Same v(set_locals ls(dec_clock v))eq_refl eq_refl eq_refl).
assert(NotOther:other_point c=false).
{ pose proof(Qav.YaR _ _ other_point_table move en c v(proj1 M)other_point_move Ac)as X;exact X. }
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
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem transfer_destroys_any input ctxt initial k ws item L en lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Ya1 start ws ->YpC log L item ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ycv bs sender \/YgS en bs tx msg fence first sender) -> (Ycv bs recipient \/YgS en bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->cheap_destroys move en.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Late Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Ycb en x bs tx msg fence first).
assert(Range:forall addr,Ycv bs addr ->Ynu tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(All:forall e,reached move en commit e ->P e).
{
apply(transfer_commits_any en P M(conj(conj Initial(Yjc en bs tx))(conj Live(fun X V=>V))));[| | | |].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Ych en x y bs tx Snap(YUY x y bs tx(f_equal fst Same)Domain Byte))].
apply(YTY bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yd0 x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(Yrx x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ych en x y bs tx Snap(Y1A x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yn in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yv4 x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(late_reached _ _ _ _ _ Late Seen _ _ Run)as Time.
pose proof(Yd0 x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya0 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ycv bs key \/YgS z bs tx msg fence first key)).
{ destruct(YLI en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycb z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YP6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(YZ4 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(YhsA input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\Yfv z bs key \/Yfp z tx 8 20 key/\Yfp z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yet z bs tx key).
{ destruct Sep as[Small|Hi];[exact(QWt.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(Ygo z bs tx key Ix Look).
- right;exact(Y2g z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ych en z y bs tx(Yej en x z bs tx eq_refl Snap) (YVO input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(Y8H input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb D(fun p u=>YiV5 input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(Ym2 en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(Ycv bs key \/YgS u bs tx msg fence first key)).
{ destruct(YId en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(YmF en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(YmF en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:Ynu tx key \/YgS u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(YgyI u last bs pl rows n bo arr tx log builder msg fence first rv key(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Yk9 u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiV4 bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Ych en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhg u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))). }
refine(cheap_through[strlit "modify_state_commit"](no_destroy move_reach)move en move_destroy_table move_destroy_root(proj1 M)_).
intros f c x args b ls rt N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qca.entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ Ac)En)as Id;change(b=commit)in Id;subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as Seen.
set(u:=set_locals ls(dec_clock x))in*.
destruct(All u Seen)as((Old&_) &Ready&Word).
pose proof(Ym2 en u move commit(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(Ycv bs key \/YgS u bs tx msg fence first key)).
{ destruct(YId en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(YmF en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(YmF en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
destruct Old as(Rows&Placed&Cache).
destruct(Yk9 u ws bs item(proj1 Cache)Placed)as(Base&Span).
exact(commit_cheap_destroys start u bs pl rows n bo arr tx log buf address msg fence first lo L ws item kb key Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span Gap Order High After Ready K Rows Cache A Read).
Qed.
End Any.
End QFk.
Module QdLS.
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
Import QBo QiD QzM Qzv QFg QE4 Qdl QbZ Qh0 QfK QeA Qas QT Qag QU Qaw Qan QaF QaW Qah Qa6 QmG QaE QvZ Qcd Qbd QQ Qba Qac Qai Qdf Qaf Qsi QJ QbR Qaj Qll QDe QEp QY QN Qc5 SiteTracker QG Qaz Qbz.
Import QCp Qab QAC QpG Qqv QpI Qdx Qaq QbF Qf1 QAL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics.
Import extra.
Import QFk QhE.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem move_entry_destroys_any input ctxt s0 k sys ws item items address lo kb lower en bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys move en ->Ya1 start ws ->YpC log items item ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycp bs tx msg fence first en sender ->Ycv bs recipient ->Step en ->cheap_destroys move en.
Proof.
intros D start main builder Step Sys Site Work Gap U P Cut Live Journal Sender Recipient SR RR Old.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(transfer_destroys_any input ctxt s0 k ws item items en lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Pro Work Gap AfterKey Old Live U P Cut Sponge Sender Recipient(YBn _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem destruct_call_destroys_any input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in Ya1 boot ws ->YpC log items item ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt,reached Yz s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "move_ether")args ->Step x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->late_run lower body(set_locals ls(dec_clock x)) ->cheap_destroys body(set_locals ls(dec_clock x)).
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt Hit Eq At Here Old En Late.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yd0 s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgoF input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")YdE opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Late with late_run _ _ ?st=>set(y:=st)in*end.
exact(move_entry_destroys_any input ctxt initial k s ws item items address lo kb lower y bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Work Gap U P Late(Yd0 x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgB x y bs tx msg fence first key(Ya0 x y bs tx msg fence first eq_refl)SR)RR(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
End QdLS.
Module Qv9.
Import QpG.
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
Import QiD QcD QzM Qdl QI8 Qas Qb2 QdM Qmj QaF QbJ QbD Qgv Qpf Qac Qai QJ QbR QcVU QcVW Qll QcVd QDe Qey QN Qau Qc5 Qat QG Qae.
Import Qab QpG QCS QpI Qdx QaV Qaq QbF SiteTracker QQ Qah QT QaE.
Import Qbf QAC QMm QbVI Qcu Qap Qcf Qbo Qzp Qbu QdF Qaj QcK Qqv Qf1 QAL QDO QdLP.
Open Scope N_scope.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Theorem destruct_destroys_any input ctxt s0 k(s h:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yt9 s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->Ya1 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcF s ev b len \/YoH ws item b len)q) -> (forall b len,YcF s ev b len ->forall c k,YV item c k ->YU b len c k) -> @Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner s ->reached Yz s opcode h ->Yj h=Yj s ->cheap_destroys opcode h.
Proof.
intros builder D start U P Site Fetch Late0 Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache Seed Hit Eq.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(destruct(evaluate(Yz,s))as[o0 z0]eqn:E0;exact(Late0 _ _ E0)).
pose proof(late_reached _ _ _ _ _ Late0 Hit)as Late.
pose proof(YkiX input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo D U P Site Fetch Cut Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache)as Writers.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof Handler as(Floor&Order&Handles).
pose proof Fields as(rt0&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f0&low&a0&b0& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&FieldsR&Linked) &_).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
assert(B:Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj FieldsR Linked))).
assert(Gap:YpC log inner item).
{ intros b1 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b1 len(or_intror(or_intror Cell))Seg)as Away;unfold YU in*;tauto. }
assert(Fr:YH ev)by exact(proj1(proj1(YaK _ _ _ Nest))).
set(Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner)in*.
pose proof(@YDS HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Keep.
pose proof(@YTY HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Move.
fold Step in Keep,Move.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Startup)).
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw L))Ev). }
assert(Same:forall x z:S,mapped x ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Step x ->Step z).
{ intros x z Mx G Dm Be0;apply(Move x z);refine(conj(f_equal snd G)(conj Dm(conj Be0 _)));intros;now rewrite(f_equal fst G:memory z=memory x). }
assert(Atom:forall q x o z,YI8 q=true ->lreach opcode h q x ->evaluate(q,x)=(o,z) ->YaX o ->lower<=clock z ->Step x ->Step z).
{ intros q x o z Check L Bd Fl _;exact(Move x z(YgQI h x z ev q o(proj1 Mh)(Active q x L)Fr Check L Bd Fl)). }
assert(Calls:forall q f xs u b1 ls rt o z,Yzv f=true ->lreach opcode h q u ->YJ q f xs ->QJ.entry_call u f xs b1 ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b1,call)=(o,z) ->Yah o ->lower<=clock z ->Step call ->Step z).
{ intros site f args x body ls rt o z Check L Here En call Bd Fl Lz Pc.
pose proof(Y8 _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
assert(Px:Step x)by(exact(Keep call x eq_refl Pc)).
unfold Yzv in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Bd)as Eq1.
destruct(evaluate_invariants _ _ _ _ Bd)as(D1&_&B1&_).
refine(Move x z(conj(f_equal snd Eq1)(conj D1(conj B1 _)))Px);intros;now rewrite(f_equal fst Eq1:memory z=memory x).
+exact(Move x z(YU0 x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Bd Fl)Px).
+apply bool_decide_spec in Mask;subst f.
exact(Move x z(YSx x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Bd Fl)Px).
+apply Ync in W.
pose proof((proj1(List.forallb_forall _ _))YgQJ f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Bd Fl)as(v& ->).
exact(proj1(Writers h site f args x body ls rt v z Hit Eq W L Here Px En Bd Lz)). }
pose proof(Keep s h Eq Seed)as Ph.
refine(destruct_through h(proj1 Mh)_);intros x args b1 ls rt c Ac Here En.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
assert(Lx:lower<=clock x).
{ destruct(evaluate(c,x))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);pose proof(late_reached _ _ _ _ _ Late Ac _ _ Ex);lia. }
destruct(YiOy opcode h Step lower YI8 Yzv Mh Same Atom Calls c x destruct_checked Ph Ac Lx)as[(L&_&Px)|[(a&v&Leaf&_&_&_&In)|(a&v&f&xs&b2&ls2&rt2&_&Lex&Here2&En2&_&_&In)]].
- exact(destruct_call_destroys_any input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a0 b0 lower D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal h c args x b1 ls rt Hit Eq L Here Px En(late_reached _ _ _ _ _ Late Inside)).
- rewrite(leaf_alone a v c x Leaf In)in Here;destruct(leaf_no_call a _ args Leaf Here).
- destruct(no_move_inside h a v f xs b2 ls2 rt2 c x args(proj1 Mh)(Y8 _ _ _ _ Lex)Here2 En2 In Here).
Qed.
End Qv9.
Module QvX.
Import QpG.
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
Import Qp2 Qdl QbZ Qas QhH QdM Qmj QaF Qa3 Qap QbJ QaG QbD Qah Qbp QaP QQ QaH Qbu Qhb QhV Qai QoY QJ Qab Qaj Qd3 Qqv Qll QrK QrJ QrB QrO QhK QgQ Qk4 QfI QfJ Qfb QaR QN QG QkK Qm4 Qgv Qi4 QjV QT QaJ QuQ QrQ Qcp QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Theorem destruct_round input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->reached Yz s opcode h ->Yj h=Yj s ->cheap_destroys opcode h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Fetch Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(Yta x s bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as Log.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
assert(Os:Yu7 s).
{ exact(YEJ x s Begin Order). }
assert(Fields:Yt9 s ev rec).
{ exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first,aa,ak.
split;[exact(conj Nest(conj(conj X(conj Res(fun _ _=>eq_refl)))(conj Ls(proj2(proj2 Layout)))))|].
exact(conj Ta(conj Indexed(conj Jn(conj Log(proj1(Yi27 s ev rec tail l Os Ca X)))))). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(_&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
refine(destruct_destroys_any input ctxt s0 k s h ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)D U Prior Site Fetch Late Layout(proj2(proj2(proj2 Ls)))Ta Jn Fields Before After Ca Nest X Ptr Buf Res Log Work Loc _ _(conj Rows Place)Hit Eq).
- intros q I d size b len[Pkt|Part]Seg.
+apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+exact(Sep q I d size b len(or_intror Part)Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt].
Qed.
End QvX.
Module QuX.
Import BBCopy QaI.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas Qdv FrameIterationWork Qa3 QaP QQ QaH Qai Qb4 QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qim Qi4 QcG QbL QaR QN QG Qa2 Qcp.
Import QpX Qn4 QcJ QfI Qik Qn8 Qah QgZ QeD Qbp Qac QT Qq6 Qcj QhO.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QbJ QdH Qcs QjX QaX QhD Qcp Qjc QcG Qke QcJ Qug Qh4 Qrs Qik QoU QhO Qqc Qp7 Qp5 Qp6 QaI.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qcj Qiq Qkh QfW Qfp Ql5 QfY Qa2 QoP Qb4 Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab Qng Qaw Qah QQ Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
Import Qsu Qrn Qrt Qrk Qjo Qqg QeD.
Import panSem.
Import QtX Qb6 QjV QkQ Qcl Qcn QcR Qej Qcy Qah QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition YkiY(start s:T)(cut:N):Prop:=exists bs pl rows n bo arr tx log buf msg fence first floor owns(Live:T->Prop),YbW bs tx log bo arr floor/\ (forall x,Qbp.driver_prefix s x ->Yam Yap x=true ->cut<=clock x ->live_history Live s x/\Live x) /\ (forall x,live_history Live s x ->Yam Yap x=true ->cut<=clock x ->YhM start s bs pl rows n bo arr tx log buf msg fence first Live x) /\ (forall x,live_history Live s x ->Yam Yap x=true ->cut<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) /\ Yjv s msg owns/\(forall x,Live x ->Y7 x bs tx msg fence first owns).
Theorem YkiZ input ctxt s0 k c(s:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start c ->YB QG.entry_call start c ->YbI start c ->Ypb start c ->reached QG.entry_call start driver s ->c+1<=clock s ->~Yl3 s ->Yrj s c ->YkiY start s(c+1).
Proof.
intros D start U P Seeds Heads At Low Open Meter.
destruct(Heads s At Low Open)as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&Facts).
cbv zeta in Facts.
destruct Facts as(H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&Nib&Under&SubR&Init& (sel&Cover&ClearSel&Incl&Sizes)).
assert(Balance:YBj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns s(c)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(YQP input ctxt s0 k(c)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns driver s a u op D U P H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(YXc s(c) (fun s:state 64 HostMemory.HostMemory=>(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav s) /\Ycs s)Meter)as Fuel.
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _(conj Code(YQ _ _ _ D):mapped start)At)as Mapped0.
assert(Handlers:YLP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start s(c)).
{ refine(YDX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start s(c)Mapped0(YDZ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)stop D(conj Code(YQ _ _ _ D))At eq_refl SubR H17 H8 H9(YDY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)D(conj Code(YQ _ _ _ D))At U P(YDW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)stop D Under U P Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(Yj1o bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns sel input ctxt s0 k s(c)D U P Seeds Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18(fun _=>H19)Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Dispatch&Inputs&Restore).
destruct(Ycd _ _ _ U P)as(Uz&Pz).
assert(Keep:forall x,Qbp.driver_prefix s x ->Yam Yap x=true ->c+1<=clock x ->live_history(fun x:state 64 HostMemory.HostMemory=>(YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav x) /\Ycs x)s x/\(fun x:state 64 HostMemory.HostMemory=>(YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav x) /\Ycs x)x).
{ intros x0 Px Ox Tx.
refine(Yj1n bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns input ctxt s0 k s(c+1)D Uz Pz(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _(fun _=>H19)_ _ Nib Under SubR Init _ _ x0 Px Ox Tx).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(Yms _ _ _ _ O)Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(Yms _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr&St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(Yms _ _ _ _ O)La ep Epi ltac:(lia)). }
destruct(Yj47 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s c D U P Seeds Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 Balance(fun _=>H19)Fuel Dispatch)as(Active&Every).
exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first,floor,owns, (fun x:state 64 HostMemory.HostMemory=>(YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav x) /\Ycs x).
split;[exact H8|split;[exact Keep|split;[exact Active|split;[exact Every|split;[exact H11|]]]]].
intros x((H&_) &_);exact(proj1 H).
Qed.
  Theorem Ykia:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall s,reached QG.entry_call start driver s ->2<=clock s ->~Yl3 s ->YkiY start s 2).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros head At Time Open.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((_&_&Later) &Late) &_).
destruct(Late(N.le_0_l _))as((Seeds&_) &Replay).
destruct Replay as(_&_&Heads&_).
exact(YkiZ input ctxt s0 k(0+1)head D U1 P1 Seeds Heads At Time Open(Y0o input ctxt s0 k(0+1)D U1 P1 Seeds Heads Later head At Time Open)).
Qed.
  Lemma Ykib(start head x:T):YkiY start head 2 ->Qbp.driver_prefix head x ->Yam Yap x=true ->2<=clock x ->exists bs pl rows n bo arr tx log buf msg fence first floor,YkL start x bs pl rows n bo arr tx log buf msg fence first floor/\ forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&owns&Live&Bounds&Past&Paid&Chains&Query&Tables)Pre On Time.
destruct(Past x Pre On Time)as(Hist&Here).
destruct(Paid x Hist On Time)as((Bank&Keys) &Packet& (Targets&_) &Journal).
exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first,floor;split.
- exact(conj Bounds(conj Bank(conj Keys(conj Packet(conj(Journal Pre Here x eq_refl)(Chains x Hist On Time)))))).
- intros ev rec tail Chain;destruct(classic(YtC x ev rec tail))as[Saved|Missing].
+exact(Yuz x bs tx msg fence first ev rec tail Chain Keys Saved).
+exact(YuM head x bs tx msg fence first ev owns Query(Tables x Here) (YuQ head bs msg x ev rec tail Targets Chain Missing)).
Qed.
Theorem YmJ:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall head x,reached QG.entry_call start driver head ->~Yl3 head ->Qbp.driver_prefix head x ->Yam Yap x=true ->2<=clock x ->exists bs pl rows n bo arr tx log buf msg fence first floor,YkL start x bs pl rows n bo arr tx log buf msg fence first floor/\ forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev).
Proof.
refine(Ya8 _ _ _ Ykia).
intros input ctxt s0 k Heads;cbv zeta;intros head x At Open Pre On Time.
pose proof(Yas _ _ _ _(Qcj.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
exact(Ykib _ head x(Heads head At ltac:(lia)Open)Pre On Time).
Qed.
End QuX.
Module QdLT.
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
Import QblL QbfU Qdl Q06 Qas QT QU QQ QbF QJ Qab QlZ QoQ Qnu QN QG.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK Qoj QD3 Qf1.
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
Import QT QaM QQ Qab QJ Qby QN.
Import QTg QU QFj QAL.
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
  Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Definition account_reach:=Eval vm_compute in YjQ commit++(strlit "modify_state_commit"::YjQ(Yh guestFn_create_ether)).
Local Example commit_point_table:forallb(Qav.YaD writer_point(in_list account_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma finish_tail:writer_tail(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1&s1&E&Later)];[apply changed_copy_refl|exfalso].
pose proof(Qav.YaR _ _ commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>exact(Qca.entry_body _ _ _ _ _ _(proj1 M)H)end);subst.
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
pose proof(Qav.YeI _ _ commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(Qav.YaR _ _ commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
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
refine(changed_copy_trans hp s m2 u C3(finish_tail F m2 u hp(YI _ _ _ _ Run2 Mx)_ Room _ I2)).
+unfold Ya;rewrite(copy_pointer _ _ _ C3);exact Ptr.
+destruct Shape as(A1&B1&D1);split;[|split];intros w V;[rewrite(copy_amount _ _ _ C3)in V;exact(A1 w V)|rewrite(copy_hash _ _ _ C3)in V;exact(B1 w V)|rewrite(copy_names _ _ _ C3)in V;exact(D1 w V)].
Qed.
  Definition nonce_rest:prog 64:=Seq(Store(field 0)(Op asm.Add[panLang.Load One(field 0);Const(n2w 1)]))(Seq writer_commit finish).
Example nonce_through:forallb(YqG[strlit "modify_state_commit"]YiV(no_destroy account_reach))(functions guestAst)=true/\ Qav.excludes_site YiV(no_destroy account_reach)(writer_body nonce_rest)=true/\ forallb(Qav.YaD other_commit(in_list account_reach))(functions guestAst)=true/\ Qav.excludes_site other_commit(in_list account_reach)(writer_body nonce_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition nonce_pinned_destroys cacheTag:=indexed_writer_destroys cacheTag nonce_rest account_reach(fun _=>false)nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through))).
Example nonce_body:Yh guestFn_increment_nonce=writer_body nonce_rest.
Proof. reflexivity. Qed.
Definition balance_rest:prog 64:=Seq(Store(field 8)(Var Local(strlit "amount")))(Seq writer_commit finish).
Definition create_rest:prog 64:=DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish)).
Example create_through:forallb(YqG[strlit "modify_state_commit"]YiV(no_destroy account_reach))(functions guestAst)=true/\ Qav.excludes_site YiV(no_destroy account_reach)(writer_body create_rest)=true/\ forallb(Qav.YaD other_commit(in_list account_reach))(functions guestAst)=true/\ Qav.excludes_site other_commit(in_list account_reach)(writer_body create_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example create_body:Yh guestFn_create_ether=writer_body create_rest.
Proof. reflexivity. Qed.
Definition code_rest:prog 64:=Seq(Store(field 48)(Var Local(strlit "h")))(Seq writer_commit finish).
Example code_through:forallb(YqG[strlit "modify_state_commit"]YiV(no_destroy account_reach))(functions guestAst)=true/\ Qav.excludes_site YiV(no_destroy account_reach)(writer_body code_rest)=true/\ forallb(Qav.YaD other_commit(in_list account_reach))(functions guestAst)=true/\ Qav.excludes_site other_commit(in_list account_reach)(writer_body code_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition cleared_rest:prog 64:=Seq(Store(field 0)(Const(n2w 0)))(Seq(Store(field 48)(Var Global(strlit "empty_code_hash")))(Seq writer_commit finish)).
Example cleared_through:forallb(YqG[strlit "modify_state_commit"]YiV(no_destroy account_reach))(functions guestAst)=true/\ Qav.excludes_site YiV(no_destroy account_reach)(writer_body cleared_rest)=true/\ forallb(Qav.YaD other_commit(in_list account_reach))(functions guestAst)=true/\ Qav.excludes_site other_commit(in_list account_reach)(writer_body cleared_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QdLT.
Module QdLU.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QbF QJ Qab QlZ QoQ QN.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QAL QFj QhE.
Import SiteTracker QN Qcs.
Open Scope N_scope.
Import lemmas.
Import Qab.
Open Scope N_scope.
Import QdLM.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Import QdLN.
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
  End QdLU.
Module QdLV.
Import Qra.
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
Import Qup Qbjn Qas QZ QT QU Qwr QQ QJ Qab QlZ QcWk QcTm QcQa Qfb QY QN QJl Qby QkF QiM Qat.
Import words alignment.
Import QbMH Q5C QbMJ QbC Qab QJl Qae QcQb QZ QT QU Qcs Qap QQ QJ QcQl QcQa QY QN Qby Qad QcWg QcWh QcWj QcWl QcTm Qfb Qas.
Import SourceAllocation.
Import SourceSemantics.
Import Qag Qcf6 QSs Qbd QHj QG2 QaW Qav Qoj Qbjn Qdl Qf1 QFj QhE QdLT QDO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
  Local Abbreviation root:=(Yh guestFn_set_code).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation guard_step:=(If YWS YFy panLang.Skip).
Local Abbreviation account_step:=(writer_body code_rest).
  Section Middle.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yj y=Yj x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached YiK s(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Lemma setter_middle u:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(guard_step,s)=(None,u) ->P s ->P u.
Proof.
intros Ts Hash Code Len Test Ps.
pose proof(reached_root YiK s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run guard_step account_step s))as Guard.
destruct(YrC _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached YiK s YFy s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run YWS YFy panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(YfrZ s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YI _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(reached_trans _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm G(fun a0 A0=>Hi a0 ltac:(change(scratchStart<=w2n a0)in A0;lia))Ps)Ev).
Qed.
End Middle.
  Definition updates_mark(p:prog 64):bool:=Yj2 p YiK.
Definition code_reach:=Eval vm_compute in YjQ root.
Example updates_shape:YiK=Seq guard_step account_step.
Proof. reflexivity. Qed.
Example code_cut_checked:forallb(cut_entry updates_mark YiV(cut_before code_reach))(functions guestAst)=true/\ YfA updates_mark YiV(cut_before code_reach)root=true/\ YfA updates_mark YiV(cut_before code_reach)(Yh guestFn_destroy_storage)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example code_selected:Ye1 updates_mark root=[YiK;YiK].
Proof. vm_compute;reflexivity. Qed.
Example updates_separate:forallb(YaD updates_mark(in_list code_reach))(functions guestAst)=true/\ forallb(fun f=>membc f code_reach)(Qca.callees root)=true/\ forallb(fun g=>forallb(fun f=>membc f code_reach)(Qca.callees(Qca.bodyof g)))code_reach=true/\ forallb(separated updates_mark(in_list code_reach))(Qca.subs root)=true/\ forallb(fun g=>forallb(separated updates_mark(in_list code_reach))(Qca.subs(Qca.bodyof g)))code_reach=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example updates_marked:updates_mark YiK=true.
Proof. vm_compute;reflexivity. Qed.
Example YkTa:forallb(YaD YiV(cut_before code_reach))(functions guestAst)=true/\excludes_site YiV(cut_before code_reach)guard_step=true.
Proof. vm_compute;split;reflexivity. Qed.
Example code_hash_checked:forallb(fun d=>negb(cut_before code_reach(fst d))||keeps_key(strlit "empty_code_hash")(cut_before code_reach)(fst(snd(snd d))))(functions guestAst)=true/\keeps_key(strlit "empty_code_hash")(cut_before code_reach)guard_step=true.
Proof. vm_compute;split;reflexivity. Qed.
Example route_marks:YiV(Seq guard_step account_step)=false/\YiV(Yh guestFn_destroy_storage)=true.
Proof. vm_compute;split;reflexivity. Qed.
Section TrackCache.
Context(cacheTag:YfQ).
End TrackCache.
End QdLV.
Module QdLW.
Import Qra.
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
Import Qup Qbjn Qas QT Qwr QJ Qab QlZ QcWk QcTm QcQa Qfb QN QJl Qby QkF QiM Qat.
Import words alignment.
Import QbMH Q5C Qtb QbMJ Qaf Qab QJl QcQb Qaz QT Qcs Qap QJ QcQa QN Qby QcWg QcWh QcWj QcWl QcTm Qfb Qas.
Import SourceAllocation.
Import SourceSemantics.
Import Qag QSs QHj QG2 Qav Qoj Qbjn Qdl QcK QFj QhE QdLT Qra Qas QT QJ Qfb Qsv QN Qby QkF QiM Qat.
Import Qbh4 QiV SiteTracker Qaq Qcs Qap QcTm.
Import QAL QdLM QdLN QdLU QdLV.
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
Example updates_inside:excludes_site updates_mark(in_list code_reach)(If YWS YFy panLang.Skip)=true/\excludes_site updates_mark(in_list code_reach)(writer_body code_rest)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition after_alloc:prog 64:=match setter with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition after_hash:prog 64:=match after_alloc with Seq _ b=>b|_=>panLang.Skip end.
Example updates_later:updates_mark setter=false/\updates_mark after_alloc=false/\updates_mark after_hash=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma setter_shaped {F}(e u:state 64 F):code e=Yi ->FLOOKUP(locals e)(strlit "amount")=None -> (forall v,FLOOKUP(globals e)(strlit "empty_code_hash")=Some v ->shape_of v=One) ->reached setter e YiK u ->amount_shaped u.
Proof.
intros C NoAmount Hash R.
pose proof(Yaf _ _(proj1 hash_name_kept)setter e _ u C(proj2 hash_name_kept)R)as(_&Keep).
destruct(step_call _ _ _ _ _ e updates_mark _ u(proj1 updates_later)updates_marked R)as[(b&ls&rt&En&In)|(b&ls&rt&hv&m&En&Run&Sh&_&R1)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b _ _ _ _ _ updates_marked In);[exact C|].
refine(YeI _ _(proj1 updates_separate)e _ _ _ _ _ C En _);vm_compute;reflexivity. }
pose proof(run_code _ _ _ _ Run C)as Cm.
destruct(down_seq updates_mark _(proj1 updates_separate)_ _ _ _ u R1 ltac:(exact Cm)(proj1(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(m2&Hashed&R2&_).
assert(C2:code m2=Yi)by(exact(run_code _ _ _ _ Hashed Cm)).
destruct(down_call updates_mark _(proj1 updates_separate)_ _ _ _ _ _ _ u R2 C2(proj2(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(ev&m3&R3&C3&_).
match type of R3 with reached _ ?st _ _=>assert(u=st)as Same end.
{ destruct(reached_step _ _ _ _ R3)as[[_ E]|(p1&s1&E&Later)];[exact E|exfalso].
change(child_run(Seq(If YWS YFy panLang.Skip)(writer_body code_rest))(set_var(strlit "eq")ev(set_locals(locals m2)m3))p1 s1)in E.
inversion E;subst.
- refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ _(proj1 updates_inside)updates_marked Later);exact C3.
- match goal with H:evaluate(_,_)=(None,s1) |-_=>pose proof(run_code _ _ _ _ H C3)as C4 end.
exact(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ C4(proj2 updates_inside)updates_marked Later). }
assert(L1:FLOOKUP(locals m2)(strlit "amount")=None/\FLOOKUP(locals m2)(strlit "h")=Some hv).
{ match type of Hashed with evaluate(?q,?st)=_=>pose proof(Yl4(strlit "amount")q eq_refl _ _ _ Hashed Logic.I)as A1;pose proof(Yl4(strlit "h")q eq_refl _ _ _ Hashed Logic.I)as A2 end.
rewrite A1,A2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact NoAmount|reflexivity]. }
split;[|split].
- intros v V;rewrite Same in V;cbn[set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(FLOOKUP(locals m2)(strlit "amount")=Some v)in V;rewrite(proj1 L1)in V;discriminate V.
- intros v V;rewrite Same in V;cbn[set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(FLOOKUP(locals m2)(strlit "h")=Some v)in V;rewrite(proj2 L1)in V;injection V as<-;exact Sh.
- intros v V;rewrite Keep in V;exact(Hash v V).
Qed.
  Definition setter_mark(p:prog 64):bool:=Yj2 p setter.
Definition no_setter f:=in_list finish_family f&&negb(bool_decide(f=strlit "create_finish")||bool_decide(f=strlit "set_code")).
Lemma excluded_inside {F} mark allow root(h:state 64 F)c x:forallb(YaD mark allow)(functions guestAst)=true ->code h=Yi ->excludes_site mark allow root=true ->reached root h c x ->excludes_site mark allow c=true.
Proof.
intros Table C Ok At;induction At as[|p s q u At IH Edge];[exact Ok|exact(Yy5 mark allow Table p s q u(YN _ _ C _ _ At)Edge IH)].
Qed.
Lemma call_allowed mark allow c f args:excludes_site mark allow c=true ->YJ c f args ->allow f=true.
Proof.
destruct c;cbn[YJ excludes_site];try contradiction;intros Ok[<- _];apply andb_true_iff in Ok as[_ Ok].
- destruct o as[[? [[? [? ?]]|]]|];try exact Ok;apply andb_true_iff in Ok;exact(proj1 Ok).
- apply andb_true_iff in Ok;exact(proj1 Ok).
Qed.
Section TrackCache.
Context(cacheTag:YfQ).
End TrackCache.
End QdLW.
Module QdLX.
Import Qra.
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
Import Qup Qas QT Qwr QJ Qab QlZ QcWk QcTm Qfb QN Qby QkF QiM Qat.
Import words alignment.
Import Qab QcQb QT Qcs Qap QJ QN QG Qby QcWg QcWh QcWj QcWl QcTm Qfb Qas.
Import SourceAllocation.
Import SourceSemantics.
Import QHj QG2 Qdl QcK QFj QhE Qra Qas QT QJ Qfb Qsv QN Qby QkF QiM Qat.
Import Qbh4 QiV SiteTracker Qcs Qap QcTm.
Import QAL QdLM QdLN QdLU QdLV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
Import QAl QbP QdLW.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
  Lemma code_hash_word input ctxt s0 k p(s:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p s ->forall v,FLOOKUP(globals s)(strlit "empty_code_hash")=Some v ->shape_of v=One.
Proof.
intros D R v V.
destruct(Yse _ _ _ _(strlit "empty_code_hash")R(YXh input ctxt s0 k D _ ltac:(right;left;reflexivity)))as(w&W).
rewrite W in V;injection V as<-;reflexivity.
Qed.
Section TrackCache.
Context(cacheTag:YfQ).
End TrackCache.
End QdLX.
Module QdLY.
Import Qra QcP.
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
Import QaD QfL QcH QI5 QbjV QbZ Qup Qbgg Qbjn Qbgh Qas QT QU Qwr QaE QcB QQ Qac QJ Qab QlZ QFo QcWk QcTm QcQa Qfb QkM QY QaJ QN Qau QJl Qby Qcp QkF QiM Qat.
Import words alignment.
Import QbMH Q5C Qtb QbMJ Qaf Qab Qbj QJl Qae QcP QcQb QbZ QfZ Qaz Qdv Qac QaD QcH QT QU Qcs Qan Qap QQ QJ Q2c QcQl QcQa QY QaJ QN Qau QG Qby Qcp Qad QcWf QcWg QcWh QcWj QcWl QcTm Qfb QEU Qas QbR Qai QaE.
Import SourceAllocation.
Import SourceSemantics.
Import Qah Qag Qbd QHj QG2 QaW Qav Qoj Qbjn Qa6 QTe Qc5 Qdl QcK Qf1 QFj QhE QdLT QDO Qra QcP QbZ Qas QT QU QaE QQ QJ QFo Qfb Qsv QN Qby Qcp Qad QkF QiM Qat.
Import Qbh4 QbjV QiV SiteTracker Qcs Qap QcTm.
Import QAL QdLM QdLN QdLV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qs0 Qap QCw QcB QQ Q67 Qaf QJ Qab Qbj QN QJl Qae Qad.
Import lemmas.
Import extra.
Import Qra QcP.
Import asm.
Import alignment.
Import alist.
Import QaD QcH QI5 QbjU Qc0v Qup QeK Qbgh Qas QT QU Qmv Qwr QaE QcB QQ Qac Qp9 QJ Qab QAq Qfb QbNR Qw2 QaJ QN Qau QJl Qae Qcp Qad QkF QiM Qat QdLW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
  Local Abbreviation setter:=(Yh guestFn_set_code).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma code_prefix {F}(s en:state 64 F):mapped s ->reached setter s YiK en ->exists ab als art hv z u mb mls mrt mv mid,QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 32)]ab als art/\evaluate(ab,set_locals als(dec_clock s))=(Some(panSem.Return hv),z) /\ evaluate(panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")],set_var(strlit "h")hv(set_locals(locals s)z))=(None,u) /\ QJ.entry_call u(strlit "memeq")[Var Local(strlit "h");Var Global(strlit "empty_code_hash");panLang.Const(n2w 32)]mb mls mrt/\ evaluate(mb,set_locals mls(dec_clock u))=(Some(panSem.Return mv),mid) /\ en=set_var(strlit "eq")mv(set_locals(locals u)mid) /\ reached setter s(after_alloc)(set_var(strlit "h")hv(set_locals(locals s)z)) /\reached setter s after_hash u.
Proof.
intros M R;pose proof(proj1 M)as C.
destruct(step_call _ _ _ _ _ s updates_mark _ en(proj1 updates_later)updates_marked R)as[(b&ls&rt&En&In)|(b&ls&rt&hv&z&En&Al&Sh&Sr&R1)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b _ _ _ _ _ updates_marked In);[exact C|].
refine(YeI _ _(proj1 updates_separate)s _ _ _ _ _ C En _);vm_compute;reflexivity. }
pose proof(reached_child _ _ _ _ _ _(reached_root setter s)(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Al Sh Sr))as T1.
pose proof(run_code _ _ _ _ Al C)as Cm.
destruct(down_seq updates_mark _(proj1 updates_separate)_ _ _ _ en R1 ltac:(exact Cm)(proj1(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(u&Hashed&R2&_).
pose proof(reached_child _ _ _ _ _ _ T1(seq_right_run _ _ _ u Hashed))as T2.
assert(C2:code u=Yi)by(exact(run_code _ _ _ _ Hashed Cm)).
destruct(step_call _ _ _ _ _ u updates_mark _ en(proj2(proj2 updates_later))updates_marked R2)as[(b2&ls2&rt2&En2&In)|(b2&ls2&rt2&mv&mid&En2&Eq&_&_&R3)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b2 _ _ _ _ _ updates_marked In);[exact C2|].
refine(YeI _ _(proj1 updates_separate)u _ _ _ _ _ C2 En2 _);vm_compute;reflexivity. }
assert(C3:code mid=Yi)by(exact(run_code _ _ _ _ Eq C2)).
exists b,ls,rt,hv,z,u,b2,ls2,rt2,mv,mid.
split;[exact En|split;[exact Al|split;[exact Hashed|split;[exact En2|split;[exact Eq|split;[|split;[exact T1|exact T2]]]]]]].
destruct(reached_step _ _ _ _ R3)as[[_ E]|(p1&s1&E&Later)];[exact E|exfalso].
change(child_run(Seq(If YWS YFy panLang.Skip)(writer_body code_rest))(set_var(strlit "eq")mv(set_locals(locals u)mid))p1 s1)in E.
inversion E;subst.
- refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ _(proj1 updates_inside)updates_marked Later);exact C3.
- match goal with H:evaluate(_,_)=(None,s1) |-_=>pose proof(run_code _ _ _ _ H C3)as C4 end.
exact(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ C4(proj2 updates_inside)updates_marked Later).
Qed.
Theorem hash_at_updates {F}(s en:state 64 F)hp n st pad frontier:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->reached setter s YiK en ->Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ Yn en(Yac hp(n2w 32)) /\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\ globals en=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ memaddrs en=memaddrs s/\be en=be s/\ (forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a).
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(code_prefix s en M Run)as(body&ls&rt&val&z&u&mb&mls&mrt&mv&mid&En&Al&Hash&En2&Eq&Same&At&Visit).
destruct En as(vs&Args&Look&_).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en0)=_=>destruct(Yd8 en0 z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Grow.
lazymatch type of Hash with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Scr:Yb5 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb5;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Ydh c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
pose proof(YN _ _(proj1 M)_ _ Visit)as Cu.
destruct En2 as(vs2&_&L&_);rewrite Cu in L.
pose proof(YPG(strlit "memeq")eq_refl vs2 mb mls mrt L(set_locals mls(dec_clock u))mid _ Cu Eq)as Obs.
rewrite Same;lazymatch goal with|-Ya ?x _ _/\_=>set(e1:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya e1 k w).
{ intros k w Ne H;unfold e1,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Gu:globals u=globals c)by(exact(YfP0 c u _ _(YN _ _(proj1 M)_ _ At)Hash)).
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
eapply(Yfrd c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YN _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yy);lia.
Qed.
Local Abbreviation guard_step:=(If YWS YFy panLang.Skip).
Local Abbreviation account_step:=(writer_body code_rest).
Local Abbreviation root:=(Yh guestFn_set_code).
Section TrackCache.
Context(cacheTag:YfQ).
Lemma hash_bundle_any(s en:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ws0 kb X ptr len key st pad frontier:let builder:=BuilderKeyBuffer buf in let Tables:=fun u:state 64 HostMemory.HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first in w2n frontier<=w2n ws0 ->w2n ws0<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws0 kb X ->mapped s ->Tables s ->Yav s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n bs ->reached setter s YiK en ->exists hp,account_snapshot s en bs tx/\ YcU cacheTag en bs pl rows n bo arr tx log buf msg fence first ws0 kb X/\ mapped en/\Tables en/\Yav en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcI hp 32 a ->YD hp 32 a) /\ YgqG s en bs tx msg fence first hp/\Ygc s en tx msg/\Yr0 s en bs tx msg/\ Yk4 s en/\YFR s en bs tx msg fence first.
Proof.
intros builder Tables Low0 Ws BL LT Seed M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
pose proof Run as Visit.
destruct(hash_at_updates s en hp len st pad frontier M H Cap Len Scratch Run)as(Hash&Narg&Loc&Top&Span&Gl&D&B&W).
set(next:=Yac hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(YmB _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(Yfv7 s en bs pl rows n bo arr tx log builder msg fence first hp next R H Top Align ltac:(lia)Bs Ts D B Above)as Re.
pose proof(YN7 s en bs tx msg fence first hp next(YS bs pl rows n bo arr tx log builder fence first)hp 0(w2n bs)R H Top ltac:(lia)ltac:(left;lia) (or_intror eq_refl)Bs Ts D B(N.le_refl _) (or_intror(Ylb bs pl rows n bo arr tx log builder fence first)) (fun a L U _=>Above a L U)Links)as Le.
destruct(YgqH s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H Top Align Span Gl D B Above)as(P&C&Ext).
exists hp;split.
{ refine(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws0 kb X s en hp Seed H D B _).
intros a A U;apply W;[lia|now left]. }
split.
{ destruct Seed as(Rx&item&address&L& (Placed&Prefix) &Gaps&Loc0&High&Rows&Saved).
split;[exact(YeA en bs tx msg fence first X _(P X Rx)(fun b k I=>or_introl I))|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Saved))))).
- refine(YiXi s en ws0 item kb bs pl rows n bo arr tx log builder msg fence first hp next Ws Placed Prefix H Top Align ltac:(lia)_ D B _).
+intros k Ne;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+intros a A U;apply W;[lia|now left].
- exact(YhMe s en bs pl rows n bo arr tx log buf address msg fence first(YpT tx cacheTag)hp next L BL LT H Align ltac:(lia)Gl D B Above Rows). }
refine(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(YgjT s en bs tx msg fence first hp H Above))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YD.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(YoW hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Ydo s hp p H Ptr)in Bound;lia].
Qed.
Theorem set_code_destroys_any input ctxt s0 k d lower(x:S)hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w 2701131776 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yev d ->reached Yev d root x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->YbC x log ->Yci x bs tx msg fence first key ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yav x ->late_run lower root x ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X -> (forall u,reached root x YiK u ->amount_shaped u) ->cheap_destroys root x.
Proof.
intros D start Base U P Rd Rx0 Before After Work Jx Made Code Len Addr Links LateX Seed Shaped e At.
pose proof(reached_trans _ _ _ _ _ _ Rd Rx0)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mx.
pose proof Seed as(_&item&address&L& (Placed&Cache) &_&_&_& (_& (_&_&_&_&_&Rx&_) &_) &_).
destruct(Yk9 x ws bs item(proj1 Cache)Placed)as(Wbase&Span).
set(builder:=BuilderKeyBuffer buf).
pose proof Rx as(_&_&_&_&_&_&_&BL&_&_&_&_&Bs&Ts&_).
assert(Low:w2n YG<=w2n bs)by(pose proof(proj1 Work);lia).
pose proof(proj2(YiXc input ctxt s0 k x root x bs tx log D Root(reached_root _ _)Bs Ts(proj1 Jx)BL))as Gap.
assert(KeyRoom:w2n(YE bs)+59<=w2n tx)by lia.
  destruct code_cut_checked as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 Mx)Init Bad At)as(q&st&Q&There&From).
pose proof(Yc7 updates_mark _ _ _ _(proj1 Mx)There Q)as In;rewrite code_selected in In;assert(q=YiK)as ->by(destruct In as[<-|[<-|[]]];reflexivity);clear In.
rename st into en;rename There into Visit.
destruct(hash_bundle_any x en bs pl rows n bo arr tx log buf msg fence first ws kb X hp len key _ _ _(proj1 Work)ltac:(lia)Before After Seed Mx Rx Links Code Len Addr(Y6j start x M Base Root)Low Visit)as(hash&Snap&Held&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&Ext&High&Preserved).
assert(Initial:YiJ8 bs tx msg fence first x en hash).
{ split;[|exact Own].
refine(conj Le(conj(YHs x en High)(conj _(conj Preserved C)))).
intros owns T;exact(Yen en bs tx msg fence first _ owns(fun b len I=>or_introl I)(Own owns T)). }
assert(TsE:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
pose(Hold:=fun u:S=>YcU cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X).
pose(I:=fun u:S=>YiJ8 bs tx msg fence first x u hash/\Hold u).
assert(Current:forall u,I u ->Yak u bs pl rows n bo arr tx log builder msg fence first).
{ intros u(((_&_&Pu&_) &_) &_);exact(Pu(YS bs pl rows n bo arr tx log builder fence first)Rx). }
pose proof(late_reached _ _ _ _ _ LateX Visit)as LateE.
rewrite updates_shape in From.
destruct(step_seq _ _ _ YiV(Yh guestFn_destroy_storage)e(proj1 route_marks)(proj2 route_marks)From)as[Inside|(u&Test&Rest)].
{ exfalso;pose proof(YaR _ _(proj1 YkTa)_ _ _ _(proj1 Me)(proj2 YkTa)Inside)as Z;vm_compute in Z;discriminate Z. }
assert(Middle:reached YiK en account_step u)by(exact(reached_child _ _ _ _ _ _(reached_root YiK en)(seq_right_run guard_step account_step en u Test))).
assert(Iu:I u).
{ refine(setter_middle en I tx hp len hash Me _ _ _ _ u TsE Hash Ptr Narg Test(conj Initial Held)).
- intros a b My E(Px&Hx);split;[|exact(pinned_frame cacheTag a b bs pl rows n bo arr tx log buf msg fence first ws kb X Before After E Hx)];pose proof Px as((L0&_) &_).
apply(Y0z bs tx msg fence first x a b hash Px).
refine(conj(Ycc a b E L0)(conj(YHs a b(Ynq a b E)) (conj(Ya0 a b _ _ _ _ _ E)(conj _(YgX a b _ _ E))))).
intros owns Rt b0 size O Lb a0 W;exact(f_equal(fun z:S=>memory z a0)E).
- intros a Pa;destruct(Current a Pa)as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros a b p top Ma Frame Keys Keep Pa.
pose proof(Current a Pa)as Ra.
destruct Pa as(Px&Hx);split;[|exact(YiRj cacheTag a b bs pl rows n bo arr tx log buf msg fence first ws kb X p top Before After Frame Keys Hx)].
apply(Y0z bs tx msg fence first x a b hash Px).
destruct(YgqI a b bs pl rows n bo arr tx log builder msg fence first p top Frame Ra)as(P0&Rec&Rep).
refine(conj(YtH a b bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)p top Ra Frame(proj1(proj1 Px)))(conj _(conj P0(conj _ Rec)))).
+apply YHs.
destruct Frame as[H T Al Span0 _ _ D0 _ _].
split;[exact Keep|split].
*intros k0 J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
*split;[exact D0|intros low(q&Q0&Bound)].
exists top;split;[exact T|rewrite(Ydo a p q H Q0)in Bound;lia].
+apply(YgjT a b bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a0 _;exact(table_older_words _ _ _ _ Frame a0).
- intros a b v tab desc Hit T K V Slot(Px&Hx)Body.
pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof Px as((La&_) &HashA).
assert(Ja:YbC a log)by exact(Yl8 root x _ a log(proj1 Mx)ltac:(split;reflexivity)Site Jx).
destruct(YiXf cacheTag start x a b bs pl rows n bo arr tx log buf msg fence first tab hash desc v ws kb X M(reached_trans _ _ _ _ _ _ Root Site)Rx La HashA Words Before After Ja Slot T K V Body Hx)as(E&Hy&_).
exact(conj(Y0z bs tx msg fence first x a b hash Px E)Hy). }
pose proof(reached_trans _ _ _ _ _ _ Visit Middle)as Site.
pose proof(Current u Iu)as Ru.
destruct Iu as(((Lu&_&Pu&_) &_) &Hu).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(Yu6 u bs pl rows n bo arr tx log builder msg fence first Ru Lu KeyRoom)as Ix.
pose proof Ru as(_&_&_&_&_&_&_&_&_&_&_&_&BsU&TsU&_).
destruct(Lu bs tx BsU TsU)as(F&Fields&_).
assert(New:Ybu u bs pl rows n bo arr tx log builder msg fence first)by(exact(conj Ru(conj(proj2(proj2 Ix))(conj F Fields)))).
assert(Ku:Ycp bs tx msg fence first u key)by(right;exact(Yca x u bs tx msg fence first key Pu Made)).
assert(Ju:YbC u log)by exact(Yl8 root x _ u log(proj1 Mx)ltac:(split;reflexivity)Site Jx).
assert(Loc:Ya u(strlit "addr")key).
{ unfold Ya;rewrite(Yl4(strlit "addr")guard_step eq_refl _ _ _ Test Logic.I);exact Key. }
assert(Au:amount_shaped u).
{ destruct(Shaped en Visit)as(A1&A2&A3).
split;[|split];intros v V.
- rewrite(Yl4(strlit "amount")guard_step eq_refl _ _ _ Test Logic.I)in V;exact(A1 v V).
- rewrite(Yl4(strlit "h")guard_step eq_refl _ _ _ Test Logic.I)in V;exact(A2 v V).
- rewrite(Yao(strlit "empty_code_hash")(cut_before code_reach)(proj1 code_hash_checked)(guard_step,en)(proj1 Me)(proj2 code_hash_checked)_ _ Test)in V;exact(A3 v V). }
exact(attempt_writer_destroys cacheTag code_rest account_reach(fun _=>true)hash_tail(proj1 code_through)(proj1(proj2 code_through))(proj1(proj2(proj2 code_through)))(proj2(proj2(proj2 code_through)))X ws kb input ctxt s0 k d u key lower bs pl rows n bo arr tx log buf msg fence first D Rd(reached_trans _ _ _ _ _ _ Rx0 Site)U P Mu Au New Loc Ku(proj1 Ju)Low(late_reached _ _ _ _ _ LateX Site)Hu e Rest).
Qed.
End TrackCache.
End QdLY.
Module QdLZ.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QU QbF QJ Qab QlZ QoQ QY QN Qaz.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QAL QFj QhE.
Import SiteTracker QN Qcs.
Open Scope N_scope.
Import lemmas.
Import QZ QU Qab.
Open Scope N_scope.
Import QdLM QdLN.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Local Abbreviation setter:=(Yh guestFn_set_code).
  Local Ltac settle B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:negb b=true)by exact B;rewrite E in H;clear E end.
Local Ltac settle_no B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:b=true)by exact B;rewrite E in H;cbn[negb]in H;clear E end.
Lemma kind_route_any {F}(s1:state 64 F)kind message child c u:code s1=Yi ->Ya s1(strlit "kind")kind ->Ya s1(strlit "msg")message ->Ya s1(strlit "child")child ->code_call c=true ->reached first_part s1 c u ->exists d,reached first_part s1 create_body d/\reached create_body d c u/\Yj d=Yj s1/\ Ya d(strlit "child")child/\Ya d(strlit "msg")message/\kind=n2w 2/\Yl s1 child 160=panSem.Word(n2w 0).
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
pose proof(Qca.entry_body _ _ _ _ _ _ C3 En)as Bd.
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
End QdLZ.
Module QdLa.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QU QbF QJ Qab QlZ QoQ Qnu QY QN Qaz.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QAL QFj QhE.
Import SiteTracker QN Qcs.
Open Scope N_scope.
Import lemmas.
Import QZ QU Qab.
Open Scope N_scope.
Import QdLM QdLN QdLZ.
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
Theorem finish_route_any {F}(en:state 64 F)rec child c u:code en=Yi ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->code_call c=true ->reached finish_code en c u ->exists d message,reached finish_code en create_body d/\reached create_body d c u/\Yj d=Yj en/\ Ya d(strlit "child")child/\Ya d(strlit "msg")message/\Yl en rec 16=panSem.Word(n2w 2) /\Yl en rec 40=panSem.Word message/\ Yl en child 160=panSem.Word(n2w 0).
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
End QdLa.
Module QdLb.
Import QcVb Qra.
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
Import QblL Qdl Qas QT QU QQ QbF QJ Qab QlZ QoQ QN QG Qaz Qaf.
Open Scope N_scope.
Import QkF Qat QJ QG2 QHj QcK.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qwa QT QU Qap QQ QQr QJ QN.
Import extra.
Import words.
Import Qdd QT Qr7 QU Qeu Qaa Qap QQ QQr QlD Qaf QJ Qab Qbj QN Qae Qby Qad.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import Qwa Qbh4 QT QJ Qae Qby Qad QbjW QbjX Qav QAL QFj QhE.
Import SiteTracker Qaq QQ QN Qcs QU Qab.
Import QdLM QdLN QdLO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation setter:=(Yh guestFn_set_code).
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");panLang.Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
  Theorem install_target_any {F}(s v:state 64 F)c args bd env sh hp n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")n ->w2n n<=65536 ->reached YEq s c v ->YJ c(strlit "set_code")args ->QJ.entry_call v(strlit "set_code")args bd env sh ->let en:=set_locals env(dec_clock v)in bd=setter/\Ya en(strlit "code")hp/\Ya en(strlit "code_len")n/\ w2n hp+w2n n<=w2n Yy/\ table_heap_frame s en hp(Yac hp(n+n2w 8)%w) /\ globals en=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n+n2w 8)%w)) /\ YgqL s en/\ (forall addr,w2n Yy<=w2n addr ->memory en addr=memory s addr).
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
lazymatch type of Al with evaluate(_,?st)=_=>destruct(Yd8 st z(n+n2w 8)%w val(proj1 M)ltac:(unfold Ya;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity)Al)as(p&Ptr&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Range:w2n hp+w2n n<=w2n Yy).
{ specialize(Grow Fit);rewrite Yq in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
match type of R1 with reached _ ?st _ _=>set(c0:=st)in*end.
assert(CodeAt:code c0=Yi)by exact(YN _ _(proj1 M)_ _ At).
change(reached(Seq(panLang.Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(panLang.Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(panLang.Const(n2w 0)))))c0 c v)in R1.
destruct(down_seq_at code_call _ T _ _ _ c v R1 CodeAt eq_refl Q ltac:(vm_compute;reflexivity))as(u&Copy&R2&_).
assert(Cu:code u=Yi)by exact(run_code _ _ _ _ Copy CodeAt).
  assert(Same:v=u/\args=deposit_setcode_args).
{ destruct(step_seq _ _ _ code_call c v eq_refl Q R2)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[E1 E2]|(p1&s1&E&Later)].
+split;[exact E2|]. rewrite E1 in Here;exact(eq_sym(proj2 Here)).
+exfalso;inversion E;subst.
match goal with H:QJ.entry_call u _ _ _ _ _|-_=>pose proof(YeI code_call _ T u _ _ _ _ _ Cu H setter_allowed)as X9 end.
refine(outside_run code_call _ T _ _ _ _ _ X9 Q Later);exact Cu.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[rewrite E in Q;discriminate Q|inversion E]. }
destruct Same as(-> & ->).
destruct(Ydh c0 u None _ _ Copy)as(bd0&lc&sc&rv&copied& (vs&A&L&_) &Eval&Frame&Names).
assert(Dst:Ya c0(strlit "stored_code")hp)by(unfold c0;apply slot_here).
assert(Nc:Ya c0(strlit "n")n)by(unfold c0;apply slot_next;[discriminate|exact Narg]).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c0)(strlit "code"))as[src|]in A;[injection A as<-|discriminate A].
assert(Fc:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(YYC st copied hp(w2n n)rv eq_refl ltac:(rewrite n2w_w2n;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yy);lia)Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_).
destruct Ent as(vs&A&L&Tick).
change(locals u=locals c0)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u(panLang.Load One(Op asm.Add[Var Local(strlit "msg");panLang.Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(YgT u _ _ Read)as(key& ->).
destruct(YKx u(strlit "msg")32 key Read)as(msg&Message&Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as<-.
assert(Fs:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal(@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(YOW st copied _ CodeAt Eval)end;exact G. }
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
- eapply(Yd3e s u);[reflexivity|exact Heap].
- exists msg,key;split;[|split;[reflexivity|]].
+unfold Ya in Message|-*;rewrite Names in Message;unfold c0 in Message;cbn[set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+exact Cell.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.
End QdLb.
Module QdLc.
Import Qra.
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
Import QbjV QbZ Qup Qas QZ QT QU Qwr QaE QQ Qac QJ Qab QlZ QFo QcWk QcTm Qfb QY QN Qby Qcp QkF QiM Qat.
Import words alignment.
Import QbMH QbMJ Qab Qae QcQb QbZ QfZ Qaz Qdv Qac QZ QT QU Qcs Qaa Qap QaG QQ QJ QY QN QG Qby Qcp QcWg QcWh QcWj QcWl QcTm Qfb Qas QbR Qai QaE.
Import SourceAllocation.
Import SourceSemantics.
Import Qah QHj QG2 Qa6 Qdl QcK Qwa Qf1 QFj QdLT QDO Qra QbZ Qas QZ QT QU Qaa QbAw QaE QQ QJ QFo Qfb Qsv QN Qby Qcp QkF QiM Qat.
Import Qbh4 QbjV QiV SiteTracker Qcs QaG Qap QcTm.
Import QAL QdLM QdLN QdLU QdLV QdLW QdLX QdLY QdLZ QdLa QdLO QdLb QhE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation setter:=(Yh guestFn_set_code).
Section TrackCache.
Context(cacheTag:YfQ).
Theorem finish_destroys_any input ctxt s0 k dd lower(en:S)child rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w 2701131776 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yev dd ->reached Yev dd finish_code en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->YbC en log ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->YF en child ->YH child ->Yav en ->Yi13 bs tx msg fence first en child rec ->late_run lower finish_code en ->YcU cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->cheap_destroys finish_code en.
Proof.
intros D start Base U P Rd Rf BL LT Work Jn Rec A Fr Links Saved Late Seed.
pose proof(reached_trans _ _ _ _ _ _ Rd Rf)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(finish_through en(proj1 Me)_);intros x args b ls rt c Ac Here En.
pose proof(call_marked _ _ _ Here)as Q.
destruct(finish_route_any en rec child c x(proj1 Me)Rec A Q Ac)as(d&message&V&W&Eq&Hc&Hm&Kind&Msg&Halt).
pose proof(path_mapped _ _ _ _ Me Ac)as Mc.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
pose proof(proj1 Seed)as R.
pose proof R as(hp&os&fs&warm&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(path_mapped _ _ _ _ Me V)as Md.
assert(Ad:YF d child)by(change(YF(Yj d)child);rewrite Eq;exact A).
destruct(create_tail_reached d x c args child message Md Ad Hc Hm W Here)as(len&cc&V1&V2&Narg&Small&Size&Msg1&_&Fee0).
pose proof(path_mapped _ _ _ _ Md V1)as Mcc.
assert(Fee:YNI en cc child)by(change(YNI(Yj d)cc child)in Fee0;rewrite Eq in Fee0;exact Fee0).
assert(Hcc:Yn cc hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(install_target_any cc x c args b ls rt hp len Mcc Hcc Cap Narg Small V2 Here En)as(-> &Code&Len&Bound&Heap&Gl& (m0&key&LocalMsg&Addr&Cell) &High).
unfold Ya in Msg1,LocalMsg;rewrite Msg1 in LocalMsg;injection LocalMsg as<-.
set(x0:=set_locals ls(dec_clock x))in*.
assert(At:reached finish_code en setter x0)by exact Inside.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
pose proof(YW6 en cc x0 child _ _ Fr Fee Heap)as Step.
destruct(YgqJ en cc x0 child _ Fee Gl High)as(Safe&Wd).
assert(Pass:Ycb en x0 bs tx msg fence first).
{ intros Q0 Tq;destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].
exact(Y4d en x0 bs tx msg fence first _ _ Q0 Q0(fun _ _ I=>or_introl I)Tq Ptr P0 Alx Span Bs Ts D0 B W0). }
destruct(Saved Kind message Msg)as(key0&Slot&Above&Held).
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(MsgSame:Yl x0 message 32=Yl en message 32).
{ unfold Yl;apply Wd.
- pose proof(proj1 Fr)as L0;change(2952790016<=w2n child)in L0;change(2952790016<=w2n(message+n2w 32)%w);lia.
- intros i I Eq0;apply(f_equal w2n)in Eq0.
destruct Fr as(_&Roof&_);change(w2n child+280<=2965299200)in Roof.
cbn in I;rewrite(Yq child i)in Eq0 by lia;lia. }
assert(key0=key)as ->by(rewrite MsgSame,Slot in Cell;congruence).
assert(Keys:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals x0)k0=FLOOKUP(globals en)k0).
{ intros k0 Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence||reflexivity. }
pose proof(YiRj cacheTag en x0 bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
pose proof(YtH en x0 bs tx msg fence first X _ _ R Step Links)as Lx.
assert(Jx:YbC x0 log)by exact(Yl8 finish_code en _ x0 log(proj1 Me)ltac:(split;reflexivity)At Jn).
refine(set_code_destroys_any cacheTag input ctxt s0 k dd lower x0 hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X D Base U P Rd(reached_trans _ _ _ _ _ _ Rf At)BL LT Work Jx(Yca en x0 bs tx msg fence first key Pass Held)Code Len Addr Lx(late_reached _ _ _ _ _ Late At)Sx _).
intros u Ru;refine(setter_shaped x0 u(proj1 Mx)_ _ Ru).
- unfold x0;cbn[set_locals locals].
destruct En as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(setter,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mc),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
destruct vs as[|v1[|v2[|v3 vs]]];reflexivity.
- exact(code_hash_word input ctxt s0 k _ x0 D(reached_trans _ _ _ _ _ _ Root At)).
Qed.
End TrackCache.
End QdLc.
Module QvT.
Import Qia Qfb.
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
Import QfL Qa3 Qah Qcj QaE Qbp QaP QaH Qb7 Qac Qai QlZ QhK QgQ QcWO QcWQ QcWJ Qpe QpX QfI QY QkF QiM Qat.
Import QfZ Qc0E Qc0F Qas QZ Qdz Qdv Qgp QeY Qcs QfH Qaa FrameIterationWork Qap QbJ QaG QaX QQ Qbu QJ Qab QiV Qk4 QcWb QcR3 QcQp Q2W QcR0 QcTm QcR8 QcWa QcWR Qux Qfb QN QG Qa2 Qs7 Qad.
Import SourceSemantics.
Import HostMemory.
Import extra.
Import list.
Import pan_commonProps.
Import Qas QZ Qa3 QbJ QaE Qbp QaP Qab Qn6 QWi Qey Qat QgQ Qsi Qbd QcZf QfD QfH Qpe QcWQ QiM QG9 QT Qag Qcu Qam QaW QhE Qf1 QdLc QkQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
  Example finish_initialized:YfA Yeg ProofBatch0087.Qsi.Y1B ProofBatch0087.Qsi.YfiR finish_code=false.
Proof. vm_compute;reflexivity. Qed.
  Lemma root_never_finishes input ctxt s0 k(head x site en:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start 1 ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->2<=clock x ->reached QG.entry_call start YR(dec_clock x) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yl x rec 16=panSem.Word(n2w 0) ->w2n Yy<=w2n(rec+n2w 16)%w ->follows_route YwE YR(dec_clock x)YmH site ->child_run YmH site Qcs.finish_body en ->False.
Proof.
intros D start Layout At Pre On Late Iter Cur Tag High Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
destruct(Yifj(dec_clock x)site(proj1 Mx)Route)as(mid&ep&Sel&Same&Epi&Kind&Frame).
pose proof(epilogue_high_from_heads input ctxt s0 k 1 head x _ en(rec+n2w 16)%w D Layout At Pre On Late Iter Route Edge High)as Keep.
assert(Fe:Yj en=Yj ep)by(rewrite<-Frame;inversion Edge;subst;reflexivity).
assert(Mid:mapped mid)by(change(mapped(Yj mid));rewrite Same;exact Mx).
assert(CurE:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(Yao _ _(proj2 active_writer_table)(Qdz.epilogue_call,mid)(proj1 Mid)eq_refl _ _ Epi).
change(FLOOKUP(globals(Yj mid))(strlit "cur_cont")=Some(ValWord rec));rewrite Same;exact Cur. }
assert(TagE:Yl ep rec 16=panSem.Word(n2w 0)).
{ unfold Yl;change(memory(Yj ep)(rec+n2w 16)%w=panSem.Word(n2w 0));rewrite<-Fe.
change(memory en(rec+n2w 16)%w=panSem.Word(n2w 0));rewrite Keep;exact Tag. }
unfold Yl5 in Kind;cbn[eval]in Kind.
destruct(eval ep(Ybc(strlit "cur_cont")16))as[[[v]| | ]|]eqn:Read;try discriminate Kind.
pose proof(YlY ep _ _ _(YdQ ep _ rec 16 CurE)Read)as Cell.
change(Yl ep rec 16=panSem.Word v)in Cell;rewrite TagE in Cell;injection Cell as<-.
vm_compute in Kind;discriminate Kind.
Qed.
Theorem finish_round input ctxt s0 k lower(en:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w 2701131776 ->Yf7 start 1 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkiV start en ->late_run lower finish_code en ->cheap_destroys finish_code en.
Proof.
intros D start Base Layout U P(head&x&site&bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Hd&Pre&On&Tx&Route&Edge&Frame&Geo&Bank&Keys&Packet&Journal&Chains)LateEn.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Hd(Yck head x Pre))as Site.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
destruct(Qb7.Yfo _ On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ w G Pos Cl))as Iter.
pose proof(reached_child _ _ _ _ _ _(Qbw.YdD _ _ _ _ _ Route)Edge)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Iter Visit)as Root.
destruct(Yifj(dec_clock x)site(proj1 M)Route)as(mid&ep&Sel&Mid0&Call&_&Fs).
assert(End:Yj en=Yj ep)by(rewrite Frame;exact Fs).
assert(Mid:Yj mid=Yj x)by exact Mid0.
pose proof Geo as(B&L&Bo&Arr&_).
assert(After:w2n log+YP<=w2n tx)by lia.
pose proof Bank as(child&rec&tail&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
assert(Chain:YaC x child rec tail)by exact(conj E(conj R Spill)).
pose proof(YcS _ _ _ Ex)as RecLow;change(2952790016<=w2n rec)in RecLow.
pose proof(proj1(proj1(YaK _ _ _ N)))as Fc.
pose proof(proj1(proj2(proj1(YaK _ _ _ N))))as RecEnd.
pose proof Fc as(Fl&Roof&_);change(2952790016<=w2n child)in Fl;change(w2n child+280<=2965299200)in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct tail as[|(parent,prev)rest].
{ exfalso;inversion Spill as[? ? Tag|? ? ? ? ? ? ? ? ? Bad];subst;[|inversion Bad].
refine(root_never_finishes input ctxt s0 k head x site en rec D Layout Hd Pre On Tx Iter R Tag _ Route Edge).
change(w2n Yy)with 2952790016;rewrite Yq by lia;lia. }
pose proof(Ymh _ _ _ _ _ N)as Older.
pose proof(proj2(Older parent prev(or_introl eq_refl)))as Fr.
pose proof(proj1(Older parent prev(or_introl eq_refl)))as Above.
destruct Packet as(Full&Floor&Own&Order).
pose proof Journal as(Rt&Low&_&_&Warm&_&Links&Jx).
  assert(Ready:YNh x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ destruct(Ygt start x bs tx msg fence first Full Floor Own)as((_&Rs) &_).
destruct(Chains child rec _ Chain)as(_&_&_&address&lo&prior&LowP&State&FloorP&Gap).
pose proof(Rs child rec _ Chain)as All.
refine(YiNd x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State FloorP _ _).
- refine(YfHW _ _ _ _ _ _ _ _ All _);intros p I;now right.
- intros hp q Hp Rq Reg b len c kk Watch Seg.
apply(Gap hp q Hp Rq Reg b len c kk);[|exact Seg].
destruct Watch as[(_&p&r&I&Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
destruct(YiK3 start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Chain Full Own Fr ltac:(change(2952790016<=w2n prev);lia) (fun p r I=>proj2(Older p r(or_intror I)))Links Geo Mid Call End(fun _ _ _ _ _ _=>Ready))as(_&LinksEn&Move&_&High&_).
  destruct(YiPX input ctxt s0 k x child rec _ bs pl rows n bo arr tx log buf msg fence first D Site Chain ltac:(lia) (conj Full(conj Floor(conj Own(conj Order Chains)))))as(ws&kb&Work&_&Old).
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb _ x Old)as(tag&Seed).
assert(Mm:mapped mid)by(change(mapped(Yj mid));rewrite Mid;exact M).
pose proof(QkF.pinned_frame tag x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Mid Seed)as S1.
destruct(YiX5 tag mid ep bs pl rows n bo arr tx log buf msg fence first floor ws kb _ Mm(Ycc x mid Mid Links)Geo Call S1)as(S2&_).
pose proof(QkF.pinned_frame tag ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After End S2)as S3.
pose proof High as(Mem&Names&_).
assert(EntryKey:Yi13 bs tx msg fence first en child rec).
{ intros Tag pm Field.
assert(KeepR:forall i,i<=40 ->Yl en rec i=Yl x rec i).
{ intros i Small;unfold Yl;apply Mem;change(w2n Yy)with 2952790016;rewrite Yq by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key&Cell&AboveKey&Held).
exists key;split;[|exact(conj AboveKey(Yca x en bs tx msg fence first key Move Held))].
unfold Yl;rewrite Mem;[exact Cell|change(w2n Yy)with 2952790016;lia]. }
  destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 Ms)Good finish_initialized Root)as(q&dd&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 Ms)Init Q)as In0;rewrite unique_initialized_tail in In0;destruct In0 as[<-|[]].
refine(finish_destroys_any tag input ctxt s0 k dd lower en child rec bs pl rows n bo arr tx log buf msg fence first ws kb _ D Base U P Init Path B After Work _ _ _ Fc LinksEn EntryKey LateEn S3).
- exact(Yl8 YR(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx).
- rewrite Names by(cbn;tauto);exact R.
- unfold YF;rewrite Names by(cbn;tauto);exact E.
Qed.
End QvT.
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
Import QG Qgt Qgr QfC Qty Qxt Qay Qao Qj3 QN QT QQ QJ Qah QcV Qa3e QtQ QdA Qa4u Qog QrR Qxk QbY Qq4 QrI Qd6 Qcl Qcn.
Open Scope N_scope.
Import QaP Qay QHU QgV QY Qfl.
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
Lemma Ykic p s q u:calm p s ->child_run p s q u ->calm q u.
Proof.
intros C E t R;pose proof(YikG _ _ _ _ _ E R)as X.
destruct(evaluate(p,s))as[r v]eqn:Z;cbn[fst]in X;subst r;exact(C v Z).
Qed.
Lemma Y1h root s q u:calm root s ->reached root s q u ->calm q u.
Proof. intros C R;induction R;[exact C|eapply Ykic;eauto]. Qed.
Lemma YBl p s r t:evaluate(p,s)=(r,t) ->r<>Some TimeOut ->evaluate(p,raised s)=(r,raised t).
Proof. intros R N;exact(evaluate_add_clock_eq p s r t d(conj R N)). Qed.
Lemma Ykid s e:eval(raised s)e=eval s e.
Proof. apply eval_upd_clock_eq. Qed.
Lemma Ykie s es:OPT_MMAP(eval(raised s))es=OPT_MMAP(eval s)es.
Proof. apply opt_mmap_eval_upd_clock_eq1. Qed.
Lemma Ykif s:clock s<>0 ->dec_clock(raised s)=raised(dec_clock s).
Proof.
intro Z;unfold raised,dec_clock;destruct s;cbn in*;unfold set_clock;cbn;f_equal;lia.
Qed.
Lemma Ykig ls s:clock s<>0 ->set_locals ls(dec_clock(raised s))=raised(set_locals ls(dec_clock s)).
Proof. intro Z;rewrite(Ykif s Z);reflexivity. Qed.
Lemma Ykih s f args b ls rt:QJ.entry_call s f args b ls rt ->QJ.entry_call(raised s)f args b ls rt.
Proof.
intros(vs&A&L&Z);exists vs;rewrite Ykie;split;[exact A|split;[exact L|]].
change(clock s+d<>0);lia.
Qed.
Lemma Ykii p s q u:child_run p s q u ->child_run p(raised s)q(raised u).
Proof.
intro E;destruct E.
- refine(dec_run x sh e p(raised s)val _ H0);now rewrite Ykid.
- constructor.
- constructor;exact(YBl _ _ _ _ H ltac:(discriminate)).
- constructor;now rewrite Ykid.
- pose proof H as(vs&_&_&Z);rewrite<-(Ykig ls s Z);econstructor;exact(Ykih _ _ _ _ _ _ H).
- pose proof H as(vs&_&_&Z);rewrite<-(Ykig ls s Z);econstructor;exact(Ykih _ _ _ _ _ _ H).
- rewrite<-(Ykif s H1);econstructor;[rewrite Ykid;exact H|exact H0|change(clock s+d<>0);lia].
- eapply while_next_run;[rewrite Ykid;exact H|exact H0|change(clock s+d<>0);lia| |exact H3].
rewrite(Ykif s H1);apply YBl;[exact H2|destruct H3;subst;discriminate].
- pose proof H as(vs&_&_&Z).
change(raised(set_var key exn(set_locals(locals s)u)))with(set_var key exn(set_locals(locals(raised s))(raised u))).
eapply handler_run;[exact(Ykih _ _ _ _ _ _ H)| |exact H1|exact H2|exact H3].
rewrite(Ykig ls s Z);apply YBl;[exact H0|discriminate].
- pose proof H as(vs&_&_&Z).
change(raised(set_var key val(set_locals(locals s)u)))with(set_var key val(set_locals(locals(raised s))(raised u))).
eapply continuation_run;[exact(Ykih _ _ _ _ _ _ H)| |exact H1|exact H2].
rewrite(Ykig ls s Z);apply YBl;[exact H0|discriminate].
Qed.
Theorem Yvq root s q u:reached root s q u ->reached root(raised s)q(raised u).
Proof. intro R;induction R;[constructor|eapply reached_child;[eassumption|now apply Ykii]]. Qed.
End Raise.
Section Work.
Context {F:Type}.
Variables(charge:prog 64->N)(d:N).
Local Abbreviation up:=(@raised F d).
Lemma Ykij(low high:@subrun F)cap: (forall p t,clock t<cap ->calm p t ->high p(up t)=low p t) ->forall p s,clock s<=cap ->calm p s ->work_layer charge high p(up s)=work_layer charge low p s.
Proof.
intros Sub p;induction p;intros st Lim C;cbn[work_layer];try reflexivity;f_equal.
- rewrite Ykid;destruct(eval st e)as[v|]eqn:E;[|reflexivity].
destruct(bool_decide _)eqn:B;[|reflexivity];apply bool_decide_spec in B.
exact(IHp(set_var _ v st)Lim(Ykic _ _ _ _ C(dec_run _ _ _ _ _ _ E B))).
- destruct(evaluate(p1,st))as[r t]eqn:E.
assert(N:r<>Some TimeOut)by(intros ->;exact(Ykic _ _ _ _ C(seq_left_run _ _ _)_ E)).
rewrite(YBl d _ _ _ _ E N).
pose proof(IHp1 st Lim(Ykic _ _ _ _ C(seq_left_run _ _ _)))as L.
destruct r;[exact L|rewrite L;f_equal].
apply IHp2;[pose proof(evaluate_clock _ _ _ _ E);lia|exact(Ykic _ _ _ _ C(seq_right_run _ _ _ _ E))].
- rewrite Ykid;destruct(eval st e)as[[[w]|fs|name fs]|]eqn:E;try reflexivity.
pose proof(Ykic _ _ _ _ C(branch_run _ _ _ _ _ E))as X.
destruct(negb _);[exact(IHp1 _ Lim X)|exact(IHp2 _ Lim X)].
- unfold Yam;rewrite Ykid.
destruct(eval st e)as[[[w]|fs|name fs]|]eqn:E;try reflexivity.
destruct(bool_decide(w=n2w 0))eqn:W;cbn[negb andb];[reflexivity|].
destruct(clock st=?0)eqn:Z.
{ exfalso;apply N.eqb_eq in Z.
refine(C(empty_locals st)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite E,W;cbn[negb];rewrite Z;reflexivity. }
assert(Zu:(clock(up st)=?0)=false)by(apply N.eqb_neq in Z;apply N.eqb_neq;change(clock st+d<>0);lia).
rewrite Zu;cbn[negb];apply N.eqb_neq in Z.
assert(W0:w<>n2w 0)by(intro X;rewrite(proj2(bool_decide_spec _)X)in W;discriminate W).
rewrite(Ykif d st Z).
pose proof(Ykic _ _ _ _ C(while_body_run _ _ _ _ E W0 Z))as Cb.
destruct(evaluate(p,dec_clock st))as[r u]eqn:R.
assert(N:r<>Some TimeOut)by(intros ->;exact(Cb _ R)).
rewrite(YBl d _ _ _ _ R N);cbv beta iota zeta.
rewrite(IHp(dec_clock st)ltac:(change(clock st-1<=cap);lia)Cb);f_equal.
destruct(Ykh r)eqn:K;[|reflexivity].
assert(Next:r=None \/r=Some Continue)by(destruct r as[[]|];try discriminate K;auto).
apply Sub;[pose proof(evaluate_clock _ _ _ _ R)as L;change(clock u<=clock st-1)in L;lia|].
exact(Ykic _ _ _ _ C(while_next_run _ _ _ _ _ _ E W0 Z R Next)).
- unfold YgK;rewrite Ykie.
destruct(OPT_MMAP(eval st)_)as[vs|]eqn:A;[|reflexivity].
change(panSem.code(up st))with(panSem.code st);destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|reflexivity].
destruct(clock st=?0)eqn:Z.
{ exfalso;apply N.eqb_eq in Z.
refine(C(empty_locals st)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L,Z;reflexivity. }
assert(Zu:(clock(up st)=?0)=false)by(apply N.eqb_neq in Z;apply N.eqb_neq;change(clock st+d<>0);lia).
rewrite Zu;apply N.eqb_neq in Z;cbv zeta.
assert(En:QJ.entry_call st _ _ b ls sh)by(exists vs;exact(conj A(conj L Z))).
rewrite(Ykig d ls st Z).
pose proof(Ykic _ _ _ _ C(called_run _ _ _ _ _ _ _ En))as Cb.
destruct(evaluate(b,set_locals ls(dec_clock st)))as[r u]eqn:R.
assert(N:r<>Some TimeOut)by(intros ->;exact(Cb _ R)).
rewrite(YBl d _ _ _ _ R N);cbv beta iota zeta.
assert(Lb:clock(set_locals ls(dec_clock st))<cap)by(change(clock st-1<cap);lia).
rewrite(Sub _ _ Lb Cb);f_equal.
destruct r as[[]|];try reflexivity.
destruct o as[[dst[[tag[key h]]|]]|];try reflexivity.
destruct(bool_decide(_=tag))eqn:T;[|reflexivity];apply bool_decide_spec in T;subst.
change(eshapes(up st))with(eshapes st);destruct(FLOOKUP(eshapes st)_)as[sh1|]eqn:Q;[|reflexivity].
change(is_valid_value(up st))with(is_valid_value st).
destruct(_&&_)%bool eqn:V;[|reflexivity];apply andb_true_iff in V as[V1 V2];apply bool_decide_spec in V1.
refine(Sub _ _ _(Ykic _ _ _ _ C(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En R Q V1 V2))).
pose proof(evaluate_clock _ _ _ _ R)as X;change(clock u<=clock st-1)in X;change(clock u<cap);lia.
- unfold YgK;rewrite Ykie.
destruct(OPT_MMAP(eval st)_)as[vs|]eqn:A;[|reflexivity].
change(panSem.code(up st))with(panSem.code st);destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|reflexivity].
destruct(clock st=?0)eqn:Z.
{ exfalso;apply N.eqb_eq in Z.
refine(C(empty_locals st)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L,Z;reflexivity. }
assert(Zu:(clock(up st)=?0)=false)by(apply N.eqb_neq in Z;apply N.eqb_neq;change(clock st+d<>0);lia).
rewrite Zu;apply N.eqb_neq in Z;cbv zeta.
assert(En:QJ.entry_call st _ _ b ls sh)by(exists vs;exact(conj A(conj L Z))).
rewrite(Ykig d ls st Z).
pose proof(Ykic _ _ _ _ C(bound_run _ _ _ _ _ _ _ _ _ En))as Cb.
destruct(evaluate(b,set_locals ls(dec_clock st)))as[r u]eqn:R.
assert(N:r<>Some TimeOut)by(intros ->;exact(Cb _ R)).
rewrite(YBl d _ _ _ _ R N);cbv beta iota zeta.
assert(Lb:clock(set_locals ls(dec_clock st))<cap)by(change(clock st-1<cap);lia).
rewrite(Sub _ _ Lb Cb);f_equal.
destruct r as[[]|];try reflexivity.
destruct(_&&_)%bool eqn:V;[|reflexivity];apply andb_true_iff in V as[V1 V2];apply bool_decide_spec in V1;apply bool_decide_spec in V2.
refine(Sub _ _ _(Ykic _ _ _ _ C(continuation_run _ _ _ _ _ _ _ _ _ _ _ En R V1 V2))).
pose proof(evaluate_clock _ _ _ _ R)as X;change(clock u<=clock st-1)in X;change(clock u<cap);lia.
Qed.
Lemma Ykik m:forall m' p s,(m<=m')%nat ->(N.to_nat(clock s)<=m)%nat ->calm p s ->Ybq charge m' p(up s)=Ybq charge m p s.
Proof.
induction m as[|m IH];intros m' p s Le Lim C.
- destruct m';cbn[Ybq];apply(Ykij _ _ 0);try exact C;try lia;intros;lia.
- destruct m' as[|m'];[lia|];cbn[Ybq];apply(Ykij _ _(N.of_nat(Datatypes.S m)));[|lia|exact C].
intros q t Lt Ct;apply IH;[lia|lia|exact Ct].
Qed.
Theorem Y1Y p s:calm p s ->source_work charge p(up s)=source_work charge p s.
Proof.
intro C;unfold source_work;apply Ykik;[|lia|exact C].
change(clock(up s))with(clock s+d);lia.
Qed.
End Work.
  Definition Yfi(d:N)(s0:state 64 HostMemory)(k:N):Prop:=exists res t,evaluate(QG.entry_call,set_clock k s0)=(res,t) /\res<>Some TimeOut/\d<=clock t.
Theorem YRr d(P Q:_ ->_ ->_ ->_ ->Prop):covered_starts(fun input ctxt s0 k=>Yfi d s0 k ->P input ctxt s0 k) -> (forall input ctxt s0 k,calm QG.entry_call(set_clock k s0) ->P input ctxt s0(k+d) ->Q input ctxt s0 k) ->covered_starts Q.
Proof.
intros A Back input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
pose proof(YikI _ _ Good)as N.
pose proof(YBl d _ _ _ _ Run N)as Run2.
apply Back.
- intros v V;rewrite V in Run;injection Run as<- _;exact(N eq_refl).
- refine(A input Gas out events Beh Cover Req Payload Raw Len ctxt s0(k+d)res(raised d t)Decls D Run2 Good _).
exists res,(raised d t);split;[exact Run2|split;[exact N|]];change(d<=clock t+d);lia.
Qed.
Theorem Ykil d p n:covered_starts(fun _ _ s0 k=>Yfi d s0 k ->YbZ QG.entry_call(set_clock k s0)p n) ->YjL p n.
Proof.
intro A;refine(YRr d _ _ A _).
intros input ctxt s0 k C B s r t w At M Run N W.
pose proof(Y1h _ _ _ _ C At)as Cs.
refine(B(raised d s)r(raised d t)w(Yvq d _ _ _ _ At)M(YBl d _ _ _ _ Run N)N _).
rewrite(Y1Y _ d p s Cs);exact W.
Qed.
Theorem Ykim d s0 k p s r t:Yfi d s0 k ->reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->d<=clock t.
Proof.
intros(res&v&Run&_&Late)At R.
assert(X:clock(snd(evaluate(QG.entry_call,set_clock k s0)))<=clock(snd(evaluate(p,s)))).
{ clear R;induction At as[|q w a u Q IH E];[reflexivity|exact(N.le_trans _ _ _ IH(YF5 _ _ _ _ E))]. }
rewrite Run,R in X;cbn[snd]in X;lia.
Qed.
End IRBackCapBuilderShift.
Module QuO.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH Qai QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QbL QN QG Qa2.
Import QpX Qn4 QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qia Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab Qng Qaw Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX Qb6 QkQ Qcl Qcn QcR Qej Qcy.
Open Scope N_scope.
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Import QvT IRBackCapBuilderShift Qf1 QhE.
Local Opaque evaluate Yi guestAst evaluate_decls.
  Lemma run_clock {F}p(s:state 64 F)r t:evaluate(p,s)=(r,t) ->clock t<=clock s.
Proof. exact(evaluate_clock p s r t). Qed.
Lemma late_start {F}lower p(s:state 64 F):late_run lower p s ->lower<=clock s.
Proof. intro L;destruct(evaluate(p,s))as[r t]eqn:E;pose proof(L r t E);pose proof(run_clock p s r t E);lia. Qed.
Lemma late_everywhere d s0 k:Yfi d s0 k ->forall p s,reached QG.entry_call(set_clock k s0)p s ->late_run d p s.
Proof. intros E p s At r t Run;exact(Ykim d s0 k p s r t E At Run). Qed.
Definition covered_ground input ctxt s0 k:Prop:=let start:=set_clock k s0 in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0/\code start=Yi/\base_addr start=n2w 2701131776/\ YC QG.entry_call start 1/\YB QG.entry_call start 1/\Yf7 start 1.
Theorem covered_ground_holds:covered_starts(fun input ctxt s0 k=>covered_ground input ctxt s0 k).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&_);unfold covered_ground;cbv zeta.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U0&P0).
destruct(Ycd _ _ _ U0 P0)as(U&P).
destruct(proj2 Meter 0 U P)as(_&_&Heads&_).
exact(conj D(conj(proj1 M)(conj B(conj U(conj P Heads))))).
Qed.
Theorem finish_covered:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall en,reached QG.entry_call(set_clock k s0)finish_code en ->cheap_destroys finish_code en).
Proof.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YkiW)).
intros input ctxt s0 k((D&_&B&U&P&Heads) &Entries)E en At.
pose proof(late_everywhere 3 s0 k E _ en At)as L.
pose proof(late_start _ _ _ L)as T.
refine(finish_round input ctxt s0 k 1 en D B Heads U P(Entries en At ltac:(lia))_).
intros r t Run;pose proof(L r t Run);lia.
Qed.
End QuO.
Module QtY.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QaF FrameIterationWork Qa3 QaP QaH Qb7 QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QbL QN QG Qa2.
Import QpX Qn4 QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QaZ QdH Qcs QjX QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qiq Qkh QaF QfW Qfp Ql5 QfY Qa2 Qbp Qb7 QaP Qam Qjv QgZ.
Import QZ QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng Qaw QN QG.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX Qb6 QsG QeW QhQ Qmz Qav QcK QkQ Qcl Qcn QcR Qej Qcy QgJ.
Import QaF FrameIterationWork Qnn Qb7.
Import Qu0 Quv QvX QuX QuO.
Open Scope N_scope.
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Import QvT IRBackCapBuilderShift Qf1 QhE.
Local Opaque evaluate Yi guestAst evaluate_decls.
    Theorem stopped_rounds:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall head x,reached QG.entry_call start driver head ->Yl3 head ->Qbp.driver_prefix head x ->Yam Yap x=true ->2<=clock x ->x=Ydf head).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros head x Hd Done Pre On Late.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
set(start:=set_clock k s0)in*.
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa start M B(Yfb _(proj1 M)Sites))as(U0&P0).
destruct(Ycd _ _ _ U0 P0)as(U&P).
destruct(proj2 Meter 0 U P)as((_&Inside) &_&Layout&_).
destruct(Inside(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots:YM1 start(0+1))by(intros s L R;exact(YGG input ctxt s0 k(0+1)D(YiC _ _ Setters) (proj1(Ym0 start 0(0+1)ltac:(lia)Auth)) (proj1 Meter _ U P)U P s ltac:(lia)R)).
exact(proj2(Yj41 input ctxt s0 k 0 head x D U P Roots Layout Hd Done Pre On ltac:(lia))).
Qed.
Lemma gas_load_word {F}(s:state 64 F)key off base val:FLOOKUP(globals s)key=Some(ValWord base) ->eval s(Ybc key off)=Some val ->exists w,val=ValWord w/\Yl s base off=panSem.Word w.
Proof.
intros H E.
assert(A:eval s(Op asm.Add[Var Global key;panLang.Const(n2w off)])=Some(ValWord(base+n2w off)%w))by exact(YdQ s key base off H).
assert(W:exists w,val=ValWord w).
{ change(eval s(panLang.Load One(Op asm.Add[Var Global key;panLang.Const(n2w off)]))=Some val)in E.
cbn[eval]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
cbn in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
injection E as<-;match goal with|-exists w,Val ?m=_=>let q:=fresh in destruct m as[q];exists q;reflexivity end. }
destruct W as(w& ->);exists w;split;[reflexivity|exact(YlY s _ _ _ A E)].
Qed.
Lemma stopped_no_dispatch {F}(head h:state 64 F):Yl3 head ->Yj h=Yj head ->eval h stop_test=Some(ValWord(n2w 0)) ->False.
Proof.
intros(rec&Cur&Cell)Eq E.
assert(Eg:globals h=globals head)by exact(f_equal(@globals 64 _)Eq).
change(Yl(Yj head)rec 32=panSem.Word(n2w 1))in Cell;rewrite<-Eq in Cell;change(Yl h rec 32=panSem.Word(n2w 1))in Cell.
rewrite<-Eg in Cur.
change stop_test with(Cmp NotEqual(Ybc(strlit "cur_cont")32)(panLang.Const(n2w 0:word 64)))in E.
cbn[eval]in E;destruct(eval h(Ybc(strlit "cur_cont")32))as[v|]eqn:V;[|discriminate E].
pose proof(gas_load_word h(strlit "cur_cont")32 rec v Cur V)as G.
destruct G as(w& -> &G);rewrite Cell in G;injection G as<-.
injection E as E;vm_compute in E;discriminate E.
Qed.
  Definition opcode_place(start head x s h:state 64 HostMemory.HostMemory)(op:prog 64)(k:N):Prop:=reached QG.entry_call start driver head/\~Yl3 head/\Qbp.driver_prefix head x/\Yam Yap x=true/\2<=clock x/\ reached QG.entry_call start Yz s/\Yj s=Yj x/\eval s Yar=Some(ValWord(n2w k)) /\ reached Yz s op h/\Yj h=Yj s.
Definition opcode_cheap(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->cheap_destroys(bodyof f)h).
Theorem destruct_covered:opcode_cheap(strlit "op_selfdestruct")255.
Proof.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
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
- refine(Ya8 _ _ _ Ye5);intros input ctxt s0 k _ c[].
- apply List.Forall_cons_iff in All as[H T];refine(Ya8 _ _ _(Yab _ _ H(IH T))).
intros input ctxt s0 k[Here Rest]d[<-|I];[exact Here|exact(Rest d I)].
Qed.
Example round_codes_checked:List.forallb(fun c=>round_check(fst c)(snd c))((strlit "op_selfdestruct",255)::launch_codes)=true.
Proof. vm_compute;reflexivity. Qed.
Example round_names_checked:forallb(YqG round_names YiV round_allow)(functions guestAst)=true/\excludes_site YiV round_allow YR=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma named_code f:named round_names f=true ->f=strlit "finish_child" \/exists k,List.In(f,k)((strlit "op_selfdestruct",255)::launch_codes).
Proof.
intro N;unfold named in N;apply List.existsb_exists in N as(g&I&E);apply bool_decide_spec in E;subst g.
destruct I as[<-|I];[left;reflexivity|right].
unfold round_names,launch_codes in I;cbn[List.map fst List.In]in I;repeat destruct I as[<-|I];try contradiction;eexists;cbn[List.In launch_codes];eauto 12.
Qed.
Lemma entry_code {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->b=bodyof f.
Proof. intros C E;pose proof(Qca.entry_body _ _ _ _ _ _ C E)as B;first[exact B|exact(eq_sym B)]. Qed.
  Theorem rounds_cheap:List.Forall(fun c=>opcode_cheap(fst c)(snd c))launch_codes ->covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->cheap_destroys YR h).
Proof.
intro Launch.
assert(Seven:List.Forall(fun c=>opcode_cheap(fst c)(snd c))((strlit "op_selfdestruct",255)::launch_codes))by(constructor;[exact destruct_covered|exact Launch]).
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->cheap_destroys(bodyof(fst c))h)_ Seven)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds(Yab _ _ finish_covered All)))).
intros input ctxt s0 r((D&C0&_) &Stopped&Finish&Codes)E h At.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
refine(cheap_through round_names round_allow YR h(proj1 round_names_checked)(proj2 round_names_checked)Ch _).
intros f c y args b ls rt N Ac Here En.
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as Ent.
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
End QtY.
Module QdLd.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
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
Import Qap.
Import SiteTracker.
Import Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qiq Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QkQ Qcl.
Import FrameIterationWork Qcn QtY QrL Qjq QWI.
Open Scope N_scope.
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Import QvT IRBackCapBuilderShift QhE.
Local Opaque evaluate Yi guestAst evaluate_decls.
  Theorem budget_inside_late d region p n:covered_starts(fun _ _ s0 k=>Yfi d s0 k ->forall s,reached QG.entry_call(set_clock k s0)region s ->YbZ region s p n) ->YmP region p n.
Proof.
intro A;refine(YRr d _ _ A _).
intros input ctxt s0 k C B s Hs x r t w At M Run N W.
pose proof(Y1h _ _ _ _ C(reached_trans _ _ _ _ _ _ Hs At))as Cs.
refine(B(raised d s)(Yvq d _ _ _ _ Hs)(raised d x)r(raised d t)w(Yvq d _ _ _ _ At)M(YBl d _ _ _ _ Run N)N _).
rewrite(Y1Y _ d p x Cs);exact W.
Qed.
Example destroy_price_fits:Ykgm<=YE1.
Proof. vm_compute;discriminate. Qed.
Theorem Ykin:List.Forall(fun c=>opcode_cheap(fst c)(snd c))launch_codes ->YmP YR(Yh guestFn_destroy_storage)YE1.
Proof.
intro Launch;refine(budget_inside_late 3 _ _ _ _).
refine(Ya8 _ _ _(rounds_cheap Launch)).
intros input ctxt s0 k Cheap E h At x r t w In _ Run N W.
pose proof(Cheap E h At x In r t w Run N W);pose proof destroy_price_fits;lia.
Qed.
End QdLd.
Module QdLe.
Import Qap.
Import QcZT Q5F Q9o QfI Qlj Qa3 QaP QgQ SiteTracker QaQ Qas QcE.
Import Qbp QhK Qup QcX4 Qbh4.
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
Import Qdv Qcs Qcj QaH Qb7 Qac QJ Qab QcX8 Q60 QhO QcG QY QN Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZe QcZc QcZd QbJ Qa2.
Import QcZf Qcp0 Qcov QcJ Qb1c Qa3 QaP QfH FrameIterationWork QcZb Qai QcE Qbp Qmg Qbw QG QbL Qcdy Qcfq QWu Qzq.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition cleanup_inputs(start head:T)cut:=exists bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns,Yj2x bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\ YkT head(cut+1)(Yj2w bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Import QaX.
Definition Ykio(start:T)lower:=forall head x,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->lower+1<=clock x ->Yb4 start x ->Y7e x/\ (forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->forall ep en r z,follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->lower<=clock z ->YifX en parent prev).
Definition Ykip(x:T)lower:=(forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->forall ep en r z,follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->lower<=clock z ->YifX en parent prev).
Theorem Ykiq input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in 0<cut ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->forall head x,reached QG.entry_call start driver head ->driver_prefix head x ->Yam Yap x=true ->cut+1<=clock x ->Y7e x -> (forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->cut+1+1<=clock x ->cleanup_inputs start head cut) ->Ykip x cut.
Proof.
intros D start Positive U0 P0 Seeds head x H Pre On Late Saved Data.
intros child rec parent prev rest Chain ep en r z Route Edge Run Time.
pose proof(YdD _ _ _ _ _ Route)as Path.
pose proof(Y34 _ _ _ _ Path)as L.
pose proof(evaluate_clock _ _ _ _ Run)as R.
assert(Spent:clock en=clock ep-1)by(inversion Edge;reflexivity).
change(clock ep<=clock x-1)in L.
assert(Tick:cut+1+1<=clock x)by lia.
destruct(Data child rec parent prev rest Chain Tick)as(bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&owns&Pack&Fuel).
destruct(Ycd _ _ _ U0 P0)as(U&P).
destruct(Yj39 bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k head(cut+1)D U P Seeds Pack Fuel)as(Keep&Heads&_).
destruct(Keep x Pre On Tick)as(Hist&Live).
destruct(Heads x Hist On Tick)as(Active&Storage).
pose proof Pack as((Site&Origin&M) & (_&Nib&Sponge&Low&Floor&PL&Bound&Geo&Room) &_&Cover&_).
assert(HeapWords:forall enS,reached driver head Qcs.finish_body enS ->YbC enS log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut(history_setter_heap bs arr tx msg fence first)).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k cut Qcs.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
assert(HighWords:forall enS,reached driver head Qcs.finish_body enS ->YbC enS log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut Yq0).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YYW input ctxt s0 k cut Qcs.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
assert(Setter:forall enS,reached driver head Qcs.finish_body enS ->YbC enS log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yq0 u v/\Yav v)).
{ intros enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Yg0 start Qcs.finish_body enS).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
exact(proj2(YHW input ctxt s0 k cut Qcs.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names ltac:(split;reflexivity)LocalOrigin(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(Yck head x Pre)as Loop.
destruct(Yfo x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(Yifj _ _(proj1(path_mapped _ _ _ _ M Iter))Route)as(a&f&_&Same&Epi&Test&End).
assert(Eq:Yj en=Yj f)by(transitivity(Yj(set_var(strlit "err2")(ValWord(n2w 0))ep));[inversion Edge;reflexivity|exact End]).
exact(Yifi bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head cut M(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Bound Geo Setter x a f en z r child rec parent prev rest Pre On Late Hist Live Same Active Storage Saved Chain Epi Test Eq(reached_trans _ _ _ _ _ _ Iter(reached_child _ _ _ _ _ _ Path Edge))Run Time).
Qed.
Theorem Ykir input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in 0<cut ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) -> (forall head x,reached QG.entry_call start driver head ->driver_prefix head x ->Yam Yap x=true ->cut+1<=clock x ->Yb4 start x ->Y7e x/\(forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->cut+1+1<=clock x ->cleanup_inputs start head cut)) ->Ykio start cut.
Proof.
intros D start Positive U0 P0 Seeds Inputs head x H Pre On Late Bank.
destruct(Inputs head x H Pre On Late Bank)as(Saved&Data).
split;[exact Saved|].
exact(Ykiq input ctxt s0 k cut D Positive U0 P0 Seeds head x H Pre On Late Saved Data).
Qed.
Import Qap.
Import QcZT Q5F Q9o QfI Qlj Qa3 QaP QgQ SiteTracker QaQ Qas QcE.
Import Qbp QhK Qup QcX4 Qbh4.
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
Import Qdv Qcs Qcj QaH Qb7 Qac QJ Qab QcX8 Q60 QhO QcG QY QN Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZe QcZc QcZd QbJ Qa2.
Import QcZf Qcp0 Qcov QcJ Qb1c Qa3 QaP QfH FrameIterationWork QcZb Qai QcE Qbp Qmg Qbw QG QbL Qcdy Qcfq QWu Qzq.
Import Qcp1 Qjo QjG Qia QtX QsG.
Import Qcp8 Qbc7.
Import Qcp9.
Theorem Ykis input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj4C start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Later Layout Roll Saved.
apply(Ykir input ctxt s0 k cut D ltac:(unfold cut;lia)U P Seeds).
intros head x At Pre On Time Bank.
split;[apply Yj4B;exact(Saved head x At Pre On Time Bank)|].
exact(Yj4A input ctxt s0 k cut D U P Seeds Heads Later Roll head x At Pre On).
Qed.
End QdLe.
Module QdLf.
Import QdLe.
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
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import QcpM.
Open Scope N_scope.
Theorem Ykit input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj5P start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Disp.
apply(Ykis input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(Yj4a input ctxt s0 k cut D U P Seeds).
intros head x y At Pre On Run Ony Time Old.
destruct(Yj4b input ctxt s0 k cut D U P Seeds Heads Meter Roll head x y At Pre On Run Ony Time)as(Open&Bank).
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D):mapped start) (reached_trans _ _ _ _ _ _ At(Yck head x Pre)))as Mx.
destruct(Yaz YA YR(dec_clock x))as(j&W).
destruct(Ym9(dec_clock x)y j(proj1 Mx)Run W)as[Step|(pc&u&b&n&Pc&Byte&Call&_&End&_)].
- exact(Yj5O input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll At Pre On Run Ony Time Bank Step Old).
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
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import lemmas.
Import QcpM.
Import QQ FrameIterationWork QaF Qab Qay Qao Qaa Qa7 QJ QG QaH Qbp QcpE Qah QY Qcj Qac Qa3 Qbu.
Import QmM QCy Qad QeY Qaw QaQ QcpO QbcC QbcH QbJ Qgp QcpL Qcm QlP QcpP Qb7 QaI Qsu QtX Q1E QhK QfI Qas Qap QbL.
Import QcPj QWw Q54 BBCopy Qqi.
Import QaG QcpQ.
Open Scope N_scope.
Theorem Ykiu input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj5d start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(Ykit input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(Yj5Z input ctxt s0 k cut D U P).
intros head x y H Pre On Run Ony Time Old Open Bank pc u b site Pc Fetch Call End Mark Ext.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(reached_trans _ _ _ _ _ _ H(Qcj.Yck head x Pre))as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Yfo x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(Yaz YA YR(dec_clock x))as(j&W).
destruct(classic(YbS(dec_clock x)y j))as[Step|Go].
{ exact(Yj5O input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(Yk6 _ _(dec_clock x)y j pc(proj1 Mx)Iter Run W Go Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Yas _ _ _ _(Qcj.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(Yj49 input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Live.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaC x ev rec tail)by exact(conj Ev(conj Cur Ch)).
destruct(classic(Yj5a b))as[Plain|Other].
- destruct(Yj5b input ctxt s0 k site u ev rec b D Mx Site Plain Fetch Fr Gap Ex Call)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
- destruct(N.eq_dec(w2n b)64)as[Hash|Other64].
2:{ pose proof(Y0o input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Past.
destruct(Past x Pre On ltac:(lia))as(base&n& (G0&ev0&rec0&E&_&Al&_) &Cap).
assert(Pay:Y0u x).
{ split;[exists n;split;[exact G0|unfold YazO;lia]|].
intros child A;unfold YF in A,E;rewrite E in A;injection A as<-;exact Al. }
destruct(YEO _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(YiGX x site Pay eq_refl Ready)as(Copy&Store&_).
assert(Ts:cut<=clock site)by(change(cut<=clock x-1);lia).
exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64(Yvk start site cut M(Yaa _ _ _ D)U P Site Ts)Copy Store). }
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as((hp&old&fresh&warm&_&_&Max&B&T&F&Msg&EndHeap&Ptr&_) &_).
change(w2n Yy)with scratchStart in Max.
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hash in Fetch.
destruct(Yj5c input ctxt s0 k site u ev rec bs D Mx Site Fetch Fr Gap Ex Ptr ltac:(lia)Call)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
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
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import lemmas.
Import QcpM.
Import QQ FrameIterationWork QaF Qab Qay Qao Qa7 QJ QG QaH Qbp QcpE Qah QY Qcj Qac Qa3 Qbu.
Import QmM QCy Qad QeY Qaw QaQ QcpO QbcC QbcH QbJ Qgp QcpL Qcm QlP QcpP Qb7 QaI Qsu QtX Q1E QhK QfI Qas Qap QbL.
Import QcpQ QfY Qbe4 QfW Qaa QaG QcPj QWw Q54 BBCopy Qqi QbD.
Import QcpR.
Open Scope N_scope.
Theorem Ykiv input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj5i start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(Ykiu input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store.
destruct(Yj5h site b Ext Other Other64 Copy Store)as[W|Test].
{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_&_&Buf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaC x ev rec tail)by exact(conj Ev(conj Cur Ch)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
destruct(Yj5f input ctxt s0 k site u ev rec b D Mx Site Test Fetch Fr Gap Ex Buf Arena Call)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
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
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import lemmas.
Import QcpM.
Import QQ FrameIterationWork QaF Qab Qay Qao Qa7 QJ QG QaH Qbp QcpE Qah QY Qcj Qac Qa3 Qbu.
Import QmM QCy Qad QeY Qaw QaQ QcpO QbcC QbcH QbJ Qgp QcpL Qcm QlP QcpP Qb7 QaI Qsu QtX Q1E QhK QfI Qas Qap QbL.
Import QcpQ QfY Qbe4 QfW Qaa QaG QcPj QWw Q54 BBCopy Qqi QbD.
Import QcpR QbTD Qbgu QdM Qco Qee QcpS.
Open Scope N_scope.
Theorem Ykiw input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->saved_log_left start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(Ykiv input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W.
destruct(classic(160<=w2n b<=164))as[Hit|OtherLog].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& ((_&Full) &_) &_).
destruct(Full ev rec tail C)as((l&X0) &_).
pose proof(YfR x site root stack ev rec tail l N eq_refl eq_refl X0)as X.
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch.
assert(Buf:Yad site ev)by exact Bf.
destruct(Ywc site ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybx site ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdU site ev)as Al.
destruct(YgDJ start site u root stack ev rec tail l(w2n b)_ _ M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(Bank&_).
apply(YBs x y site u ev rec tail root stack C N eq_refl End Bank).
intros i Choice;refine(YgkE start site u root stack ev rec tail l(w2n b)_ _ _ M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al _(proj2(Yz5 ev rec i Fe Gap Choice))Call).
unfold saved_slot;rewrite Yq by(pose proof(w2n_lt ev);lia).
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
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import lemmas.
Import QcpM.
Import FrameIterationWork Qa7 QaH Qbp QcpE QY Qcj Qa3.
Import QmM QCy Qaw QaQ QcpO QbcC QbcH QbJ QcpL Qcm QlP QcpP Qb7 QaI Qsu QtX Q1E QhK QfI Qas QbL.
Import QcpQ QfY Qbe4 QfW QaG QcPj QWw Q54 BBCopy Qqi.
Import QcpR QbTD Qbgu Qco Qee QcpS.
Import QT Qaa QsI Qay Qab SiteTracker Qao Qkh.
Import Qgp QeY QdM QD2 QaF Qap QbD Qah Qzs Qfp QQ Qbu Qac QJ Qey Qmi QG Qad QcpT.
Open Scope N_scope.
Theorem Ykix input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj5n start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(Ykiw input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog.
destruct(N.eq_dec(w2n b)93)as[Hit|Other93].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as(Rt&_&Before&After&_&_&_&J&Cap).
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(Yj5m input ctxt s0 k site u ev rec bs pl rows n bo arr tx log _ msg fence first D Site Fetch Call Ex Fe Gap Rt Before After J Cap)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack C N eq_refl End Words Slots).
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
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import lemmas.
Import QcpM.
Import QQ FrameIterationWork QaF Qab Qay Qao Qa7 QJ QG QaH Qbp QcpE Qah QY Qcj Qac Qa3 Qbu.
Import QmM QCy Qad QeY Qaw QaQ QcpO QbcC QbcH QbJ Qgp QcpL QlP QcpP Qb7 QaI Qsu Q1E QhK QfI Qas Qap QbL.
Import QcpQ QfY Qbe4 QfW Qaa QaG QcPj QWw Q54 BBCopy Qqi QbD.
Import QcpR QbTD Qbgu QdM Qco Qee QcpT QcpU QcpV QYd QrE Qdl QtX Qcm QcpW.
Open Scope N_scope.
Theorem Ykiy input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->saved_self_left start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(Ykix input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H(Qcj.Yck head x Pre)))as Mx.
destruct(Yaz YA YR(dec_clock x))as(j&Work).
destruct(Yj5r(dec_clock x)y u pc j(proj1 Mx)Run Work Pc Call)as[Step|Ty].
{ exact(Yj5O input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
destruct(N.eq_dec(w2n b)71)as[Hit|Other71].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 ltac:(lia)). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Yas _ _ _ _(Qcj.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Yj5q input ctxt s0 k(cut+1)head D U1 P1 Seeds Heads H ltac:(lia)Open(Y0o input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)x Pre On ltac:(lia)ev rec tail C)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&Ix&Target).
pose proof(Yfg x site _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yfh bs tx msg fence first x site ev eq_refl Target)as T.
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YiBY input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first D U P Site Fetch Call ltac:(lia)Ex Bf Fe Gap Index T)as(Words&_).
apply(YBs x y site u ev rec tail root stack C N eq_refl End Words).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
exact(Yj5p input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first D U P Site Fetch Call ltac:(lia)Ex Fe Gap Index T addr Clear(proj2(Yz5 ev rec i Fe Gap Choice)) (YJ7 site ev rec addr _ Clear(conj Ex eq_refl))).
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
Import QJ QG QaF Qai Qbu Qbe4 QM7 Qfp QQ Qah Qac QY QaH Qbp QaP Qa3 FrameIterationWork Qcp9 Qsu Qab QmM QcpP BBCopy QaG QcpR QcpE QcJ Qjo QjG Qia QcpW QbJ Qk4 QdM Qzs Qey QbZ Qmi QbD QhV QcSI Qaa QbcC QeY.
Import QcpX.
Open Scope N_scope.
Theorem Ykiz input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj5u start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(Ykiy input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu.
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|NotAcc].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Ygt start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yj site=Yj x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfT input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycx site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya0 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(YeY(Yj x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yad site ev)by(change(Yad(Yj site)ev);rewrite Eq;exact Bf).
pose proof(Ygw site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct(YiMU input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YBs x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(Yz5 ev rec i Fe Gap Choice)as(Unt&Hand).
exact(Yj5t input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak addr D Acc Site U P ltac:(lia)Floor Order Nest(YcS site ev rec Ex) (conj X(conj C(fun _ _=>eq_refl)))Handles(proj2 L)Clear Hand Unt(proj1 Clear) (YJ7 site ev rec addr _ Clear(conj Ex eq_refl))Fetch Call).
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
Import QJ QG QaF Qai Qbu Qbe4 QM7 Qfp QQ Qah Qac QY QaH Qbp QaP Qa3 FrameIterationWork Qcp9 Qsu Qab QmM QcpP BBCopy QaG QcpR QcpE QcJ Qjo QjG Qia QcpW QbJ Qk4 QdM Qzs Qey QbZ Qmi QbD QhV QcSI Qaa QbcC QeY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy Qgp QeY QdM QaF Qaa QaG QbD Qah Qfp QQ Qbu Qac Qai QJ Qab Qey QG.
Import QcpX QcSL QcpZ.
Open Scope N_scope.
Theorem Ykj0 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj60 start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(Ykiz input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc.
destruct(N.eq_dec(w2n b)60)as[Hit|Other60].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Ygt start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yj site=Yj x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfT input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycx site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya0 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(YeY(Yj x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yad site ev)by(change(Yad(Yj site)ev);rewrite Eq;exact Bf).
pose proof(Ygw site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YiMW input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YBs x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(Yz5 ev rec i Fe Gap Choice)as(Unt&Hand).
assert(Ne:forall j,j<=40 ->addr<>(ev+n2w j)%w).
{ intros j J EqA;apply(f_equal w2n)in EqA;pose proof(proj1(proj2 Fe))as Hi;change(w2n ev+280<=2965299200)in Hi.
destruct Clear as(_&Top&_).
rewrite Yq in EqA by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Yj5z input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia)addr(conj Clear(conj Unt(conj(proj1 Clear)(conj(Ne 32 ltac:(lia))(Ne 40 ltac:(lia))))))Hand(YJ7 site ev rec addr _ Clear(conj Ex eq_refl))).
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
Import QaF Qmi QJ QT Qab SiteTracker QG Qap Qai QbD BBCopy QmM QQ Qah Qzs Qac Qbe4 Qaa QbcC QeY QY Qee Qzk QbhU QaH Qbp QaP Qa3 FrameIterationWork Qcp9 Qsu QcpP QaG QcpR QcpE QcJ Qjo QjG Qia QcpZ Qbu QbJ Qk4 QdM QfJ QcLN.
Import Qcpa.
Open Scope N_scope.
Theorem Ykj1 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj62 start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(Ykj0 input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60.
destruct(N.eq_dec(w2n b)84)as[Hit|Other84].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Ygt start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yj site=Yj x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof(Storage x Hist On ltac:(lia)ev rec tail Chain)as Stored.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x site _ Eq Stored)as StorageSite.
destruct(Yi3R input ctxt s0 k site ev rec bs pl rows n bo arr tx log _ msg fence first aa ak D Site(proj2 L) (proj1 StorageSite))as(Head&_).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(saved_load_dispatch input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first aa ak D Site Fetch Call Ex Fe Gap(proj2 L)U P ltac:(lia)Head Bf Copy Arena)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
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
Import Qmi SiteTracker QG Qai QbD BBCopy Qah Qzs Qac Qbe4 QbcC QY Qee Qzk QbhU QaH Qbp QaP Qcp9 Qsu QcpP QcpR QcpE QcJ Qjo QjG Qia QcpZ Qk4 QdM QfJ QcLN.
Import Qcpa Q1F QdL QcpL QcpO QM7 QbZ Qbc7 Qgp QmM QeY QbJ QaG QaQ Qbu Qb4 Q8y Qcm QJ Qa3 QbSK QlP Qbe QT Qaa Qap QQ Qao Qay Qa7 Qum QbM QaF Qab.
Import FrameIterationWork.
Import Qcpb.
Open Scope N_scope.
Theorem Ykj2 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->Yj65 start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(Ykj1 input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yaz YA YR(dec_clock x))as(j&Work).
destruct(classic(YbS(dec_clock x)y j))as[Step|Go].
{ exact(Yj5O input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(Yj64(dec_clock x)y u j pc(proj1 Ms)Run Work Go Pc Call)as Out.
destruct(classic(Ye6 site b))as[Price|No].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No(YBk(dec_clock x)y j pc b Pc Fetch No W)). }
destruct Price as[Paid|Short].
{ destruct(Yw5 _ W)as(J&Ji&_).
exfalso;exact(Yi1X b Ext J Ji(fun E=>Other(or_intror(or_introl E)))Paid). }
destruct Bank as(ev&rec&tail&root&stack&Live0&Nest&Spill&_).
pose proof(proj1 Live0)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(B:YdX site u ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfet site u ev rec b E Fetch Ms Fr Gap Live0 Call).
- change(YF site ev)in Ev;unfold YF in Active,Ev;rewrite Ev in Active;injection Active as<-.
exact(Yg2l site u ev rec b Ms Fr Gap Live0 Test Fetch Call). }
apply(YBs x y site u ev rec tail root stack Chain Nest eq_refl End B).
intros i I;destruct(Yz5 ev rec i Fr Gap I)as(A&C).
exact(proj2(Yfev site u ev rec b Short Fetch Ms Fr Gap(proj1 Live0)Call)_ A C).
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
Import Qmi SiteTracker QG Qai QbD BBCopy Qah Qzs Qac Qbe4 QbcC QY Qee Qzk QbhU QaH Qbp QaP Qcp9 Qsu QcpP QcpR QcpE QcJ Qjo QjG Qia QcpZ Qk4 QdM QfJ QcLN.
Import Qcpa Q1F QdL QcpL QcpO QM7 QbZ Qbc7 Qgp QmM QeY QbJ QaG QaQ Qbu Qb4 Q8y Qcm QJ Qa3 QbSK QlP Qbe QT Qaa Qap QQ Qao Qay Qa7 Qum QbM QaF Qab.
Import FrameIterationWork.
Import Qcpb Qcpc Qr6 QoX QcpT Qgv Qcpd Qcpe.
Open Scope N_scope.
Theorem Ykj3 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->dispatch_ready 85(Yxx cut)start cut ->Yj6F start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Rest.
apply(Ykj2 input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After.
destruct(N.eq_dec(w2n b)85)as[Hit|Other85].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85). }
destruct(Yw5 _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Writes head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Ygt start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yj site=Yj x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Yj6C input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first tail l aa ak D Site Fetch Call X Fe Gap(proj2 L)U P ltac:(lia) (Cells ev rec Ex Fe Gap)Bf)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Theorem Ykj4 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->dispatch_ready 85(Yxx cut)start cut ->dispatch_ready 255 Yt9 start cut ->Yj6H start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Rest.
apply(Ykj3 input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85.
destruct(N.eq_dec(w2n b)255)as[Hit|Other255].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _).
clear -W OtherLog Other93 Other71 NotAcc Other60 Other84 Other85 Other255.
unfold Yj5g in W;cbn[List.In]in W|-*;intuition lia. }
destruct(Yw5 _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Destroy head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Yj6E input ctxt s0 k site u ev rec cut D U P Site Fetch Call ltac:(lia) (Cells ev rec Ex Fe Gap)Bf Fe Gap)as(Words&Slots).
exact(YBs x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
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
Import SiteTracker QbD BBCopy Qzs Qbe4 QbcC Qee Qzk QbhU Qsu QcpP QcpR QcpZ Qk4 QdM QfJ QcLN.
Import Qcpa Q1F QdL QcpO QM7 QbZ Qbc7 Qgp QmM QeY QbJ QaG Qbu Qb4 Q8y Qcm QbSK QlP Qbe QT Qaa Qap Qa7 Qum QbM Qcpb Qcpc Qr6 QoX QcpT Qcpe Qo7 QcpD Qa2 QaQ Qim Qmi Qgv QaR.
Import QG QJ QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QaF Qab QcpE Qai QcJ Qjo QjG Qia QcpF Qac QY Qcj QQ Qah Qay Qao QcpL.
Import lemmas.
Import QcpM.
Import QQ FrameIterationWork QaF Qab Qay Qao Qaa Qa7 QJ QG QaH Qbp QcpE Qah QY Qcj Qac Qa3 Qbu.
Import QmM QCy Qap Qad QeY Qaw QaQ QcpO QbcC QbcH QbJ Qgp QcpL Qcm QlP Qcpf.
Open Scope N_scope.
Theorem Ykj5 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start(cut+1) ->Ypb start(cut+1) ->YoU start(cut+1) ->Yf7 start cut ->Yf7 start(cut+1) ->dispatch_ready 85(Yxx cut)start cut ->dispatch_ready 255 Yt9 start cut ->Y1F start cut ->Yj6K start cut ->Ykio start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Ready Rest.
apply(Ykj4 input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes Destroy).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&_).
destruct(Ready head bs pl rows n bo arr tx log buf msg fence first(fun z=>exists owns,Y7 z bs tx msg fence first owns/\Yjv head msg owns)H(fun _ A=>A))as(_&_&_&Route&_).
pose proof(proj2(Route x y j Pre On Run Ony ltac:(lia)Bank Work pc u b Pc Site Fetch Call Go Out No W Kind Arena ev rec tail root stack Chain Ex Nest Bf))as Result.
exact(Yj6J start cut x y site u ev rec tail root stack Chain Nest eq_refl End Result(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result)).
Qed.
End QdLf.
Module QdLg.
Import Qcpi QcTS.
Import Qo7 QdL Qod QCY.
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
Import QmN.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qhx Qgr Qb6 QZg Qai QeW QJ QcJ QbL Qgs QG QmN Qga Qee Qqg Qeb Qd0I Qd0K Qd0M QpJ Qod Qpx QdLe QdLf.
Open Scope N_scope.
Lemma Ykj6 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yob start(lower+1) ->YXO start lower ->Yqx start(lower+1) ->YA0 start(lower+1) ->YAe start(lower+1) ->YiCK start(lower+1) ->lower+1<=clock start ->Ykio start(lower+1).
Proof.
intros D start U P Hist(Warm&Roll&_)Light Paid Cr Memory.
intro In.
destruct(Ycd _ _ _ U P)as(Up&Pp).
destruct(proj2 Hist(lower+1)ltac:(lia)Up Pp)as(((_&_&Meter) &Sites) &_&NextRoll&_).
destruct(Sites In)as((Seeds&_) &_&_&Heads&_).
pose proof Light as(_&_&Destroy&_&_&Writes&Core).
pose proof(YiH9 input ctxt s0 k(lower+1)D U P Warm Core Paid Cr)as Launch.
pose proof(YiPZ input ctxt s0 k(lower+1)D U P Warm Light Paid Cr Memory)as Dispatch.
exact(Ykj5 input ctxt s0 k lower D U P Seeds Heads Meter Roll NextRoll Writes Destroy(YiVf input ctxt s0 k(lower+1)D U P Warm Paid Cr Launch Dispatch) (YjSp input ctxt s0 k(lower+1)D U P Seeds Heads Meter)).
Qed.
Lemma Ykj7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in meter_steps start ->YoL start ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower+1<=clock start ->Ykio start(lower+1).
Proof.
intros D start Steps(T&Full).
pose proof(fun cut U P=>conj(proj1(proj1(Full cut U P)))(proj2(Full cut U P)))as Joint.
intros U P.
destruct(Steps lower U P)as((Core&Se&_) &Sender&Create&Self&Transient&Storage&_&Logs&Destruct&Writes).
pose proof(Y5F start(lower+1)(conj T Full))as HistL.
specialize(Core HistL);specialize(Sender HistL);specialize(Create HistL);specialize(Self HistL);specialize(Transient HistL);specialize(Storage HistL);specialize(Logs HistL);specialize(Destruct HistL);specialize(Writes HistL).
pose proof(conj Logs(conj Destruct Writes))as Other.
pose proof(proj1(proj1(Joint lower U P)))as StepsAt.
destruct(Ycd _ _ _ U P)as(Up&Pp).
assert(Paid:YA0 start(lower+1)).
{ exact(YjSr input ctxt s0 k lower D U P(proj1(proj2(Full lower U P)))Core Sender). }
exact(Ykj6 input ctxt s0 k lower D U P HistL(proj2(Full lower U P)) (conj Self(conj Logs(conj Destruct(conj Transient(conj Storage(conj Writes Core))))))Paid Create(proj1(proj2(proj1(Joint lower U P))))).
Qed.
Import QCY.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAk Qgr Qai QeW QJ QcJ Qga Qhx Qpx QGN Qd1Q.
Import QsG Qd14 Qd11 QaP FrameIterationWork Qa3 QaH Qbp.
Import QdL Qgs Qcl Qej QcR Qsp Qaw QbL Qcy Qb6.
Theorem Ykj8:covered_starts(fun _ _ s0 k=>1<=k ->Ykio(set_clock k s0)1).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(YkKa input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Sites&Steps&Later&Arrays&Merge).
assert(Metered:Qpx.meter_steps(set_clock k s0)).
{ intros lower U P;destruct(Steps lower U P)as(Core&Sender&Create&Self&Transient&Storage&Paid&Other).
refine((conj Core(conj Sender(conj Create(conj Self(conj Transient(conj Storage(conj _ Other)))))))).
intros Seeds Prior Meter Tr Au;destruct(Ycd _ _ _ U P)as(U1&P1).
apply(YjIy input ctxt s0 k(lower+1+1)D U1 P1).
refine(YjTM input ctxt s0 k D _ lower U P Seeds Prior Meter Tr Au).
intros cut Uc Pc;destruct(Steps cut Uc Pc)as(_&_&_&_&_&_&Pay&_).
exact Pay.
}
pose proof(YjTJ input ctxt s0 k D Metered)as History.
destruct(Ycn input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Sites0&_).
pose proof(Yaa _ _ _ D)as Bs.
destruct(Yfa(set_clock k s0)M Bs(Yfb _(proj1 M)Sites0))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
exact(Ykj7 input ctxt s0 k 0 D Metered History U1 P1).
Qed.
End QdLg.
Module QdLh.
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
Import QN QT QJ Qaf Qaq Qav QcT QaW Que QU QbX Qab Qbv.
Open Scope N_scope.
Import Qam Qmt Qcu Qag QaG.
Local Abbreviation root:=Ydt.
Local Abbreviation union:= (Yh guestFn_htab_union_into).
Import Q8e.
Local Opaque Yi evaluate.
Theorem destination_exists {F}(start en:state 64 F)parent:code start=Yi ->YF start parent ->reached root start union en ->exists dst,Ya en(strlit "dst")dst.
Proof.
intros Code Ev R. destruct deletion_checks as(Decl&Parents&Closed&Sites&Check&Fn).
destruct(Ygm union_header(fun _=>false)named_union Decl Parents root start en union Code eq_refl eq_refl R eq_refl)as(site&caller&At&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:Yf8T site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YaR _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(Yc7 _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _ Code Check At))Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals&Args&Lookup&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybc(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller(YlN 136))as[src|]eqn:S;[|discriminate].
injection Args as<-.
unfold Ybc in T;cbn[eval]in T;rewrite(YdQ caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word(memory caller)(parent+n2w 136)%w)in T;injection T as<-.
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ At),Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate].
exists(load_table(memory caller)parent 136);reflexivity.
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
Import QaG QJ Qaf QN QT Qap QQ ProtectedGlobal Qag QcK Qk2 Qcu SiteTracker Qaq QZ.
Import panSem.
Import Qk2 Qdx QpI.
Import QSu QRp QaG QU QN QT Qaf QQ QZ ProtectedGlobal Qaq Qas Qae Qab Qap.
Import Qb5y Q9X QaQ Qbv Q9y Qb5z Qb60 Qam QaM Qav Qag QcK Q2V QJ.
Import SiteTracker QtL QDq.
Import lemmas.
Import QT QN QU Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import QZ Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw Qag CoreSites2 SiteTracker Qam Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QT QN QQ QZ Qgk QaG QaH QJ Qaf Qa3 QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qam Qag Qcs Qjc QcG Qby Qae Q2V QRp QcK Qaq.
Import extra.
Import Qvj.
Import QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QAJ Qmt QZ Que Qap QaG Qaq QQ Qae QN QT QJ QU Qbv Qab Qag.
Import Qk2 Qlc Qav.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ Qag ProtectedGlobal Qae.
Import Qam Qaq Qaf.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA QaW QcT Qef QgV Qow QiB QJZ QLT QLE QbX QtK Qcu QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR Qbb QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef Qav.
Import Classical.
Import QbX Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby Qaf.
Import QeG QaH FrameIterationWork Qab.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 QtL QU Que QaG Qap QZ SiteTracker QbRO QJ QQ QT QN Qbv QAJ ProtectedGlobal.
Import QaQ Qmt QRk QhD QcT QaW Qbp Qaq Qav QaX Qef Qag Qcu Qbb.
Import Qam Q7l Qae QbRy Qcs QbRq QKh QE1 QbAZ Q3y Q8e QPQ QAv QAZ Qgb.
Open Scope N_scope.
Theorem packet_destination {F}(u:state 64 F)child parent prev:mapped u ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YF u parent ->Ya u(strlit "child")child ->YEa u parent prev ->forall en,reached root u union en ->exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst/\ YnX en dst keys nodes ord cap size stride.
Proof.
intros Mu Fr Above Low Gap Act Ch(tab&keys&nodes&ord&cap&size&stride&Htab&R&Order&Own&Rb&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold Yl in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp&Ptr&Limit).
rewrite<-Etab in Own,R,Order.
intros en At;destruct(destination_exists u en parent(proj1 Mu)Act At)as(dst&D).
destruct(Yf8V u en parent dst(proj1 Mu)Act At D)as(caller&Call&Mem2&Dom2& ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(YfR4 u parent child Mu Act Ch Above Fr)Own keys nodes ord cap size stride R Order caller Call)as(Field&Keep).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite<-Etab;unfold load_table;now rewrite Field).
rewrite E in D;rewrite Etab in R,Order,Keep.
destruct(Yf7A u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop&Ptr' &Lo&Hi).
assert(Re:YnX en tab keys nodes ord cap size stride).
{ refine(YWM u en tab keys nodes ord cap size stride R(YbH _ _ _ _ At)_ _).
- intros low(h&H&B&_);unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists tab,keys,nodes,ord,cap,size,stride;exact(conj D Re).
Qed.
End QdLh.
Module QdLi.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qaa Qap QaG Qa2 Qbjn QY Qby Qup Qmv Qwr Qad QJs QU Qab QZ QT QQ Qac QJ QcQb QcQa QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QcQa QN QG QaT.
Import words alignment.
Import QcQb Qac QZ QT QU Qcs Qaa Qap QaG QQ QJ QcQl QcQa QY QN QG Qby Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN Qai QN QT QJ QaM Qdc QQ QY QaX Qad Qah QG QU Qaa QhI QaI Qbw QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap Qac QaT QZ.
Import panSem.
Import Qas QT QU QQ QO5 Qac QJ Qab QN QaT Qad Qnu Qap QG Qai Qc7 Qa9 Qaa Qat QbaY QY Qah.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QZ QT QU Q7l Qcs Qaa Qap QbJ QaG QQ QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN QG Qa2 Qby Qad QY Qac QjJ Qia Qcp4 Qcp2.
Import SiteTracker QbRb Qwa QcQa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcp2 Qcp6 QbAp Q8e Qac QaQ Qap QQ QRk Q3y QF4 Qe0.
Import SiteTracker QtL QZ QT QU.
Import QaG Qab QJ.
Import QP2 Qmt QN QhD QAJ Qup Qad Qaa.
Import Qsu Qia QfH QdKv Qbu QjX QfB Qcj Qa3 QaP QaH Qbp Qug Qua Qrm Qyz Qts Qgf QeY Qit Qai Qbw FrameIterationWork QbJ Qb7.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Import QdKz QdLh QdLe QcpK QfB QbF QE1.
Lemma exact_site {F}(iter site:state 64 F):follows_route YwE YR iter YmH site ->exists ep,site=set_var(strlit "err2")(ValWord(n2w 0))ep.
Proof.
intros(q1&s1& [= <-] &E1&q2&mid& [= <-] &E2&q3&s3& [= <-] &E3&q4&s4& [= <-] &E4&q5&ep& [= <-] &E5&q6&s6& [= <-] &E6&q7&last& [= <-] &E7&_& ->).
exists s6;inversion E7;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end.
Qed.
Theorem finish_destination input ctxt s0 k(fin u en:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start 1 ->Ykio start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->Ykh5 start ->Ykh6 start ->reached QG.entry_call start Qcs.finish_body fin ->2<=clock fin ->reached Qcs.finish_body fin Ydt u ->reached Ydt u(Yh guestFn_htab_union_into)en ->exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst/\ YnX en dst keys nodes ord cap size stride.
Proof.
intros D start Heads Price(r&z&Top&Ztime)U P Live Stop Fin Fclk Vu Ven.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdDM start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(Yfo pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(Yas _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiFH input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ydyd _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(YdyO _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(Yl3 head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Y9W input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YZc start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yl in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yq by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
pose proof Bank as Bank0.
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaK _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YF fin child)by(unfold YF;rewrite Ke;exact Ev).
destruct(YZc start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yl pre rec 16=panSem.Word kd).
{ unfold Yl in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yq by lia;lia. }
assert(K:Yl pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg7e pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaC pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yl fin rec 0=panSem.Word parent).
{ unfold Yl in G0|-*;rewrite Hi;[exact G0|change(w2n Yy)with scratchStart;rewrite Yq by lia;lia]. }
pose proof(QAv.YifF fin u _(proj1 Mf)Vu(proj1 QAv.YifG))as Lu.
destruct(Ykh2 fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag&Kid&ActU&sn&m&v&ww&Psn&Fsn&Ks&Pre&Skip&Eq).
destruct(exact_site _ _ Route)as(ep0& ->).
destruct(evaluate(Qcs.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya7 _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact(packet_destination u child parent prev(path_mapped _ _ _ _ Mf Vu)Fp ltac:(lia)Sc Gp1 ActU Kid(YfC _ _ _(Yj5J fin u parent prev Ready Lu))en Ven).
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
Import QT QU QN Qao Qay QBQ Qd1 QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qa7 Qap Qbe QpR.
Import alignment.
Import QbM Qcz Qcg QaL Qau Q99.
  Theorem Ykj9 {F}(s t:state 64 F)(tab heap nodes:word 64)cap stride ret k:mapped s ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Yan s tab 80(n2w cap) ->Yan s tab 8(n2w stride) ->Yan s tab 40 nodes ->aligned 3 nodes ->YU tab 88 nodes((cap+1)*32) -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_htab_grow)s=Some k ->forall C,96<=C ->k+C*room t<=471+C*room s.
Proof.
intros M T H L B End Cap Size Ns A Sep Place Fit Big Run Work C Rate.
pose proof(YaaY s t tab cap stride ret k M T(proj1 Cap) (proj2 Cap) (proj1 Size) (proj2 Size)Fit Run Work)as Price.
unfold YaaW in Price.
destruct(Yf69 s t tab heap nodes cap stride ret(proj1 M)T H L B End Cap Size Ns A Sep Place Fit Big Run)as(ns&os&hp&_&_&_&Keys&Nodes&Ord&Lim&_&_&_&Ptr&_).
rewrite(Ytr s heap H L),(Ytr t hp Ptr Lim).
clear - Keys Nodes Ord Lim Price Rate.
assert(Units:forall n,Yr8 n<=n)by(intros n;unfold Yr8;lia).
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
End QdLj.
Module QdLk.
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
Import QT QU QN Qbe QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr7 Qbe Qao Qay Qt2 Qjj QZ QbM Qa8 Qk9 QqT QQ QcL QiF Qbg Qap Qd1.
Import Qae Qad QpR Qtu Qcz Qcg QaL Qau QdLj QdJx.
Import alignment.
Definition scratch_room {F}(s:state 64 F)(tab heap:word 64)cap:=w2n Yy<=w2n tab/\w2n tab+88<=dimword 64/\exists nodes,Yan s tab 40 nodes/\aligned 3 nodes=true/\YU tab 88 nodes((cap+1)*32) /\ ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap).
Lemma YkjA {F} (s t:state 64 F)tab heap cap stride k:mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yjl cap stride ->YjV cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->evaluate(Yub,s)=(None,t) ->source_work YA Yub s=Some k ->forall rate,96<=rate ->k+rate*room t<=473+rate*room s.
Proof.
intros M T Dc C Ds S Fit Big Hp B Lim E W rate R12;unfold Yub in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
cbn[extra.OPT_MMAP eval]in E,W;rewrite T in E,W;cbn[option.OPTION_BIND Basics.compose]in E,W.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E,W;rewrite(proj1 M),Fn in E,W;destruct(_&&_)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]z]eqn:R;[destruct r|];try discriminate E.
destruct(Yaz YA(Yh guestFn_htab_grow)entry)as(j&J);rewrite J in W;injection W as<-.
destruct B as(Hi&End&ns&Slot&A&Sep&Place).
pose proof(Ykj9 entry z tab heap ns cap stride _ j M ltac:(reflexivity)Hp Lim Hi End(conj Dc C) (conj Ds S)Slot A Sep Place Fit Big R J rate R12)as Bound.
destruct(negb _)in E;[discriminate E|injection E as<-].
change(2+(j+0)+rate*room z<=473+rate*room entry);lia.
Qed.
Lemma YkjB {F} (s t:state 64 F)tab heap cap stride ret k:mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yjl cap stride ->YjV cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->eval s YzQ=Some(ValWord(n2w 1)) ->let p:=Seq(If YzQ Yub panLang.Skip)YabW in evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YA p s=Some k ->forall rate,96<=rate ->k+rate*room t<=496+rate*room s.
Proof.
intros M T Dc C Ds S Fit Big Hp Low Lim G p E W rate Rate.
destruct(YaaS _ _ _ _ _ _(fun a b v R=>YiM(If YzQ Yub panLang.Skip)eq_refl a b _ R)E W)as(u&j&h&Guard&J&End&H& ->).
pose proof(YI _ _ _ _ Guard M)as Mu.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YdS(If YzQ Yub panLang.Skip)s u _ ltac:(vm_compute;reflexivity)M Hs Guard eq_refl))as Hu.
pose proof(proj1(YdS YabW u t _ ltac:(vm_compute;reflexivity)Mu Hu End eq_refl))as Lt.
pose proof(N.mul_le_mono_l _ _ rate Lt)as Lr.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite G in Guard.
rewrite YaO in J;cbn[work_layer]in J;rewrite G in J.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard,J.
rewrite<-YaO in J;destruct(Yaz YA Yub s)as(a&A);rewrite A in J;injection J as<-.
pose proof(YkjA _ _ _ heap cap stride _ M T Dc C Ds S Fit Big Hp Low Lim Guard A rate Rate)as Cost.
pose proof(YdY _ Ywd _ _(eq_refl:Yda Ytj YabW=Some 15)u _ _ _ Mu End ltac:(discriminate)H)as Last.
change(1+(7+a+h)+rate*room t<=496+rate*room s);lia.
Qed.
Theorem YkjC {F} (s t:state 64 F)tab free next heap cap stride ret k:mapped s ->Ya s(strlit "t")tab -> (forall off w,(off,w)=(72,free) \/ (off,w)=(64,next) \/ (off,w)=(80,n2w cap) \/ (off,w)=(8,n2w stride) ->memaddrs s(tab+n2w off)%w/\ Yl s tab off=panSem.Word w) ->cap<dimword 64 ->Yjl cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_htab_new_node)s=Some k ->YjV cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->forall rate,96<=rate ->k+rate*room t<=512+rate*room s.
Proof.
intros M T Fields Small Fits E W Big Hp Low Lim rate Rate.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(N.mul_le_mono_l _ _ rate(proj1(YdS(Yh guestFn_htab_new_node)s t _ ltac:(vm_compute;reflexivity)M Hs E eq_refl)))as Drop.
destruct(Fields _ _(or_introl eq_refl))as(Df&Fv).
destruct(Fields _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
destruct(Fields _ _(or_intror(or_intror(or_introl eq_refl))))as(Dc&Cv).
destruct(Fields _ _(or_intror(or_intror(or_intror eq_refl))))as(Ds&Sv).
rewrite YabY in E,W.
destruct(YQy _ _ _ _ _ _ _ _ E W)as(f&last&a&Read&Body&A&Loc1& ->).
rewrite(YdB _ _ _ _ T Df Fv)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord free)s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(F1:Ya one(strlit "f")free)by apply YaS.
destruct(bool_decide(free=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst free.
assert(G:eval one YHJ=Some(ValWord(n2w 0)))by(cbn[YHJ eval];rewrite F1;reflexivity).
destruct(Yaba _ _ _ _ _ _ _ G Body A)as(b&Rest&B& ->).
destruct(YQy _ _ _ _ _ _ _ _ Rest B)as(v&u&c&Read&End&C&Loc2& ->).
change(eval one(Ye9 64)=Some v)in Read;rewrite(YdB _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(N2:Ya two(strlit "next")next)by apply YaS.
assert(Test:eval two YzQ=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold YzQ;cbn[eval];rewrite(YdB two tab 80 _ T2 Dc Cv),N2;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,(N.mod_small _ _ Small);reflexivity. }
destruct(cap<?w2n next).
+pose proof(YkjB two u tab heap cap stride ret c M T2 Dc Cv Ds Sv Fits Big Hp Low Lim Test End C rate Rate).
rewrite Loc1,Loc2;change(5+(6+(5+c))+rate*room u<=512+rate*room two);lia.
+destruct(Yaba _ _ _ _ _ _ _ Test End C)as(d&Fin&D& ->).
pose proof(YdY _ Ywd _ _(eq_refl:Yda Ytj YabW=Some 15)two _ _ _ M Fin ltac:(discriminate)D).
change(5+(6+(5+(9+d)))+rate*room t<=512+rate*room s);lia.
- assert(G:eval one YHJ=Some(ValWord(n2w 1)))by(cbn[YHJ eval];rewrite F1;cbn[ValWord word_cmp];rewrite Z;reflexivity).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
rewrite YaO in A;cbn[work_layer]in A;rewrite(evaluate_eqn(If _ _ _))in A;cbn[evaluate_body]in A;rewrite G in A.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body,A.
destruct(evaluate(YabV,one))as[[r|]u]eqn:R;[injection Body as -> ->|exact(False_ind _(Yabb one u R))].
rewrite<-YaO in A;destruct(Yaz YA YabV one)as(j&J);rewrite J in A;injection A as<-.
pose proof(YdY _ Ywd _ _(eq_refl:Yda Ytj YabV=Some 21)one _ _ _ M R ltac:(discriminate)J).
change(5+(1+(4+j))+rate*room t<=512+rate*room s);lia.
Qed.
End QdLk.
Module QdLl.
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
Import QT QU QN Qao Qay QBQ Qd1 QQ Qa8 Qk9 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT QaZ Qap Qbe QgI QeE QpR Qcg Qcz QbM QdJy QdLk QbAM QaDo Qa7.
Lemma YkjD {F} (s t:state 64 F)tab free next cap stride q ret k n heap rate:YjV cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->96<=rate ->floor_ok q=true ->mapped s ->Ya s(strlit "t")tab ->Ydd s tab free next cap stride ->cap<dimword 64 ->Yjl cap stride -> (forall(entry z:state 64 F)idx,mapped entry ->Ya entry(strlit "t")tab ->memory entry=memory s ->memaddrs entry=memaddrs s ->globals entry=globals s ->evaluate(Yh guestFn_htab_new_node,entry)=(Some(panSem.Return idx),z) ->let cont:=set_var(strlit "n")idx(set_locals(locals s)z)in forall u h,evaluate(q,cont)=(Some(panSem.Return ret),u) ->source_work YA q cont=Some h ->h<=n) ->let p:=DecCall(strlit "n")One(strlit "htab_new_node") [Var Local(strlit "t")]q in evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YA p s=Some k ->k+rate*room t<=2+512+n+rate*room s.
Proof.
intros Big Hp Low Lim C Fl M T Head Fit Sizes Post p E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YkjC entry z tab free next heap cap stride val j M ltac:(reflexivity)Head Fit Sizes Call J Big Hp Low Lim rate C)as Price.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YdS(Yh guestFn_htab_new_node)entry z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl))as Hz.
pose proof(YI _ entry _ _ Call M)as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
pose proof(N.mul_le_mono_l _ _ rate(proj1(YdS q cont u _ Fl Mz Hz Tail eq_refl)))as Drop.
change(rate*room u<=rate*room z)in Drop.
pose proof(Post entry z val M ltac:(reflexivity)eq_refl eq_refl eq_refl Call u h Tail H).
rewrite End;change(2+(j+h)+rate*room u<=2+512+n+rate*room entry);lia.
Qed.
Theorem YkjE {F} (s t:state 64 F)tab heap next cap stride size ret k:let free:word 64:=n2w 0 in mapped s ->Ya s(strlit "t")tab ->Ydd s tab free next cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 0)%w ->Yl s tab 0=panSem.Word(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_htab_new_leaf)s=Some k ->forall rate,96<=rate ->k+rate*room t<=643+96*Yr8 size+rate*room s.
Proof.
intros free Map T Header Hp Low Lim D Len Small Size Fits Large E W.
intros rate C;rewrite Y1G in E,W.
replace(643+96*Yr8 size)with(2+512+(129+96*Yr8 size))by lia.
eapply(YkjD s t tab free next cap stride Y3y ret k _ heap rate Large Hp Low Lim C ltac:(vm_compute;reflexivity)Map T Header Small Fits);[|exact E|exact W].
intros entry z idx M Te Mem Dom Gl Run;cbv zeta;intros u h End Cost.
assert(Hd:Ydd entry tab free next cap stride).
{ intros off w O;unfold Yl;rewrite Dom,Mem;exact(Header off w O). }
assert(Hp':Yn entry heap)by(unfold Yn;rewrite Gl;exact Hp).
destruct Low as(Hi&Rt&_).
assert(Equal:Yl z tab 0=Yl entry tab 0).
{ apply(Yf5a entry z tab heap cap stride next idx(proj1 M)Te Hd Hp' Lim Hi Rt Small Fits Large Run).
- rewrite(proj1 WORD_ADD_0);exact Hi.
- intros off O Eq;unfold YIr in O;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
lazymatch type of End with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Dc:memaddrs cont(tab+n2w 0)%w)by(change(memaddrs z(tab+n2w 0)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),Dom;exact D).
assert(Lc:Yl cont tab 0=panSem.Word(n2w size))by(change(Yl z tab 0=panSem.Word(n2w size));rewrite Equal;unfold Yl;rewrite Mem;exact Len).
exact(YaZ7 cont tab size(YI _ _ _ _ Run M)Tc Dc Lc Size _ _ _ End ltac:(discriminate)Cost).
Qed.
Theorem YkjF {F} (s t:state 64 F)tab free next cap stride ret k:mapped s ->Ya s(strlit "t")tab ->Ydd s tab free next cap stride ->cap<dimword 64 ->Yjl cap stride ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_htab_new_internal)s=Some k ->forall heap rate,YjV cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->96<=rate ->k+rate*room t<=557+rate*room s.
Proof.
intros M T Fields Fit Sizes E W heap rate Big Hp Low Lim C.
eapply(YkjD s t tab free next cap stride Yabf ret k 43 heap rate Big Hp Low Lim C ltac:(vm_compute;reflexivity)M T Fields Fit Sizes);[|exact E|exact W].
intros entry z idx Map _ _ _ _ Call;cbv zeta;intros u h End Work.
pose proof(YI _ _ _ _ Call Map)as Mz.
lazymatch type of End with evaluate(_,?st)=_=>exact(YdY Ytj Ywd _ _ Yabg st _ _ _ Mz End ltac:(discriminate)Work)end.
Qed.
End QdLl.
Module QdLm.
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
Import QT QU QN Qao Qay QBQ Qd1 QQ Qa8 Qk9 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qa7 Qap Qbe QgI QeE QpR QAI.
Import QdJy Qcg Qcz QdLk QdLl QZ0 Qaz4.
Theorem YkjG {F} (s t:state 64 F)tab free next cap stride ret k:mapped s ->Ya s(strlit "t")tab ->Ydd s tab free next cap stride ->cap<dimword 64 ->Yjl cap stride ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->source_work YA Ypc s=Some k ->forall heap rate,YjV cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->96<=rate ->k+rate*room t<=653+rate*room s.
Proof.
intros M T Head Fit Sizes E W heap rate Big Hp Low Lim C.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal") [Var Local(strlit "t");Var Local(strlit "d")]Yvo)in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;destruct(FLOOKUP(locals s) (strlit "d"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YkjF st z tab free next cap stride val j M eq_refl Head Fit Sizes Call J heap rate Big Hp Low Lim C)as ACost;pose proof(YI _ st _ _ Call M)as Map end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(YdY Ytj Ywd Yvo 93 Yabk st _ _ _ Map Tail ltac:(discriminate)H)as Relink end.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(proj2(YdS(Yh guestFn_htab_new_internal)st z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl))as Hz end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(YdS Yvo st u _ ltac:(vm_compute;reflexivity)Map Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
change(j+rate*room z<=557+rate*room s)in ACost.
rewrite End;change(3+(j+h)+rate*room u<=653+rate*room s);lia.
Qed.
Theorem YkjH {F} (s t:state 64 F)tab heap next cap stride size ret k keys nodes ord pos value:mapped s ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)next cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 0)%w ->Yl s tab 0=panSem.Word(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yjl cap stride ->YjV cap stride ->w2n next<=cap ->w2n pos<cap ->Yn7 s tab keys nodes ord pos size stride cap ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->source_work YA YjD s=Some k ->forall rate,96<=rate ->k+rate*room t<=1300+96*Yr8 size+rate*room s.
Proof.
intros M T Head Hp Low Lim D Cell Small Size Fit Large Bound Ps Lay V E W rate C.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf") [Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
pose proof A as Args;pose proof L as Lookup.
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A.
destruct(FLOOKUP(locals s) (strlit "key"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YkjE entry z tab heap next cap stride size val j M eq_refl Head Hp Low Lim D Cell Small Size Fit Large Call J rate C)as Leaf.
destruct(YeUr entry z tab next size stride keys nodes ord pos cap value val M eq_refl eq_refl Head Bound Ps Lay Call)as(_&_&_&Gz&After&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
destruct(YdS(Yh guestFn_htab_new_leaf)entry z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl)as(Down&lo&stop&Post&_&Max).
rewrite(Ytr z stop Post Max),(Ytr entry heap Hp Lim)in Down.
assert(Low2:scratch_room cont tab stop cap).
{ destruct Low as(Hi&R&ns&Slot&A1&Sep&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ns&_).
assert(ns=nodes)by(destruct Slot as(_&X);destruct Ns as(_&Y);rewrite Y in X;congruence).
subst ns;destruct Layout as(_&_&_&_&_&_&_&_&_&Vn&_).
split;[exact Hi|split;[exact R|exists nodes;split;[exact Vn|split;[exact A1|split;[exact Sep|]]]]].
destruct Place;[left;assumption|right;lia]. }
pose proof(YkjG cont u tab(n2w 0) (next+n2w 1)%w cap stride ret h(YI _ entry _ _ Call M)Tc After Small Fit Tail H stop rate Large Post Low2 Max C)as Internal.
change(h+rate*room u<=653+rate*room z)in Internal.
rewrite End;change(4+(j+h)+rate*room u<=1300+96*Yr8 size+rate*room entry);lia.
Qed.
End QdLm.
Module QdLn.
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
Import QQ Qao Qay QT QU QN QdH QOC QaP QvH QBn QAI Qd1 QeE Qae QaL Q12 Qad Qt2 QZ Qab Qa36 QdJx Qcz QBQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdK0 QdLk QdLm QZ0 Qqx QE1.
Theorem scratch_setup_credit {F} (s t:state 64 F)tail nodes root ret k:mapped s ->eval s(Yve 40)=Some(ValWord nodes) ->eval s(Yve 56)=Some(ValWord root) ->evaluate(YE7 tail,s)=(Some(panSem.Return ret),t) ->source_work YA(YE7 tail)s=Some k ->exists(u fin:state 64 F)h,mapped u/\ Yj u=Yj s/\ FLOOKUP(locals u)(strlit "t")=FLOOKUP(locals s)(strlit "t") /\ FLOOKUP(locals u)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\ evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ source_work YA tail u=Some h/\ room t=room fin/\ k<=13+Yhwk+h.
Proof.
intros M Nodes Root E W.
destruct(YQy _ _ _ _ _ _ _ _ E W)as(n&last&a&Read&Body&A&R1& ->).
change(eval s(Yve 40)=Some n)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(YQy _ _ _ _ _ _ _ _ Body A)as(zero&next&b& [= <-] &More&B&R2& ->).
destruct(YQy _ _ _ _ _ _ _ _ More B)as(i&fin&c&Read&Run&C&R3& ->).
change(eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (Yve 56)=Some i)in Read.
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (Yve 56)=eval s(Yve 56))by(unfold Yve;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=Y87 s nodes root)in*.
destruct(YaaS _ _ _ _ _ _(@Yacj F)Run C)as(u&j&h&Loop&J&End&H& ->).
pose proof(Yhwl entry None u j M Loop ltac:(discriminate)J)as Cost.
pose proof(proj1(Y4M(strlit "t")YsN eq_refl entry u _ Loop)I)as Obs.
pose proof(proj1(Y4M(strlit "value")YsN eq_refl entry u _ Loop)I)as Val.
unfold Yacf in Obs,Val;pose proof(f_equal fst Obs)as Frame;pose proof(f_equal snd Obs)as Table;pose proof(f_equal snd Val)as Value;cbn[fst snd]in Frame,Table,Value.
unfold entry,Y87 in Table,Value;cbn[set_var set_locals locals]in Table,Value;try rewrite !FLOOKUP_UPDATE in Table;try rewrite !FLOOKUP_UPDATE in Value.
exists u,fin,h;split;[exact(YI _ entry _ _ Loop M)|split;[exact Frame|split;[exact Table|split;[exact Value|split;[exact End|split;[exact H|]]]]]].
split;[congruence|].
change(5+(2+(5+(1+(j+h))))<=13+Yhwk+h);lia.
Qed.
Definition scratch_insert_fee size:=option_map(fun p=>8+p+(13+Yhwk)+(1300+96*Yr8 size)) (Yab5 size).
Theorem scratch_new_key_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->Yan s tab 56 root ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->Yn7 s tab keys nodes order pos size stride cap ->scratch_insert_fee size=Some price ->evaluate(YY5,s)=(Some(panSem.Return ret),t) ->source_work YA YY5 s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros M T V K Wbit(Dr&R)Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_insert_fee in Quote;destruct(Yab5 size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+(13+Yhwk)+(1300+96*Yr8 size))=Some price)in Quote.
assert(P:price=8+p+(13+Yhwk)+(1300+96*Yr8 size))by congruence.
destruct(YkZH _ _ _ _ _ _ _ M K Wbit Price E W)as(cont&z&d&j&Same&D&Bound&Map&Setup&J&R1&Search).
set(st:=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s))in*.
assert(Ts:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof Layout as(_&_&_&_&_&_&_&_&_& (Dn&N) &_).
rewrite Same in Setup,J,D,Map.
destruct(scratch_setup_credit st z YjD nodes root ret j Map(YdB st tab 40 nodes Ts Dn N) (YdB st tab 56 root Ts Dr R)Setup J)as(u&fin&h&Mu&Frame&Tu&Vu&Alloc&H&R2&Prefix).
change(Yj u=Yj s)in Frame.
assert(Mem:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Globals:globals u=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Tu':Ya u(strlit "t")tab)by(unfold Ya;rewrite Tu;exact Ts).
assert(Vu':FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Vu;unfold st;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Hu:Ydd u tab(n2w 0)idx cap stride)by(unfold Ydd,Yl in*;rewrite Mem,Dom;exact Head).
assert(Lu:Yn7 u tab keys nodes order pos size stride cap)by(unfold Yn7,Yan,Yl in*;rewrite Mem,Dom;exact Layout).
destruct(Yf6O cap stride Cap Wide)as(Fit&Large).
assert(Lo:scratch_room u tab heap cap)by(unfold scratch_room,Yan,Yl in*;rewrite Mem,Dom;exact Low).
pose proof Lu as(_&_&_&_&Sz&_& (D0&Len) &_).
pose proof(YkjH u fin tab heap idx cap stride size ret h keys nodes order pos value Mu Tu' Hu ltac:(unfold Yn;rewrite Globals;exact Hp)Lo Limit D0 Len ltac:(change(cap<18446744073709551616);lia)Sz Fit Large Next Pos Lu Vu' Alloc H rate Rate)as Cost.
assert(Eq:room u=room s)by(unfold room;rewrite Globals;reflexivity).
rewrite R1,R2,<-Eq;lia.
Qed.
End QdLn.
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
Import QQ Qao Qay QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH QaP QeE Qae QaL Qab Qad QeQ QbM QQO Qcz Qcg QdK1 QdLn QdLk QZ0.
Definition scratch_compare_fee size:=match scratch_insert_fee size with Some rest=>Yact size rest|None=>None end.
Theorem scratch_occupied_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->Yan s tab 56 root ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->Yn7 s tab keys nodes order pos size stride cap ->scratch_compare_fee size=Some price ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->source_work YA Yq4 s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros M T V K Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_compare_fee in Quote;destruct(scratch_insert_fee size)as[rest|]eqn:R;try discriminate Quote.
assert(Fit:size+32<dimword 64)by(change(dimword 64)with 18446744073709551616 in*;lia).
eapply(YkZK s t size rest price ret k rate ltac:(exists 0,heap;split;[exact Hp|lia])M K Fit);[|exact Quote|exact E|exact W].
intros fuel val u h;cbv zeta;intros Run Work;set(cont:=set_clock fuel(set_var(strlit "eq")val s))in*.
refine(scratch_new_key_credit cont u tab heap idx size stride keys nodes order pos cap root value ret h rest M _ _ _ Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout R Run Work rate Rate).
all:unfold cont,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End QdLo.
Module QdLp.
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
Import Qbx QQ Qao Qay QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH QaP QeE Qae QaL Qab Qad Qjj Qt2 QZ QsX Qa8 Qk9 QeQ QbM Qe6 Qy1 QpR Qd1 QdJy QdJx Qcz Qcg QBQ QdK3 QdLk QdLl QdLo QZ0 QE1 QKp.
Lemma scratch_publish_credit {F} (s t:state 64 F)tab heap idx size stride cap ret k rate:96<=rate ->mapped s ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->Yan s tab 0(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yjl cap stride ->YjV cap stride ->evaluate(Yqr,s)=(Some(panSem.Return ret),t) ->source_work YA Yqr s=Some k ->k+rate*room t<=655+96*Yr8 size+rate*room s.
Proof.
intros Rate Map T Head Hp Low Lim[Dom Cell]Small Size Fits Large E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H&Last& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals s) (strlit "key")), (FLOOKUP(locals s) (strlit "value"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YkjE entry z tab heap idx cap stride size val j Map eq_refl Head Hp Low Lim Dom Cell Small Size Fits Large Call J rate Rate)as Bound.
pose proof(YI _ _ _ _ Call(Map:mapped entry))as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(YdY Ytj Ywd _ _ YaaG st _ _ _ Mz Tail ltac:(discriminate)H)as Publish end.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YdS(Yh guestFn_htab_new_leaf)entry z _ ltac:(vm_compute;reflexivity)Map Hs Call eq_refl))as Hz.
lazymatch type of Tail with evaluate(?q,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(YdS q st u _ ltac:(vm_compute;reflexivity)Mz Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
rewrite Last;change(4+(j+h)+rate*room u<=655+96*Yr8 size+rate*room entry);lia.
Qed.
Definition scratch_set_fee size:=option_map(fun comparison=>18+167189148973+N.max(5+(655+96*Yr8 size)) (6+comparison)) (scratch_compare_fee size).
Theorem scratch_set_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yan s tab 56 root ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->Yn7 s tab keys nodes order pos size stride cap ->scratch_set_fee size=Some price ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_htab_set)s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros M T V Root Head Hp Low Lim Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_set_fee in Quote;destruct(scratch_compare_fee size)as[cmp|]eqn:Cmp;try discriminate Quote.
change(Some(18+167189148973+N.max(5+(655+96*Yr8 size)) (6+cmp))=Some price)in Quote.
assert(P:price=18+167189148973+N.max(5+(655+96*Yr8 size)) (6+cmp))by congruence.
pose proof Layout as(_&_&_&Width&_&_&Len&_).
pose proof(Yf6O cap stride Cap Wide)as Fits.
assert(Small:cap<dimword 64/\ size+32<dimword 64/\ size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;split;[lia|split;nia]).
destruct(YQy _ _ _ _ _ _ _ _ E W)as(len&u&a&Read&Body&A&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB s tab 0 _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(YQy _ _ _ _ _ _ _ _ Body A)as(v&mid&b&_&B&J&R2& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(bind_credit _ _ _ _ _ _ _ _ _ B J)as(vs&body&ls&sh&val&z&u2&j&h&Args&L&Call&Cost&Tail&H&R3& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tb in Args;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Price:j<=167189148973).
{ exact(@YaJs F(Yh guestFn_htab_find_leaf) (2+YDu)167189148973(f_equal(fun p=>fst(fst p))checked_access_prices)YaYD entry _ z j M Call ltac:(discriminate)Cost). }
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(YQy _ _ _ _ _ _ _ _ Tail H)as(keyptr&last&h1&_&End&H1&R4& ->).
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Map:mapped st0)by exact(YI _ entry _ _ Call M).
assert(Ts:Ya st0(strlit "t")tab)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Len0:Ya st0(strlit "klen") (n2w size))by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hu:Ydd st0 tab(n2w 0)idx cap stride)by(unfold Ydd,Yl in*;rewrite Mem,Dom;exact Head).
assert(Hp0:Yn st0 heap)by(unfold Yn;rewrite Gl;exact Hp).
assert(Slots:forall off w,Yan s tab off w ->Yan st0 tab off w)by(unfold Yan,Yl;intros;rewrite Mem,Dom;assumption).
assert(Lu:Yn7 st0 tab keys nodes order pos size stride cap)by(unfold Yn7,Yan,Yl in*;rewrite Dom,Mem;exact Layout).
assert(Lo:scratch_room st0 tab heap cap)by(unfold scratch_room,Yan,Yl in*;rewrite Mem,Dom;exact Low).
pose proof(YkZO st0 last ret h1(655+96*Yr8 size)cmp rate(fun u n=>scratch_publish_credit st0 u tab heap idx size stride cap ret n rate Rate Map Ts Hu Hp0 Lo Lim(Slots _ _ Len) (proj1 Small) (proj1(proj2 Small)) (proj1 Fits) (proj2 Fits)) (fun u n Run Work=>scratch_occupied_credit st0 u tab heap idx size stride keys nodes order pos cap root value ret n cmp Map Ts Vs Len0(proj2(proj2 Small)) (Slots _ _ Root)Hu Hp0 Lo Lim Min Next Pos Cap Wide Lu Cmp Run Work rate Rate)End H1)as Branch.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change(5+(5+(3+(j+(5+h1))))+rate*room last<=price+rate*room st0);lia.
Qed.
End QdLp.
Module QdLq.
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
Import QQ Qao Qay QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH QaP Qab QeQ QbM Qcz Qcg QdLk QE1 QdLp.
Definition scratch_fee:N:=346042673026.
Lemma scratch_sizes size:size=20 \/size=52 ->exists p,scratch_set_fee size=Some p/\p<=scratch_fee.
Proof. intros[->| ->];(eexists;split;[vm_compute;reflexivity|vm_compute;discriminate]). Qed.
Theorem deletion_set_credit {F}(s t:state 64 F)tab keys nodes ord cap size stride value ret k rate:YnX s tab keys nodes ord cap size stride ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->96<=rate ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_htab_set)s=Some k ->k+rate*room t<=scratch_fee+rate*room s.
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
End QdLq.
Module QdLr.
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
Import QT QN QU QaA QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAa Qef QVb.
Import Parameters.
Import Qdi QnC Qat Qcz Qcg QbM Qao Qay QJ.
Open Scope N_scope.
Import QE1 QdLq QmI.
Definition scratch_setters {F} root(start:state 64 F):=forall u,reached root start YJA u ->exists tab ks ns os c size stride,code start=Yi/\Ya start(strlit "dst")tab/\YnX u tab ks ns os c size stride/\ root=Yh guestFn_htab_union_into.
Theorem union_write_credit {F} root(start s t:state 64 F)k rate:scratch_setters root start ->reached root start YJA s ->mapped s ->96<=rate ->evaluate(YJA,s)=(None,t) ->source_work YA YJA s=Some k ->k+rate*room t<=346042673036+rate*room s.
Proof.
intros P At M Rate Run Work.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")YblI(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(YkD _ _ _ _ Run))]. }
destruct(P s At)as(tab&ks&ns&os&c&size&stride&Code&Dst&Ready& ->).
set(en:=set_locals ls(dec_clock s))in*.
destruct(YblN start en tab Code Dst(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Entry)))as(caller&key&val&_&T&K&V&_).
destruct(Yaz YA(Yh guestFn_htab_set)en)as(j&J).
pose proof(deletion_set_credit en z tab ks ns os c size stride(Word val)rv j rate Ready M T V Rate Exec J)as Cost.
unfold scratch_fee in Cost.
unfold YJA in Work;rewrite YaO in Work;cbn[work_layer]in Work;unfold YgK in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(YkD _ _ _ _ Run)),Exec,J in Work;injection Work as<-.
change(6+(j+0)+rate*room z<=346042673036+rate*room en);lia.
Qed.
End QdLr.
Module QdLs.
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
Import QT QN QQ Qk9.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDz QaZ QbAa Qef QVb QLZ.
Import Parameters.
Import QnC Qat Qcz Qcg QbM Qao Qay QJ.
Open Scope N_scope.
Import QdLr Qa8.
Lemma select_credit {F} root(start s t:state 64 F)k rate:scratch_setters root start ->reached root start item_if s ->mapped s ->96<=rate ->evaluate(item_if,s)=(None,t) ->source_work YA item_if s=Some k ->k+rate*room t<=346042673041+rate*room s.
Proof.
intros P A M Rate E W;rewrite guard_shape in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W.
destruct(eval s item_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ YJA Skip s w G))as At.
destruct(negb _).
- rewrite<-YaO in W.
destruct(Yaz YA YJA s)as(j&J);rewrite J in W;injection W as<-.
pose proof(union_write_credit root start s t j rate P At M Rate E J).
change(5+j+rate*room t<=346042673041+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as<-;injection W as<-.
change(6+rate*room s<=346042673041+rate*room s);lia.
Qed.
Lemma item_seq_credit {F} root(start s t:state 64 F)k rate:scratch_setters root start ->reached root start YNY s ->mapped s ->96<=rate ->evaluate(YNY,s)=(None,t) ->source_work YA YNY s=Some k ->k+rate*room t<=346042673046+rate*room s.
Proof.
intros P A M Rate E W;rewrite YblT in A,E,W.
destruct(Ya5 _ _ _ _ E)as(u&L&R).
rewrite YaO in W;cbn[work_layer]in W;rewrite L,<- !YaO in W.
destruct(Yaz YA item_if s)as(j&J).
destruct(Yaz YA YblR u)as(h&H).
rewrite J,H in W;injection W as<-.
pose proof(select_credit root start s u j rate P(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M Rate L J).
pose proof(YdY Ytj Ywd YblR 4 eq_refl u _ _ h(YI _ _ _ _ L M)R ltac:(discriminate)H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(Yb8z YblR eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=346042673046+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root(start s t:state 64 F)k rate:scratch_setters root start ->reached root start YCg s ->mapped s ->has_heap s ->96<=rate ->evaluate(YCg,s)=(None,t) ->source_work YA YCg s=Some k ->k+rate*room t<=346042673102+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite YblS in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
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
lazymatch type of E with context[evaluate(YNY,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YNY,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(Yaz YA(Yh guestFn_htab_item)entry)as(j&J);rewrite J in W.
destruct(Yaz YA YNY cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start YNY cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(item_seq_credit root start cont u h rate P C(YI _ _ _ _ B M)Rate Q H).
pose proof(YdY Ytj Ywd(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YdS(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=346042673102+rate*room s);lia.
Qed.
End QdLs.
Module QdLt.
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
Import QT QN QU Qny QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDz Qdo QaN QbAa Qef QVb.
Import Parameters.
Import QnC Qat Qcg QbM QJ.
Open Scope N_scope.
Import QdLr Qa8 QcQ QcL QdLs QdLB QdJO QRM.
Import lemmas.
Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YCg.
Theorem scan_credit {F} root(start s:state 64 F)count rate:scratch_setters root start ->reached root start union_scan s ->mapped s ->has_heap s ->96<=rate ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->YdR rate s union_scan(union_step+4+346042673106*YD3 count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YCg).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\ exists i,Ya st index_key i/\ fuel=YeS count-YeS i).
refine(paid_early_exit rate root start scan_guard body Inv 346042673102 union_step _ _ _(YD3 count)s A M H _).
- apply Yri;[vm_compute;reflexivity|].
intros x r t k _;exact(@YdY F _ YFD _ _ union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(YiM body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:YeS i<YeS count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiM body Falls _ _ _ B)|].
pose proof(YhI index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YO9 i 1(YeS count)Lt ltac:(rewrite N.add_0_r;unfold YeS;apply N.mod_lt;discriminate))as Step.
exists(YeS count-YeS(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybg bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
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
Import QT QN QU QZ Qny QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAa Qef QVb.
Import Parameters.
Import QnC Qat Qcg QbM Qay QJ.
Open Scope N_scope.
Import QdLr Qa8 QdLs QdJO QRM QbT.
Import lemmas.
Import QdLt QnS Qad.
Definition union_allowance n:=union_step+14+346042673106*n+96*(1+w2n Yy).
Theorem union_credit_work {F}(s:state 64 F)src count n:mapped s ->has_heap s ->scratch_setters YxV s ->Ya s(strlit "src")src ->Yl s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->QbT.Ybq s YxV(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=union_step+4+346042673106*n+96*(1+w2n Yy)).
replace(union_allowance n)with(declaration_work YxV(1+(work+2)))by(unfold union_allowance;change(5+(2+(1+(work+2)))=union_step+14+346042673106*n+96*(1+w2n Yy));unfold work;lia).
apply(YWZ YxV s(1+(work+2)));intros cap A.
pose proof(YsQ _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGO union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@YdY F _ YFD(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached YxV s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:YdR 96 entry union_scan(union_step+4+346042673106*YD3 count)).
{ apply(scan_credit YxV s entry count 96 P At M H ltac:(lia));unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B&_).
pose proof(YkTR count n Le Small).
destruct H as(low&Floor);pose proof(YkUq low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import Q2U Qat Qek QoC QmI Qa9 QQ QJ Qab QU Qad QT QN QVb Qok QnC Qap Qef.
End QdLu.
Module QHJ.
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
Import QbAa Qef QVb.
Import Parameters.
Import QnC Qat Qcg QbM Qay QJ.
Open Scope N_scope.
Import QdLr QdLs QRM QbT.
Import lemmas.
Import QdLt Qac Qab QE1 QdLu QmI QWI.
Lemma live_setters {F}(s:state 64 F)tab ks ns os c size stride:mapped s ->Ya s(strlit "dst")tab ->YnX s tab ks ns os c size stride ->scratch_setters YxV s.
Proof.
intros M Dst Ready u At.
exists tab,ks,ns,os,c,size,stride;split;[exact(proj1 M)|split;[exact Dst|split;[|reflexivity]]].
change(YnX(Yj u)tab ks ns os c size stride).
refine(YblG s(fun a=>YnX a tab ks ns os c size stride) (proj1 M)_ YJA u Ready At eq_refl).
intros entry finish v R Run H.
destruct(YblN s entry tab(proj1 M)Dst R)as(caller&key&val&_&T&K&V&_).
exact(proj1(Yf6Q entry finish tab ks ns os key c size stride(Word val)v H(path_mapped _ _ _ _ M R)T K V Run)).
Qed.
Definition scratch_union_price:=union_allowance Ykgo.
Theorem scratch_union_work {F}(s:state 64 F)tab ks ns os c size stride src count:mapped s ->Ya s(strlit "dst")tab ->YnX s tab ks ns os c size stride ->Ya s(strlit "src")src ->Yl s src 24=panSem.Word count ->w2n count<=Ykgo ->QbT.Ybq s YxV scratch_union_price.
Proof.
intros M Dst Ready Src Cell Small.
refine(union_credit_work s src count Ykgo M _(live_setters s tab ks ns os c size stride M Dst Ready)Src Cell Small eq_refl).
destruct Ready as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&hpinfo&_).
destruct hpinfo as(hp&H&Bounds);exists 0,hp;split;[exact H|lia].
Qed.
End QHJ.
Module QIL.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 QY Qby Qup Qmv Qwr QJs Qab QT QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQc QN QaT.
Import words alignment.
Import QcQb QT Qcs Qap QJ QY QN Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc QY QaX Qaw QhI QaI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT Qaf.
Import panSem.
Import Qas QT QO5 QJ Qab QN QaT Qnu Qap Qc7 Qa9 Qat QbaY QY Qaw.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QJ Qab Q9o QN Qa2 Qby QY QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Import Qcp2 QaQ Qap QRk QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp.
Import QrL QdKz Qcn QcR Qej Qfl Qsu QN QT QJ Qcj Qaf QY QbX Qcy Qaw QdKx Qb6 QeW QhQ QsG QbL SiteTracker FrameIterationWork.
Import Qsp QdLd QdLg QdLi QHJ QbF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem scratch_inside_rounds:YmP YR(Yh guestFn_htab_union_into)scratch_union_price.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(Ya8 _ _ _(Yab _ _ Ykj8(Yab _ _ Ye5(Yab _ _ Ykgi(Yab _ _ Ycn Yei))))).
intros input ctxt s0 k(Price&D&Open&Facts&Meter&_) (result&last&Top&_&Ztime)s At en r t j Inside Men Run Good Work.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Bs.
destruct(Yfa(set_clock k s0)M Bs(Yfb _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YM1 start(0+1))by(intros q Late R;exact(YGG input ctxt s0 k(0+1)D(YiC _ _ Setters) (proj1(Ym0 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YM1 start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Yj43 input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(Yj3u input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:Ykh5 start).
{ intros head pre Hd Px On Late Op.
pose proof(Yas _ _ _ _(Qcj.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykh6 start).
{ intros head pre Hd Px On Late Dn;exact(Yj41 input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(YkhM s en(YN _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin&u&Fin&Vu&Ven).
pose proof(reached_trans _ _ _ _ _ _ At Fin)as LF.
destruct(evaluate(Qcs.finish_body,fin))as[rr zz]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(Yas _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(Ykh7 input ctxt s0 k fin u en D Heads1 Facts0 Clean0 U1 P1 Lv St LF Late Vu Ven)as(src&count&Src&Cell&Small).
destruct(finish_destination input ctxt s0 k fin u en D Heads1(Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top(N.le_trans 2 3 _ ltac:(lia)Ztime))))U1 P1 Lv St LF Late Vu Ven)as(dst&keys&nodes&ord&cap&size&stride&Dst&Ready).
exact(scratch_union_work en dst keys nodes ord cap size stride src count Men Dst Ready Src Cell Small r t j Run Good Work).
Qed.
End QIL.
Module QIH.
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
Import Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbT QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QjS Qjq QeC FrameIterationWork Qa8.
Import QAt.
Import Qhf Qcg QBB.
Import QkT Qny QdL5 QH2 QHJ.
Definition scratch_given:=List.app Yfd[(strlit "htab_union_into",scratch_union_price)].
  Definition scratch_mc_tail m:=Yda(YaI m)Yu2.
Definition scratch_merge_tail_flat:N:=Eval vm_compute in match scratch_mc_tail(YbL scratch_given)with Some n=>n|None=>0 end.
Definition scratch_mc_body m:=region_quote(YkhV scratch_merge_tail_flat) (fun _ _=>None) (YaI m)YIw.
Definition scratch_merge_flat:N:=Eval vm_compute in match scratch_mc_body(YbL scratch_given)with Some n=>n|None=>0 end.
Lemma scratch_merge_checked:let m:=YbL scratch_given in andb(Qjq.YdF(scratch_mc_tail m)scratch_merge_tail_flat) (Qjq.YdF(scratch_mc_body m)scratch_merge_flat)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque region_quote YaI YbL normal_quote_using Yu2.
Theorem scratch_merge_reached {F} root(start:state 64 F):List.Forall(YaW root start)scratch_given -> (forall s,reached root start YkhU s ->QbT.Ybq s YoK YkhJ) ->YbZ root start YIw scratch_merge_flat.
Proof.
intros G Log.
pose proof(YDH _ _ _ G)as Env.
destruct(proj1(andb_true_iff _ _)scratch_merge_checked)as[H1 H2].
pose proof(Qjq.YdT _ _ H1)as Tail;unfold scratch_mc_tail in Tail.
pose proof(Qjq.YdT _ _ H2)as Quote;unfold scratch_mc_body in Quote.
refine(Y2d(YkhV scratch_merge_tail_flat) (fun _ _=>None)_(reached root start) (fun _=>true) (fun p s q u _ _ R B=>reached_child _ _ _ _ _ _ R B)Env _ _ _ _ Quote).
- apply YS4;rewrite YkhW;intros q a[E|[]];injection E as<- <-.
intros s r t k At M.
refine(Ykhb YoK Yu2 YkhJ scratch_merge_tail_flat s M(Log s At)_ r t k).
intros u L rr tt jj.
refine(YMu root start _ _ Env Yu2 scratch_merge_tail_flat(YSG _)_ u rr tt jj _ _).
+change(Yda(YaI(YbL scratch_given))Yu2=Some scratch_merge_tail_flat);exact Tail.
+exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L)).
+exact(YI _ _ _ _ L M).
- unfold YIw;cbv[Yh guestFn_incorporate_child_on_success body];cbn[context_checks];repeat split;intros;discriminate.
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
Import Qbe QT Qap QN QQ Qay Qa7 Qum QbM Qab.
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
Import Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbT QbM.
Import Qys QzH QJ QyO QzQ Qzt Qzw.
Import Qwc QjS Qjq QeC FrameIterationWork Qa8.
Import QAt Qhf Qcg QBB QIf Qfo Qtm QH2 QBL QtF QtH.
Definition new_given:=(strlit "incorporate_child_on_success",scratch_merge_flat)::Yfd.
Definition YkjI:N:=Eval vm_compute in match exit_cost(YbL new_given)with Some n=>n|None=>0 end.
Print scratch_merge_flat.
Print YkjI.
Local Opaque normal_quote_using YbL YaI Ybo walk known Yea.
End QIH.
Module QrU.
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
Import Qbe QT Qap QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7 Qum QbM.
Import QcO Qab.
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
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QvJ QzQ Qzt Qzw Qff.
Import Qwc QjS Qjq QlB QeC FrameIterationWork.
Import QAt.
Import Qhf Qcg QBB.
Import QcO QIf Qfo.
Import Qtm QH2 QBL QtF QtH QDg.
Definition Yj0:=(strlit "destroy_storage",YiL)::List.tl Yfd.
Definition dispatch_quote:=let m:=YbL Yj0 in YuJ round_rate m(split_rows m)split_all.
Definition mark_flat:N:=3939428576834312937.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Definition mark_select:N:=3939428576834313068.
Lemma mark_select_ok:paid_quote(YaI(YbL Yj0)) [(dispatch_name,mark_flat)]Yex=Some mark_select.
Proof. vm_cast_no_check(eq_refl(Some mark_select)). Qed.
Local Opaque walk known YbL Yea.
Theorem marked_dispatch {F} root(start:state 64 F)gs q: (let m:=YbL gs in YuJ round_rate m(split_rows m)split_all=Some q) ->List.Forall(YaW root start)gs ->YcM witness_rate root start(Qff.Ybh hot_layers) ->Ybt round_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Check G E.
refine(split_cost root start _ _ _(Yhp _ _ _ G)_ Check).
unfold split_rows;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(YkeT _ _ _ _ G)].
Qed.
End QrU.
