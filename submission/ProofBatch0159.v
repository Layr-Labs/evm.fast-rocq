From Candidate Require Import ProofBatch0120 ProofBatch0154 ProofBatch0158 ProofBatch0155 ProofBatch0043 ProofBatch0020 ProofBatch0041 ProofBatch0017 ProofBatch0035 ProofBatch0000 ProofBatch0007 ProofBatch0013 ProofBatch0001 ProofBatch0034 ProofBatch0044 ProofBatch0039 ProofBatch0019 ProofBatch0018 ProofBatch0024 ProofBatch0087 ProofBatch0145 ProofBatch0146 ProofBatch0068 ProofBatch0119 ProofBatch0022 ProofBatch0066 ProofBatch0014 ProofBatch0006 ProofBatch0063 ProofBatch0138 ProofBatch0021 ProofBatch0003 ProofBatch0004 ProofBatch0015 ProofBatch0042 ProofBatch0045 ProofBatch0011 ProofBatch0010 ProofBatch0025 ProofBatch0005 ProofBatch0002 ProofBatch0040 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0047 ProofBatch0054 ProofBatch0051 ProofBatch0012 ProofBatch0112 ProofBatch0069 ProofBatch0008 ProofBatch0026 ProofBatch0032 ProofBatch0052 ProofBatch0023 ProofBatch0038 ProofBatch0076 ProofBatch0072 ProofBatch0137 ProofBatch0079 ProofBatch0135 ProofBatch0114 ProofBatch0115 ProofBatch0055 ProofBatch0128 ProofBatch0077 ProofBatch0070 ProofBatch0095 ProofBatch0126 ProofBatch0132 ProofBatch0105 ProofBatch0103 ProofBatch0085 ProofBatch0104 ProofBatch0067 ProofBatch0073 ProofBatch0062 ProofBatch0080 ProofBatch0078 ProofBatch0133 ProofBatch0129 ProofBatch0125 ProofBatch0093 ProofBatch0075 ProofBatch0113 ProofBatch0057 ProofBatch0074 ProofBatch0028 ProofBatch0046 ProofBatch0061 ProofBatch0036 ProofBatch0139 ProofBatch0134 ProofBatch0140 ProofBatch0059 ProofBatch0029 ProofBatch0106 ProofBatch0053 ProofBatch0130 ProofBatch0060 ProofBatch0037 ProofBatch0089 ProofBatch0058 ProofBatch0156 ProofBatch0088 ProofBatch0082 ProofBatch0056 ProofBatch0081 ProofBatch0096 ProofBatch0102 ProofBatch0098 ProofBatch0092 ProofBatch0123 ProofBatch0118 ProofBatch0097 ProofBatch0116 ProofBatch0141 ProofBatch0091 ProofBatch0071 ProofBatch0009 ProofBatch0111 ProofBatch0049 ProofBatch0090 ProofBatch0131 ProofBatch0099 ProofBatch0084 ProofBatch0064 ProofBatch0083 ProofBatch0100 ProofBatch0101 ProofBatch0086 ProofBatch0122 ProofBatch0124 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0117 ProofBatch0121 ProofBatch0127 ProofBatch0050 ProofBatch0142 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0150 ProofBatch0143 ProofBatch0094 ProofBatch0144 ProofBatch0136.
From Galette Require Base Classical.
From InitE.Guest Require Ast Basic HostMemory GasLimit.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation Parameters.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Stdlib Require NArith List Lia Bool Relations ZArith.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics Require ast.
From InitE Require Parameters.
Module QdPZ.
Import Base.
Import Qgf QjG Qdk QdPT Qxo QyB QFs Qll QzV QzZ QdPY QdK6 QjL QjK QjH QxZ QT.
Import Ast.
Open Scope N_scope.
  Definition YkvW:=Eval vm_compute in YcA3 Ykax YcAX.
Definition YkvX:=Eval vm_compute in Yank+2*YkvW.
Definition YkvY:=Eval vm_compute in match root_calc table_limit Ykax YcAX Yasp with Some n=>n|None=>0 end.
Lemma YkvZ:YcA3 Ykax YcAX=YkvW.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykva:Yank+2*YkvW=YkvX.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykvb:root_calc table_limit Ykax YcAX Yasp=Some YkvY/\dead_cost(Yh guestFn_compute_state_root)<=YkvY.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque root_calc YcA3 Ykax YcAX Yasp YkvY YkvW YkvX Yank.
Theorem Ykvc:phase_ok PayloadTrie YkvW.
Proof. rewrite<-YkvZ;exact(YkKq _ _ Ykaz(YkL1 Ycw)). Qed.
Theorem Ykvd:phase_ok Header YkvX.
Proof. rewrite<-Ykva;exact(YkKr _ Ykvc). Qed.
Theorem Ykve:phase_ok StateRoot YkvY.
Proof. exact(YkMN _ _ _ _ Ykaz(YkL1 Ycw)(YkL4 Ycw)(proj1 Ykvb)(proj2 Ykvb)). Qed.
Definition second_prices:prices:=replaced(replaced(replaced(replaced(YkMr today YkOf YkMl YkOg)PayloadTrie YkvW)Header YkvX)StateRoot YkvY)Merkle YkvT.
Theorem Ykvf:YK7 second_prices.
Proof.
apply YEd;[|exact YkvV].
apply YEd;[|exact Ykve].
apply YEd;[|exact Ykvd].
apply YEd;[|exact Ykvc].
exact(YkOk _ YkuN).
Qed.
End QdPZ.
Module QdPa.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ Qk8 Qk0 Qe4 Qfy Qgf.
Import Qa3 FrameIterationWork QaH.
Import Qdk QeT QFs Q4w QdIv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition Ykvg:=Eval vm_compute in match Y9g YkOf YER with Some t=>t|None=>0 end.
Lemma Ykvh:Y9g YkOf YER=Some Ykvg.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykvi p:YK7 p ->YK7(replaced p Transactions(window_rows Ykvg)).
Proof. exact(YkPw Ycw YeF p _ _ Ykvh YkOj). Qed.
End QdPa.
Module QdPb.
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
Import QgV QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcL Qgf QcJL Qkk.
Open Scope N_scope.
  Definition Ykvj:N:=14358219240370299625074847586509298999326564573776726169073821395474143808716690.
Lemma Ykvk:Yaua YhxM=Some Ykvj.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykvl:phase_ok AccessList Ykvj.
Proof.
refine(Ybk _ _ _ Ygd);intros input ctxt s0 k _.
exact(Yaue _ _ YhxM Ykvj(Ydz _ _(Yh guestFn_sort_elems)YhxM(@YhxN HostMemory))Ykvk).
Qed.
End QdPb.
Module QdPc.
Import Base.
Import Qgf QdPZ QdPa QdPb Qk0.
Open Scope N_scope.
  Local Opaque second_prices Ykvg Ykvj.
Definition Ykvm:prices:=replaced(replaced second_prices Transactions(window_rows Ykvg))AccessList Ykvj.
Theorem Ykvn:YK7 Ykvm.
Proof. apply YEd;[exact(Ykvi _ Ykvf)|exact Ykvl]. Qed.
Local Transparent second_prices Ykvg Ykvj.
End QdPc.
Module QdPd.
Import Base.
Import Ast.
Import Qgf QjG Qdk Qll QzV QzZ QdK6 QjL QxZ QT QdPc QdJ4 QtT Qrf QdJA Qk0.
Import ListNotations.
Open Scope N_scope.
  Definition Ykvo:=Eval vm_compute in match root_calc table_limit Ykax YcAX YWL with Some n=>n|None=>0 end.
Lemma Ykvp:root_calc table_limit Ykax YcAX YWL=Some Ykvo/\dead_cost(Yh guestFn_compute_state_root)<=Ykvo.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque root_calc Ykax YcAX YWL Ykvo Ykvm YkQH YkQK YkQL YkQM YkS3 capped_state_init window_rows.
Theorem Ykvq:phase_ok StateRoot Ykvo.
Proof. exact(YkMN _ _ _ _ Ykaz(YkL1 Ycw)YkOS(proj1 Ykvp)(proj2 Ykvp)). Qed.
Definition Ykvr:prices:=replaced(replaced(replaced(replaced(replaced(replaced(replaced Ykvm StateRoot Ykvo)Block YkS3)Init capped_state_init)Withdrawals YkQH)SystemCall YkQK)Requests YkQL)Transactions(window_rows YkQM).
Theorem Ykvs:YK7 Ykvr.
Proof.
apply YkQO.
apply YEd;[|exact init_capped].
apply YEd;[|exact YkSA].
apply YEd;[exact Ykvn|exact Ykvq].
Qed.
Local Transparent root_calc Ykax YcAX YWL Ykvo Ykvm YkQH YkQK YkQL YkQM YkS3 capped_state_init window_rows.
End QdPd.
Module QdPe.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdIm QJ Qi2 QrO QsA Qpp QcJT QdK9.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition finish_steps(vs:list(panSem.v 64)):N:=match vs with[panSem.Val(Word d);panSem.Val(Word p)]=>800+YiN(w2n(p-(d+n2w 9))%w)|_=>800 end.
Theorem finish_list_spec F:@spec_ok F(strlit "rlp_finish_list") (priced finish_steps(fun _ _=>True)).
Proof.
eapply(body_ok F[(strlit "rlp_list_header_len",_);(strlit "memcpy",_);(strlit "rlp_encode_list_header",_)]20);[tables;[exact(Yhwd F)|exact(Y8j F)|exact(Yhwj F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];destruct vs as[|[[d]|?|? ?] [|[[p]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn[finish_steps]in Hx,Hr;unfold guestFn_rlp_finish_list;walk.
all:repeat match goal with H:_<=YiN ?a|-_=>progress change a with(w2n(p-(d+n2w 9))%w)in H end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
Qed.
Lemma Ykvt(d a b c e:word 64):w2n a<=9 ->w2n b<=9 ->w2n c<=29 ->w2n e<=9 ->finish_steps[panSem.Val(Word d);panSem.Val(Word(d+n2w 9+a+b+c+e)%w)]<=2300.
Proof.
intros A B C E;cbn[finish_steps].
replace(d+n2w 9+a+b+c+e-(d+n2w 9))%w with(a+b+c+e)%w by stack_removeProof.wring.
assert(L:w2n(a+b+c+e)%w<=56).
{ rewrite<-(n2w_w2n a),<-(n2w_w2n b),<-(n2w_w2n c),<-(n2w_w2n e),!word_add_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small;lia. }
unfold YiN;lia.
Qed.
Definition withdrawal_cost:N:=8000.
Lemma Ykvu F:@Yb9 F YE(Yh guestFn_encode_withdrawal_rlp)withdrawal_cost.
Proof.
refine(Yhxf[(strlit "alloc",_);(strlit "rlp_encode_word",_);(strlit "rlp_encode_bytes",_);(strlit "rlp_finish_list",_)]40 _[strlit "wd"]_ _ _); [tables;[exact(YQf F)|exact(Yhwi F)|exact(Yhwm F)|exact(finish_list_spec F)]|].
intros[|wd[|? ?]]w kx L Hx;try discriminate L;clear L;unfold withdrawal_cost in Hx.
unfold guestFn_encode_withdrawal_rlp;walk.
Ltac pieces:=match goal with|-match wordLang.word_op ?a ?b with _=>_ end=>destruct(wordLang.word_op a b)| |-match ?x with _=>_ end=>destruct x end.
Ltac twenty:=match goal with H:_<=YsB(w2n ?a) |-_=>let E:=fresh in assert(E:YsB(w2n a)=1200)by(vm_compute;reflexivity);rewrite E in H;clear E end.
all:repeat(progress(try pieces;walk;try twenty;try solve[apply Hx;unfold after,YsB,Yhd in*;lia])).
all:match goal with H:_<=finish_steps[_;panSem.Val(Word(?d+_+?a+?b+?c+?e)%w)],A:written _ _ _(panSem.Val(Word ?a)),B:written _ _ _(panSem.Val(Word ?b)),C:YNc[_;_;panSem.Val(Word ?n)] (panSem.Val(Word ?c)),D:written _ _ _(panSem.Val(Word ?e)) |-_=>assert(Fs:finish_steps[panSem.Val(Word d);panSem.Val(Word(d+n2w 9+a+b+c+e)%w)]<=2300)by(refine(Ykvt d a b c e(proj2(proj2 A)) (proj2(proj2 B))_(proj2(proj2 D)));exact(proj1(proj2(proj2(proj2 C)))));pose proof(N.le_trans _ _ _ H Fs)end.
all:apply Hx;unfold after in*;lia.
Qed.
Lemma Ykvv:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
End QdPe.
Module QdPf.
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm Qbf QbY Qr8 QJ QtV Qi2 QcL Qgf QjG QdJA QxM Qx0 QdPe QdK9 QxZ QfP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition trie_price:N:=Eval vm_compute in YcA3 set_price root_price.
Lemma trie_price_checked:YcA3 set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;exact(YkKq _ _ sharp_set sharp_root). Qed.
Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(Yh guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_layers:=(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=23135240787201409085250164882226.
Lemma payload_checked:YmK(over header_layers)2(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP Yi(strlit "build_mpt_indexed")=Some(trie_params,(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(Ykbd _ _ _ _ payload_checked).
refine(YRp _ _ _ _ _ _ _ requests_known(Ybk _ _ _ Ygd)).
2:{ intros input ctxt s0 k _;apply Ydz;exact(Ykba _ _ _ _(Ykbg _)requests_checked). }
refine(YRp _ _ _ _ _ _ _ Ykvv(Ybk _ _ _ Ygd)).
2:{ intros input ctxt s0 k _;apply Ydz;exact(Ykvu _). }
exact(YRp _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
  Definition block_known f:=least(YkaW f)(YkS0 f).
Lemma block_known_sound F:@Yds F block_known.
Proof. exact(YkRz F _ _(sharp_sound F)(YkS2 F)). Qed.
Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))Yanr then Some(0,[f])else option_map Y2S(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))Yanr then Some(cost f)else block_known f.
Local Opaque block_known.
End QdPf.
Module QdPg.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcL Qgf Qll QzV QaR QbZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk Qx0 QtT Qrf QJ QY.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
  Definition witness_params:=match FLOOKUP Yi(strlit "mpt_from_witness")with Some(ps,_)=>ps|None=>[]end.
Lemma witness_decl:FLOOKUP Yi(strlit "mpt_from_witness")=Some(witness_params,(Yh guestFn_mpt_from_witness,One)).
Proof. vm_compute;reflexivity. Qed.
Definition root_layers:list(mlstring*N):=(strlit "mpt_from_witness",YWL)::trie_tops++trie_layers.
Lemma root_layers_covered:Y3k root_layers.
Proof. exact(YRp _ _ _ _ _ _ trie_env_covered witness_decl(YkOS)). Qed.
Definition paid_root_price:N:=17696353637293078558396552009632.
Lemma paid_root_checked:heap_root_calc table_limit set_price(over root_layers)YWL=Some paid_root_price/\dead_cost replay<=paid_root_price.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque heap_root_calc set_price over YWL paid_root_price root_layers.
Theorem paid_root_phase:phase_ok StateRoot paid_root_price.
Proof.
refine(Ybk _ _ _(Yad _ _ YkML(Yad _ _ root_layers_covered(YkOS)))).
intros input ctxt s0 k(Counts&Env&Bw)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite YaS in Work;exact(N.le_trans _ _ _(YkMJ _ _ en j Z Work)(proj2 paid_root_checked)).
- refine(heap_root_paid replay en table_limit set_price YWL(over root_layers)_(Counts en At _)_ _ _(proj1 paid_root_checked)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
Qed.
End QdPg.
Module QdPh.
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
Import Qb4 QaR Qe9 QT QN QQ QdY QcL Qgf Qdk QeT QzV QzZ QdIN Qaz QJ QbZ QaT Qbh Qau QaE QcIv QcIz QdEk QcJZ QdIO Qcc QcIw QdEB QcA QRq Qae Qaw Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation Ybr:=(Qb4.Ybr).
  Lemma Ykvw {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->Ybr s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(YPA _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem Ykvx(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->YbT caller bo arr pl rows n bs cell ->Yk7S caller bs low arr ->Ybr(set_locals ls(dec_clock caller))listbody YkMV.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in*.
destruct(YkMQ caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&_) &_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yn in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaJ]) ->exists r,YaV caller bs row r/\YaD caller hq r/\forall b m,YV r b m ->X b m/\Y b m).
{ intros row In;destruct(Yk4f caller bs items row All In)as(r&Ir&Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaQ caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaJ]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaJ]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8& (S8&B8&_) &I8&X8);destruct(Item _ In24)as(r24& (S24&B24&_) &I24&X24).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qau.Yq r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qau.Yq r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24 Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(YKF X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yhsf X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
Qed.
Definition Ykvy:N:=32000000002359294800000000000048.
Lemma Ykvz:YkMV=Ykvy/\dead_cost listbody<=Ykvy.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_scanned:phase_ok AccessList Ykvy.
Proof.
destruct Ykvz as(Val&Dead).
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ YkMK YeF)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite YaS in Work;exact(N.le_trans _ _ _(YkMJ _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs&Gb)|No].
2:{ refine(Ykvw en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(YkMR start en(proj1 M)At)as(caller&args&ls&rt&Enter&En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QdFw.YkBy input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YP):word 64).
assert(Lw:w2n low=w2n lg+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(Ykvx start caller ls bs bo arr pl rows n cell low M(Yac _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QdPh.
Module QdPi.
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
Import QU QT Qap QQ QN QbQ QcW QbZ Qaz.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 Qdx QiD.
Import QJ Qe9 Qap QaO Qhz QaR Qpu Qc6.
Import Classical.
Import QbQ Qva Qasa QaM QaL Qfy QTu QcM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Paid.
Context {F:Type}(C:N).
Lemma at_dec(s:state 64 F)key sh e q n:mapped s -> (forall v,eval s e=Some v ->sh=shape_of v ->Yd8 C(set_var key v s)q n) ->Yd8 C s(Dec key sh e q)(YE(Dec key sh e q)+n).
Proof.
intros M Q r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaS in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaC YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl Shp o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YE(Dec key sh e q)+j+owed C o z<=YE(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma at_seq(s:state 64 F)p q a b:Yd8 C s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->Yd8 C u q b) ->Yd8 C s(Seq p q)(1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaS in W;destruct(YaC YE p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaC YE q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma YZj(s:state 64 F)p a b:Yd8 C s p a ->a<=b ->Yd8 C s p b.
Proof. intros P L r t k E Nt W;destruct(P r t k E Nt W)as(X&Y);split;[lia|exact Y]. Qed.
Definition leaf(p:prog 64):bool:=match p with Assign Local _ _|panLang.Return _|panLang.Skip=>true|_=>false end.
Lemma leaf_paid root(start:state 64 F)p:leaf p=true ->Yby C root start p(YE p).
Proof.
intro L;apply Yr3;[destruct p;try discriminate L;[reflexivity|destruct v;[reflexivity|discriminate L]|reflexivity]|].
intros s r t k _ _ _ _ W;rewrite YaS in W;destruct p;try discriminate L;cbn[work_layer]in W;injection W as<-;lia.
Qed.
Lemma Ykw0(s:state 64 F)p:leaf p=true ->mapped s ->has_heap s ->Yd8 C s p(YE p).
Proof. intros L M H;exact(leaf_paid p s p L s(reached_root p s)M H). Qed.
  Lemma count_rounds root(start s:state 64 F)i upper body price bound:nested_stride i body=Some 1 ->nested_stride upper body=Some 0 ->Yby C root start body price ->reached root start(While(Y4R i upper)body)s ->mapped s ->has_heap s ->Ya s i(n2w 0) ->Ya s upper bound ->Yd8 C s(While(Y4R i upper)body)(YE(While(Y4R i upper)body)+(YE(While(Y4R i upper)body)+price)*w2n bound).
Proof.
intros Adv Pres Pay Re M H Zero Up.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i v/\Ya st upper bound/\n=YeQ bound-YeQ v).
eapply YZj;[|apply N.add_le_mono_l,N.mul_le_mono_l,(Ye5h bound)].
refine(paid_rounds C root start(Y4R i upper)body inv price Pay _ _ s Re M H(ex_intro _(n2w 0)(conj Zero(conj Up eq_refl)))).
intros st n v r u Here Map(idx&Idx&Held0& ->)Test NZ Fuel Run OK.
pose proof(Ye5g _ _ _ _ _ _ Idx Held0 Test NZ)as Lt.
pose proof(Yhy _ _ _ Adv(dec_clock st)idx Idx)as Next.
pose proof(Yhy _ _ _ Pres(dec_clock st)bound Held0)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:YeQ(idx+n2w 1)%w=YeQ idx+1).
{ apply(YOY _ 1(YeQ bound));[exact Lt|].
assert(YeQ bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
destruct r as[r|];[destruct r|];try solve[lia|contradiction].
all:exists(YeQ bound-YeQ(idx+n2w 1)%w);split;[rewrite Step;lia|exists(idx+n2w 1)%w;exact(conj Next(conj Held eq_refl))].
Qed.
  Definition Ykw1 e c:N:=YE YgE+(YE(Dec(strlit "j")One(panLang.Const(n2w 0))YNb)+ (YE YNb+(YE YNb+e)*c)).
Lemma Ykw2 root(start s:state 64 F)e tab c:Yby C root start Yhj e ->reached root start YgE s ->mapped s ->has_heap s ->Ya s(strlit "inner")tab ->Yao s tab 24 c ->Yd8 C s YgE(Ykw1 e(w2n c)).
Proof.
intros Pay Re M H Tab Cell;unfold Ykw1;rewrite storage_scan_shape in Re|-*.
apply at_dec;[exact M|];intros v V Sv;pose proof(YKc _ _ _ _ _ Tab Cell V)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Sv))as R1.
apply at_dec;[exact M|];intros z Z Sz.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Z Sz))as R2.
cbn[eval]in Z;injection Z as<-.
refine(count_rounds root start _(strlit "j")(strlit "icap")Yhj e c(f_equal(fun x=>fst(fst x))storage_scan_checks)(f_equal(fun x=>snd(fst x))storage_scan_checks)Pay R2 M H _ _).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
Qed.
  Definition item_price:N:=Eval vm_compute in match YaN YauN(strlit "htab_item")with Some n=>n|None=>0 end.
Lemma item_checked:YaN YauN(strlit "htab_item")=Some item_price.
Proof. vm_compute;reflexivity. Qed.
Definition Ykw3(d:option(list(varname*shape)*(prog 64*shape))):bool:=match d with Some(_,(b,_))=>floor_ok b|None=>false end.
Lemma Ykw4:Ykw3(FLOOKUP Yi(strlit "htab_item"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma item_paid root(start:state 64 F):forall ps body rt,FLOOKUP Yi(strlit "htab_item")=Some(ps,(body,rt)) ->Yby C root start body item_price.
Proof.
intros ps body rt D;pose proof Ykw4 as Ok;rewrite D in Ok;cbn in Ok.
apply Yr3;[exact Ok|apply Ydz;exact(YauQ _ _ _ _ _ D item_checked)].
Qed.
End Paid.
End QdPi.
Module QdPj.
Import QcmU Qcc QaJ Qcmm Qcin QcmV Qcml Q0x QlL Qcmn QnI Qms Qbj Qak Qac QC9 QT2 Qu4 QIN QfQ QVb Qcmo Qfg Qaj QQ QNr QM7 QLO Qu8 QcnN QcnO QL1 QsN QXH QMg QtQ Qaa Qat.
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
Import QWd QYs Qct.
Import QdB QFr.
Import Qcb QcY QqU QRR QCL QYa QQX QN6 Qnq QBv QcD Qln QWW QVZ QBA Qsg Qlt QAN Qb2 QQF QXX Qa8.
Import QMJ QUZ.
Import QaC QeD Qas Qfy QbU Qan Qg8 QAG Qa9 Qai QaQ QG Qay QvH QtF Qxc Qd3 Qau QaT Qae QYQ QN QT QJ QaP Qcz QbV Qao QY Qab Qeg QeJ QcmU Qcc QaJ Qcmm Qcin QcmV Qcml Q0x QlL Qcmn QnI Qms Qbj Qak Qac QC9 QT2 Qu4 QIN Qaa QfQ QVb Qcmo Qfg Qaj QQ QNr QM7 QLO Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg Qat.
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
Import QaC QcD Qcb Qb2 QeD Qas Qfy QT QbU Qan Qg8 QAG Qa9 QcY Qai QJ Qab QqU Qsg QQX QBv QRR QN6 QBA QCL Qlt QN Qau QG Qay QAN QvH QtF Qxc Qcz QbV Qae Qd3 QIS QJk QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QQF QXX Qa8 QMJ QdB Qct.
Import QFr QWd QUZ QYs QaT QUU Qtu Qfg Qsg QuC QY Qab Qae Qau Qb2 Qlt QeJ QO2 QIw Qcoh Qd0a QYQ QN6 QEX QaQ Q5h.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QvH QtF Qxc QiD Qfy QdIg.
  Theorem Ykw5 packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf sys ->reached Yaf sys Yba en ->reached Yba en Ybs b ->Yj b=Yj en ->reached Ybs b(While outer_guard Ycz)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard Ycz,first_head)=(None,z) ->lower<=clock z ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbT sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yas out ->reached Yas out Yba en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdS start en bs arr ->reached Ybs b YbB z ->exists tx msg fence first h0 outer sources,Yh5 z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns/\forall p k,Yde sources p k ->owns p k) /\ forall inner,reached YbB z YgE inner ->lower<=clock inner -> (exists X,YhG inner h0 sources X) /\Ykb z inner tx.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YJX start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Yivu start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:Yb0 b hp ws item)by(change(Yb0(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yay _ _ _ _ ToEn);pose proof(Yay _ _ _ _ Build);pose proof(Yay _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(YiwA start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key YiwB ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YM9 _ _ _ Code Route key J).
exact(YM9 _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Yixc sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(YiwC start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybv=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybv=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(YixX sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->w2n dir<=w2n(Yq ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Yixd sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yal bs tx)by(unfold Yal;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Yom tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(Y6o tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yaz en w q ->Yl7 bs arr tx packet q/\Yiv bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(Yed b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(YiwJ sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YixZ sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(Y5e sys b(YBA sys en b AcOrigin(YEp en b Frame))Origin Pair0)as Pair.
destruct(Yixe sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->YdG b dir(YiS c l))by(intros c l[]).
assert(Limit0:YdG b dir(YnY Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YxC b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbI b msg).
{ pose proof(YwU en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YCi b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnV b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaG=Some(ValWord nib)).
{ rewrite(Ykt input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yaz en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Yp3 en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yaz b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YUe item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(Y0I sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,YgA pl bo a ->Yfg region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(Yy2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YC p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfg;rewrite Yo by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YV3 sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End QdPj.
Module QdPk.
  Import NArith List Lia Bool.
Import ListNotations.
Open Scope N_scope.
Definition total(l:list(N*N)):N:=fold_right(fun x a=>snd x+a)0 l.
Definition beside(x y:N*N):Prop:=fst x+snd x<=fst y \/fst y+snd y<=fst x.
Lemma Ykw6 f l:total l=total(List.filter f l)+total(List.filter(fun x=>negb(f x))l).
Proof. induction l as[|x l IH];[reflexivity|]. cbn[List.filter];destruct(f x);cbn[negb total fold_right]in*;unfold total in*;lia. Qed.
Lemma Ykw7(R:N*N->N*N->Prop)f l:List.ForallOrdPairs R l ->List.ForallOrdPairs R(List.filter f l).
Proof.
induction 1 as[|x l H P IH];[constructor|cbn[List.filter];destruct(f x);[constructor;[|exact IH]|exact IH]].
rewrite List.Forall_forall in H|-*;intros y I;apply List.filter_In in I as(I&_);exact(H y I).
Qed.
Theorem Ykw8:forall k l lo hi,(length l<=k)%nat ->lo<=hi ->List.ForallOrdPairs beside l -> (forall x,List.In x l ->0<snd x/\lo<=fst x/\fst x+snd x<=hi) ->total l<=hi-lo.
Proof.
induction k as[|k IH];intros[|(b&n)l]lo hi Len Order Pairs Inside;try(cbn;lia);[cbn in Len;lia|].
inversion Pairs as[|? ? Head Rest];subst.
destruct(Inside(b,n)(or_introl eq_refl))as(P0&P1&P2);cbn[fst snd]in P0,P1,P2.
rewrite List.Forall_forall in Head.
set(f:=fun x:N*N=>fst x+snd x<=?b).
assert(A:total(List.filter f l)<=b-lo).
{ apply IH;[pose proof(List.filter_length_le f l);cbn in Len;lia|lia|exact(Ykw7 _ _ _ Rest)|].
intros x I;apply List.filter_In in I as(I&F);unfold f in F;apply N.leb_le in F.
destruct(Inside x(or_intror I))as(Q0&Q1&Q2);auto. }
assert(B:total(List.filter(fun x=>negb(f x))l)<=hi-(b+n)).
{ apply IH;[pose proof(List.filter_length_le(fun x=>negb(f x))l);cbn in Len;lia|lia|exact(Ykw7 _ _ _ Rest)|].
intros x I;apply List.filter_In in I as(I&F);unfold f in F;apply negb_true_iff,N.leb_gt in F.
destruct(Inside x(or_intror I))as(Q0&Q1&Q2);destruct(Head x I)as[Q|Q];cbn[fst snd]in Q;[auto|lia]. }
change(n+total l<=hi-lo);rewrite(Ykw6 f l);lia.
Qed.
End QdPk.
Module QdPl.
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
Import QT QN QJ QbY QQ Qc7 QG.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ QbY QZ Qad Qab Qiz Qas QHm QaM.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QU Qoz QTO QZ QaP Qhl Qeg.
Import finite_map.
Import panLang.
Import Qhx Qj7 Qad.
Import SourceSemantics.
Import QBa QaH Qab Qao Qfv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT QU Qq7 QQ QJ QN Qau QG.
Import HostMemory.
Import QaL Qau Qa8 QZ QaP QaM QJ Qab QQ Qad Qxa Qiz QzM.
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
Import QZ QaM QQ QbM QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 QYF Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX QiD Qfy QaQ Qa0 QaT Qau QaK QdC8 QvS QdIW QdIX QCC Q3w Qxc QtF QvH QdIh QdPj QdIi QVt.
Open Scope N_scope.
Import QMQ QjC Qa8 QaL Qwo QdPk QuH QXI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Definition blocks(r:table_instance):list(N*N):=let a:=table_arrays_at r in[(w2n(Yq r),88);(w2n(array_keys a),(Yc5 a+1)*table_stride r);(w2n(array_nodes a),(Yc5 a+1)*32);(w2n(array_order a),(Yc5 a+1)*8)].
Lemma Ykw9 r x:List.In x(blocks r) ->exists b n,YV r b n/\x=(w2n b,n).
Proof.
unfold blocks,YV,YIm,Ytf;cbv zeta;intros[<-|[<-|[<-|[<-|[]]]]];do 2 eexists;(split;[|reflexivity]);tauto.
Qed.
Lemma YkwA {F}(s:state 64 F)hp r:Ybi s hp r ->List.ForallOrdPairs beside(blocks r) /\(forall x,List.In x(blocks r) ->0<snd x/\2701131776<=fst x/\fst x+snd x<=2952790016) /\ exists c,Yl s(Yq r)24=panSem.Word c/\memaddrs s(Yq r+n2w 24)%w/\2*w2n c<=Yc5(table_arrays_at r) /\Yau r<=table_stride r/\20<=Yau r.
Proof.
intros(Base&Key&Wide&Half1&_&_&_&End&pos&next&live&slots&Layout&_&_&Balance& (_&Next) &_).
destruct Layout as((A1&A2&A3) &K1&K2&_&Width&_&_&_&_& (D&Cell) &_).
change(2701131776<=w2n(Yq r))in Base;change(w2n Yy)with 2952790016 in A3.
unfold blocks;set(a:=table_arrays_at r)in*;cbv zeta in*;set(cap:=Yc5 a)in*.
assert(Pos:0<(cap+1)*table_stride r)by(apply N.mul_pos_pos;lia).
split;[|split].
- repeat constructor;unfold beside;cbn[fst snd];lia.
- intros x[<-|[<-|[<-|[<-|[]]]]];cbn[fst snd];lia.
- exists pos;split;[exact Cell|split;[exact D|split;[|split;[exact Width|]]]].
+unfold Yuk in Balance;destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z;rewrite Z;clear;lia|clear -Balance Next;lia].
+clear -Key;destruct Key as[[->|[->|[-> | ->]]]| ->];lia.
Qed.
Lemma YkwB(R:N*N->N*N->Prop)l m:List.ForallOrdPairs R l ->List.ForallOrdPairs R m ->(forall x y,List.In x l ->List.In y m ->R x y) ->List.ForallOrdPairs R(l++m).
Proof.
intros P Q J;induction P as[|x l Hx P IH];[exact Q|].
constructor;[apply List.Forall_app;split;[exact Hx|apply List.Forall_forall;intros y I;exact(J x y(or_introl eq_refl)I)]|].
apply IH;intros u y I;exact(J u y(or_intror I)).
Qed.
  Theorem joint_entries {F}(s u:state 64 F)hp h0 r q:Ybi s hp r ->Ybi u h0 q ->Yau q=32 ->Yav(YV q)r ->exists c d,Yl s(Yq r)24=panSem.Word c/\memaddrs s(Yq r+n2w 24)%w/\Yl u(Yq q)24=panSem.Word d/\memaddrs u(Yq q+n2w 24)%w/\ 120*w2n c+144*w2n d<=251658240.
Proof.
intros R Q W Apart.
destruct(YkwA s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(YkwA u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q)).
{ apply YkwB;[exact Pr|exact Pq|].
intros x y I J;destruct(Ykw9 r x I)as(b&n&Sb& ->);destruct(Ykw9 q y J)as(e&m&Se& ->).
destruct(Apart e m b n Se Sb)as[L|L];[right|left];exact L. }
pose proof(Ykw8 _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pairs(fun x I=>match List.in_app_or _ _ _ I with or_introl A=>Ir x A|or_intror B=>Iq x B end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
set(cr:=Yc5(table_arrays_at r))in*;set(cq:=Yc5(table_arrays_at q))in*;rewrite W in Wd.
assert(Mr:(cr+1)*20<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;clear -Wc Kc;lia).
assert(Mq:(cq+1)*32<=(cq+1)*table_stride q)by(apply N.mul_le_mono_l;exact Wd).
clear -Sum Mr Mq Hc Hd;lia.
Qed.
Lemma single_entries {F}(s:state 64 F)hp r:Ybi s hp r ->exists c,Yl s(Yq r)24=panSem.Word c/\memaddrs s(Yq r+n2w 24)%w/\w2n c<=2097152.
Proof.
intro R;destruct(YkwA s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
exists c;split;[exact Cc|split;[exact Dc|]].
pose proof(Ykw8 _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pr Ir)as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[total fold_right snd]in Sum.
set(cr:=Yc5(table_arrays_at r))in*.
assert(Mr:(cr+1)*20<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;clear -Wc Kc;lia).
clear -Sum Mr Hc;lia.
Qed.
  Definition joint_at {F}(low:N)(z:state 64 F):=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yao z tx 32 out/\Yao z out 24 c/\ w2n c<=2097152/\ forall st,reached YbB z YgE st ->low<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yao st ptr 24 d/\120*w2n c+144*w2n d<=251658240.
Definition joint_counts {F}(z:state 64 F):=joint_at 0 z.
Lemma joint_more {F}(c:N)(z:state 64 F):joint_at c(YdT c z) ->joint_counts z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Le|]]]].
intros st At _;exact(All(YdT c st)(Yi4 c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
Lemma joint_from_directory(initial z:S)bs tx msg fence first owns h0 outer sources low:mapped initial ->reached QG.entry_call initial YbB z ->Y7 z bs tx msg fence first owns ->(forall p k,Yde sources p k ->owns p k) ->Yh5 z tx h0 outer sources -> (forall st,reached YbB z YgE st ->low<=clock st ->(exists X,YhG st h0 sources X) /\Ykb z st tx) ->joint_at low z.
Proof.
intros M Root Tabs Cover Dir All.
pose proof Dir as(Ts&Slot&_).
pose proof Tabs as(hp&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&_) &_).
destruct(YAu _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_).
change(Yao z tx 32(Yq r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&Away).
destruct(single_entries z hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yq r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
intros st At Late;destruct(All st At Late)as((X&Rows) &Snap).
destruct(YeMs YbB initial z st storage_outer_scan_scope(proj1 M)Root At)as(y&en&done_&a&ptr0&_&_&Item&_&Ptr&_).
destruct(YkO0 en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkNM initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q&I&Ad&Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Apart:Yav(YV q)r)by(intros b n e k J Seg;exact(Away b n e k(Cover b n(ex_intro _ q(conj I(conj Wd J))))Seg)).
destruct(joint_entries z st hp h0 r q Rr Rq Wd Apart)as(c1&d&C1&_&Cn&Dd&Sum).
rewrite Cc in C1;injection C1 as<-;exists ptr,d;rewrite<-Ad in*.
split;[exact Ptr|split;[split;[exact Dd|exact Cn]|exact Sum]].
Qed.
End QdPl.
Module QdPm.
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
Import QU QT Qap QQ QN QbZ.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QZ QiD.
Import Qll QJ Qe9 Qap Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM QaL Qfy QB8 QXC Q3w QcM Qac QdPi QdPl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma assigned {F}(s u:state 64 F)k e o:evaluate(Assign Local k e,s)=(o,u) ->o=None ->exists v,eval s e=Some v/\u=set_var k v s.
Proof.
intros E ->;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-;exists v;split;reflexivity.
Qed.
Definition row_cost e c:N:=YE YDc+(item_price+(1+(YE YeMh+N.max(YE YeMi+Ykw1 e c)(YE(@panLang.Skip 64))+YE YeMj))).
Definition outer_loop:prog 64:=While(Y4R(strlit "i")(strlit "cap"))YDc.
Definition tail_cost e m c:N:=YE YbB+(1+(YE Ye5z+(1+(YE Ye60+(1+((YE outer_loop+(YE outer_loop+row_cost e c)*m)+YE Ye5x)))))).
Section Tail.
Context {F:Type}(C:N).
Lemma YkwC e c d:c<=d ->Ykw1 e c<=Ykw1 e d.
Proof. intro L;unfold Ykw1;repeat apply N.add_le_mono_l;apply N.mul_le_mono_l;exact L. Qed.
Lemma row_paid root(z:state 64 F)e c:Yby C root z Yhj e -> (forall st,reached root z YgE st ->exists ptr d,Ya st(strlit "inner")ptr/\Yao st ptr 24 d/\w2n d<=c) ->Yby C root z YDc(row_cost e c).
Proof.
intros Pay Counts;unfold row_cost.
assert(Scan:Yby C root z YgE(Ykw1 e c)).
{ intros st At M H;destruct(Counts st At)as(ptr&d&P&Slot&Le).
exact(YZj C st _ _ _(Ykw2 C root z st e ptr d Pay At M H P Slot)(YkwC e _ _ Le)). }
rewrite YeMo;apply YkVO;[intros ps body rt D;exact(item_paid C root z ps body rt D)|].
rewrite YeMp;apply paid_seq;[|apply leaf_paid;vm_compute;reflexivity].
rewrite YeMq;apply paid_if;[|apply leaf_paid;reflexivity].
rewrite YeMr;apply paid_dec;exact Scan.
Qed.
Theorem YkwD(z:state 64 F)e tx out m c:mapped z ->has_heap z ->Yby C YbB z Yhj e ->FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yao z tx 32 out ->Yao z out 24 m -> (forall st,reached YbB z YgE st ->exists ptr d,Ya st(strlit "inner")ptr/\Yao st ptr 24 d/\w2n d<=c) ->Yd8 C z YbB(tail_cost e(w2n m)c).
Proof.
intros M H Pay Ts Slot Cell Counts;pose proof(row_paid YbB z e c Pay Counts)as Row.
assert(R0:reached YbB z(Dec(strlit "outer")One Ye64 Ytn)z)by(rewrite<-storage_tail_shape;apply reached_root).
unfold tail_cost;rewrite storage_tail_shape.
apply at_dec;[exact M|];intros v V Sv.
pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1.
assert(Ev:v=ValWord out).
{ unfold Ye64 in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
destruct Slot as(Ds&Gs);cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yl in Gs.
change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Gs in V;injection V as<-;reflexivity. }
subst v;set(y:=set_var(strlit "outer")(ValWord out)z)in*.
assert(Oy:Ya y(strlit "outer")out)by(unfold Ya;cbn[y set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(My:mapped y)by exact M.
assert(Hy:has_heap y)by exact H.
assert(Cy:Yao y out 24(m))by exact Cell.
rewrite prep_shape in R1|-*.
apply at_seq;[apply Ykw0;[reflexivity|exact My|exact Hy]|];intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Eu))as R2.
destruct(assigned y u _ _ _ Eu eq_refl)as(w&Ew& ->).
pose proof(YKc y _ out m w Oy Cy Ew)as ->.
apply at_seq;[apply Ykw0;[reflexivity|exact My|exact Hu]|];intros q Eq Hq.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Eq))as R3.
destruct(assigned _ q _ _ _ Eq eq_refl)as(x&Ex& ->).
cbn[eval]in Ex;injection Ex as<-.
unfold Ye61 in R3|-*;change(While outer_guard YDc)with outer_loop in*.
apply at_seq;[|intros p Ep Hp;apply Ykw0;[reflexivity| |exact Hp]].
- refine(count_rounds C YbB z _(strlit "i")(strlit "cap")YDc _ m(f_equal(fun a=>fst(fst(snd a)))builder_outer_controls)(f_equal(fun a=>snd(fst(snd a)))builder_outer_controls)Row(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _))My Hq _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- refine(path_mapped _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq outer_loop Ye5x)_)(seq_right_run _ _ _ _ Ep)));exact My.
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
  Definition row_fixed:N:=YE YDc+(item_price+(1+(YE YeMh+(YE YeMi+Ykw1 0 0+YE(@panLang.Skip 64))+YE YeMj))).
Definition tail_joint e:N:=tail_cost 0 0 0+(YE outer_loop+row_fixed)*2097152+(YE YNb+e)*joint_product.
Lemma tail_joint_cost e m c:m<=2097152 ->120*m+144*c<=251658240 ->tail_cost e m c<=tail_joint e.
Proof.
intros L J;pose proof(joint_bound m c J)as Pr.
assert(Row:row_cost e c<=row_fixed+(YE YNb+e)*c).
{ unfold row_cost,row_fixed,Ykw1;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:tail_cost e m c=tail_cost 0 0 0+(YE outer_loop+row_cost e c)*m).
{ unfold tail_cost;generalize(YE outer_loop+row_cost e c)(YE outer_loop+row_cost 0 0);intros;lia. }
rewrite A;unfold tail_joint.
clear A;revert Row;generalize(tail_cost 0 0 0)(row_cost e c)row_fixed(YE YNb+e);intros base row fixed w Row.
generalize(YE outer_loop);intro o.
transitivity(base+(o+(fixed+w*c))*m).
- apply N.add_le_mono_l,N.mul_le_mono_r;lia.
- assert(X:(o+fixed)*m<=(o+fixed)*2097152)by(apply N.mul_le_mono_l;exact L).
assert(Y:w*(m*c)<=w*joint_product)by(apply N.mul_le_mono_l;exact Pr).
clear -X Y;replace((o+(fixed+w*c))*m)with((o+fixed)*m+w*(m*c))by ring;lia.
Qed.
Theorem YkwE {F}(C:N)(z:state 64 F)e:mapped z ->has_heap z ->joint_counts z ->Yby C YbB z Yhj e ->Yd8 C z YbB(tail_joint e).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All)Pay.
set(c:=(251658240-120*w2n m)/144).
assert(J:120*w2n m+144*c<=251658240)by(pose proof(N.Div0.mul_div_le(251658240-120*w2n m)144);unfold c;lia).
refine(YZj C z _ _ _(YkwD C z e tx out m c M H Pay Ts Slot Cell _)(tail_joint_cost e(w2n m)c Le J)).
intros st At;destruct(All st At(N.le_0_l _))as(ptr&d&P&Sd&Sum);exists ptr,d;split;[exact P|split;[exact Sd|]].
unfold c;apply N.div_le_lower_bound;lia.
Qed.
End QdPm.
Module QdPn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf Qav Qbg Qak QbV Qcz Qf4 Qkn Qfy QXC QaW Qab QdIW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition tail_mark(p:prog 64):bool:=match p with Dec key _ _ q=>bool_decide(key=strlit "outer") &&prep_mark q|_=>false end.
Example tail_scope:forallb(YaF tail_mark Yth)(functions guestAst)=true/\ excludes_site tail_mark Yth Ycz=true/\ True.
Proof. split;[|split;[|exact Logic.I]];vm_compute;reflexivity. Qed.
Example tail_merge_cut:forallb(cut_entry merge_mark tail_mark Yth)(functions guestAst)=true/\ Yfu merge_mark tail_mark Yth Yaf=true/\ Yfu merge_mark tail_mark Yth YbB=false/\ YeM merge_mark Yaf=[Yba;Yba;Yba;Yba].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example tail_incorporation_split:exists q,Yh guestFn_incorporate_tx_into_block=Seq Ybs q/\excludes_site tail_mark Yth q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example tail_marked:tail_mark YbB=true.
Proof. reflexivity. Qed.
Example tail_loop_split:exists g1 g2 g3,Yh guestFn_update_builder_from_tx=Dec(strlit "idx")One g1(Dec(strlit "aw")One g2(Dec(strlit "cap")One g3(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While outer_guard Ycz) (Dec(strlit "outer")One Ye64 Ytn))))).
Proof.
do 3 eexists;change(Yh guestFn_update_builder_from_tx)with YjD;rewrite builder_entry_shape;unfold YTN;rewrite account_scan_shape;unfold Y9t;rewrite storage_tail_shape;reflexivity.
Qed.
Example tail_site_marks:merge_mark Yba=true/\tail_mark Yba=false/\tail_mark Ybs=false.
Proof. repeat split;reflexivity. Qed.
Example tail_loop_scope:excludes_site tail_mark Yth(While outer_guard Ycz)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkwF {F}(p:prog 64)(s t:state 64 F):code s=Yi ->evaluate(p,s)=(None,t) ->code t=Yi.
Proof. intros C E;exact(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Local Opaque YbB Ytn Ycz excludes_site.
Lemma YkwG {F}(s u:state 64 F)p:code s=Yi ->excludes_site tail_mark Yth p=true ->reached p s YbB u ->False.
Proof. intros C E R;pose proof(YaU _ _(proj1 tail_scope)p s _ u C E R)as Bad;rewrite tail_marked in Bad;discriminate Bad. Qed.
Example prep_unmarked:excludes_site tail_mark Yth Ytn=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkwH {F}(z st:state 64 F):code z=Yi ->reached YbB z YbB st ->st=z.
Proof.
intros C R;pose proof R as R0;rewrite storage_tail_shape in R0 at 1;destruct(YkNC _ _ _ _ _ _ _ R0)as[(_&E)|(v&V&_&R1)];[exact E|].
exfalso;exact(YkwG(set_var(strlit "outer")v z)st Ytn C prep_unmarked R1).
Qed.
Local Ltac Yiz H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in destruct(YkNC _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YkwI {F}(sys st:state 64 F):code sys=Yi ->reached Yaf sys YbB st ->exists inc b first z,reached Yaf sys Yba inc/\reached Yba inc Ybs b/\ Yj b=Yj inc/\reached Ybs b(While outer_guard Ycz)first/\Yj first=Yj b/\ evaluate(While outer_guard Ycz,first)=(None,z) /\reached Ybs b YbB z/\st=z.
Proof.
intros C R;destruct tail_merge_cut as(Closed&Root&Bad&Only);destruct tail_site_marks as(_&N1&N2).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yba)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(YJ _ _ C _ _ Seen)as Ci.
destruct(YNA _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YbB=Yba)in E;rewrite<-E in N1;rewrite tail_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct tail_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Yba inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Yba inc Ybs b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkwG t st q(YkwF _ _ _ Cb Et)Xq Later). }
destruct(YNA _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YbB=Ybs)in E;rewrite<-E in N2;rewrite tail_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybs b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct tail_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yiz In4 Enter2. Yiz In4 Enter2. Yiz In4 Enter2. Yiz In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yj first=Yj b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkwG _ _ _ Cf tail_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact(YkwH z st(YkwF _ _ _ Cf Ez)In5).
Qed.
End QdPn.
Module QGF.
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
Import QU QT Qap QQ QN QbZ Qaz.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QZ QiD.
Import Qll QJ Qe9 Qap QaO Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM QaL Qfy QB8 QXC QcM Qac QdPi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKh QdPn.
Import HostMemory.
Import Qgf IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition accounts_at {F}(b:state 64 F):=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yao b tx 16 acc/\Yao b acc 24 c/\w2n c<=2097152.
Section Pointwise.
Context {F:Type}.
Variable C:N.
Lemma YGh(D:N)(s:state 64 F)p b:C<=D ->floor_ok p=true ->mapped s ->has_heap s ->Yd8 C s p b ->Yd8 D s p b.
Proof.
intros Le Ok M H P r t k E Nt W;destruct(P r t k E Nt W)as(X&Y);split;[|exact Y].
unfold owed in*;destruct(resumes r)eqn:R;[pose proof(proj1(YeB p s t r Ok M H E R));replace D with(C+(D-C))by lia;nia|nia].
Qed.
End Pointwise.
Definition account_loop:prog 64:=While(Y4R(strlit "i")(strlit "cap"))Ycz.
Definition YQk tail:N:=YE YjD+(YE YTN+(YE YN9+(YE Y9t+ (1+((YE account_loop+(YE account_loop+account_row_price)*2097152)+tail))))).
Lemma YkwJ:floor_ok Ycz=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkwK:Y9t=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq account_loop YbB).
Proof. reflexivity. Qed.
Local Opaque Ycz YbB source_work.
Lemma YkwL {F}(z:state 64 F)tx acc v:FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yao z tx 16 acc ->eval z Ye66=Some v ->v=ValWord acc.
Proof.
intros Ts(Ds&Gs)V;unfold Ye66 in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yl in Gs.
change(n2w 16+n2w 0)%w with(n2w 16:word 64)in V;rewrite Gs in V;injection V as<-;reflexivity.
Qed.
  Theorem builder_paid {F}(C:N)(s:state 64 F)tail:mapped s ->accounts_at s -> (forall z,reached YjD s YbB z ->mapped z ->has_heap z ->Yd8 C z YbB tail) ->Yd8 C s YjD(YQk tail).
Proof.
intros M(H&tx&acc&m&Ts&Slot&Cell&Le)Tail;unfold YQk.
pose proof(reached_root YjD s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YE YjD)with(YE(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YTN))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YTN in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(YkwL y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in*.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yao z acc 24 m)by exact Cell.
replace(YE YN9)with(YE(Dec(strlit "cap")One(Ye5y(strlit "aw"))Y9t))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YKc z _ acc m c Az Cz Vc)as ->.
rewrite YkwK in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(YZj C u _ _ _(count_rounds C YjD s u(strlit "i")(strlit "cap")Ycz account_row_price m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (Yr3 C _ _ _ _ YkwJ(Ydz _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.add_le_mono_l,N.mul_le_mono_l;exact Le.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbB)u)(seq_right_run _ _ _ _ Eq))).
Qed.
End QGF.
Module QdPo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf Qav Qbg Qak Qf4 Qfy QXC QaW Qab QdIW QdIi QbV Qcz QdJ1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YkwM(p:prog 64):bool:=match p with Dec k _(Var Global g)_=>bool_decide(k=strlit "idx") &&bool_decide(g=strlit "bal_index")|_=>false end.
Example top_scope:forallb(YaF YkwM Yth)(functions guestAst)=true/\ match YjD with Dec _ _ _ q=>excludes_site YkwM Yth q|_=>false end=true.
Proof. split;vm_compute;reflexivity. Qed.
Example top_merge_cut:forallb(cut_entry merge_mark YkwM Yth)(functions guestAst)=true/\ Yfu merge_mark YkwM Yth Yaf=true/\ Yfu merge_mark YkwM Yth YjD=false/\ YeM merge_mark Yaf=[Yba;Yba;Yba;Yba].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example top_sys_cut:forallb(cut_entry YkQ2 YkwM Yth)(functions guestAst)=true/\ Yfu YkQ2 YkwM Yth sys_body=true/\ Yfu YkQ2 YkwM Yth YjD=false/\ YeM YkQ2 sys_body=[YeJ;YeJ].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example top_sys_tail:exists q,YeJ=Seq Yba q/\excludes_site YkwM Yth q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example top_incorporation_split:exists q,Yh guestFn_incorporate_tx_into_block=Seq Ybs q/\excludes_site YkwM Yth q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example top_marked:YkwM YjD=true.
Proof. vm_compute;reflexivity. Qed.
Example top_site_marks:YkwM Yba=false/\YkwM Ybs=false/\YkwM YeJ=false.
Proof. repeat split;reflexivity. Qed.
Example Yfkc:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(YjD,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YjD excludes_site YeJ.
Lemma YkwN {F}(p:prog 64)(s t:state 64 F):code s=Yi ->evaluate(p,s)=(None,t) ->code t=Yi.
Proof. intros C E;exact(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Lemma no_top {F}(s u:state 64 F)p:code s=Yi ->excludes_site YkwM Yth p=true ->reached p s YjD u ->False.
Proof. intros C E R;pose proof(YaU _ _(proj1 top_scope)p s _ u C E R)as Bad;rewrite top_marked in Bad;discriminate Bad. Qed.
Example top_unfold:exists sh e q,YjD=Dec(strlit "idx")sh e q/\excludes_site YkwM Yth q=true.
Proof. do 3 eexists;split;[vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Lemma YkwO {F}(z st:state 64 F):code z=Yi ->reached YjD z YjD st ->st=z.
Proof.
intros C R;destruct top_unfold as(sh&e&q&E&X);rewrite E in R at 1;destruct(YkNC _ _ _ _ _ _ _ R)as[(_&S)|(v&V&_&R1)];[exact S|].
exfalso;exact(no_top(set_var(strlit "idx")v z)st q C X R1).
Qed.
  Lemma top_from_call {F}(inc st:state 64 F):code inc=Yi ->reached Yba inc YjD st ->exists b,reached Yba inc Ybs b/\Yj b=Yj inc/\Yj st=Yj b.
Proof.
intros Ci Path;destruct top_site_marks as(N1&N2&_).
destruct(YNA _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YjD=Yba)in E;rewrite<-E in N1;rewrite top_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct top_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Yba inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
pose proof(reached_child _ _ _ _ _ _ Enter(seq_left_run _ _ _))as Build.
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q(YkwN _ _ _ Cb Et)Xq Later). }
destruct(YNA _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YjD=Ybs)in E;rewrite<-E in N2;rewrite top_marked in N2;discriminate N2. }
assert(E2:body2=YjD).
{ unfold lookup_code in L2;rewrite Cb,Yfkc in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
subst body2;exists b;split;[exact Build|split;[reflexivity|]].
rewrite(YkwO(set_locals ls2(dec_clock b))st Cb In4);reflexivity.
Qed.
Theorem builder_origin {F}(sys st:state 64 F):code sys=Yi ->reached Yaf sys YjD st ->exists inc b,reached Yaf sys Yba inc/\reached Yba inc Ybs b/\Yj b=Yj inc/\Yj st=Yj b.
Proof.
intros C R;destruct top_merge_cut as(Closed&Root&Bad&Only).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yba)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(top_from_call inc st(YJ _ _ C _ _ Seen)Path)as(b&A);exists inc,b;exact(conj Seen A).
Qed.
Theorem system_builder_origin {F}(sys st:state 64 F):code sys=Yi ->reached sys_body sys YjD st ->exists inc b,reached sys_body sys YeJ inc/\reached Yba inc Ybs b/\Yj b=Yj inc/\Yj st=Yj b.
Proof.
intros C R;destruct top_sys_cut as(Closed&Root&Bad&Only).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YeJ)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YJ _ _ C _ _ Seen)as Ci.
destruct top_sys_tail as(q&Eq&Xq);pose proof(proj2(proj2 top_site_marks))as N3.
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[In1b|(t&Et&Later)]].
{ exfalso;pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q(YkwN _ _ _ Ci Et)Xq Later). }
destruct(top_from_call inc st Ci In1b)as(b&A);exists inc,b;exact(conj Seen A).
Qed.
End QdPo.
Module QdPp.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw QcE Qb7 Qai Qak Qe4 QaJ QbS Qfy QcK QcL Qgf QuH QvS Qy4 QwR Qxp QXI.
Open Scope N_scope.
Import Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO QcE Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qai QeJ Qa8 QaP Qab Qxa Qiz QzM Qaf QaM QQ QbM QJ QN QG Qak Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QdPj QdPn QdPl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YkwP input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YkN9 start lower ->forall sys(z:S),reached QG.entry_call start Yaf sys ->reached Yaf sys YbB z ->lower+1<=clock z ->joint_at(lower+1)z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(YkwI sys z(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3;pose proof(Yay _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(Yyj input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdS start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YJX start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(YjIn start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YZ9 out start sys o inc inc bo arr pl rows n bs cell M(Yac _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(Ykw5 out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs&Cover) &All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YZ9 out start sys o inc b bo arr pl rows n bs cell M(Yac _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)). }
exact(joint_from_directory start z1 bs tx msg fence first owns h0 outer sources(lower+1)M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Route(reached_trans _ _ _ _ _ _ Build Tail)))Tabs Cover Dir All).
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem YkwQ:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yaf sys ->reached Yaf sys YbB z ->joint_counts z).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 1 _ Ycw)(Yl6 1 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+1)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
pose proof(YkNB input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(joint_more 1 z(YkwP input ctxt s0(k+1)0 D U1 P1 Scans(YdT 1 sys) (YdT 1 z) (Yi4 1 _ _ _ _ Root) (Yi4 1 _ _ _ _ At) (N.le_add_l _ _))).
Qed.
End Facts.
End QdPp.
Module QdPq.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw QcE Qb7 Qak Qe4 QbS Qfy QcK QcL Qgf QuH QvS Qy4 QwR Qxp QXI.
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
Import QT QN QJ QbY QQ Qc7 Qak QY QG.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QQ QY Qaw Qah QbY Qab Qiz Qas QbV QHm QaM Qak.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbV Qoz QTO QaP QcE Qhl Qeg Qcz.
Import finite_map.
Import panLang.
Import Qhx Qj7 QY.
Import SourceSemantics.
Import QBa QaH Qab Qah Qaw Qao Qfv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT Qq7 QQ QJ QN Qau QG.
Import HostMemory.
Import QaL Qau Qa8 QaP QaM Qcz QY QJ Qab QbV QQ Qak Qxa Qiz QzM.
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
Import QaM QQ QbM QJ QN QG Qak Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QYF Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX Qfy QaQ Qa0 QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdPj QdIi QMQ.
Import finite_map.
Import panSem panProps.
Import QGF QaL QdPp QcM.
Open Scope N_scope.
Import Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO QcE Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 QaL Qa8 QaP Qcz Qab QbV Qxa Qiz QzM QaM QQ QbM QJ QN QG Qak Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QYF Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaQ Qa0 QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h QdPJ QdPj QdPn QdPl.
Import finite_map.
Import panSem panProps.
Import QGF QaL QdPp QcM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma owned_accounts(b:S)bs tx msg fence first owns:Y7 b bs tx msg fence first owns ->accounts_at b.
Proof.
intros(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(YAu _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_).
change(Yao b tx 16(Yq r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(single_entries b hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yq r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|exact Le]]].
Qed.
Theorem YkwR input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YkN9 start lower ->forall sys inc(b:S),reached QG.entry_call start Yaf sys ->reached Yaf sys Yba inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->lower+1<=clock inc ->accounts_at b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YJX start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
destruct(YZ9 out start sys o inc b bo arr pl rows n bs cell M(Yac _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work))as(tx&log&buf&cell0&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&hp0&registry&oldRegions&private&Inner&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Input).
exact(owned_accounts b _ _ _ _ _ _(proj1(proj1 Input))).
Qed.
Lemma accounts_clock {F}(c:N)(b:state 64 F):accounts_at(YdT c b) ->accounts_at b.
Proof. exact(fun H=>H). Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem YkwS:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yaf sys ->reached Yaf sys Yba inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->accounts_at b).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 1 _ Ycw)(Yl6 1 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+1)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
pose proof(YkNB input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(accounts_clock 1 b(YkwR input ctxt s0(k+1)0 D Scans(YdT 1 sys)(YdT 1 inc)(YdT 1 b) (Yi4 1 _ _ _ _ Root) (Yi4 1 _ _ _ _ Route) (Yi4 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End QdPq.
Module QdPr.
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
Import QT QN QbZ.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4.
Import QJ QY Qe9 Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QXC QcM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPm QdPn.
Import HostMemory.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT Qj6.
Import Qab QcK QcL Qdk Qxp Qak Qaf QGF QdPo QdPp QdPq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Lemma accounts_frame {F}(b s:state 64 F):Yj s=Yj b ->accounts_at b ->accounts_at s.
Proof. intros E H;change(accounts_at(Yj s));rewrite E;exact H. Qed.
Definition YkwT:N:=200000000000000000000.
Definition YkwU:N:=Eval vm_compute in YQk(tail_joint YkhS).
Lemma YkwV:YQk(tail_joint YkhS)=YkwU.
Proof. vm_cast_no_check(eq_refl YkwU). Qed.
Example builder_floor:floor_ok YjD=true.
Proof. vm_compute;reflexivity. Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem YkwW:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yaf sys ->Yby YkwT Yaf sys(Yh guestFn_update_builder_from_tx)YkwU).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _(YkwS Ycw YeF) (Yad _ _(YkwQ Ycw YeF)YkhT)))).
intros input ctxt s0 k(Facts&Accounts&Joint&Rate)sys Root s At Ms Hs.
change(reached Yaf sys YjD s)in At;change(Yd8 YkwT s YjD YkwU).
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
apply(YGh YkhR);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite<-YkwV;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;apply YkwE;[exact Mz|exact Hz|exact(Joint sys z Root(reached_trans _ _ _ _ _ _ At Rz))|].
exact(YhI _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End QdPr.
Module QdPs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ QY Qaf Qav Qbg QbV Qcz Qfy QaW Qab Qur QdIW QdIi QdL4 QdJ1 QdPF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Example sys_seed_cut:forallb(cut_entry YkQ2 Ykt8 Ykt9)(functions guestAst)=true/\ Yfu YkQ2 Ykt8 Ykt9 sys_body=true/\ Yfu YkQ2 Ykt8 Ykt9 merge_program=false/\ YeM YkQ2 sys_body=[YeJ;YeJ].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_seed_tail:exists q,YeJ=Seq Yba q/\excludes_site Ykt8 Ykt9 q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example then_mark_unseeded:Ykt8 YeJ=false.
Proof. reflexivity. Qed.
Local Opaque merge_program excludes_site YeJ.
Lemma YkwX {F}(inc s:state 64 F):code inc=Yi ->reached Yba inc merge_program s ->exists b final,reached Yba inc Ybs b/\ Yj b=Yj inc/\evaluate(Ybs,b)=(None,final) /\ reached Yba inc merge_program s/\Yj s=Yj final/\clock s<=clock final.
Proof.
intros Ci Path;destruct seed_site_marks as(_&N1&N2).
destruct(YNA _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(merge_program=Yba)in E;rewrite<-E in N1;rewrite merge_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
assert(Enter:reached Yba inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached Yba inc Ybs b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E in Bad1;vm_compute in Bad1;discriminate Bad1. }
{ exfalso;pose proof(YaU _ _(proj1 builder_unmarked)_ b _ s Cb(proj2 builder_unmarked)In3)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
assert(Ct:code t=Yi)by exact(none_code _ _ _ Cb Et).
pose proof(reached_child _ _ _ _ _ _ Enter(seq_right_run _ _ _ _ Et))as Go.
destruct(seq_head _ _ _ _ _ Later)as[(E&_)|[In4|(y&Ey&Last)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E in Bad1;vm_compute in Bad1;discriminate Bad1. }
2:{ exfalso;pose proof(YaU _ _(proj1 seed_scope)_ y _ s(none_code _ _ _ Ct Ey) (proj2 seed_scope)Last)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
pose proof(reached_child _ _ _ _ _ _ Go(seq_left_run _ _ _))as AtMerge.
pose proof(reached_trans _ _ _ _ _ _ AtMerge In4)as Whole.
destruct(YNA _ _ _ _ _ In4)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In5)].
{ exfalso;change(merge_program=Y8l)in E;rewrite<-E in N2;rewrite merge_marked in N2;discriminate N2. }
assert(E2:body2=merge_program).
{ unfold lookup_code in L2;rewrite Ct,merge_root_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
subst body2.
assert(s=set_locals ls2(dec_clock t))as Es.
{ exact(YktA(set_locals ls2(dec_clock t))s Ct In5). }
exists b,t;split;[exact Build|split;[reflexivity|split;[exact Et|split;[exact Whole|]]]].
rewrite Es;split;[reflexivity|change(clock t-1<=clock t);lia].
Qed.
Theorem YkwY {F}(sys s:state 64 F):code sys=Yi ->reached sys_body sys merge_program s ->exists inc b final,reached sys_body sys YeJ inc/\reached Yba inc Ybs b/\ Yj b=Yj inc/\evaluate(Ybs,b)=(None,final) /\ reached Yba inc merge_program s/\Yj s=Yj final/\clock s<=clock final.
Proof.
intros C R;destruct sys_seed_cut as(Closed&Root&Bad&Only).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YeJ)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YJ _ _ C _ _ Seen)as Ci.
destruct sys_seed_tail as(q&Eq&Xq).
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[In1b|(t&Et&Later)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E,<-Eq,then_mark_unseeded in Bad1;discriminate Bad1. }
2:{ exfalso;assert(Ct:code t=Yi)by exact(YJ _ _ Ci _ _(reached_child _ _ _ _ _ _(reached_root(Seq Yba Skip)inc)(seq_right_run _ _ _ _ Et))).
pose proof(YaU _ _(proj1 seed_scope)_ t _ s Ct Xq Later)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
destruct(YkwX inc s Ci In1b)as(b&final&A);exists inc,b,final;exact(conj Seen A).
Qed.
End QdPs.
Module QdPt.
Import Classical.
Import Ast HostMemory.
Import QuD Qxa Q2B Q3i QXc QGi QY1 Q15 Q3u QBs QDo Q3h QHR Qkf Q2h QTy QnN Q4R ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q Q2T Qj5 QZm Q4m QZd Q4n Q4v QUk Q5g QzH Qwr QzI Q44 Q5b QEm Q42 Q1N Q4C QVJ QIg.
Import Q5u Q5R Q4Z Q3J QFk QyC QQA QTc Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA.
Import SourceSemantics.
Import finite_map.
Import QZ0 Q6L Q8y QXJ QaBb QaY6 QasO Q9h Qa0a Q1e Qa0y QasH Qqm QaZp QaY3 QaoC.
Import words alignment.
Import Qcht Qcio Qcin Qcip Qciw Qcik Qcnd Qcne.
Import Base.
Import Qb89 QW0 Qc3e Qchh QcqQ Qai1 QavS Qazj Qazk Q5N Qgn QtJ QQw Qb0x QcYL QcYM QY7 QcoS QNp QceX QceY Qrr Qq8 Q77 QcfM QcfL QcfK QcfC QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL Q8M QcfT Qccn Qcck Qccl Qccm Qccp QcfU QcWd Q7m QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QcY1 QcYe Q73 QcZC QYg QcY0 QwY QbE5 QbB1 QbAy QbB0 Q9d QbQg QQa QZj Q8p QbBU QbBV QbBX Q93 QU1 QbQb QbQc QbQd QbQe QbQf QPj QAU Q5O Qpg Q1K QZT QF5 QxB Q8V QdL Qqo Qoa QLu QIL QCI QuK Qi2 Qe4 QSV QfR Qmk MessageFields QIS QJk QRI QU2 QAt QV5 Qaqm QG5 Q4L Qzk QvO QPr QDC Qwi Q8v QzT QbOU Qbgb QbsI QbsX QD7 QbRR Q59 QUh QW5 Qxw QTO QBa Qfv QTP Qrl QcZF QbsZ QbsK Qbgc Q9e Qbis QbRf QP8 QcWi Qos QbsY QbsL QcWj Qbgd QcQc QcQT Q8s Qiv QpM Qzt Qb5d Q9P Q9F Qb5e Qb5f QfG QjJ Q2I.
Import QQ2 QTK QkC RunInvCont QKY Qhx QGD QhQ QIy QK9 QKL QsC QDT Qw4 QDy QHa QCC LowCells QJK QKy QLG QKF QEU QDH QLw QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBV QzD QBy QBW QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe9 QAT QEW QJy QKG QDK RmdEffect ShaEffect QOL QIJ QOu QCJ QHP Qj0 Qkm Qv8 QDD QL7 QCO Qw5 Qmx FirstDirectRows QnJ Qg7 QDM QSM QjN QRz QRU QcF Qdu Qbs QbZ QuX QFg SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 QpC CoreSites3 Qr0 Qko Qf2 QIB LinDom LinRel QEw QPP SiteTracker QbQz QRn Qh8 Q7S QbRZ QPa QPO Qoz Qtb QbL QBF QsL Qkt QU5 QE6 QadW Qex Qo3 QaMd QzF QCF QAx QbLV QcZG Qui Qao Qub Qgz Q20 QBb QiS Qje Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QpO Qjl Qkj Qgk Qfs Ql8 Qgx Qpe QjW BBPc BBJump BBSwap Qem QjT QgV QsT QgU Qpy QmJ QSN QuC Qcnu Qcnv Qsp Qcnx Qcny Qdv FrameIterationWork Qa4 QaR QqQ QhP QoF Qrb QjB Qqn QpG QoQ QpV Qha Qbz Qa3 QBD Qr3 Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qsd QoM QlH QoJ BBCopy QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QAF Q4f Q5s QfY Qjx QcB Q6j Q8f.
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
Import Qc3d QSO QHL Qp9 Qt9 QcHv QXx QcHy QcI2 Q7v Qc3c QkT Qiz QbS Q6f QUT QcpU QcpV QZK QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal Qbx Qgy QaX Qhf Qb8 Qgt Qfw Qbb QBR Qh5 QmM Qhl Qgv Qj7 Qh7 Qd6 Qcg QLe QYL QZl QZB QOZ QZP QZ5 QbY QaJ Qlu QaP Qcc QEK Qit QpL Qt8 QPS QXt QZ2 QVi QQO QWI Q1S Q18 QzX Qq7 QQG QchV QJE QaH QAo QK4 Qcpb QXe QPX Qcq4 Qtu Q9k QcvB QctM QcHh QcO QF0 Q6P Qcv5 Q2P.
Import panProps.
Import QCN QYs QnI QFr QYa Qnq Qln QWW QVZ QXX QcA QMg QXF QYQ Q6Q QTt Q3z Q3y QdB Qchs Q99 QcnQ Qac Qcnb Q4o Qciu Qcis QT2 Qcnc QXH Q3P Qms Q4g Qu8 QsN Q9y Qc0 Qaa QZQ Qa8 QaQ QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb QAG Qa9 QcY Qai QJ Qab QqU Qsg QBv QHB QRR QBA QN Qat Qau QG Qay QAN QfQ QbV Qae Q64 Qaf QY Qah QQ QlP QaT QDz QeJ QOc QtQ QlL QQX QWd QMJ QUZ Qcnf.
Import Qcng Q0S Qcnk QcnM Qc5q Qg2 QcnN QcnP Qaw Qd0Y Qd0Z Qd0d Q5h QUJ QcvI Qic QcqR QrT QcvD.
Import QOT.OpusSystemCutRun.
Import QOT.OpusSystemCutLate.
Import QOT.OpusSystemCutExtTarget.
Import QOT.OpusSystemCutEntry.
Import QqR QqI QqG QqF Qig Q3z Q3y Qcht Qchv Q77 QaT Qchw QaR Q5f QaQ Qha Qd6 Qbq QlP Qci0 Qci1 QcfM QcfL QcfC Qac Qc0 QBA Qfy Qu8 Q3P.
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
Import QcA QQw Q5s Qci2 Q4f QaC QcD Qb2 QeD Qas QT QU Qdv Qcc Qaw QbU Qan Qaa Qa4 Qah QaJ QAG QAo Qcg QQ QbM QaH Qa9 QcY QVb Qai Qaf QJ Qab QeJ QciL QciU QOc QF0 QHB QDz QcO QjB Qjx QcB QbS Qfv QY QN Qat Qau QG Qa3 Qay Qt8 QfQ QcHh QbV Qcnf Q0S Q9k Qciw QTt Q4o QqU Qcj4 QcjA QcjB Qc9M QcjF Qcj5 Qcj8 Qcj2 QtQ Qcik QlL Qms QBv Qae QcjM QcjL QT2 QAF Qg2 QnI QMJ QsN Qcmo Qcnd Qcne Qcpd Qcpe Qcpf QctF QctJ QctK QaX Qcb Qb8 Qbx Qb68 QcjJ QctL QctM QcvC QcvB Qcnn Qcpb QK4 Qd0d QcvD.
Import QOT.OpusSystemCutRun.
Import QOT.OpusSystemCutLate.
Import QOT.OpusSystemCutBind.
Import Qd1M.OpusSystemCutAreaPublication.
Import Qd1N.OpusSystemCutLaterReady.
Import Qd1O.OpusSystemCutHistoryDriverTables.
Import Qd1O.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import Qc3f Qfw.
Import Qd1O.OpusSystemCutFirstScan.
Import Qd1O.OpusSystemCutFirstSeed.
Import Qd1O.OpusSystemCutFirstMark.
Import QOT.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdIw.
Local Definition scratchStart:N:=2952790016.
Theorem YkwZ input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret lo0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start high ->YA QG.entry_call start high ->lower<=clock fin ->YlL(Yh guestFn_process_unchecked_system_transaction)sys ret fin ->YbT sys bo arr pl rows n bs cell ->YdS start sys bs arr ->w2n bs+80<=w2n(YD bs) ->w2n cell+8<=w2n bs ->YCK sys ->YbR start high ->YcO sys bs ->YiB sys(Yc2(Yic sys)) -> (forall w q,Yaz sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs) ->YsG sys bs ->sourceBase<=w2n lo0 -> (forall key,FLOOKUP(globals sys)Ybv=Some(ValWord key) ->initialized_builder_tables sys lo0 key builder_rows) ->exists en,reached body sys YeJ en/\Qc3e.Yv6 en bs.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry LowCache InitBlock LoLow Slab0.
assert(BufOrder:forall key,FLOOKUP(globals sys)Ybv=Some(ValWord key) ->forall w q,Yaz sys w q ->Yiv bs key q).
{ intros key _ w q Live c l Seg;left;exact(LowCache w q Live c l Seg). }
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(Yxu _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(Yay _ _ _ _ Hist);lia).
pose proof(Yz9 input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yas out/\Ya out(strlit "pl")pl/\ reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeW _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YL0 _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Yn4 input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YF9 start sys bs arr Map(Qaw.Yac _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycm _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yjcz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yjd0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yn in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(Yjcm input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Ycg sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Ycd(YV q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(Y1J head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YD bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
assert(ArrDir:w2n arr+128<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
pose proof Geometry as Geo.
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ym4 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yb8 x ->YbF x log).
{ intros x Visit.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head Visit))))as Path.
destruct(YQx start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold YbF;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(Y3R input ctxt s0 k beacon sys high driver head dir buf D Beacon Hist Root ltac:(lia)U0 P0(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
assert(OldIndex:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->w2n dir<=w2n(Yq ix) /\Yav(YV ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(Yuo sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- pose proof(LowCache v prev OldCache c count CacheSeg);lia. }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YD bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)Ybv=Some(ValWord buf)).
{ rewrite(YSe sys before _(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaG=Some(ValWord nib)).
{ rewrite(Ykt input ctxt s0 k out before _ D Out(reached_trans _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,YgA pl bo a ->Yfg region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(Yy2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YC p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfg;rewrite Yo by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=Yze sys bs tx arr owns).
pose proof(YXp sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(YAr head bs tx msg fence first protected FullGroup) (proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Yca 20 owns q ->Yca 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:YnF protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbX bs tx log bo arr floor)by exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(Yjcd input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg))) (fun wide IncWide LiveWide ReadWide=>YFs bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YFu bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal(YFt bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high D Map Driver U0 P0(YFr bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R)) (Y3A head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound).
pose proof Group as(_&_&_&_&_&_&_&_&Tx&Fence&_).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yal bs tx)by(unfold Yal;lia).
pose proof(Ycg sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(YirE tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop Source Room Size)as Pub.
assert(ThroughWords:YwT sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside) (eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YC in Inside.
rewrite Yo in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
assert(BaseBs:sourceBase<=w2n bs)by lia.
pose proof(YJ _ _(proj1 Map)_ _ Root)as CodeSys.
pose proof(Ycg sys tailfin before bs tx DriverRows Pub)as Whole.
destruct(Yjd5 sys bs BaseBs InitBlock)as(old0&Rows0&Ready0).
destruct(YhRr sys bs arr BaseBs InitBlock)as(Based0&tab0& (Slot0&Zero0&_)).
assert(OuterEmpty:Qc3e.Yv6 before bs).
{ refine(Yjd6 sys before bs tx _ old0 Rows0 Ready0 Whole _).
intros bw Cw;rewrite Slot0 in Cw;injection Cw as<-;exact Zero0. }
exists before;exact(conj Seen OuterEmpty).
Qed.
End QdPt.
Module QdPu.
Import Classical.
Import Ast HostMemory.
Import QuD Qxa Q2B Q3i QXc QGi QY1 Q15 Q3u QBs QDo Q3h QHR Qkf Q2h QTy QnN Q4R ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q Q2T Qj5 Q4v QUk Q5g QzH Qwr QzI Q44 Q5b QEm Q42 Q1N Q4C QVJ QIg.
Import Q5u Q5R Q4Z Q3J QFk QyC QQA QTc Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA.
Import SourceSemantics.
Import finite_map.
Import QZ0 Q6L Q8y QXJ QaBb QaY6 QasO Q9h Qa0a Q1e Qa0y QasH Qqm QaZp QaY3 QaoC.
Import words alignment.
Import Qcht Qcio Qcin Qcip Qciw Qcnd Qcne.
Import Base.
Import Qb89 QW0 Qc3e Qchh QcqQ Qai1 QavS Qazj Qazk Q5N Qgn QtJ QQw Qb0x QcYL QcYM QY7 QcoS QNp QJZ QN7 Qb0w QceX QceY Qrr Qq8 Q77 QcfM QcfL QcfK QcfC QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL Q8M QcfT Qccn Qcck Qccl Qccm Qccp QcfU QcWd Q7m QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QcY1 QcYe Q73 QcZC QYg QcY0 QwY QbE5 QbB1 QbAy QbB0 Q9d QbQg QQa QZj Q8p QbBU QbBV QbBX Q93 QU1 QbQb QbQc QbQd QbQe QbQf QPj QAU Q5O Q1K QZT QF5 QxB Q8V QdL Qqo Qoa QLu QIL QCI QuK Qi2 Qe4 QSV QfR Qmk MessageFields QIS QJk QRI QU2 QAt QV5 Qaqm QG5 Q4L Qzk QvO QPr QDC Qwi Q8v QzT QbOU Qbgb QbsI QbsX QD7 QbRR Q59 QUh QW5 Qxw QTO QBa Qfv QTP Qrl QcZF QbsZ QbsK Qbgc Q9e Qbis QbRf QP8 QcWi Qos QbsY QbsL QcWj Qbgd QcQc QcQT Q8s Qiv QpM Qzt Qb5d Q9P Q9F Qb5e Qb5f QfG QjJ Q2I.
Import QQ2 QTK QkC RunInvCont QKY Qhx QhQ QIy QK9 QKL QsC QDT Qw4 QDy QHa QCC LowCells QJK QKy QLG QKF Qu6 QEU QDH QLw QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QnX QNV Qhz QLU Qgb QvB QBV QzD QBy QBW QCD QNF QNT QsR QsJ QOa QNo QNU QOi QwZ Qe9 QAT QEW QJy QKG QDK RmdEffect ShaEffect QOL QIJ QOu QCJ QHP Qj0 Qkm Qv8 QDD QL7 QCO Qw5 Qmx FirstDirectRows QnJ Qg7 QDM QSM QjN QRz QRU QcF Qdu Qbs QbZ QuX QFg SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 QpC CoreSites3 Qr0 Qko QIB LinDom LinRel QEw QPP SiteTracker QbQz QRn Qh8 Q7S QbRZ QPa QPO Qoz Qtb QbL QBF QsL Qkt QU5 QE6 QadW Qex Qo3 QaMd QzF QCF QAx QbLV QcZG Qui Qao Qub Qgz Q20 QBb QiS Qje Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QpO Qjl Qkj Qgk Qfs Ql8 Qgx Qpe QjW BBPc BBJump BBSwap Qem QjT QgV QsT QgU Qpy QmJ QSN Qcnu Qcnv Qsp Qcnx Qcny FrameIterationWork Qa4 QaR QqQ QhP QoF Qrb QjB Qqn QpG QoQ QpV Qha Qbz Qa3 QBD Qr3 Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu Qsd QoM QlH QoJ BBCopy QoV Qq3 Qou Qhn Qbq QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG QAF QfY QcB QJ0 Q6j Q8f.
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
Import Qc3d QSO QHL Qp9 Qt9 QcHv QXx QcHy QcI2 Q7v Qc3c QkT Qiz Q6f QUT QTz Q5Q QcpU QcpV QZK QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal Qgy Qg4 QaX Qdh Qhf Qgr Qb8 Qgt QfU Qfw Qbb QBR Qh5 QmM Qhl Qgv Qj7 Qh7 QLe QYL QZl QZB QOZ QZP QZ5 QbY QaJ QaP Qcc QEK Qit Qt8 QPS QXt QZ2 QVi QQO QWI Q1S Q18 QzX Qq7 QQG QchV QJE QaH QK4 Qcpb QXe QPX Qcq4 Qtu Q9k QcvB QctM QcHh QcO QF0 Q6P Qcv5 Q2P.
Import panProps.
Import QCN QYs QnI QFr QYa Qnq Qln QWW QVZ QXX QcA QMg QXF Qcy QYQ Q6Q QTt Q3z Q3y QdB Qchs Q99 QcnQ Qac Qcnb Q4o Qciu Qcis QT2 Qcnc QXH Q3P Qms Q4g Qu8 QsN Q9y QZQ Qa8 QcD Qcb QeD Qas Qfy QT QU QKb Qai QJ Qab QqU Qsg QBv QHB QRR QBA QN Qau QG Qay QAN QfQ QbV Q64 Qag Qah QQ QZ QaT QDz QeJ QOc QtQ QQX QWd QMJ QUZ Qcnf.
Import Qcng Q0S Qcnk QcnM Qc5q QcnN QcnP Qaw Qd0Y Qd0Z Qd0d Q5h Q5U Q60 QUJ QcvI Qic QcqR QrT Qk7 QcvD.
Import QOT.OpusSystemCutRun.
Import QOT.OpusSystemCutLate.
Import QOT.OpusSystemCutExtTarget.
Import QOT.OpusSystemCutEntry.
Import QqR QqI QqG QqF Qig Q3z Q3y Qcht Qchv Q77 QaT Qchw QaR Q5f Qha Qbq Qci0 QcfM QcfL QcfC Qac QBA QZ Qfy Qu8 Q3P.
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
Import QcA QQw Qci2 QcD QeD Qas QT QU Qcc Qaw Qa4 Qah QaJ QQ QbM QaH Qai QJ Qab QeJ QciL QciU QOc QF0 QHB QDz QcO QjB QcB Qfv QN Qau QG Qa3 Qay Q60 Qt8 QfQ QcHh QbV Qk7 Qcnf Q0S Q9k Q5U Qciw QTt Q4o QqU Qcj4 QcjA QcjB Qc9M QcjF Qcj5 Qcj8 Qcj2 QtQ Qms QBv QcjM QcjL QT2 QAF QnI QMJ QsN Qcmo Qcnd Qcne Qcpd Qcpe Qcpf QctF QctJ QctK QaX Qcb Qb8 QcjJ QctL QctM QcvC QcvB Qcnn Qcpb QK4 Qd0d QcvD.
Import QOT.OpusSystemCutRun.
Import QOT.OpusSystemCutLate.
Import QOT.OpusSystemCutBind.
Import Qd1M.OpusSystemCutAreaPublication.
Import Qd1N.OpusSystemCutLaterReady.
Import Qd1O.OpusSystemCutHistoryDriverTables.
Import Qd1O.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import Qfw Qb8C.
Import Qd1O.OpusSystemCutFirstScan.
Import Qd1O.OpusSystemCutFirstSeed.
Import Qd1O.OpusSystemCutFirstMark.
Import QOT.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qd0d QdIw QdIx QdIy QdPt.
  Lemma Ykwa input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->Yfx start(lower+1+1) ->lower+1+1<=clock inc ->YjaS start inc ->exists sys out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\ reached body sys YeJ inc/\Qd0d.YjXf start sys out inc inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Time(b&first&sys&Rb&First&After&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(Yay _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2&P2).
assert(Late:YlL body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,Ya sys(strlit "target")target)by exact(YjaQ sys inc _(proj1 Ms)Late).
destruct(YjaP input ctxt s0 k(lower+1)D U2 P2(YwI input ctxt s0 k(lower+1)D U P Seeds)Txs sys b first Rs ltac:(lia)Rb First After Target)as(bo&arr&pl&rows&n&bs&cell&Places&State).
destruct Places as(b1&Rb1&Pl&_&_&_&Low&_&KeyLo&_).
pose proof(Yfo start b b1(proj1 M)Rb Rb1)as<-.
pose proof State as((Cat&Cache&Link&Seed&Order) &Arch&Addr).
assert(Hist:reached YaO b body sys).
{ destruct Target as(target&Target);destruct(Y0M input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2&B2&Path&_).
pose proof(Yfo start b b2(proj1 M)Rb B2)as<-;exact Path. }
destruct(YF9 start sys bs arr M(Yac _ _ _ D)Rs Cache)as(v&prev&hp&H&Al&_).
pose proof(Arch hp H Al)as Archive.
assert(Miss:YCK sys)by exact(YjAT input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(Qd1O.OpusSystemCutFacts.Yjd1 input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)as(o&inc2&packet&Root&To&Seen2&Name2&Scan).
pose proof(YDX sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Root(conj To(conj Seen Scan))).
Qed.
Lemma Ykwb input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->lower+1+1<=clock inc ->YjaT start inc ->exists sys out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\ reached body sys YeJ inc/\YkPy start sys out inc packet bs pl rows n bo arr/\Qc3e.Yv6 inc bs.
Proof.
intros D start U P Seeds Time(b&sys&Rb&Entry&Hist&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yay _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:Yj sys=Yj b)by(destruct Entry as(vs&bd&ls&rt&_&_& ->);reflexivity).
assert(Late:YlL body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(YhnT input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)as(bo&arr&pl&rows&n&bs&cell&_&PlB&_&CellFit&CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(Qcc.Yyf b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:YdS start sys bs arr).
{ change(YdS start(Yj sys)bs arr);rewrite Fr.
exact(YiqE input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(YD bs)).
{ destruct(Yecy input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2&f2&bo2&B2&R2&_& (bs2&_&_&_&_&_&Bs2&_&_&Lo&_) &_).
pose proof(Yfo start b b2(proj1 M)Rb B2)as<-.
pose proof(Yai _ _(proj1 Qdh.block_pointer_after_init)YaO b _ f2(proj1 Mb)ltac:(vm_compute;reflexivity)R2)as(_&Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as<-;exact Lo. }
assert(Ready:system_entry_ready start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(Yfo start b b2(proj1 M)Rb B2)as<-.
unfold Ya in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(Yj6k input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_&Seed&Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yj sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:YCK sys).
{ apply(YhqE input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(Yfo start b b1(proj1 M)Rb B1)as<-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,Yaz sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b0&hp&ws&bs0&bo0&item&At0&_&H&Hi&Bs0&Early&Work&CacheB&_).
pose proof(Yfo start b b0(proj1 M)Rb At0)as<-.
rewrite Bs in Bs0;injection Bs0 as<-.
intros w q Live c l Seg;change(Yaz(Yj sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
change(YaD b h q)in R.
destruct CacheB as(W0& (_&Ptr0) &_&_&R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as<-.
assert(Eq:q=item).
{ refine(Ya9 b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
change(Yl b ws 32=Word(Yq q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
assert(Block:YsG sys bs).
{ destruct(Ycxi input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&hdr&bo1&arr1&pl1&rows1&n1&bs1&B1&_&F1&_&_& (_&Bs1&_) &_&_&Init&_).
pose proof(Yfo start b b1(proj1 M)Rb B1)as<-.
rewrite Bs in Bs1;injection Bs1 as<-.
change(YsG(Yj sys)bs);rewrite Fr,<-F1;exact Init. }
destruct(YezF input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&bs1&pl1&rows1&n1&bo1&arr1&lo&buf&hp&B1&_&F1&_&_&_&_&_&_&Slab&Buf&_&LoLow&_).
pose proof(Yfo start b b1(proj1 M)Rb B1)as<-.
assert(SlabSys:forall key,FLOOKUP(globals sys)Ybv=Some(ValWord key) ->initialized_builder_tables sys lo key builder_rows).
{ intros key K;change(FLOOKUP(globals(Yj sys))(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Fr,<-F1 in K;change(FLOOKUP(globals f1)(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Buf in K;injection K as<-.
change(initialized_builder_tables(Yj sys)lo buf builder_rows);rewrite Fr,<-F1;exact Slab. }
destruct(YkQ0 input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed LowCache Block LoLow SlabSys)as(o&inc2&packet&Ro&To&Seen2&_&Scan).
pose proof(YDX sys inc inc2(proj1 Ms)Seen Seen2)as<-.
destruct(YkwZ input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed LowCache Block LoLow SlabSys)as(inc3&Seen3&Outer).
pose proof(YDX sys inc inc3(proj1 Ms)Seen Seen3)as<-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Ro(conj To(conj Seen(conj Scan Outer)))).
Qed.
End QdPu.
Module QdPv.
Import QtQ QlP Qc0 Qat.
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
Import QCN.
Import QFr.
Import Qln.
Import QXF.
Import Q9y.
Import Qc0.
Import Qa8.
Import Qu4 QIN QaQ QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb QAG Qa9 QcY Qai QJ QbX Qab QqU Qer Qsg QBv QHB Qvu QBA QCL QpH Qlt QN Qat QG Qay QAN QfQ QuB Qcz QbV Qae QdJ Qd3 Qag Qaf QY Qah QQ QaT QDz QeJ Qu8 QdB QWh Qchs QtQ QOc Q99 QlP Qw1 Qau Qac Qoq QcnY QUZ QT2 Qg8 QMJ QlL Qms.
Import Q9y.
Import Qc0 Qa8.
Import Qu4 QIN QaQ QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb Qg8 QAG Qa9 QcY Qai QJ QbX Qab QqU Qer Qsg QBv QHB Qvu QBA QCL QpH Qlt QN Qat Qau QG Qay QAN QfQ QuB Qcz QbV Qae QdJ Qd3 QWh Qag Qaf QY Qah QQ Qw1 QlP QaT QDz QeJ QOc Qu8 Qba QTX QtQ.
Import QtQ QlP Qc0 Qat.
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
Import QCN.
Import QFr.
Import Qln.
Import QXF.
Import Q9y.
Import Qc0.
Import Qa8.
Import Qu4 QIN QaQ QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb QAG Qa9 QcY Qai QJ QbX Qab QqU Qer Qsg QBv QHB Qvu QBA QCL QpH Qlt QN Qat QG Qay QAN QfQ QuB Qcz QbV Qae QdJ Qd3 Qag Qaf QY Qah QQ QaT QDz QeJ Qu8 QdB QWh Qchs QtQ QOc Q99 QlP Qw1 Qau Qac Qoq QcnY QUZ QT2 Qg8 QMJ QlL Qms.
Import Q9y.
Import Qc0 Qa8.
Import Qu4 QIN QaQ QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb Qg8 QAG Qa9 QcY Qai QJ QbX Qab QqU Qer Qsg QBv QHB Qvu QBA QCL QpH Qlt QN Qat Qau QG Qay QAN QfQ QuB Qcz QbV Qae QdJ Qd3 QWh Qag Qaf QY Qah QQ Qw1 QlP QaT QDz QeJ QOc Qu8 Qba QTX QtQ.
Import Q9y.
Import Qc0 Qa8.
Import Qu4 QIN QaQ QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb Qg8 QAG Qa9 QcY Qai QJ QbX Qab QqU Qer Qsg QBv QHB Qvu QBA QCL QpH Qlt QN Qat Qau QG Qay QAN QfQ QuB Qcz QbV Qae QdJ Qd3 QWh Qag Qaf QY Qah QQ Qw1 QlP QaT QDz QeJ QOc QtQ QlL QMJ QUZ Qcnf.
Import Q0S Qc5q Qw1 QcnN QcnP Qd0Z Qcnj QdPG QdPH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem system_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YeJ en ->reached Yba en Ybs b ->Yj b=Yj en ->evaluate(Ybs,b)=(None,final) ->lower<=clock final ->reached Yba en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->YdS start sys bs arr ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals en)Ybv=Some(ValWord buf) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Ykn en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->Yl7 bs arr tx packet q/\Yiv bs buf q) ->YlB en dir ->YlJ tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yok en dir tx ->Yom tailfin en tx packet ->YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yaz sys v prev -> (forall w0 i w q,Yaz sys w0 i ->Yaz en w q ->Yo5 tx i q) -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->w2n dir<=w2n(Yq ix) /\Yav(YV ix)prev) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->FLOOKUP(globals sys)Ybv=Some(ValWord buf) ->Ybd start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,YgA pl bo a ->Yfg owns lo bs arr buf a) ->let Q:=You z0 h0 bs prior in YhU z0 h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) -> (forall b k,YxG bs prev b k ->oldOwn b k) ->w2n h0<=w2n tx ->Yt8 z0 h0 bs tx previous prior ->memaddrs sys=memaddrs z0 ->be sys=be z0 ->account_snapshot z0 sys bs tx ->account_snapshot sys en bs tx ->Ycd Q z0 en -> (forall c l,Q c l ->w2n buf+64<=w2n c/\YdG en dir(YiS c l) /\ forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->forall p k,YV ix p k ->YU c l p k) -> (forall b final,reached Yba en Ybs b ->Yj b=Yj en ->evaluate(Ybs,b)=(None,final) ->Ye7 b bs arr/\Yb7 b tx/\ YSO sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) -> (forall b q c len,Yj b=Yj en ->target_clear sys bs tx arr q ->YV q c len ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=len))) ->exists extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q Top Low88 More H0 Inners Dom0 Byte0 ZSys SysEn KeptZ QSeg Builder Owned0.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys Yba en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya6 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
  assert(Stable:YbI b msg).
{ pose proof(YwU en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YCi b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnV b _ r p k R Piece);lia. }
pose proof(Yed b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(QClear:forall c l,Q c l ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c l).
{ intros c l J;split;[exact(proj1(QSeg c l J))|];destruct J as(q&Iq&_&Rq&_&Seg).
exists q;split;[|exact Seg].
exact(YOW z0 sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq). }
assert(ReadsB:forall c l,Q c l ->YdG b dir(YiS c l)).
{ intros c l J;exact(YXX en b dir(YiS c l)Frame(proj1(proj2(QSeg c l J)))). }
assert(ReadsAll:YdG b dir(YnY Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YxC b hp1 dir parts records zones Q Cat ReadsB). }
destruct(Yiz3 input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words QClear ReadsAll(fun h ix Ptr Nm Rd c k Piece p0 k0 J=>proj2(proj2(QSeg p0 k0 J))h ix Ptr Nm Rd c k Piece) (fun c l J=>match QClear c l J with conj _(ex_intro _ q(conj Cl Seg))=>YVW b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c l Tabs(Owned0 b q c l Frame Cl Seg)(ReadsB c l J)end))as(Finished0&_).
pose proof(Yiz8 b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(reached_trans _ _ _ _ _ _ ToEn Site)as SysS.
assert(WsLow:sourceBase<=w2n ws).
{ pose proof(proj1 Work)as W0;assert(Mn:sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
assert(Fs:account_snapshot z0 b bs tx).
{ exact(Yd5 z0 en b bs tx Frame(Ycg z0 sys en bs tx ZSys SysEn)). }
assert(Ks:Ycd Q z0 b).
{ intros c l a J Cw;exact(eq_trans(f_equal(fun u=>memory u a)Frame)(KeptZ c l a J Cw)). }
pose proof(proj1 Ord)as BsKey.
exact(YktD start b final s z0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 previous prior oldTx oldOwn M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf ltac:(lia)Hi Packet ltac:(lia)ltac:(change(w2n YG)with 2701132496 in*;lia)Order WsLow Fields FitPacket Size Finished Fe Rs Top Low88 H0 Inners(eq_trans(YbJ _ _ _ _ SysS)Dom0)(eq_trans(QTX.reached_byte_order _ _ _ _ SysS)Byte0)Fs Ks(fun c l J=>proj1(QSeg c l J))).
Qed.
End QdPv.
Module QdPw.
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
Import QCN.
Import QFr.
Import Qln.
Import QXF.
Import Q9y.
Import Qa8.
Import Qcb Qas Qfy QT QKb Qai QJ Qab QHB QN QG QAN QfQ Qcz QbV QaT QDz QdB Qchs QOc Q99 Qau Qms.
Import Q9y.
Import Qa8.
Import Qcb Qas Qfy QT QKb Qai QJ Qab QHB QN Qau QG QAN QfQ Qcz QbV QaT QDz QOc.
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
Import QCN.
Import QFr.
Import Qln.
Import QXF.
Import Q9y.
Import Qa8.
Import Qcb Qas Qfy QT QKb Qai QJ Qab QHB QN QG QAN QfQ Qcz QbV QaT QDz QdB Qchs QOc Q99 Qau Qms.
Import Q9y.
Import Qa8.
Import Qcb Qas Qfy QT QKb Qai QJ Qab QHB QN Qau QG QAN QfQ Qcz QbV QaT QDz QOc.
Import Q9y.
Import Qa8.
Import Qcb Qas Qfy QT QKb Qai QJ Qab QHB QN Qau QG QAN QfQ Qcz QbV QaT QDz QOc Qcnf.
Import Q0S Qc5q Qaw Qd0Z Qd0d Qcnj QdPv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem scan_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas o ->reached Yas o body sys ->reached body sys YeJ inc ->YjXf start sys o inc inc packet bs pl rows n bo arr ->reached Yba inc Ybs b ->Yj b=Yj inc ->evaluate(Ybs,b)=(None,final) ->lower<=clock final ->reached Yba inc(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->exists tx extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Build Frame Run Late Site Fe.
destruct Facts as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&z0&h0&previous&prior&oldOwn&oldTx&Facts).
cbv zeta in Facts.
destruct Facts as(F0&F1&F2&F3&F4&F5&F6&F7&F8&F9&F10&F11&F12&F13&F14&F15&F16&F17&F18&F19&F20&F21&F22&F23&F24&F25&F26&F27&F28&F29&F30&F31&F32&F33&F34&F35&F36&F37&F38&F39&F40&F41&F42&F43&F44&F45&F46&F47&F48&F49&F50&F51&F52&F53).
exists tx;refine(system_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx D(Yac _ _ _ D)Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 F41 F42 F43 F44 F45 F46 F47 F48 F49 F50 F51 F52 F53).
Qed.
End QdPw.
Module QdPx.
Import QcnN.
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
Import QaC Qbl Qas QQw QbU Qbh QCv Qay Qxk QuB QMQ QaT Qat QZ Qau Qw1 QtF QHB Qc9L QQ QG QJ QvH QdJ Qab Qa8 QN QT.
Import HostMemory.
Import QzW Qxc Qc4a QKb Q64 QOc QHB QG QL1 QXH QsN Qcmo Qu8 QCv Qab Qfy QcnP Qcnl Qc5q Qw1 Qay Qcz QuB QfQ Qcnn Q0S Qcng QqU QMg QtQ Qc0 QZ Qaa Qat.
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
Import QCN.
Import QWd QYs.
Import QnI QFr.
Import QYa.
Import Qnq Qln QWW QVZ QXX QMg.
Import QXF QYQ Q6Q.
Import Q9y.
Import QMQ Qc0 Qaa.
Import QcTM Qa8.
Import QaC Qas Qfy QT QbU QKb QzW QJ Qab QqU Qsg QQX QBv QHB QRR QBA QCv QN Qat QG Qay Qxk QAN QvH QtF Qxc QfQ QuB Qcz QdJ Q64 QQ Qbh QZ QaT Qbl QDz QTt Q3z Q3y Qu8 QdB QZQ Qchs QtQ QOc Q99 Qw1 Qau QbO QcnQ Qcnb QUZ QsN Q4o Qciu Qcis QT2 Qcnc QXH Q3P QMJ Qms Q4g.
Import Q9y.
Import QbO QMQ Qc0 Qaa QZQ QcTM Qa8.
Import QaC Qas Qfy QT QbU QKb QzW QJ Qab QqU Qsg QQX QBv QHB QRR QBA QCv QN Qat Qau QG Qay Qxk QAN QvH QtF Qxc QfQ QuB Qcz QdJ Q64 QQ Qbh QZ Qw1 QaT Qbl QDz QOc Qu8 QtQ QsN.
Import Q9y.
Import QbO QMQ Qc0 Qaa QZQ QcTM Qa8.
Import QaC Qas Qfy QT QbU QKb QzW QJ Qab QqU Qsg QBv QHB QRR QBA QCv QN Qat Qau QG Qay Qxk QAN QvH QtF Qxc QfQ QuB Qcz QdJ Q64 QQ Qbh QZ Qw1 QaT Qbl QDz QOc QtQ QQX QWd QMJ QUZ Qcnf Qcng.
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
Import QaC Qbl Qas QZ QT QQw QbU QMQ Qw1 Qbh QCv QN Qau Qay Qxk QtF QuB QdJ QcnZ Qcna Qc9L Qc3e Qdj QcnQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q0S Qcng Qcnm QqU QMg QtQ Qc0 QZ Qaa Qat.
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
Import QCN.
Import QWd QYs.
Import QnI QFr.
Import QYa.
Import Qnq Qln QWW QVZ QXX QMg.
Import QXF QYQ Q6Q.
Import Q9y.
Import QMQ Qc0 Qaa.
Import QcTM Qa8.
Import QaC Qas Qfy QT QbU QKb QzW QJ Qab QqU Qsg QQX QBv QHB QRR QBA QCv QN Qat QG Qay Qxk QAN QvH QtF Qxc QfQ QuB Qcz QdJ Q64 QQ Qbh QZ QaT Qbl QDz QTt Q3z Q3y Qu8 QdB QZQ Qchs QtQ QOc Q99 Qw1 Qau QbO QcnQ Qcnb QUZ QsN Q4o Qciu Qcis QT2 QXH Q3P QMJ Qms Q4g.
Import Q2F Qcnc QqU Q73 Qnq QJE Qcnj Qc5i Qcmo.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem Ykwc(initial b final s:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo h0 old:mapped initial ->reached QG.entry_call initial Ybs b ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Yb7 b tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YiyI b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo(fun _ _=>False) ->Yj s=Yj final ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->List.Forall2(YaV b bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaD b h0 r) ->Qc3e.Yv6 b bs ->exists extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros M Rb Order Front Small Before Fit K L ArrBuf BufTx Fields MsgP PacketStop(mid&last&rv&hp0&outer&sources&Rm&Ws&Dir&Floor&Pair&Late&Tail&Exit&_&KeptQ&Seen&WarmMid&Kept)En At Rows Ready Empty.
pose proof(eq_trans En Exit)as Fs.
destruct(YizC b mid last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources lo _ Kept WarmMid MsgP PacketStop)as(X&ws1&item&hp&origin&registry&regions&parts&records&zones&st&ix&Loop&Work&R&Peers&Heads&WX&Name1&Data&Hp&Cat&Group&Accounts&Private&NameS&WidthS&CatS&NameI&ReadyI&RtE&AwayW&ByPacket&LowReads&WReads&Layout&Protected&Based&TxWords&Stable&KeptW&Snap&HighBuf).
set(E:=YizB last hp dir registry regions X packet st ix(YdE arr)item parts zones)in*.
assert(SouE:forall r,List.In r sources ->Yau r=32 ->Yav E r).
{ intros r I Wd c l p k J Seg;apply(AwayW c l J p k);right;exists r;exact(conj I(conj Wd Seg)). }
pose proof Kept as(((X1&_&_&_&_& (St&Marks) &_) &_) &_).
assert(Whole:account_snapshot b s bs tx).
{ refine(Yd5 b last s bs tx Fs(Ycg b mid last bs tx Seen _)).
exact(conj(YiQv mid last bs tx sources ltac:(pose proof(w2n_lt arr);lia)St)Marks). }
set(spec:=Build_record_table 32 20 24 32).
assert(J:List.In spec block_rows)by(unfold spec;cbn;tauto).
destruct(YAu _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(br&Ib& (_&Field) &_).
destruct(proj1 Whole spec J b h0 br(Ready br Ib)Field(fun _ _ _ _ _=>eq_refl))as(Final&KeepBr).
assert(EmptyS:Qc3e.Yv6 s bs).
{ intros bw Cw;change(record_offset spec)with 32 in Final,Field;rewrite Final in Cw;injection Cw as<-.
pose proof(Empty _ Field)as Zero;unfold Qdj.Yep,Yl in*.
rewrite(KeepBr(Yq br)88(Yq br+n2w 56)%w);[exact Zero|left;split;reflexivity|].
pose proof(Ydo b h0 br _ _(Ready br Ib)(or_introl(conj eq_refl eq_refl)))as(_&Top).
pose proof(w2n_lt h0);unfold YC;rewrite Yo by lia;lia. }
destruct(YhbY mid last s bs tx sources Fs Stable)as(h1&os&fs&Bl&Tr&Rd&Ap&_).
pose proof(Y5J last s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Fs Loop)as Post.
pose proof(proj1(proj1 Post))as(hp2&os2&fs2&warm&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(FieldsE:Yb7 s tx).
{ apply(Yih b s tx Fields).
intros sp I;pose proof(YDd sp I).
transitivity(Yl last tx(record_offset sp));[exact(f_equal(fun x=>Yl x tx(record_offset sp))Fs)|].
unfold Yl;apply TxWords;unfold YC;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
set(none:=fun(_:word 64)(_:N)=>False).
assert(ClearN:Yj00 s bs tx none).
{ split;[intros h b0 k _[] |intros h o f _ _ _ _ r _ b0 k c l[]]. }
destruct(Yj01 mid s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X none none(proj1 Post)(Yx6 last s bs tx buf arr msg owns X Fs Work) (YhbY mid last s bs tx sources Fs Stable)(YX1 last s bs bo buf _ Fs Peers)Order Front Small Before Fit OB OT K L ltac:(lia) (YqJ last s bs _ Fs Based)FieldsE(YUW last s hp0 sources X Fs R)Floor Pair ClearN(fun r _ _ c l p k J _=>match J with end) (fun c l J=>match J with end))as(hpT&oldT&others&Top&Members).
{ intros h o O D r I b0 k c l[]. }
assert(Same:(fun c l=>merge_protected bs tx none c l \/none c l)=merge_protected bs tx none).
{ apply functional_extensionality;intro c;apply functional_extensionality;intro l;apply propositional_extensionality;unfold none;tauto. }
rewrite Same in Top.
pose proof Top as(_&_&_&_&_&RowsT&_&ReadyT&_).
destruct(YAu _ _ _ RowsT spec(in_or_app _ _ _(or_introl J)))as(bt&It& (_&FieldT) &_).
change(Yl s bs 32=panSem.Word(Yq bt))in FieldT.
pose proof(EmptyS _ FieldT)as ZeroT.
exists none,0,none.
refine(Yj02 initial s hpT bs tx arr oldT others hp0 outer sources none 0 none M At Top(YMf mid s tx hp0 outer sources Dir(YEI mid last s tx Fs Snap)Ts)Members _(fun _ _=>N.le_0_l _)_ Floor FieldsE).
- intros bw Cw;rewrite FieldT in Cw;injection Cw as<-;split.
+exact(proj1(YhUc s hpT bt _ _(ReadyT bt It)ZeroT)).
+intros r Ir Er;refine(proj2(YhUc s hpT r(n2w 0)(fun _=>True)(ReadyT r Ir)_));rewrite Er;exact ZeroT.
- intros bw Cw;rewrite FieldT in Cw;injection Cw as<-.
exact(proj1(YhUc s hpT bt _ _(ReadyT bt It)ZeroT)).
Qed.
End QdPx.
Module QdPy.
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
Import QCN.
Import QYs.
Import QnI QFr.
Import QYa.
Import Qnq Qln QWW QVZ QXX QMg QXF QYQ Q6Q.
Import QTt Q3z Q3y QdB Qchs Q99 QcnQ Qac Qoq Qcnb Q4o Qciu Qcis QT2 Qcnc QXH Q3P Qms Q4g Qu8 QsN Q9y.
Import QZQ Qa8.
Import Qu4 QIN QaC QcD Qcb Qb2 QeD Qas Qfy QT QU QbU Qan QKb Qg8 QAG Qa9 QcY Qai QJ QbX Qab QqU Qer Qsg QBv QHB QRR Qvu QBA QCL QpH Qlt QN Qau QG Qay QAN QfQ QuB Qcz QbV Qae QdJ Qd3 Q64 Qag Qaf QY Qah QQ Qbh QaT Qbl QDz QeJ QOc QtQ QlL QQX QWd QMJ QUZ Qcnf Qcng.
Import Qcng Q0S Qcnk QcnM Qc5q QcnN QcnP Qd0Y Q5h Qd0Z Qcnj QdPx QdIw Qaw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem first_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YeJ en ->reached Yba en Ybs b ->Yj b=Yj en ->evaluate(Ybs,b)=(None,final) ->lower<=clock final ->reached Yba en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->YdS start sys bs arr ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals en)Ybv=Some(ValWord buf) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Ykn en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->Yl7 bs arr tx packet q/\Yiv bs buf q) ->YlB en dir ->YlJ tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yok en dir tx ->Yom tailfin en tx packet ->YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yaz sys v prev -> (forall w0 i w q,Yaz sys w0 i ->Yaz en w q ->Yo5 tx i q) -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->w2n dir<=w2n(Yq ix) /\Yav(YV ix)prev) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->FLOOKUP(globals sys)Ybv=Some(ValWord buf) ->Ybd start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,YgA pl bo a ->Yfg owns lo bs arr buf a) ->let Q:=fun(_:word 64)(_:N)=>False in Qc3e.Yv6 en bs -> (forall b final,reached Yba en Ybs b ->Yj b=Yj en ->evaluate(Ybs,b)=(None,final) ->Ye7 b bs arr/\Yb7 b tx/\ YSO sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) ->exists extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q OuterEmpty Builder.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys Yba en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya6 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
  assert(Stable:YbI b msg).
{ pose proof(YwU en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YCi b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnV b _ r p k R Piece);lia. }
pose proof(Yed b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(ReadsAll:YdG b dir(YnY Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YxC b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(Yiz3 input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words(fun c l(J:Q c l)=>match J with end)ReadsAll(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end) (fun c l(J:Q c l)=>match J with end))as(Finished0&_).
pose proof(Yiz8 b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(proj1 Ord)as BsKey.
assert(EmptyB:Qc3e.Yv6 b bs)by exact(Qc3e.YhRo en b bs Frame OuterEmpty).
assert(OldRows:exists h0 old,List.Forall2(YaV b bs)(block_rows++[YaJ])old/\forall r,List.In r old ->YaD b h0 r).
{ pose proof Input as(_&h0&_&_&_&old&fresh&_&_&_&BlO&_&_&StrongO&_).
exists h0,old;split;[exact BlO|intros r Ir;exact(StrongO r(List.in_or_app _ _ _(or_introl Ir))(or_introl Ir))]. }
destruct OldRows as(h0&old&RowsO&ReadyO).
exact(Ykwc start b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 old M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf Hi Fields FitPacket Size Finished Fe Rs RowsO ReadyO EmptyB).
Qed.
Theorem open_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas o ->reached Yas o body sys ->reached body sys YeJ inc ->YkPy start sys o inc packet bs pl rows n bo arr ->Qc3e.Yv6 inc bs ->reached Yba inc Ybs b ->Yj b=Yj inc ->evaluate(Ybs,b)=(None,final) ->lower<=clock final ->reached Yba inc(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->exists tx extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Outer Build Frame Run Late Site Fe.
destruct Facts as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(F0&F1&F2&F3&F4&F5&F6&F7&F8&F9&F10&F11&F12&F13&F14&F15&F16&F17&F18&F19&F20&F21&F22&F23&F24&F25&F26&F27&F28&F29&F30&F31&F32&F33&F34&F35&F36&F37&F38&F39&F40&F41).
exists tx;refine(first_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v D(Yac _ _ _ D)Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 Outer(fun b1 _ S1 E1 _=>F41 b1 S1 E1)).
Qed.
End QdPy.
Module QdPz.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw QcE Qb7 Qai Qe4 QaJ QbS Qfy QcK QcL Qgf QuH QvS Qy4 QwR Qxp QXI.
Open Scope N_scope.
Import Qaz Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO QcE Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qai Qa8 QaP Qab Qxa Qiz QzM Qaf QaM QQ QbM QJ QN QG Q1f Qic Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h Qcnj QdL4 QdPE QdPJ.
Import QcO Qic Qai QbS Qaf.
Import QOT.OpusSystemCutLater.
Import QdPK QdPs QdJ0 QdPu QdPw QdPy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y30.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem system_seeded_from input ctxt s0 k lower sys(s:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->Yfx start(lower+1+1) ->reached QG.entry_call start sys_body sys ->reached sys_body sys merge_program s ->lower+1+1<=clock s ->exists bs tx arr extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros D start U P Seeds Txs Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YkwY sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&final&Seen&Build&Frame&Run&Site&Fe&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(Yay _ _ _ _ Build)as T3.
assert(Late:lower+1+1<=clock inc)by lia.
destruct(YjaW input ctxt s0 k(lower+1)inc D U P(reached_trans _ _ _ _ _ _ Root Seen)ltac:(lia))as[First|Later].
- destruct(Ykwb input ctxt s0 k lower inc D U P Seeds Late First)as(sys1&out&packet&bs&pl&rows&n&bo&arr&Ro&To&Se&Facts&Outer).
destruct(open_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Outer Build Frame Run ltac:(lia)Site Fe)as(tx&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;exact Seed.
- destruct(Ykwa input ctxt s0 k lower inc D U P Seeds Txs Late Later)as(sys1&out&packet&bs&pl&rows&n&bo&arr&Ro&To&Se&Facts).
destruct(scan_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Build Frame Run ltac:(lia)Site Fe)as(tx&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;exact Seed.
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem system_merge_seeded:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->exists bs tx arr extra H Old,YWc s bs tx arr extra H Old).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
destruct(system_seeded_from input ctxt s0(k+2)0(YdT 2 sys) (YdT 2 s)D U1 P1 Seeds Txs(Yi4 2 _ _ _ _ Root) (Yi4 2 _ _ _ _ At) (N.le_add_l _ _))as(bs&tx&arr&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;exact(YktK 2 s _ _ _ _ _ _ Seed).
Qed.
Theorem Ykwd:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->Qb4.Ybr s merge_program Y30).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw system_merge_seeded)).
intros input ctxt s0 k(Facts&Seeds)sys s Root At.
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Seeds sys s Root At)as(bs&tx&arr&extra&H&Old&hp&old&others&Src&bw&ow&T&F&_).
exact(Ykt7(set_clock k s0)s hp _ bs tx arr old others Src bw ow M(reached_trans _ _ _ _ _ _ Root At)T F).
Qed.
End Facts.
End QdPz.
Module QdQ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf Qav Qbg QbV Qcz Qkn Qfy QaW Qab QdIi QdIW QdPn QdJ1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Example sys_tail_cut:forallb(cut_entry YkQ2 tail_mark Yth)(functions guestAst)=true/\ Yfu YkQ2 tail_mark Yth sys_body=true/\ Yfu YkQ2 tail_mark Yth YbB=false/\ YeM YkQ2 sys_body=[YeJ;YeJ].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_tail_rest:exists q,YeJ=Seq Yba q/\excludes_site tail_mark Yth q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Local Opaque YbB Ytn Ycz excludes_site YeJ.
Local Ltac Yiz H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in destruct(YkNC _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem Ykwe {F}(sys st:state 64 F):code sys=Yi ->reached sys_body sys YbB st ->exists inc b first z,reached sys_body sys YeJ inc/\reached Yba inc Ybs b/\ Yj b=Yj inc/\reached Ybs b(While outer_guard Ycz)first/\Yj first=Yj b/\ evaluate(While outer_guard Ycz,first)=(None,z) /\reached Ybs b YbB z/\st=z.
Proof.
intros C R;destruct sys_tail_cut as(Closed&Root&Bad&Only);destruct tail_site_marks as(_&N1&N2).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YeJ)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YJ _ _ C _ _ Seen)as Ci.
destruct sys_tail_rest as(q0&Shape0&X0).
rewrite Shape0 in Path;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[Path1|(t0&Et0&Later0)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkwG t0 st q0(YkwF _ _ _ Ci Et0)X0 Later0). }
clear Path;rename Path1 into Path.
destruct(YNA _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YbB=Yba)in E;rewrite<-E in N1;rewrite tail_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct tail_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Yba inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Yba inc Ybs b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkwG t st q(YkwF _ _ _ Cb Et)Xq Later). }
destruct(YNA _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YbB=Ybs)in E;rewrite<-E in N2;rewrite tail_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybs b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct tail_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yiz In4 Enter2. Yiz In4 Enter2. Yiz In4 Enter2. Yiz In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yj first=Yj b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkwG _ _ _ Cf tail_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact(YkwH z st(YkwF _ _ _ Cf Ez)In5).
Qed.
End QdQ0.
Module QdQ1.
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
Import QT QN QJ QbY Qap QQ Qai Qc7 QY QG.
Import alignment.
Import QVe QaR QaJ QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QaJ QbY Qiz Qas QHm QaM QG QT QN QJ QQ QbV Qaf Qai Qoz QTO QaP QcE Qhl Qeg Qcz Qhx Qj7 QY QBa QaH Qab Qah Qaw Qao Qfv.
Import finite_map alist.
Import QT Qq7 QQ Qai Qaf QJ QN Qau QG.
Import HostMemory.
Import QaL Qa8 QaP Qab Qxa Qiz QzM Qaf QaM QQ QbM QJ QN QG Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN QF0 Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QaJ QYF Qsg QM7 QO2 QIw QH7 Qd0a Q5h QEX QiD Qfy QXC QaQ Qa0 QaT Qau QdC8 QMQ QvS QdIW QdIX QCC QdIh QdIi QVt QcO Qic Qai QbS Qcz QbV QwR QXI QdIw QdIz QdJ0 QdJ1.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw QcE Qb7 Qai Qe4 QaJ QbS QiD Qfy QcK QcL Qgf QuH QvS Qy4 QwR QVt QXI QdJ2.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QiD Qll QJ QY Qe9 Qap Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM QaL Qfy QXC QcM QdPl QdPm Qcz QbV QdPn.
Import QcK QcL Qgf IRBackCapBuilderShift Qdk QeT Qj6.
Import Qab Qaf QdPp QdQ0 QGF QdPo QdPq QdPr QdPm Qj6 QdJ3 QdJ2 QdJ0 QdIz QdIw QdJ1 QuH QwR QcL QcK QeT Qdk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition outer_ready {F}(z:state 64 F):Prop:=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yao z tx 32 out/\Yao z out 24 c/\w2n c<=2097152.
Lemma Ykwf(z:S)bs tx msg fence first owns:Y7 z bs tx msg fence first owns ->outer_ready z.
Proof.
intros(hp&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
destruct(YAu _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_).
change(Yao z tx 32(Yq r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(single_entries z hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yq r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|exact Le]]].
Qed.
Lemma Ykwg {F}(c:N)(z:state 64 F):outer_ready(YdT c z) ->outer_ready z.
Proof. exact(fun H=>H). Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YB QG.entry_call start(lower+1).
Hypothesis P:YA QG.entry_call start(lower+1).
Hypothesis Seeds:YbR start(lower+1).
Hypothesis Txs:Yfx start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem system_accounts sys0 inc(b:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YeJ inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->lower+1+1<=clock inc ->accounts_at b.
Proof.
intros Root Route Build Frame Time.
destruct(YkQ1 input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root Route)Time)as(sys&out&packet&bs&pl&rows&n&bo&arr&_&_&_& (tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)).
cbv zeta in Facts.
do 41(let H:=fresh in destruct Facts as[H Facts];clear H).
destruct(Facts b Build Frame)as(_&_&initialX&_&_&_&_&_&_&Input).
exact(owned_accounts b _ _ _ _ _ _(proj1 Input)).
Qed.
Theorem Ykwh sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YbB z ->lower+1+1<=clock z ->outer_ready z.
Proof.
intros Root0 At Time.
pose proof(Yac _ _ _ D)as Base.
destruct(Ykwe sys0 z(YJ _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(YkQ1 input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys Yba inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&_& (owns&Tabs) &_).
exact(Ykwf z1 bs tx msg fence first owns Tabs).
Qed.
End At.
Theorem Ykwi:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys -> (forall inc(b:S),reached sys_body sys YeJ inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->accounts_at b) /\ (forall z,reached sys_body sys YbB z ->outer_ready z) /\ (forall st,reached sys_body sys YgE st ->Ye5m st(strlit "inner")inner_limit)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
split;[|split].
- intros inc b Route Build Frame.
exact(accounts_clock 2 b(system_accounts input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdT 2 sys)(YdT 2 inc)(YdT 2 b) (Yi4 2 _ _ _ _ Root)(Yi4 2 _ _ _ _ Route)(Yi4 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros z At.
exact(Ykwg 2 z(Ykwh input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdT 2 sys)(YdT 2 z) (Yi4 2 _ _ _ _ Root)(Yi4 2 _ _ _ _ At)(N.le_add_l _ _))).
- intros st At.
exact(YkQ4 input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdT 2 sys)(YdT 2 st) (Yi4 2 _ _ _ _ Root)(Yi4 2 _ _ _ _ At)(N.le_add_l _ _)).
Qed.
Definition system_tail:N:=tail_cost YkhS 2097152 inner_limit.
Lemma Ykwj m:m<=2097152 ->tail_cost YkhS m inner_limit<=system_tail.
Proof. intro L;unfold system_tail,tail_cost;pose proof(N.mul_le_mono_l m 2097152(YE outer_loop+row_cost YkhS inner_limit)L);lia. Qed.
Definition system_builder_literal:N:=Eval vm_compute in YQk system_tail.
Lemma system_builder_literal_eq:YQk system_tail=system_builder_literal.
Proof. vm_cast_no_check(eq_refl system_builder_literal). Qed.
Lemma paid_more {F}(C:N)(s:state 64 F)p b c:b<=c ->Yd8 C s p b ->Yd8 C s p c.
Proof. intros L H r t w Run N W;destruct(H r t w Run N W)as(A&B);split;[lia|exact B]. Qed.
Theorem system_builder_rate:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->Yby YkhR sys_body sys(Yh guestFn_update_builder_from_tx)system_builder_literal).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _ Ykwi YkhT))).
intros input ctxt s0 k(Facts&Tables&Rate)sys Root s At Ms Hs.
change(reached sys_body sys YjD s)in At;change(Yd8 YkhR s YjD system_builder_literal).
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
destruct(Tables sys Root)as(Accounts&Outer&Inner).
destruct(system_builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
rewrite<-system_builder_literal_eq;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts inc b Seen Build Fb))|].
intros z Rz Mz Hz.
pose proof(reached_trans _ _ _ _ _ _ At Rz)as Az.
destruct(Outer z Az)as(tx&out&c&Ts&Slot&Cell&Le).
refine(paid_more YkhR z _ _ _(Ykwj(w2n c)Le)_).
refine(YkwD YkhR z YkhS tx out c inner_limit Mz Hz _ Ts Slot Cell _).
- exact(YhI _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Az)Rate).
- intros st Rs;exact(Inner st(reached_trans _ _ _ _ _ _ Az Rs)).
Qed.
End QdQ1.
Module QdQ2.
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
Import QT QN QJ QbY Qc7.
Import alignment.
Import QVe QaR QaX Q4l QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qiz Qas QHm QaM QT QN QJ Qoz QTO QaP Qhl Qeg Qhx Qj7 QBa QaH Qab Qao Qfv.
Import finite_map alist.
Import QT Qq7 QJ QN Qau.
Import HostMemory.
Import Qa8 QaP Qab Qxa Qiz QaM QbM QJ QN Q1f Qtu Qms QzX QNr QL1 Qfy QaT Qau QdIW QCC QdIi QcO QdJ1.
Import Basic Ast HostMemory.
Import QN QT QJ Qe4 Qfy QcL Qgf.
Import panSem.
Import panProps.
Import QT QN QbZ.
Import list.
Import QuK Qqo Qi2 Qe4 QJ Qe9 Qhz QaR Qpu.
Import Classical.
Import Qva Qasa QaM Qfy QcM QdPn.
Import QcL Qgf IRBackCapBuilderShift Qj6.
Import Qab QdQ0 QGF QdPr Qj6 QdJ1 QcL QdQ1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Example system_builder_fits:system_builder_literal<=QdPR.YkuH.
Proof. vm_compute;discriminate. Qed.
Theorem Ykwk:QdPR.YkuI.
Proof.
refine(Ybk _ _ _ system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YGh YkhR QG8.heap_rate s _ _ _ _ Ms Hs(paid_more YkhR s _ _ _ system_builder_fits(H sys Root s At Ms Hs))).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
End QdQ2.
Module QdQ3.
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
Import Qau Qa8 QaP QaM QJ Qab Qxa Qiz.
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
Import Qtu Qms QzX QNr QL1 QSO QuD.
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
Import QN QaM QcO QJ Qab Qtu Q7J QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QN QJ QaT Qau Qas Qab ProtectedGlobal QT QaM QEm QHm Qiz SiteTracker QbL QqP Qxa QlD QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qgy Qhf Qfw QWJ QiP Qr0 QaR.
Import QaX Q4l QVe Qb11 QcL Qdk QeT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOj QdOk QdOi QdOn QcM QdPD Qgf QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPQ QdPR QdPS QdPd QdPf QdPg QdPh QdKB.
Import FrameIterationWork QcL Qdk QeT QdPr QdPz.
  Theorem Ykwl:builder_paid.
Proof. exact(YkwW Ycw YeF). Qed.
Theorem Ykwm:YkuJ.
Proof.
refine(Ybk _ _ _(Ykwd Ycw YeF)).
intros input ctxt s0 k H sys Rs s r t j R _ E Good W;exact(H sys s Rs R r t j E Good W).
Qed.
Definition Ykwn:N:=101152278653741003748579600718163.
Definition Ykwo:N:=801063258182661370876543165029.
Definition Ykwp(block:N):prices:=replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced Ykvr PayloadTrie trie_price)Header payload_price)Block block)Attempt Ykwn)AccessList Ykvy)Withdrawals Ykwo)AccessCheck Ykbl)StateRoot paid_root_price)SystemCall system_price)Requests requests_price)Transactions Yku2.
  Definition value_at(ph:phase):N:=Ykwp 0 ph.
  End QdQ3.
Module QdQ4.
Import NArith Lia.
Local Open Scope N_scope.
  Definition YYd(a d base q r:N) :=r<d/\ a/base=d*q+r.
Lemma Ykwq a d base hi:hi<d ->a/base=hi ->YYd a d base 0 hi.
Proof. unfold YYd. intros;rewrite N.mul_0_r;auto. Qed.
Lemma Ykwr a d b radix q r digit k rem:b<>0 ->radix<>0 ->YYd a d(b*radix)q r ->digit= (a/b)mod radix ->radix*r+digit=d*k+rem ->rem<d ->YYd a d b(radix*q+k)rem.
Proof.
intros B R[_ H] ->V L. split;[exact L|].
rewrite<- N.Div0.div_div in H.
pose proof(N.div_mod(a/b)radix R)as D. rewrite H in D. nia.
Qed.
Lemma division_bit a d b q r bit:b<>0 ->YYd a d(b*2)q r ->bit=(a/b)mod 2 ->let t:=2*r+bit in if d<=?t then YYd a d b(2*q+1) (t-d)else YYd a d b(2*q)t.
Proof.
intros B P E t.
assert(T:t<2*d).
{ unfold t. destruct P. rewrite E. pose proof(N.mod_lt(a/b)2 ltac:(lia)). lia. }
destruct(d<=?t)eqn:C.
- apply N.leb_le in C. apply(Ykwr a d b 2 q r bit _ _ B ltac:(lia)P E);unfold t in*;lia.
- apply N.leb_gt in C. rewrite<- (N.add_0_r(2*q)).
apply(Ykwr a d b 2 q r bit _ _ B ltac:(lia)P E);unfold t in*;lia.
Qed.
Lemma Ykws a d q r:YYd a d 1 q r ->a/d=q/\ a mod d=r.
Proof.
intros[R H]. rewrite N.div_1_r in H.
split;symmetry;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
  Definition estimate(base hi lo top next q r:N) :=hi=q*top+r/\ hi*base+lo< (q+1)*(top*base+next).
Lemma Ykwt base hi lo top next q r:lo<base ->hi=q*top+r ->r<top ->estimate base hi lo top next q r.
Proof.
intros L H R. split;[exact H|].
assert(T:hi+1<= (q+1)*top)by nia.
pose proof(N.mul_le_mono_r _ _ base T). nia.
Qed.
Lemma Ykwu base hi lo top next r:hi=(base-1)*top+r ->hi*base+lo<base*(top*base+next) ->estimate base hi lo top next(base-1)r.
Proof. unfold estimate. intros. split;[assumption|]. replace(base-1+1)with base by nia. assumption. Qed.
Lemma Ykwv base hi lo top next q r:estimate base hi lo top next q r ->r*base+lo<q*next ->estimate base hi lo top next(q-1) (r+top).
Proof.
intros[E H]G. assert(0<q)by nia.
split;[nia|]. rewrite N.sub_add by lia. rewrite E. nia.
Qed.
Lemma Ykww base hi lo top next q r:next<base ->q<base ->estimate base hi lo top next q r -> (base<=r \/q*next<=r*base+lo) -> (hi*base+lo)/(top*base+next) =q.
Proof.
intros Nxt Q[E H]F.
assert(A:q*next<=r*base+lo)by(destruct F;nia).
assert(B:q*(top*base+next)<=hi*base+lo)by(rewrite E;nia).
symmetry. apply N.div_unique with(r:=hi*base+lo-q*(top*base+next));nia.
Qed.
End QdQ4.
Module QdQ5.
Import NArith Lia.
Import QdQ4.
Local Open Scope N_scope.
  Definition trial(b hi lo t v q r:N) :=estimate b hi lo t v q r/\ q<b/\ r<2*b.
Lemma Ykwx b hi lo t v:0<b ->t<b ->v<b ->hi<b*t+v ->lo<b ->b*t<=hi ->trial b hi lo t v(b-1) (hi-(b-1)*t).
Proof.
intros. split;[apply Ykwu|split];nia.
Qed.
Lemma Ykwy b hi lo t v q r:t<b ->lo<b ->hi<b*t ->YYd hi t 1 q r ->trial b hi lo t v q r.
Proof.
intros T L H[R E]. rewrite N.div_1_r in E.
split;[apply Ykwt;nia|split;nia].
Qed.
Lemma Ykwz b hi lo t v q r:t<b ->r<b ->r*b+lo<q*v ->trial b hi lo t v q r ->q<>0/\ trial b hi lo t v(q-1) (r+t).
Proof.
intros T R H[E[Q B]]. split;[nia|]. split;[apply Ykwv;assumption|split;lia].
Qed.
Lemma Ykx0 b hi lo t v q r:v<b ->trial b hi lo t v q r -> (b<=r \/q*v<=r*b+lo) ->let x:=hi*b+lo in let d:=t*b+v in YYd x d 1 q(x-q*d).
Proof.
intros V[E[Q R]]End x d.
assert(D:0<d)by(unfold d;destruct E;nia).
assert(K:x/d=q)by exact(Ykww _ _ _ _ _ _ _ V Q E End).
pose proof(N.div_mod x d ltac:(lia))as A. rewrite K in A.
pose proof(N.mod_lt x d ltac:(lia)).
unfold YYd. rewrite N.div_1_r, (N.mul_comm q d). replace(x-d*q)with(x mod d);[auto|]. rewrite A at 2. rewrite N.add_comm,N.add_sub. reflexivity.
Qed.
  Definition borrow(b u p k out next:N) :=out<b/\ u+next*b=out+p+k.
Lemma Ykx1 b x y z u v q a c k h:0<b ->z<b ->u<b ->v<b ->borrow b x(q*u)0 a k ->borrow b y(q*v)k c h ->YYd((z*b+y)*b+x) (v*b+u)1 q( (z*b+y)*b+x-q*(v*b+u) ) ->z=h/\ YYd((z*b+y)*b+x) (v*b+u)1 q(c*b+a).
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
assert(z=h)by lia. subst z. split;[reflexivity|]. unfold YYd. rewrite N.div_1_r. split;nia.
Qed.
End QdQ5.
Module QdQ6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import Qa0h QdQ5.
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
Lemma Ykx2(w:word 64):w2n(word_asr w 32)=if 9223372036854775808<=?w2n w then(W-B)+w2n w/B else w2n w/B.
Proof.
unfold word_asr. rewrite word_msb_w2n. change(INT_MIN 64)with 9223372036854775808.
destruct(9223372036854775808<=?w2n w);[|apply shr_hi].
unfold word_or. rewrite shr_hi.
change(w2n(n2w(N.lor((B-1)*2^32) (w2n w/B)):word 64)=(W-B)+w2n w/B).
rewrite N.lor_comm,pack_lanes by apply word_hi.
rewrite w2n_n2w. change(dimword 64)with W. change((B-1)*2^32)with(W-B).
rewrite N.mod_small;[lia|pose proof(word_hi w);lia].
Qed.
Lemma Ykx3(x y:word 64):w2n(x-y)%w+w2n y=w2n x \/w2n(x-y)%w+w2n y=w2n x+W.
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
Lemma Ykx4(x k p y:word 64)q:w2n x<B ->w2n k<=q ->q<B ->w2n p<=q*(B-1) ->w2n y=w2n p mod B ->let t:=(x-k-y)%w in let next:=(word_lsr p 32-word_asr t 32)%w in borrow B(w2n x) (w2n p) (w2n k) (w2n t mod B) (w2n next) /\ w2n next<=q.
Proof.
intros X K Q P Y t next.
assert(T:w2n t<W)by exact(w2n_lt t).
assert(A:w2n(x-k)%w<W)by exact(w2n_lt(x-k)%w).
assert(Nw:w2n next<W)by exact(w2n_lt next).
assert(L:w2n y<B)by(rewrite Y;apply N.mod_lt;lia).
assert(S:w2n t+w2n k+w2n y=w2n x \/w2n t+w2n k+w2n y=w2n x+W).
{ pose proof(Ykx3 x k). pose proof(Ykx3(x-k)%w y). unfold t in*. lia. }
pose proof(Ykx3(word_lsr p 32) (word_asr t 32))as E.
fold next in E. rewrite shr_hi,Ykx2 in E.
pose proof(N.div_mod(w2n p)B ltac:(lia))as DP.
pose proof(N.div_mod(w2n t)B ltac:(lia))as DT.
pose proof(N.mod_lt(w2n t)B ltac:(lia))as MT.
pose proof(word_hi p)as HP.
assert(F:w2n x+w2n next*B=w2n t mod B+w2n p+w2n k).
{ destruct(N.leb_spec 9223372036854775808(w2n t));destruct S;lia. }
unfold borrow. split;[auto|lia].
Qed.
End QdQ6.
Module QdQ7.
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
Import QbDZ Qa27 QdQ6.
Open Scope N_scope.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Definition lo32(x:word 64):=(x&&n2w 4294967295)%w.
Lemma Ykx5 x:w2n x=B*w2n(word_lsr x 32)+w2n(lo32 x) /\ w2n(lo32 x)<B/\ w2n(word_lsr x 32)<B.
Proof.
rewrite shr_hi. unfold lo32,word_and. change(w2n(n2w 4294967295:word 64))with(N.ones 32).
rewrite N.land_ones,w2n_n2w. change(dimword 64)with W. change(2^32)with B.
pose proof(N.mod_lt(w2n x)B ltac:(discriminate))as L.
rewrite(N.mod_small _ W)by lia. split;[apply N.div_mod;discriminate|split;[exact L|apply word_hi]].
Qed.
Lemma Ykx6(x y:word 64):w2n x<B ->w2n y<B ->w2n(x*y)%w=w2n x*w2n y.
Proof.
intros. unfold word_mul. rewrite w2n_n2w. apply N.mod_small. change(dimword 64)with W. nia.
Qed.
Lemma Ykx7(x:word 64):w2n(word_lsl x 32)+W*w2n(word_lsr x 32)=B*w2n x.
Proof.
rewrite shr_hi. change(w2n(n2w(w2n x*B):word 64)+W*(w2n x/B)=B*w2n x).
rewrite w2n_n2w. change(dimword 64)with W.
pose proof(N.div_mod(w2n x)B ltac:(discriminate)).
pose proof(N.mod_lt(w2n x)B ltac:(discriminate)).
replace(w2n x*B)with(B*(w2n x mod B)+(w2n x/B)*W)by lia.
rewrite N.Div0.mod_add,N.mod_small by lia. lia.
Qed.
Lemma Ykx8(a b r k:word 64):word_add_carry a b(n2w 0)=(r,k) ->w2n k<=1/\ w2n r+W*w2n k=w2n a+w2n b.
Proof.
intros E. pose proof(YaQK a b(n2w 0)r k ltac:(vm_compute;discriminate)E)as H.
change(w2n(n2w 0:word 64))with 0 in H. rewrite N.add_0_r in H. exact H.
Qed.
Lemma Ykx9(x y:word 64):w2n x+w2n y<W ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros. unfold word_add. rewrite w2n_n2w. apply N.mod_small. assumption. Qed.
Theorem YkxA a b:w2n(fst(Y4n a b))+W*w2n(snd(Y4n a b))=w2n a*w2n b.
Proof.
destruct(Ykx5 a)as(A&AL&AH). destruct(Ykx5 b)as(C&BL&BH).
unfold Y4n. cbv zeta. fold(lo32 a) (lo32 b).
destruct(word_add_carry(lo32 a*word_lsr b 32)%w(word_lsr a 32*lo32 b)%w(n2w 0))as[m k]eqn:M. cbv beta iota delta[fst snd].
destruct(word_add_carry(lo32 a*lo32 b)%w(word_lsl m 32) (n2w 0))as[l e]eqn:L. cbv beta iota delta[fst snd].
destruct(Ykx8 _ _ _ _ M)as[K Mid].
destruct(Ykx8 _ _ _ _ L)as[E Low].
rewrite(Ykx6 _ _ AL BH),(Ykx6 _ _ AH BL)in Mid. rewrite(Ykx6 _ _ AL BL)in Low.
pose proof(Ykx7 m)as P.
assert(Sk:w2n(word_lsl k 32)=w2n k*B).
{ change(w2n(n2w(w2n k*B):word 64)=w2n k*B).
rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with W;lia]. }
assert(Val:w2n l+W*(w2n(word_lsr a 32)*w2n(word_lsr b 32)+ (w2n(word_lsr m 32)+(w2n k*B+w2n e)))=w2n a*w2n b).
{ rewrite A,C. nia. }
assert(X:w2n a<W)by exact(w2n_lt a).
assert(Y:w2n b<W)by exact(w2n_lt b).
rewrite(proj1 WORD_ADD_0).
assert(S1:w2n(word_lsl k 32+e)%w=w2n k*B+w2n e).
{ rewrite Ykx9,Sk by(rewrite Sk;lia). reflexivity. }
assert(S2:w2n(word_lsr m 32+(word_lsl k 32+e))%w=w2n(word_lsr m 32)+(w2n k*B+w2n e)).
{ rewrite Ykx9,S1 by(rewrite S1,shr_hi;pose proof(word_hi m);lia). reflexivity. }
rewrite Ykx9;rewrite S2,(Ykx6 _ _ AH BH);[exact Val|].
assert(w2n a*w2n b<W*W)by nia. lia.
Qed.
End QdQ7.
Module QdQ8.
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
Import QaB.
Import string.
Import mlstring.
Import QN QT Qe9.
Import Ast.
Import QdL QaB Q3S Qa1T QbDZ QdQ7.
Definition prod2(a b:word 64):=panSem.RStruct[ValWord(fst(Y4n a b));ValWord(snd(Y4n a b))].
Definition prod4(a b:word 64):=panSem.RStruct[ValWord(fst(Y4n a b));ValWord(snd(Y4n a b));zw;zw].
Lemma YkxB {F} (s t:state 64 F)pc ls sh a w v:lookup_code Yi(strlit "mul64x64") [ValWord a;ValWord w]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->v=prod2 a w.
Proof.
unfold lookup_code;rewrite YaJN;destruct(_&&_)%bool;[intros[= <- <- <-]|discriminate].
apply(YfPP _ _ a w);unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "a",ValWord a) |+ (strlit "b",ValWord w));repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YkxC {F} (s t:state 64 F)a w v:code s=Yi ->FLOOKUP(locals s) (strlit "a")=Some(word256 a) ->FLOOKUP(locals s) (strlit "b")=Some(word256 w) ->evaluate(Yh guestFn_u256_mul,s)=(Some(panSem.Return v),t) ->v=prod4 a w.
Proof.
intros C A B E;unfold Yh in E;cbn[guestFn_u256_mul body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(If ?g ?p _,_)] =>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval extra.OPT_MMAP];rewrite A,B;reflexivity);rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E;destruct(evaluate(p,s))as[[res|]u]eqn:U end.
- injection E as ->_;destruct(YaJG _ _ _ _ _ _ _ _ U)as(vs&pc&ls&sh&value&z&q&args&L&calc&R).
cbn[extra.OPT_MMAP eval]in args;rewrite A,B in args;injection args as<-.
rewrite C in L;pose proof(YkxB(dec_clock s)z _ _ _ a w value L calc)as ->.
apply YaJB in R;cbn[eval extra.OPT_MMAP set_var set_locals locals]in R;rewrite FLOOKUP_UPDATE in R;injection R as<-;reflexivity.
- destruct(Yhp _ _ _ _ _ _ _ U)as(vs&pc&ls&sh&value&z&q&args&L&calc&R&_).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;match type of R with context[eval ?st ?expr]=>destruct(eval st expr)end;[match type of R with context[if ?c then _ else _]=>destruct c end|];discriminate.
Qed.
Theorem YkxD {F} (s t:state 64 F)a b v:code s=Yi ->FLOOKUP(locals s) (strlit "a")=Some(word256 a) ->FLOOKUP(locals s) (strlit "b")=Some(word256 b) ->evaluate(Yh guestFn_u256_mul,s)=(Some(panSem.Return v),t) ->w2n a*w2n b<18446744073709551616 ->v=word256(n2w(w2n a*w2n b)).
Proof.
intros C A B E L. rewrite(YkxC _ _ _ _ _ C A B E).
pose proof(YkxA a b)as P.
assert(Z:snd(Y4n a b)=n2w 0).
{ apply word_eq_w2n. change(w2n(n2w 0:word 64))with 0. lia. }
assert(X:fst(Y4n a b)=n2w(w2n a*w2n b)).
{ apply word_eq_w2n. rewrite Z in P. change(w2n(n2w 0:word 64))with 0 in P.
rewrite w2n_n2w,N.mod_small by exact L. lia. }
unfold prod4. rewrite X,Z. reflexivity.
Qed.
End QdQ8.
Module QdQ9.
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
Import QN QT Qe9.
Import Ast.
Import QdL Q3S Qa1 Qa1T Qa1U QbDZ QdQ7 QdQ8.
Import backend_common.
Local Opaque Yi evaluate.
Local Abbreviation W:= (18446744073709551616%N).
Definition YyK(a b c d:word 64):=w2n a+W*(w2n b+W*(w2n c+W*w2n d)).
Definition Y8J(a b c d:word 64):=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d].
Lemma YkxE {F} dst sh a b p(s t:state 64 F)out x y:evaluate(DecCall dst sh(strlit "mul64x64") [a;b]p,s)=(Some(panSem.Return out),t) ->code s=Yi ->eval s a=Some(ValWord x) ->eval s b=Some(ValWord y) ->exists z u:state 64 F,code z=Yi/\ evaluate(p,set_var dst(prod2 x y) (set_locals(locals s)z))=(Some(panSem.Return out),u).
Proof.
intros E C A B;destruct(YaJG _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&u&args&L&calc&R).
cbn[extra.OPT_MMAP]in args;rewrite A,B in args;injection args as<-.
rewrite C in L;pose proof(YkxB(dec_clock s)z _ _ _ x y _ L calc)as ->.
exists z,u;split;[rewrite(evaluate_code_invariant _ _ _ _ calc);exact C|exact R].
Qed.
Definition YkxF(v:panSem.v 64)n:=exists a b c d e f g h,v=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d;ValWord e;ValWord f;ValWord g;ValWord h] /\ YyK a b c d+W*W*W*W*YyK e f g h=n.
Lemma YkxG a:prod2 a(n2w 0)=zero128.
Proof.
pose proof(YkxA a(n2w 0))as H. change(w2n(n2w 0:word 64))with 0 in H.
assert(L:fst(Y4n a(n2w 0))=n2w 0)by(apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia).
assert(R:snd(Y4n a(n2w 0))=n2w 0)by(apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia).
unfold prod2. rewrite L,R. reflexivity.
Qed.
Local Opaque Y4n word_add_carry.
Lemma YkxH(a b:word 64)v:pan_primop AddCarry[ValWord a;ValWord b;ValWord(n2w 0)]=Some v ->exists r k,v=panSem.RStruct[ValWord r;ValWord k] /\ w2n k<=1/\ w2n r+W*w2n k=w2n a+w2n b.
Proof.
intro Q. change((let '(r,k):=word_add_carry a b(n2w 0)in Some(panSem.RStruct[ValWord r;ValWord k]))=Some v)in Q.
destruct(word_add_carry a b(n2w 0))as[r k]eqn:K. injection Q as<-.
exists r,k. split;[reflexivity|exact(Ykx8 _ _ _ _ K)].
Qed.
Lemma YkxI(a:word 64)v:pan_primop AddCarry[ValWord a;ValWord(n2w 0);ValWord(n2w 0)]=Some v ->v=panSem.RStruct[ValWord a;ValWord(n2w 0)].
Proof.
intros P. destruct(YkxH _ _ _ P)as(r&k&->&K&L).
change(w2n(n2w 0:word 64))with 0 in L.
assert(w2n a<W)by exact(w2n_lt a).
assert(r=a)by(apply word_eq_w2n;lia).
assert(k=n2w 0)by(apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia).
subst;reflexivity.
Qed.
Lemma YkxJ {F} (s t:state 64 F)a b c d w v:code s=Yi ->FLOOKUP(locals s) (strlit "a")=Some(Y8J a b c d) ->FLOOKUP(locals s) (strlit "b")=Some(word256 w) ->evaluate(Yh guestFn_u256_mul_full,s)=(Some(panSem.Return v),t) ->YkxF v(YyK a b c d*w2n w).
Proof.
intros C A B E;unfold Yh in E;cbn[guestFn_u256_mul_full body]in E.
Ltac read_operand A B:=cbn[eval set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;repeat match goal with|- context[if decide ?p then ?x else ?y] =>let q:=constr:(if decide p then x else y)in first[change q with x|change q with y]end;first[rewrite A|rewrite B];reflexivity.
Ltac launch_mul A B E:=let z:=fresh "z" in let u:=fresh "u" in let Cz:=fresh "Cz" in let D:=fresh "D" in edestruct(YkxE _ _ _ _ _ _ _ _ _ _ E ltac:(cbn[set_var set_locals code];assumption)ltac:(read_operand A B)ltac:(read_operand A B))as(z&u&Cz&D);clear E;rename D into E.
do 16 launch_mul A B E.
rewrite !YkxG in E.
Ltac fullstep E:=let D:=fresh "Rhs" in let E':=fresh "E'" in let P:=fresh "P" in lazymatch type of E with|evaluate(Dec _ _ _ _,_)=_=>destruct(returned_decl _ _ _ _ _ _ _ E)as(? & ? &D&E' &_);clear E;rename E' into E;injection D as<- |evaluate(Seq(Assign _ _ _)_,_)=_=>destruct(YaJR _ _ _ _ _ _ E)as(? &D&E');clear E;rename E' into E;injection D as<- |evaluate(Seq(Primitive _ _ _)_,_)=_=>destruct(YaJJ _ _ _ _ _ _ _ E)as(? & ? &D&P&E');clear E;rename E' into E;injection D as<-;first[apply YkxI in P;subst|let K:=fresh "Carry" in let S:=fresh "Sum" in destruct(YkxH _ _ _ P)as(?&?&->&K&S);clear P]end.
repeat fullstep E.
apply YaJB in E;injection E as<-.
repeat rewrite(proj1 WORD_ADD_0)in*.
repeat rewrite(proj2 WORD_ADD_0)in*.
do 8 eexists. split;[reflexivity|].
repeat match goal with H:context[w2n(?p+?q)%w] |- _=>rewrite(Ykx9 p q)in H by lia end.
pose proof(YkxA a w)as A0. pose proof(YkxA b w)as A1.
pose proof(YkxA c w)as A2. pose proof(YkxA d w)as A3.
unfold YyK. change(w2n(n2w 0:word 64))with 0.
rewrite !N.mul_add_distr_r. repeat rewrite<-N.mul_assoc. lia.
Qed.
End QdQ9.
Module QdQA.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QdQ4 Qa0h.
Lemma YkxK h lo i:i<32 -> (h*2^32+lo)/2^i mod 2=lo/2^i mod 2.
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
{ eapply N.le_lt_trans;[apply N.Div0.div_le_upper_bound|exact(Ykh lo)].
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
apply YkRS in S;[subst t|lia]. rewrite word_lsl_n2w.
change(dimindex 64-1)with 63. destruct(N.ltb_spec 63(i-1));[lia|].
assert(A:2^(i-1)<2^i)by(apply N.pow_lt_mono_r;lia).
assert(B:2^i<=2^32)by(apply N.pow_le_mono_r;lia).
rewrite N.mul_1_l. unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,!small_word by(unfold wrap in*;lia).
rewrite n2w_w2n,small_word by(unfold wrap in*;lia). rewrite N.lor_comm. rewrite(pack_lanes _ q _ A).
replace(q*2^i)with(q*(2*2^(i-1)))by(rewrite<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity).
f_equal;ring.
Qed.
Definition YkxL(vs:list(panSem.v 64)) (_:world) :=exists h l d,vs=[ValWord h;ValWord l;ValWord d] /\ w2n h<w2n d/\ w2n l<2^32/\ w2n d<2^32.
Definition YkxM(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) (w':world) :=exists h l d q r,vs=[ValWord h;ValWord l;ValWord d] /\ v=panSem.RStruct[ValWord q;ValWord r] /\ w'=w/\ YYd(w2n h*2^32+w2n l) (w2n d)1(w2n q) (w2n r).
Definition YkxN(lo d h:word 64) (w:world) (l:env) (u:world) (a:N):Prop:=exists i q r,i<=32/\ YYd(w2n h*2^32+w2n lo) (w2n d) (2^i)q(w2n r) /\ q*2^i<2^32/\ l=[(strlit "i",ValWord(n2w i));(strlit "r",ValWord r);(strlit "q",ValWord(n2w(q*2^i)));(strlit "hi",ValWord h);(strlit "lo",ValWord lo);(strlit "d",ValWord d)] /\u=w/\ a+100*i<=3300.
Theorem YkxO F:@spec_ok F(strlit "div64by32") (tracked YkxL 4000 YkxM).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkRL eq_refl).
intros vs w kx kr Sh((h&lo&d&->&H&L&D)&Hx&Hr). clear Sh.
unfold guestFn_div64by32;open_step;walk;try(apply Hx;unfold after in*;lia).
apply(Ye1(YkxN lo d h w)).
{ exists 32,0,h;split;[lia|]. split.
- apply Ykwq;[exact H|]. symmetry. apply N.div_unique with(r:=w2n lo);nia.
- split;[lia|]. split;[reflexivity|]. split;[reflexivity|unfold after;lia]. }
intros l u a(i&q&r&Le&P&Low&->&->&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkRR by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
all:assert(I:i-1<32)by lia;pose proof(joined_value lo r w0 w1(i-1)I ltac:(pose proof(proj1 P);lia)Sh Sh0)as J;remember(word_or w0(word_or(word_and w1(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0)))as t;assert(Pow:2^i=2^(i-1)*2)by(rewrite N.mul_comm,<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity);pose proof P as P';rewrite Pow in P';pose proof(division_bit _ _ _ _ _ _(N.pow_nonzero 2(i-1)ltac:(lia))P' (eq_sym(YkxK(w2n h) (w2n lo)_ I)))as V;cbv zeta in V;rewrite<- J in V.
+apply YsW in H1. cbn[word_cmp]in H1. rewrite YpC in H1.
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
+apply YzL in H1. cbn[word_cmp]in H1. rewrite YpC in H1.
apply Bool.negb_false_iff,N.ltb_lt in H1.
rewrite(proj2(N.leb_gt _ _)H1)in V.
exists(i-1),(2*q),t. split;[lia|]. split;[exact V|].
replace(2*q*2^(i-1))with(q*2^i)by(rewrite Pow;ring).
split;[exact Low|]. split;[reflexivity|]. split;[reflexivity|unfold after in*;lia].
- apply YzL in G. rewrite QdKP.small_less in G by lia.
apply N.ltb_ge in G. assert(i=0)by lia. subst i.
split;[apply Hx;unfold after in*;lia|]. apply Hr;[unfold after in*;lia|].
exists h,lo,d,(n2w(q*2^0)),r. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. rewrite small_word by(unfold wrap in*;lia).
rewrite N.pow_0_r,N.mul_1_r. exact P.
Qed.
End QdQA.
Module QdQB.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdQ4 QdQA.
Definition radix32:N:=2^32.
Definition limb(a i:N) :=a/radix32^i mod radix32.
Lemma YkxP a i:limb a i<radix32.
Proof. unfold limb. apply N.mod_lt;discriminate. Qed.
Lemma YkxQ a d i q r c s:YYd a d(radix32^(i+1))q r ->YYd(r*radix32+limb a i)d 1 c s ->YYd a d(radix32^i) (radix32*q+c)s/\ limb(a/d)i=c.
Proof.
intros P S. assert(C:c<radix32).
{ destruct P as[R _]. destruct S as[_ H]. rewrite N.div_1_r in H.
pose proof(YkxP a i). nia. }
rewrite N.pow_add_r,N.pow_1_r in P.
assert(Next:YYd a d(radix32^i) (radix32*q+c)s).
{ apply(Ykwr a d(radix32^i)radix32 q r(limb a i));try exact P;try reflexivity.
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
Definition YOn(w:world)p a low high:=forall i,low<=i ->i<high ->w2n(YjQ w p i)=limb a i.
Definition YkxR(p q:word 64) :=forall i j,i<8 ->j<8 ->cell p i<>cell q j.
Definition YkxS a d(vs:list(panSem.v 64)) (w:world) :=exists q r u m v,vs=[ValWord q;ValWord r;ValWord u;ValWord(n2w m);ValWord v;ValWord(n2w 1)] /\ m<=8/\ a<radix32^m/\ 0<d/\ d<radix32/\ w2n(Ygw w v)=d/\ YOn w u a 0 m/\ YOn w q 0 m 8/\ YkxR q u/\ (forall i,i<8 ->r<>cell q i).
Definition YkxT a d(vs:list(panSem.v 64)) (w0:world) (_:panSem.v 64) (w:world) :=wg w=wg w0/\ exists q tail,vs=ValWord q::tail/\ YOn w q(a/d)0 8.
Definition YkxU(w0:world)E a d q u m(l:env) (w:world) (cost:N) :=wg w=wg w0/\ exists j c k,j<=m/\ YYd a d(radix32^j)c(w2n k) /\ YOn w q(a/d)j 8/\ YOn w u a 0 j/\ l=upd(strlit "j") (ValWord(n2w j)) (upd(strlit "k") (ValWord k)E) /\ cost+4100*j<=80000.
Definition short_table:specs:=[(strlit "div64by32",tracked YkxL 4000 YkxM)].
Lemma short_ok F:@specs_ok F short_table.
Proof. apply specs_cons;[apply YkxO|apply specs_nil]. Qed.
Theorem single_spec F a d:@spec_ok F(strlit "divmnu") (tracked(YkxS a d)YVI(YkxT a d)).
Proof.
apply(body_ok F short_table 40 _ _ _ _ _(short_ok F)YkRe eq_refl).
intros vs w kx kr Sh((q&r&u&m&v&->&M&A&D&B&V&U&Q&Sep&Out)&Hx&Hr). clear Sh.
unfold guestFn_divmnu,short_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
2:{ discriminate First. }
lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(Ye1(YkxU w l a d q u m))end.
{ split;[reflexivity|]. exists m,0,(n2w 0). split;[lia|]. split.
- apply Ykwq;[exact D|apply N.div_small;exact A].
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
split;[change(w2n(YjQ w1 u(j-1))<radix32);rewrite Read by lia;apply YkxP|exact B].
+match goal with X:YkxM _ _ _ _|- _=>destruct X as(h1&l1&d1&q1&r1&Eq&Ret&W&QR);injection Eq as E1 E2 E3;subst h1 l1 d1;injection Ret as E4;subst l;subst w' end.
rewrite V in QR. change(YYd(w2n k*radix32+w2n(YjQ w1 u(j-1)))d 1(w2n q1) (w2n r1))in QR.
rewrite Read in QR by lia.
assert(J:j-1+1=j)by lia.
destruct(YkxQ a d(j-1)c(w2n k)_ _ ltac:(rewrite J;exact P)QR)as[Next Val].
lwalk;fin Hx.
split;[exact Glob|]. exists(j-1),(radix32*c+w2n q1),r1. split;[lia|]. split;[exact Next|]. split.
*intros i I Y. rewrite YkRW by lia. destruct(N.eqb_spec(j-1)i);[subst i;symmetry;exact Val|apply T;lia].
*split.
-- intros i I Y. rewrite<- Read by lia. unfold YjQ,Ygw,stored;cbn[wm].
destruct(decide _)as[X|X];[exfalso;exact(Sep(j-1)i ltac:(lia)ltac:(lia)X)|reflexivity].
-- split;[reflexivity|unfold after in*;lia].
- apply YzL in G. cbn[word_cmp]in G. rewrite YpC in G.
rewrite small_word in G by(unfold wrap;lia). rewrite small_word in G by(unfold wrap;lia).
apply N.ltb_ge in G. assert(j=0)by lia. subst j.
lwalk;fin Hx. apply Hr;[unfold after,YVI,round_price in*;lia|].
split;[exact Glob|]. exists q. eexists. split;[reflexivity|]. intros i I Y. rewrite<-T by lia.
unfold YjQ,Ygw,stored;cbn[wm]. destruct(decide _)as[X|X];[exfalso;exact(Out i Y X)|reflexivity].
Qed.
End QdQB.
Module QdQC.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QdQB QdQ9.
Lemma YkxV(a:word 64)b: (w2n a+wrap*b)/wrap=b.
Proof. rewrite N.mul_comm,N.div_add by(unfold wrap;discriminate).
rewrite N.div_small by apply Ykh. reflexivity. Qed.
Lemma YkxW(a:word 64)b i:limb(w2n a+wrap*b) (2+i)=limb b i.
Proof. unfold limb. rewrite N.pow_add_r,<-N.Div0.div_div.
change(radix32^2)with wrap;rewrite YkxV;reflexivity. Qed.
Lemma pair_low(a:word 64)b:limb(w2n a+wrap*b)0=w2n a mod radix32.
Proof.
unfold limb;rewrite N.pow_0_r,N.div_1_r.
change wrap with(radix32*radix32);rewrite<-N.mul_assoc,(N.mul_comm radix32(radix32*b)),N.Div0.mod_add;reflexivity.
Qed.
Lemma pair_high(a:word 64)b:limb(w2n a+wrap*b)1=w2n a/radix32.
Proof.
unfold limb;rewrite N.pow_1_r. change wrap with(radix32*radix32).
rewrite<-N.mul_assoc,(N.mul_comm radix32(radix32*b)),N.div_add by discriminate.
rewrite(N.mul_comm radix32 b),N.Div0.mod_add,N.mod_small by apply YkRa. reflexivity.
Qed.
Definition YkxX(vs:list(panSem.v 64)) (w:world) (_:panSem.v 64) (w':world):Prop:=forall p a b c d,vs=[ValWord p;Y8J a b c d] ->wg w'=wg w/\ YOn w' p(YyK a b c d)0 8/\ forall x,(forall i,i<8 ->cell p i<>x) ->Ygw w' x=Ygw w x.
Theorem YkxY F:@spec_ok F(strlit "u256_to_digits") (tracked YkRc 200 YkxX).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkRN eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|x[|? ?]]];try discriminate Sh;try contradiction Few;clear Sh.
cbn[YkRc four]in Few.
destruct x as[?|[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]]|? ?];try contradiction Few;clear Few.
unfold guestFn_u256_to_digits;open_step;fwalk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after in*;lia|].
repeat match goal with H:ordinaryDomain _|- _=>clear H end.
repeat match goal with H:wordLang.word_sh ast.Lsr _ _=Some _|- _=>apply YkRZ in H end.
intros p' a' b' c' d' E;unfold Y8J in E;injection E as<- <- <- <- <-;split;[reflexivity|].
match goal with|-context[YOn ?W p]=>match W with context[stored(stored(stored(stored(stored(stored(stored(stored w p ?c0)_ ?c1)_ ?c2)_ ?c3)_ ?c4)_ ?c5)_ ?c6)_ ?c7]=>pose proof(YkRX w p c0 c1 c2 c3 c4 c5 c6 c7)as At end end.
cbv zeta in At;destruct At as(A0&A1&A2&A3&A4&A5&A6&A7).
split.
- intros j _ Hj;assert(j=0\/j=1\/j=2\/j=3\/j=4\/j=5\/j=6\/j=7)as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]by lia.
all:rewrite ?A0,?A1,?A2,?A3,?A4,?A5,?A6,?A7,?YkRY.
all:unfold YyK;change 18446744073709551616 with wrap.
all:try match goal with H:w2n ?x=_|-w2n ?x=_=>rewrite H end.
all:repeat match goal with|- _=limb(w2n ?x+wrap*?y) ?i=>let j:=eval compute in(i-2)in change(limb(w2n x+wrap*y)i)with(limb(w2n x+wrap*y) (2+j));rewrite(YkxW x y j)end.
all:try rewrite pair_low;try rewrite pair_high;try reflexivity.
+unfold limb;rewrite N.pow_0_r,N.div_1_r;reflexivity.
+unfold limb;rewrite N.pow_1_r,N.mod_small by apply YkRa;reflexivity.
- intros x Sep.
assert(S:p<>x/\ (p+n2w 8)%w<>x/\ (p+n2w 16)%w<>x/\ (p+n2w 24)%w<>x/\ (p+n2w 32)%w<>x/\ (p+n2w 40)%w<>x/\ (p+n2w 48)%w<>x/\ (p+n2w 56)%w<>x).
{ repeat split;[specialize(Sep 0 eq_refl)|specialize(Sep 1 eq_refl)|specialize(Sep 2 eq_refl)|specialize(Sep 3 eq_refl)|specialize(Sep 4 eq_refl)|specialize(Sep 5 eq_refl)|specialize(Sep 6 eq_refl)|specialize(Sep 7 eq_refl)];unfold cell in Sep;rewrite word_mul_n2w in Sep;cbn[N.mul Pos.mul]in Sep;try rewrite(proj1 WORD_ADD_0)in Sep;exact Sep. }
destruct S as(S0&S1&S2&S3&S4&S5&S6&S7).
unfold Ygw,stored;cbn[wm];repeat(destruct(decide _);[contradiction|]);reflexivity.
Qed.
End QdQC.
Module QdQD.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QdQB.
Definition YkxZ(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) (w':world):Prop:=match vs with[panSem.Val(Word p);panSem.Val(Word n)]=>w'=w/\exists r,v=ValWord(n2w r) /\r<=w2n n/\(forall j,r<=j ->j<w2n n ->YjQ w p j=n2w 0) /\(0<r ->YjQ w p(r-1)<>n2w 0)|_=>False end.
Theorem Ykxa F:@spec_ok F(strlit "digits_len") (tracked word_pair 1000 YkxZ).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkRM eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite<-(n2w_w2n n)in*;rewrite small_word in*by apply Ykh;set(m:=w2n n)in*;clearbody m;clear n.
assert(Vm:w2n(n2w m:word 64)=m)by(apply small_word;unfold wrap;lia);cbn[YkxZ]in Hr;rewrite Vm in Hr.
apply(Ye1(count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a(i&Le& -> & -> &Zero&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkRR by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
+apply Hr;[unfold after in*;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[exact Zero|intros _;apply YsW in H1;cbn[word_cmp]in H1;exact(YkRU _ H1)]]]]].
+exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in*;lia]]]].
intros j A B;destruct(N.eq_dec j(i-1))as[->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_|- _=>apply YzL in H1;exact(YkRV _ H1)end.
- assert(i=0)as ->by(destruct(N.eq_dec i 0)as[|D];[assumption|exfalso;apply YzL in G;cbn[word_cmp]in G;rewrite YpC in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n(n2w 0:word 64))with 0 in G;lia]).
walk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after in*;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[exact Zero|lia]]]]].
Qed.
Lemma Ykxb a m r:a<radix32^m ->r<=m -> (forall j,r<=j ->j<m ->limb a j=0) ->a<radix32^r.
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
Lemma Ykxc w p a m r:a<radix32^m ->YOn w p a 0 m ->r<=m -> (forall j,r<=j ->j<m ->YjQ w p j=n2w 0) -> (0<r ->YjQ w p(r-1)<>n2w 0) ->a<radix32^r/\ (0<r ->radix32^(r-1)<=a).
Proof.
intros A D R Z T;split.
- eapply Ykxb;[exact A|exact R|]. intros j L U.
rewrite<-(D j ltac:(lia)U),Z by assumption;reflexivity.
- intro P;destruct(N.le_gt_cases(radix32^(r-1))a)as[L|L];[exact L|].
exfalso;apply T;[exact P|]. apply word_eq_w2n;rewrite D by lia.
unfold limb;rewrite N.div_small by lia;reflexivity.
Qed.
Lemma Ykxd w p d r:0<d ->d<2^34 ->YOn w p d 0 8 ->r<=8 -> (forall j,r<=j ->j<8 ->YjQ w p j=n2w 0) -> (0<r ->YjQ w p(r-1)<>n2w 0) -> (r=1/\ d<radix32) \/ (r=2/\ radix32<=d/\ 1<=limb d 1<=3).
Proof.
intros P B D R Z T.
destruct(Ykxc w p d 8 r ltac:(change(d<2^256);lia)D R Z T)as[U L].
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
End QdQD.
Module QdQE.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QdQB.
Definition area(base:word 64) (off:N):=(base+n2w off)%w.
Lemma Ykxe base x y i j:x+8*i<1024 ->y+8*j<1024 ->x+8*i<>y+8*j ->cell(area base x)i<>cell(area base y)j.
Proof.
intros A B H E. unfold cell,area in E.
rewrite !word_mul_n2w,<-!WORD_ADD_ASSOC,!word_add_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Lemma Ykxf w p i c q j:cell p i<>cell q j ->YjQ(stored w(cell p i)c)q j=YjQ w q j.
Proof.
unfold YjQ,Ygw,stored,cell;cbn[wm]. intro D;destruct(decide _);[contradiction|reflexivity].
Qed.
Definition Ykxg base w a d:=wg w(strlit "u256_ws")=Some(ValWord base) /\ YOn w(area base 424)a 0 8/\ YOn w(area base 560)d 0 8.
Definition cleared base w a d m:=Ykxg base w a d/\ YOn w(area base 216)0 0 m.
Lemma Ykxh base w a d i:i<16 ->cleared base w a d i ->cleared base(stored w(cell(area base 216)i) (n2w 0))a d(i+1).
Proof.
intros I((G&U&V)&Q);split.
- split;[exact G|];split;intros j L B;rewrite Ykxf by(apply Ykxe;lia);auto.
- intros j L B;unfold cell;rewrite YkRW by lia.
destruct(N.eqb_spec i j);[|apply Q;lia].
unfold limb;rewrite N.Div0.div_0_l;reflexivity.
Qed.
Lemma Ykxi base w a d i:i<8 ->cleared base w a d 16 ->cleared base(stored w(cell(area base 352)i) (n2w 0))a d 16.
Proof.
intros I((G&U&V)&Q);split;[split;[exact G|split]|];intros j L B;rewrite Ykxf by(apply Ykxe;lia);auto.
Qed.
Definition Ykxj base m n:=[ValWord(area base 216);ValWord(area base 352);ValWord(area base 424);ValWord(n2w m);ValWord(area base 560);ValWord(n2w n)].
Definition Ykxk a d n(vs:list(panSem.v 64))w:=exists base m,vs=Ykxj base m n/\ cleared base w a d 16/\ m<=8/\ n<=m/\ a<radix32^m/\ 0<d/\ d<2^34/\ ((n=1/\ d<radix32) \/ (n=2/\ radix32<=d/\ 1<=limb d 1<=3)).
Lemma Ykxl a d vs w:Ykxk a d 1 vs w ->YkxS a d vs w.
Proof.
intros(base&m&->&((G&U&V)&Q)&M&L&A&D&B&[(E&S)|(E&_) ]);[|discriminate].
exists(area base 216),(area base 352),(area base 424),m,(area base 560).
split;[reflexivity|]. split;[exact M|]. split;[exact A|]. split;[exact D|]. split;[exact S|].
split.
- specialize(V 0 ltac:(lia)eq_refl);unfold YjQ,limb in V.
rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0),N.pow_0_r,N.div_1_r,N.mod_small in V by exact S;exact V.
- split;[intros j J K;apply U;lia|]. split;[intros j J K;apply Q;lia|].
split;[intros i j I J;apply Ykxe;lia|].
intros i I;pose proof(Ykxe base 352 216 0 i ltac:(lia)ltac:(lia)ltac:(lia))as X.
unfold cell in X;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in X;exact X.
Qed.
Import QES.
Definition ws_any a d(vs:list(panSem.v 64))w:=exists n,Ykxk a d n vs w.
Theorem ws_cases F a d: @spec_ok F(strlit "divmnu") (tracked(Ykxk a d 2)YVI(YkxT a d)) -> @spec_ok F(strlit "divmnu") (tracked(ws_any a d)YVI(YkxT a d)).
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh((n&X)&Hx&Hr).
assert(n=1 \/n=2)by(destruct X as(?&?&?&?&?&?&?&?&?&[(?&_)|(?&_)]);auto).
destruct H as[->| ->].
- exact(single_spec F a d ps body sh Decl s w vs kx kr M W L Sh(conj(Ykxl _ _ _ _ X) (conj Hx Hr))).
- exact(Two ps body sh Decl s w vs kx kr M W L Sh(conj X(conj Hx Hr))).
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
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdJ8 QdQB QdQ9 QdQC QdQD QdQE Qa1T.
Definition keep_read:=tracked(fun _ _=>True)100(fun _ w _ w'=>w'=w).
Lemma keep_read_ok F:@spec_ok F(strlit "digits_to_u256")keep_read.
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkRk eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after;lia|reflexivity].
Qed.
Definition exact_calls a d:specs:=[(strlit "u256_to_digits",tracked YkRc 200 YkxX); (strlit "digits_len",tracked word_pair 1000 YkxZ); (strlit "divmnu",tracked(ws_any a d)YVI(YkxT a d)); (strlit "digits_to_u256",keep_read)].
Definition two_case F a d:=@spec_ok F(strlit "divmnu") (tracked(Ykxk a d 2)YVI(YkxT a d)).
Lemma exact_calls_ok F a d:two_case F a d -> @specs_ok F(exact_calls a d).
Proof.
intro T;apply specs_cons;[apply YkxY|apply specs_cons;[apply Ykxa|apply specs_cons;[apply ws_cases;exact T|apply specs_cons;[apply keep_read_ok|apply specs_nil]]]].
Qed.
Definition exact_args base a d(vs:list(panSem.v 64))w:=vs=[ValWord(area base 424);ValWord(n2w 8);word256(n2w d)] /\ wg w(strlit "u256_ws")=Some(ValWord base) /\ YOn w(area base 424)a 0 8/\ a<2^256/\ 0<d/\ d<2^34/\ d<=a.
Definition exact_result base a d(_:list(panSem.v 64)) (w:world) (_:panSem.v 64)w':=wg w' (strlit "u256_ws")=Some(ValWord base) /\ YOn w' (area base 216) (a/d)0 8.
Definition clear_state E base a d n target(l:env) (w:world) (k:N):Prop:=exists i,i<=n/\ l=upd(strlit "i") (ValWord(n2w i))E/\ k+60*(n-i)<=target/\ cleared base w a d(if n=?16 then i else 16).
Lemma digits_spec F base a d:two_case F a d -> @spec_ok F(strlit "digits_divmod") (tracked(exact_args base a d)YkRs(exact_result base a d)).
Proof.
intro T;apply(body_ok F(exact_calls a d)40 _ _ _ _ _(exact_calls_ok F a d T)YkRj eq_refl).
intros vs w kx kr Sh((->&Glob&Read&A&D&B&AD)&Hx&Hr);clear Sh.
unfold guestFn_digits_divmod,exact_calls,keep_read;cbn[Yh body].
lwalk;fin2 Hx.
1,2:vm_compute;discriminate.
rewrite Glob in H,H0,H1;injection H as<-;injection H0 as<-;injection H1 as<-.
destruct(H3(area base 560) (n2w d) (n2w 0) (n2w 0) (n2w 0)eq_refl)as(GG&VV&Frame).
assert(E:YyK(n2w d) (n2w 0) (n2w 0) (n2w 0)=d).
{ unfold YyK;rewrite small_word by(unfold wrap;lia);rewrite N.add_0_r;reflexivity. }
rewrite E in VV.
assert(UU:YOn w' (area base 424)a 0 8).
{ intros j L U. unfold YjQ. rewrite Frame;[apply Read;lia|intros i I;apply Ykxe;lia]. }
match goal with X:YkxZ _ w' _ ?u,Y:YkxZ _ ?u _ _|- _=>destruct Y as(->&m&Em&M&Zm&Tm);destruct X as(->&n&En&N&Zn&Tn);injection Em as ->;injection En as ->end.
change(w2n(n2w 8:word 64))with 8 in*.
destruct(Ykxc _ _ a 8 m A UU M Zm Tm)as(Ma&_).
destruct(Ykxc _ _ d 8 n ltac:(change(d<2^256);lia)VV N Zn Tn)as(_&Nd).
pose proof(Ykxd _ _ d n D B VV N Zn Tn)as Cases.
assert(NM:n<=m).
{ destruct(N.le_gt_cases n m);[assumption|].
assert(radix32^m<=radix32^(n-1))by(apply N.pow_le_mono_r;[discriminate|lia]).
specialize(Nd ltac:(lia));lia. }
match goal with|- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(Ye1(clear_state l base a d 16 5000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[split;[rewrite GG;exact Glob|auto]|intros j L U;change(j<0)in U;lia]. }
intros l u e(i&Li&->&Pay&Cl);enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|apply Ykxh;assumption]]]. }
apply YzL in G;cbn[word_cmp]in G;rewrite YpC in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap;lia). assert(i=16)by lia;subst i.
clear G;lwalk;fin2 Hx.
{ match goal with L:(if word_cmp Lower _ _ then _ else _)<>n2w 0|- _=>apply more_up in L;unfold wrap;lia end. }
match goal with|- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(Ye1(clear_state l base a d 8 8000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|exact Cl]]]. }
intros l' u' e' (j&Lj&->&Pay'&Cl');enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(j+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|apply Ykxi;assumption]]]. }
clear G;lwalk;fin2 Hx.
{ exists n,(base),m. split;[reflexivity|]. split;[exact Cl'|]. auto 8. }
apply Hr;[unfold after,YkRs,YVI,round_price in*;lia|].
subst w'1.
match goal with Y:YkxT _ _ _ _ _ _|- _=>destruct Y as(Keep&q&tail&Eq&Ans);injection Eq as<- _ end.
split;[rewrite Keep;exact(proj1(proj1 Cl'))|exact Ans].
Qed.
End QdQF.
Module QdQG.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdJ8 QdQ9 Qa1T Q3S.
Definition Ykxm a b c d x(vs:list(panSem.v 64)) (_:world) :=vs=[Y8J a b c d;word256 x].
Definition Ykxn a b c d(x:word 64) (_:list(panSem.v 64)) (w:world) (v:panSem.v 64)w' :=w'=w/\ ((v=ValWord(n2w 1) /\ YyK a b c d<w2n x) \/ (v=ValWord(n2w 0) /\ w2n x<=YyK a b c d)).
Lemma Ykxo a b c d(x:word 64): (b<>n2w 0 \/c<>n2w 0 \/d<>n2w 0) ->w2n x<=YyK a b c d.
Proof.
intros H. pose proof(Ykh x)as L. unfold wrap in L.
assert(P:forall z:word 64,z<>n2w 0 ->0<w2n z).
{ intros z Z;destruct(N.eq_dec(w2n z)0)as[E|];[exfalso;apply Z;rewrite<- (n2w_w2n z),E;reflexivity|lia]. }
unfold YyK;destruct H as[N|[N|N]];apply P in N;lia.
Qed.
Lemma Ykxp F a b c d x:@spec_ok F(strlit "u256_lt") (tracked(Ykxm a b c d x)100(Ykxn a b c d x)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YkRl eq_refl).
intros vs w kx kr Sh(->&Hx&Hr);clear Sh.
unfold guestFn_u256_lt,Y8J,word256,zw;cbn[Yh body];lwalk;try(apply Hx;unfold after;lia).
all:apply Hr;[unfold after;lia|split;[reflexivity|]].
all:repeat match goal with|E:(if word_cmp NotEqual ?t _ then _ else _)<>_|- _=>apply YsW in E;apply YkRU in E|E:(if word_cmp NotEqual ?t _ then _ else _)=_|- _=>apply YzL in E;apply YkRV in E;subst t|E:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply YsW in E;cbn[word_cmp]in E;rewrite YpC in E;apply N.ltb_lt in E|E:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YzL in E;cbn[word_cmp]in E;rewrite YpC in E;apply N.ltb_ge in E end.
all:try solve[match goal with E:w2n ?y<w2n _|- _=>change(w2n y<0)in E;lia end].
all:try solve[right;split;[reflexivity|apply Ykxo;auto]].
all:change(YyK a(n2w 0) (n2w 0) (n2w 0))with(w2n a+0);rewrite N.add_0_r;first[left;split;[reflexivity|assumption]|right;split;[reflexivity|assumption]].
Qed.
End QdQG.
Module QdQH.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdJ8 QdQB QdQ9 Qa0h.
Lemma Ykxq(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n(word_or x(word_or(word_lsl y 32) (n2w 0)))=w2n x+w2n y*radix32.
Proof.
intros A B. rewrite<- (n2w_w2n y)at 1;rewrite word_lsl_n2w. change(dimindex 64-1)with 63.
cbn[N.ltb N.compare Pos.compare Pos.compare_cont].
unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,n2w_w2n. change(2^32)with radix32.
rewrite(small_word(w2n y*radix32))by(unfold wrap,radix32 in*;lia).
unfold radix32;rewrite pack_lanes by exact A. rewrite small_word by(unfold wrap,radix32 in*;lia).
reflexivity.
Qed.
Lemma Ykxr a i:a/radix32^i=limb a i+radix32*(a/radix32^(i+1)).
Proof.
unfold limb;rewrite N.pow_add_r,N.pow_1_r,<-N.Div0.div_div.
rewrite N.add_comm. apply N.div_mod;discriminate.
Qed.
Lemma Ykxs a:a<2^256 ->a=(limb a 0+limb a 1*radix32)+wrap*((limb a 2+limb a 3*radix32)+wrap*((limb a 4+limb a 5*radix32)+wrap*(limb a 6+limb a 7*radix32))).
Proof.
intros B. pose proof(Ykxr a 0)as E.
rewrite N.pow_0_r,N.div_1_r in E.
do 7(cbn[N.add Pos.add Pos.succ Pos.add_carry]in E;rewrite(Ykxr a _)in E).
cbn[N.add Pos.add Pos.succ Pos.add_carry]in E.
rewrite N.div_small in E by exact B. unfold wrap,radix32 in*;lia.
Qed.
Definition read_args a(vs:list(panSem.v 64))w:=exists p,vs=[ValWord p] /\ YOn w p a 0 8/\ a<2^256.
Definition read_result a(_:list(panSem.v 64)) (w:world) (v:panSem.v 64)w' :=w'=w/\ exists b c d e,v=Y8J b c d e/\ YyK b c d e=a.
Lemma Ykxt a w p i:YOn w p a 0 8 ->i+1<8 ->w2n(word_or(YjQ w p i) (word_or(word_lsl(YjQ w p(i+1))32) (n2w 0)))=limb a i+limb a(i+1)*radix32.
Proof.
intros D U. rewrite Ykxq;rewrite !D by lia;try apply YkxP;reflexivity.
Qed.
Lemma Ykxu F a:@spec_ok F(strlit "digits_to_u256") (tracked(read_args a)100(read_result a)).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkRk eq_refl).
intros vs w kx kr Sh((p&->&D&B)&Hx&Hr);clear Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after;lia|].
unfold read_result;split;[reflexivity|]. do 4 eexists;split;[reflexivity|].
repeat match goal with H:wordLang.word_sh ast.Lsl _ _=Some ?y|- _=>apply YkRS in H;[subst y|reflexivity]end.
pose proof(Ykxt a w p 0 D eq_refl)as L0.
pose proof(Ykxt a w p 2 D eq_refl)as L2.
pose proof(Ykxt a w p 4 D eq_refl)as L4.
pose proof(Ykxt a w p 6 D eq_refl)as L6.
unfold YjQ in L0,L2,L4,L6.
rewrite !word_mul_n2w in L0,L2,L4,L6.
cbn[N.add Pos.add Pos.succ Pos.add_carry N.mul Pos.mul]in L0,L2,L4,L6.
rewrite(proj1 WORD_ADD_0)in L0.
change(w2n(n2w 32:word 64))with 32.
unfold YyK;rewrite L0,L2,L4,L6;symmetry;exact(Ykxs a B).
Qed.
End QdQH.
Module QdQI.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QdQ4 Qa0h.
Lemma joined_value(lo r u v:word 64)i:i<64 ->w2n r<2^63 ->wordLang.word_sh ast.Lsl r(w2n(n2w 1:word 64))=Some u ->wordLang.word_sh ast.Lsr lo(w2n(n2w i:word 64))=Some v ->w2n(word_or u(word_or(word_and v(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0))) =2*w2n r+(w2n lo/2^i mod 2).
Proof.
intros I R S T. change(Some(word_lsl r 1)=Some u)in S. injection S as<-.
rewrite small_word in T by(unfold wrap;lia). unfold wordLang.word_sh in T.
replace(dimindex 64<=?i)with false in T by(symmetry;apply N.leb_gt;change(i<64);lia).
rewrite Bool.andb_false_r in T. change(Some(word_lsr lo i)=Some v)in T. injection T as<-.
replace(word_and(n2w 1) (word_1comp(n2w 0:word 64)))with(n2w 1:word 64)by(vm_compute;reflexivity).
assert(A:w2n lo/2^i<wrap).
{ eapply N.le_lt_trans;[apply N.Div0.div_le_upper_bound|exact(Ykh lo)].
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
apply YkRS in S;[subst t|lia]. rewrite word_lsl_n2w.
change(dimindex 64-1)with 63. destruct(N.ltb_spec 63(i-1));[lia|].
assert(A:2^(i-1)<2^i)by(apply N.pow_lt_mono_r;lia).
assert(B:2^i<=2^64)by(apply N.pow_le_mono_r;lia).
rewrite N.mul_1_l. unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,!small_word by(unfold wrap in*;lia).
rewrite n2w_w2n,small_word by(unfold wrap in*;lia). rewrite N.lor_comm. rewrite(pack_lanes _ q _ A).
replace(q*2^i)with(q*(2*2^(i-1)))by(rewrite<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity).
f_equal;ring.
Qed.
Definition Ykxv(vs:list(panSem.v 64)) (_:world) :=exists x d,vs=[ValWord x;ValWord d] /\ 0<w2n d/\ w2n d<=2^63.
Definition Ykxw(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) (w':world) :=exists x d q r,vs=[ValWord x;ValWord d] /\ v=panSem.RStruct[ValWord q;ValWord r] /\ w'=w/\ YYd(w2n x) (w2n d)1(w2n q) (w2n r).
Definition Ykxx(x d:word 64) (w:world) (l:env) (u:world) (a:N):Prop:=exists i q r,i<=64/\ YYd(w2n x) (w2n d) (2^i)q(w2n r) /\ q*2^i<2^64/\ l=[(strlit "i",ValWord(n2w i));(strlit "r",ValWord r);(strlit "q",ValWord(n2w(q*2^i)));(strlit "a",ValWord x);(strlit "b",ValWord d)] /\u=w/\ a+100*i<=6500.
Theorem Ykxy F:@spec_ok F(strlit "udivmod") (tracked Ykxv 7000 Ykxw).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil QdJ8.YkRm eq_refl).
intros vs w kx kr Sh((lo&d&->&H&D)&Hx&Hr). clear Sh.
unfold guestFn_udivmod;open_step;walk;try(apply Hx;unfold after in*;lia).
{ apply YsW in H0. cbn[word_cmp]in H0. apply bool_decide_spec in H0. subst d. change(0<0)in H. lia. }
{ match goal with X:context[word_cmp Lower _ _] |- _=>apply YsW in X;cbn[word_cmp]in X;rewrite YpC in X;apply N.ltb_lt in X end.
apply Hr;[unfold after;lia|]. exists lo,d,(n2w 0),lo. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. apply Ykwq;[assumption|apply N.div_1_r]. }
apply(Ye1(Ykxx lo d w)).
{ exists 64,0,(n2w 0). split;[lia|]. split.
- apply Ykwq;[exact H|]. apply N.div_small. exact(Ykh lo).
- split;[lia|]. split;[reflexivity|]. split;[reflexivity|unfold after;lia]. }
intros l u a(i&q&r&Le&P&Low&->&->&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(Pos:0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkRR by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
all:match goal with X:context[word_cmp NotLower _ _] |- _=>rename X into Cond end.
all:assert(I:i-1<64)by lia;pose proof(joined_value lo r w0 w1(i-1)I ltac:(pose proof(proj1 P);lia)Sh Sh0)as J;remember(word_or w0(word_or(word_and w1(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0)))as t;assert(Pow:2^i=2^(i-1)*2)by(rewrite N.mul_comm,<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity);pose proof P as P';rewrite Pow in P';pose proof(division_bit _ _ _ _ _ _(N.pow_nonzero 2(i-1)ltac:(lia))P' (eq_refl: (w2n lo/2^(i-1))mod 2=(w2n lo/2^(i-1))mod 2))as V;cbv zeta in V;rewrite<- J in V.
+apply YsW in Cond. cbn[word_cmp]in Cond. rewrite YpC in Cond.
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
+apply YzL in Cond. cbn[word_cmp]in Cond. rewrite YpC in Cond.
apply Bool.negb_false_iff,N.ltb_lt in Cond.
rewrite(proj2(N.leb_gt _ _)Cond)in V.
exists(i-1),(2*q),t. split;[lia|]. split;[exact V|].
replace(2*q*2^(i-1))with(q*2^i)by(rewrite Pow;ring).
split;[exact Low|]. split;[reflexivity|]. split;[reflexivity|unfold after in*;lia].
- apply YzL in G. rewrite QdKP.small_less in G by lia.
apply N.ltb_ge in G. assert(i=0)by lia. subst i.
split;[apply Hx;unfold after in*;lia|]. apply Hr;[unfold after in*;lia|].
exists lo,d,(n2w(q*2^0)),r. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. rewrite small_word by(unfold wrap in*;lia).
rewrite N.pow_0_r,N.mul_1_r. exact P.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 Qjf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QES QDY Qa1T Qgb QdQ9.
Lemma Ykxz(a b:word 64):word_or a b=n2w 0<->a=n2w 0/\ b=n2w 0.
Proof.
split;[|intros[-> ->];reflexivity].
intro E;apply(f_equal w2n)in E;unfold word_or in E;change(w2n(n2w 0:word 64))with 0 in E.
rewrite small_word in E by(apply(Yb4p _ _ 64 eq_refl);[exact(w2n_lt a)|exact(w2n_lt b)]).
apply N.lor_eq_0_iff in E as[A B];split;[rewrite<- (n2w_w2n a),A|rewrite<- (n2w_w2n b),B];reflexivity.
Qed.
Lemma Yky0(a b c d:word 64):word_or a(word_or b(word_or c(word_or d(n2w 0))))=n2w 0<->YyK a b c d=0.
Proof.
rewrite !Ykxz. unfold YyK.
split;[intros(->&->&->&->&_);reflexivity|].
intro H;repeat split;apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia.
Qed.
Definition Yky1(vs:list(panSem.v 64)) (_:world)v(_:world) :=forall x,vs=[ValWord x] ->v=word256 x.
Definition Yky2:=tracked(fun _ _=>True)100 Yky1.
Lemma from_spec F:@spec_ok F(strlit "u256_from_word")Yky2.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil YaJa eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[[x]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_u256_from_word;open_step;walk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after;lia|intros y E;injection E as<-;reflexivity].
Qed.
Definition Yky3(vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=forall a b c d,vs=[Y8J a b c d] ->exists z,v=ValWord z/\ (z=n2w 0<->YyK a b c d<>0).
Definition Yky4:=tracked(fun _ _=>True)100 Yky3.
Lemma Yky5 F:@spec_ok F(strlit "u256_is_zero")Yky4.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil YaJb eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[|xs|] [|? ?]];try discriminate Sh.
destruct xs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
unfold guestFn_u256_is_zero;open_step;lwalk;try(apply Hx;unfold after in*;lia).
assert(O:wordLang.word_op Or[a;b;c;d]=Some(word_or a(word_or b(word_or c(word_or d(n2w 0))))))by reflexivity.
rewrite O;lwalk;try(apply Hx;unfold after in*;lia).
all:apply Hr;[unfold after;lia|intros x y u v E;unfold Y8J in E;injection E as<- <- <- <-;eexists;split;[reflexivity|]].
all:rewrite<-Yky0;cbn[word_cmp]in H.
all:destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z|assert(NZ:word_or a(word_or b(word_or c(word_or d(n2w 0))))<>n2w 0)by(intro Y;match type of Z with ?b=false=>assert(b=true)by(apply bool_decide_spec;exact Y)end;congruence)].
all:assert(Nz:(n2w 1:word 64)<>n2w 0)by(intro Y;apply(f_equal w2n)in Y;discriminate);intuition congruence.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdJ8 QdQ9 QdQC QdQH QdQE QdQF QdQG QdQI QdQ4 Qa1T Q3S QdQJ.
Definition flex_digits a d:spec:=fun vs w kx kr=>exists base,tracked(exact_args base a d)YkRs(exact_result base a d)vs w kx kr.
Definition both_calls a b c d x:specs:=[ (strlit "u256_lt",tracked(Ykxm a b c d x)100(Ykxn a b c d x)); (strlit "udivmod",tracked Ykxv 7000 Ykxw); (strlit "u256_to_digits",tracked YkRc 200 YkxX); (strlit "digits_divmod",flex_digits(YyK a b c d) (w2n x)); (strlit "digits_to_u256",tracked(read_args(YyK a b c d/w2n x))100(read_result(YyK a b c d/w2n x)))].
Lemma both_calls_ok F a b c d x:two_case F(YyK a b c d) (w2n x) -> @specs_ok F(both_calls a b c d x).
Proof.
intro T;apply specs_cons;[apply Ykxp|apply specs_cons;[apply Ykxy|apply specs_cons;[apply YkxY|apply specs_cons;[|apply specs_cons;[apply Ykxu|apply specs_nil]]]]].
intros ps body sh Decl s w vs kx kr M W L Sh(base&H).
exact(digits_spec F base _ _ T ps body sh Decl s w vs kx kr M W L Sh H).
Qed.
Definition result_pair n(_:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world):=exists a b c d r s t u,v=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d;r;s;t;u] /\ YyK a b c d=n.
Ltac together:=repeat first[match goal with H:(if word_cmp Equal(n2w _) (n2w 1)then _ else _)=_|- _=>discriminate H|H:(if word_cmp Equal(n2w 0) (n2w 1)then _ else _)<>_|- _=>exfalso;apply H;reflexivity end|exact I|progress intros|fields|open_tracked|one_step|wide|match goal with|- _/\ _=>split end].
Lemma both_value F a b c d x:0<w2n x ->w2n x<2^34 ->two_case F(YyK a b c d) (w2n x) -> @spec_ok F(strlit "u256_divmod") (tracked(Ykxm a b c d x)YkRw(result_pair(YyK a b c d/w2n x))).
Proof.
intros P B T;apply(body_ok F(both_calls a b c d x)40 _ _ _ _ _(both_calls_ok F a b c d x T)YkRn eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold Ykxm in E;subst vs;clear Sh.
unfold guestFn_u256_divmod,both_calls,Y8J,word256,zw;cbn[Yh body];together;fin3 Hx.
{ apply YsW in H;cbn[word_cmp]in H;apply bool_decide_spec in H.
apply Ykxz in H as[X _];subst x;change(0<0)in P;lia. }
{ reflexivity. }
match goal with Y:Ykxn _ _ _ _ _ _ _ _ _|- _=>destruct Y as(->&[(->&L)|(->&L)])end.
- unfold ValWord;together;fin3 Hx.
apply Hr;[unfold after,YkRw,YkRs,YVI,round_price in*;lia|].
do 8 eexists;split;[reflexivity|rewrite N.div_small by exact L;reflexivity].
- unfold ValWord;together;fin3 Hx.
+exists a,x;split;[reflexivity|split;[exact P|lia]].
+match goal with Y:Ykxw _ _ _ _|- _=>destruct Y as(aa&xx&q&r&Eq&->&_&QR);injection Eq as<- <- end.
match goal with E:(if word_cmp Equal(word_or _ _)_ then _ else _)<>_|- _=>apply YsW in E;cbn[word_cmp]in E;apply bool_decide_spec in E;rewrite !Ykxz in E;destruct E as(->&->&->&_)end.
together;apply Hr;[unfold after,YkRw,YkRs,YVI,round_price in*;lia|].
do 8 eexists;split;[reflexivity|].
change(w2n q+0=(w2n a+0)/w2n x). rewrite !N.add_0_r;symmetry;exact(proj1(Ykws _ _ _ _ QR)).
+destruct v as[[base]|?|? ?];cbv beta iota;together;fin3 Hx.
destruct(H6(area base 424)a b c d eq_refl)as(GG&DD&_).
assert(Lim:YyK a b c d<2^256).
{ clear;pose proof(Ykh a);pose proof(Ykh b);pose proof(Ykh c);pose proof(Ykh d);unfold YyK,wrap in*;lia. }
exists base;split.
{ split;[rewrite n2w_w2n;reflexivity|]. split;[rewrite GG;exact H4|auto 6]. }
split;[intros;fin3 Hx|]. intros r u cost C(GU&Q);together;fin3 Hx.
match goal with Y:wg u _=Some ?z|- _=>is_var z;rewrite GU in Y;injection Y as<- end. unfold ValWord;cbv beta iota.
together;fin3 Hx.
{ exists(area base 216);split;[reflexivity|split;[exact Q|]].
eapply N.le_lt_trans;[|exact Lim];apply N.div_le_upper_bound;[lia|].
clear -P;generalize(YyK a b c d);intros y;nia. }
destruct H9 as(_&e&f&g&h&->&Ans).
destruct(quad_words r(eq_sym H7))as(r1&r2&r3&r4&->).
unfold Y8J;cbv beta iota;together;fin3 Hx.
apply Hr;[unfold after,YkRw,YkRs,YVI,round_price in*;lia|].
do 8 eexists;split;[reflexivity|exact Ans].
Qed.
End QdQK.
Module QdQL.
Import NArith Lia.
Local Open Scope N_scope.
  Definition Yky6(n d i a:N) :=1<=i/\ i<=1284/\ a<2^256/\ (a=0 \/ (0<d/\ ((514*d<=n/\ i<=256/\ 2^(i-1) <=a) \/ (n<514*d/\ a*2^(i-1028) <2^256)))).
Lemma Yky7 n d a:a<2^256 -> (d=0 ->a=0) ->Yky6 n d 1 a.
Proof.
intros A Z. unfold Yky6. split;[lia|]. split;[lia|]. split;[exact A|].
destruct(N.eq_dec a 0);[now left|]. right. split;[lia|].
destruct(N.le_gt_cases(514*d)n).
- left. change(514*d<=n/\ 1<=256/\ 1<=a). lia.
- right. change(n<514*d/\ a*1<2^256). lia.
Qed.
Lemma Yky8 n d i a:Yky6 n d i a ->a<>0 ->i<=1283/\ 0<d.
Proof.
intros(_&I&_&[Z|[D[[_[J _]]|[_ A]]]])H;try lia.
assert(i<>1284);[intro E;subst i;change(a*2^256<2^256)in A;lia|lia].
Qed.
Lemma Yky9 n d i a b:Yky6 n d i a ->a<>0 ->b<2^256 ->b= (a*n)/(i*d) ->Yky6 n d(i+1)b.
Proof.
intros W H B E. destruct(Yky8 _ _ _ _ W H)as[I D].
destruct W as(Lo&_&_&[Z|[_[[L[J G]]|[L G]]]]);[contradiction| |].
- assert(Q:2*a<=b).
{ rewrite E. apply N.div_le_lower_bound;[nia|].
assert(T:2*(i*d)<=n)by nia. pose proof(N.mul_le_mono_l _ _ a T). nia. }
assert(P:2^((i+1)-1)<=b).
{ replace(i+1-1)with(N.succ(i-1))by lia.
rewrite N.pow_succ_r';lia. }
assert(i<>256).
{ intro T;subst i. change(2^256<=b)in P. lia. }
unfold Yky6. split;[lia|]. split;[lia|]. split;[exact B|].
right. split;[exact D|]. left. repeat split;lia.
- unfold Yky6. split;[lia|]. split;[lia|]. split;[exact B|].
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 Qmj QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdJ8 Qa1T Qgb QdQ9 QdQ8.
Definition fixed_cost(f:mlstring) :=match Yamz f with Some n=>n|None=>0 end.
Lemma priced_return F f ps body sh(G:list(panSem.v 64)->Prop) (P:list(panSem.v 64)->panSem.v 64->Prop) :Yk4 f ps body sh ->Yamz f=Some(fixed_cost f) -> (forall(s t:state 64 F)vs v,code s=Yi ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->G vs ->evaluate(body,s)=(Some(panSem.Return v),t) ->P vs v) -> @spec_ok F f(tracked(fun vs _=>G vs) (fixed_cost f) (fun vs _ v _=>P vs v)).
Proof.
intros D C R ps' body' sh' D' s w vs kx kr M W L Sh(A&Hx&Hr)r t k E Nt K.
unfold Yk4 in D;rewrite D in D';injection D' as<- <- <-.
pose proof(@Yan0 F _ _ _ _ _ D C s r t k M E Nt K)as Le.
destruct r as[[]|];try exact(Hx k Le).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEl|].
apply Hr;[exact Le|eapply R;[exact(proj1 M)|exact L|exact Sh|exact A|exact E]].
Qed.
Definition YkyA(vs:list(panSem.v 64)) :=exists a b,vs=[word256 a;word256 b] /\ w2n a*w2n b<2^64.
Definition YkyB(vs:list(panSem.v 64))v:=forall a b,vs=[word256 a;word256 b] ->v=word256(n2w(w2n a*w2n b)).
Definition YkyC(vs:list(panSem.v 64)) :=exists a b c d w,vs=[Y8J a b c d;word256 w].
Definition YkyD(vs:list(panSem.v 64))v:=forall a b c d w,vs=[Y8J a b c d;word256 w] ->YkxF v(YyK a b c d*w2n w).
Definition YkyE f G P:=tracked(fun vs _=>G vs) (fixed_cost f) (fun vs _ v _=>P vs v).
Local Transparent Yi guestAst.
Lemma full_decl:Yk4(strlit "u256_mul_full")YaJc(Yh guestFn_u256_mul_full) (Comb[One;One;One;One;One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Example mul_costs:fixed_cost(strlit "u256_mul")<=100000/\ fixed_cost(strlit "u256_mul_full")<=100000.
Proof. split;vm_compute;discriminate. Qed.
Local Opaque Yi guestAst.
Lemma YkyF F:@spec_ok F(strlit "u256_mul") (YkyE(strlit "u256_mul")YkyA YkyB).
Proof.
refine(priced_return F _ _ _ _ _ _ YaJd _ _);[vm_compute;reflexivity|].
intros s t vs v C L _(a&b&->&B)E x y Eq. unfold word256 in Eq. injection Eq as<- <-.
eapply YkxD;[exact C| | |exact E|exact B];rewrite L;reflexivity.
Qed.
Lemma YkyG F:@spec_ok F(strlit "u256_mul_full") (YkyE(strlit "u256_mul_full")YkyC YkyD).
Proof.
refine(priced_return F _ _ _ _ _ _ full_decl _ _);[vm_compute;reflexivity|].
intros s t vs v C L _ _ E a b c d w ->. eapply YkxJ;[exact C| | |exact E];rewrite L;reflexivity.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 Qjf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdJ8 Qa1T Qgb QdQ9 QdQM QdQJ Qo3.
Definition small_quotient(vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=forall a b c d x,vs=[Y8J a b c d;word256 x] ->0<w2n x ->w2n x<2^34 ->exists e f g h,v=Y8J e f g h/\ YyK e f g h=YyK a b c d/w2n x.
Definition div_op:=tracked(fun _ _=>True)YkRx small_quotient.
Definition trap_op:=YkyE(strlit "trap_with") (fun _=>True) (fun _ _=>False).
Definition taylor_ops:specs:=[ (strlit "u256_from_word",Yky2); (strlit "u256_is_zero",Yky4); (strlit "u256_mul",YkyE(strlit "u256_mul")YkyA YkyB); (strlit "u256_mul_full",YkyE(strlit "u256_mul_full")YkyC YkyD); (strlit "u256_div",div_op); (strlit "u256_add",Yfl 100000); (strlit "trap_with",trap_op)].
Local Transparent Yi guestAst.
Lemma add_decl:Yk4(strlit "u256_add")YaJc(Yh guestFn_u256_add) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma taylor_ops_ok F:@spec_ok F(strlit "u256_div")div_op -> @specs_ok F taylor_ops.
Proof.
intros D.
apply specs_cons;[apply from_spec|].
apply specs_cons;[apply Yky5|].
apply specs_cons;[apply YkyF|].
apply specs_cons;[apply YkyG|].
apply specs_cons;[exact D|].
apply specs_cons;[eapply(fixed_low F _ 100000 _ _ _ _ add_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[|apply specs_nil].
refine(priced_return F _ _ _ _ _ _ YO6 _ _);[vm_compute;reflexivity|].
intros s t vs v C L S A E. exact(YRd _ _ _ E).
Qed.
Example trap_price:fixed_cost(strlit "trap_with")<=100000.
Proof. vm_compute;discriminate. Qed.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY QhR Qs5 QBG QB4 Qjf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdJ8 Qa1T Qgb Q3S QdQ9 QdQL QdQM QdQJ QdQN.
Definition blob_inputs(vs:list(panSem.v 64)) (_:world) :=exists n,vs=[ValWord(n2w 1);n;ValWord(n2w 11684671)].
Definition blob_op:=tracked blob_inputs 6000000000000000(fun _ _ _ _=>True).
Local Transparent Yi guestAst.
Lemma exp_decl:Yk4(strlit "taylor_exponential") [(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)] (Yh guestFn_taylor_exponential) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Local Opaque fixed_cost YkRx.
Ltac pay_series:=unfold after in*;try rewrite quotient_work_value in*;repeat match goal with H: ?X|- _=>lazymatch X with N.le _ _=>fail|N.lt _ _=>fail|_=>clear H end end;lia.
Local Abbreviation den:= (n2w 11684671:word 64).
Lemma quad_limit a b c d:YyK a b c d<2^256.
Proof.
pose proof(Ykh a);pose proof(Ykh b);pose proof(Ykh c);pose proof(Ykh d).
unfold YyK,wrap in*;lia.
Qed.
Lemma limb_factor i:1<=i ->i<=1283 ->0<i*11684671/\ i*11684671<2^34/\ w2n(n2w i:word 64)*w2n den=i*11684671.
Proof.
intros L H;rewrite small_word by(unfold wrap;lia);change(w2n den)with 11684671;lia.
Qed.
Definition series(n:word 64) (l:env) (_:world) (k:N):Prop:=exists i out a b c d z,l=[(strlit "nz",ValWord z);(strlit "zero",zero256);(strlit "i",ValWord(n2w i));(strlit "out",out); (strlit "acc",Y8J a b c d);(strlit "num",word256 n);(strlit "den",word256 den); (strlit "factor",ValWord(n2w 1));(strlit "numerator",ValWord n);(strlit "denominator",ValWord den)] /\ (z=n2w 0<->YyK a b c d<>0) /\ Yky6(w2n n)11684671 i(YyK a b c d) /\ k+4500000000000*(1284-i)<=5900000000000000.
Ltac from_eq:=match goal with H:Yky1[Val(Word ?x)]_ ?v _|-_=>is_var v;specialize(H x eq_refl);subst v end.
Ltac assumption_false:=match goal with H:False|-_=>destruct H end.
Ltac twalk:=repeat first[assumption_false|exact I|from_eq|progress intros|fields|open_tracked|one_step|match goal with|- _/\ _=>split end].
Lemma blob_spec F:@spec_ok F(strlit "u256_div")div_op ->@spec_ok F(strlit "taylor_exponential")blob_op.
Proof.
intros D.
apply(body_ok F taylor_ops 60 _ _ _ _ _(taylor_ops_ok F D)exp_decl eq_refl).
intros vs w kx kr Sh((n&->)&Hx&Hr);destruct n as[[n]|?|? ?];try discriminate Sh;clear Sh.
destruct mul_costs as[MC FC].
unfold guestFn_taylor_exponential,taylor_ops,Yky2,Yky4,YkyE,trap_op,div_op,YkyE;open_step;twalk;try(apply Hx;pay_series).
{ exists(n2w 1),den;split;reflexivity. }
match goal with H:YkyB _ ?v|- _=>specialize(H(n2w 1)den eq_refl);subst v end.
match goal with H:Yky3 _ _ ?v _|- _=>destruct(H den(n2w 0) (n2w 0) (n2w 0)eq_refl)as(z&->&Nz)end.
apply(Ye1(series n)).
{ exists 1,zero256,den,(n2w 0),(n2w 0),(n2w 0),z. split;[reflexivity|split;[exact Nz|split]].
- apply Yky7;[reflexivity|discriminate].
- unfold after;lia. }
clear -Hx Hr MC FC.
intros l u k(i&out&a&b&c&d&z&->&Nz&W&Pay).
pose proof(proj1 W)as Lo. pose proof(proj1(proj2 W))as Hi.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
2:{ twalk;rewrite ?quotient_work_value in*;try(apply Hx;pay_series);try(apply Hr;[pay_series|exact I]). }
twalk;try(apply Hx;pay_series).
{ exists a,b,c,d,n;reflexivity. }
assert(A:YyK a b c d<>0).
{ apply Nz;cbn[word_cmp]in G;destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;exact E|contradiction]. }
pose proof(proj1(Yky8 _ _ _ _ W A))as Step.
match goal with H:YkyD _ ?p|- _=>destruct(H a b c d n eq_refl)as(aa&bb&cc&dd&ee&ff&gg&hh&->&P)end.
pose proof trap_price as TC.
twalk.
assert(O:wordLang.word_op Or[ee;ff;gg;hh]=Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0))))))by reflexivity.
change(wordLang.word_op Or[ee;ff;gg;hh])with(Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0)))))). cbv iota beta. twalk. all:try(apply Hx;pay_series).
{ clear -Lo Step. exists(n2w i),den;split;[reflexivity|].
destruct(limb_factor i Lo Step)as(_&L&V). rewrite V. clear -L. exact(N.lt_trans _(2^34) (2^64)L eq_refl). }
assert(High:YyK ee ff gg hh=0).
{ apply Yky0. cbn[word_cmp]in H4. destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;exact E.
- apply(f_equal w2n)in H4;discriminate. }
destruct(limb_factor i Lo Step)as(Pos&Lim&V).
match goal with H:YkyB _ ?x|- _=>specialize(H(n2w i)den eq_refl);rewrite V in H;subst x end.
assert(Di:w2n(n2w(i*11684671):word 64)=i*11684671)by(clear -Lim;apply small_word;unfold wrap;lia).
match goal with H:small_quotient _ _ ?q _|- _=>destruct(H aa bb cc dd(n2w(i*11684671))eq_refl ltac:(rewrite Di;exact Pos)ltac:(rewrite Di;exact Lim))as(j&l&m&o&->&Q)end.
match goal with H:Yky3 _ _ ?x _|- _=>destruct(H j l m o eq_refl)as(nz&->&Z)end.
exists(i+1),v,j,l,m,o,nz. split;[rewrite word_add_n2w;reflexivity|split;[exact Z|split]].
- eapply Yky9;[exact W|exact A|apply quad_limit|].
rewrite Di in Q. rewrite Q,<-P. rewrite High,N.mul_0_r,N.add_0_r;reflexivity.
- match goal with B3:k3<=_,B4:k4<=_,B5:k5<=_|- _=>clear -Pay H H1 H5 MC FC Step B3 B4 B5 end.
unfold after in*;rewrite quotient_work_value in*;lia.
Qed.
Theorem blob_price F:@spec_ok F(strlit "u256_div")div_op -> @Yb9 F YE(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Proof.
intros D.
refine(YqE F[(strlit "taylor_exponential",blob_op)]10 _[strlit "excess_blob_gas"]_ _ _).
{ apply specs_cons;[apply blob_spec;exact D|apply specs_nil]. }
intros vs w L. destruct vs as[|x[|? ?]];try discriminate L.
unfold guestFn_calculate_blob_gas_price,blob_op;cbn[Yh body];twalk;unfold after in*;try lia.
exists x;reflexivity.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY QhR Qs5 QBG QB4 Qjf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdJ8 QdQ9 QdQF QdQG QdQK Qa1T Qgb QdQN QdQO.
Definition needed_two F:=forall a d,a<2^256 ->0<d ->d<2^34 ->two_case F a d.
Lemma exact_quotient F a b c d x:0<w2n x ->w2n x<2^34 ->needed_two F -> @spec_ok F(strlit "u256_div") (tracked(Ykxm a b c d x)YkRx small_quotient).
Proof.
intros P B Two.
apply(body_ok F[(strlit "u256_divmod",tracked(Ykxm a b c d x)YkRw(result_pair(YyK a b c d/w2n x)))]20 _ _ _ _ _(specs_cons _ _ _(both_value F a b c d x P B(Two _ _(quad_limit a b c d)P B))specs_nil)YaJe eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold Ykxm in E;subst vs;clear Sh.
unfold guestFn_u256_div,YaJc;cbn[Yh body];together;try(apply Hx;unfold after,YkRx in*;lia).
all:try reflexivity.
match goal with Y:result_pair _ _ _ _ _|- _=>destruct Y as(aa&bb&cc&dd&r&s&t&u&->&A)end.
cbv beta iota;together;try(apply Hx;unfold after,YkRx in*;lia).
apply Hr;[unfold after,YkRx in*;lia|].
intros i j k' l y Y _ _;unfold Y8J,word256 in Y;injection Y as<- <- <- <- <-.
exists aa,bb,cc,dd;split;[reflexivity|exact A].
Qed.
Theorem quotient_case F:needed_two F ->@spec_ok F(strlit "u256_div")div_op.
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh(_&Hx&Hr).
destruct(classical_dec(exists a b c d x,vs=[Y8J a b c d;word256 x] /\ 0<w2n x/\ w2n x<2^34))as[(a&b&c&d&x&E&P&B)|Neg].
- exact(exact_quotient F a b c d x P B Two ps body sh Decl s w vs kx kr M W L Sh(conj E(conj Hx Hr))).
- apply(Yu8 F _ _ _ _ _ YaJe(YkRy F)ps body sh Decl s w vs kx kr M W L Sh).
split;[exact Hx|]. intros v w' k Le _. apply Hr;[exact Le|].
intros a b c d x E P B;exfalso;apply Neg;exists a,b,c,d,x;auto.
Qed.
Theorem blob_from_two F:needed_two F -> @Yb9 F YE(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Proof. intro T. apply blob_price,quotient_case;exact T. Qed.
End QdQP.
Module QdQQ.
Import Base Classical.
Import QdQB Qa0h.
Open Scope N_scope.
Lemma YkyH a b s:s<>0 ->b<>0 ->a*s/(b*s)=a/b.
Proof. intros. apply N.Div0.div_mul_cancel_r;assumption. Qed.
Lemma YkyI a i s:s<=32 ->limb(a*2^s) (i+1) = (limb a(i+1)*2^s+limb a i/2^(32-s))mod radix32.
Proof.
intros S.
assert(B:radix32=2^(32-s)*2^s).
{ rewrite<-N.pow_add_r. replace(32-s+s)with 32 by lia. reflexivity. }
unfold limb. rewrite N.pow_add_r,N.pow_1_r.
replace(a*2^s/(radix32^i*radix32))with(a/radix32^i/2^(32-s)).
2:{ rewrite N.Div0.div_div. rewrite B at 3. rewrite N.mul_assoc.
symmetry. apply YkyH;[apply N.pow_nonzero;lia|apply N.neq_mul_0;split;apply N.pow_nonzero;discriminate]. }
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
Lemma YkyJ a s:limb(a*2^s)0=(limb a 0*2^s)mod radix32.
Proof. unfold limb. rewrite N.pow_0_r,!N.div_1_r,N.Div0.mul_mod_idemp_l. reflexivity. Qed.
Lemma YkyK a i s:s<=32 ->N.land(N.lor(limb a(i+1)*2^s) (limb a i/2^(32-s))) (N.ones 32) =limb(a*2^s) (i+1).
Proof.
intros S. rewrite YkyI by exact S. rewrite N.land_ones,N.lor_comm,pack_lanes.
- rewrite N.add_comm. reflexivity.
- apply N.Div0.div_lt_upper_bound.
rewrite<-N.pow_add_r. replace(32-s+s)with 32 by lia. apply YkxP.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES.
  Definition YkyL(n s:N) :Prop:=n<4/\ 2^31<=n*2^s/\ n*2^s<2^32.
Theorem YkyM F(n:N) (L:0<n) (U:n<=3) : @spec_ok F(strlit "nlz32") (tracked(fun vs _=>vs=[ValWord(n2w n)])200(fun _ w v w'=>w'=w/\ exists s,v=ValWord(n2w s) /\ YkyL n s/\ 30<=s/\ s<=31)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil shift_decl eq_refl).
intros vs w kx kr Sh(->&Hx&Hr). clear Sh.
assert(n=1 \/n=2 \/n=3)by lia.
destruct H as[-> | [-> | ->]];unfold guestFn_nlz32;open_step.
all:repeat first[solve[apply Hx;unfold after in*;lia] |solve[match goal with X:_<>n2w 0|- _=>exfalso;apply X;vm_compute;reflexivity end] |solve[match goal with X:_=n2w 0|- _=>vm_compute in X;discriminate X end] |progress intros|progress values|match goal with|- match wordLang.word_sh ?o ?a ?k with _=>_ end=>let s:=eval vm_compute in(wordLang.word_sh o a k)in change(wordLang.word_sh o a k)with s;cbv iota end|open_step|match goal with|- _/\ _=>split end].
all:apply Hr;[unfold after;lia|split;[reflexivity|]].
all:first[exists 31;split;[vm_compute;reflexivity|unfold YkyL;repeat split;vm_compute;congruence] |exists 30;split;[vm_compute;reflexivity|unfold YkyL;repeat split;vm_compute;congruence]].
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4 Qjf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QdQB QdQQ.
Definition masked(x:word 64):=word_and x(word_and(n2w 4294967295) (word_1comp(n2w 0))).
Lemma YkyN(x:word 64)s:w2n x<radix32 ->s<=32 ->w2n(word_lsl x s)=w2n x*2^s.
Proof.
intros X S;rewrite<- (n2w_w2n x)at 1;rewrite word_lsl_n2w.
change(dimindex 64-1)with 63;destruct(N.ltb_spec 63 s);[lia|].
apply small_word. assert(2^s<=radix32)by(apply N.pow_le_mono_r;lia).
unfold radix32,wrap in*;nia.
Qed.
Lemma YkyO(x:word 64)s:w2n(word_lsr x s)=w2n x/2^s.
Proof.
rewrite word_lsr_n2w_div;apply small_word;pose proof(Ykh x).
eapply N.le_lt_trans;[|exact H];apply N.div_le_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(N.pow_nonzero 2 s ltac:(discriminate));nia.
Qed.
Lemma YkyP a i s(x y:word 64):w2n x=limb a(i+1) ->w2n y=limb a i ->s<=32 ->w2n(masked(word_or(word_lsl x s) (word_or(word_lsr y(32-s)) (n2w 0))))=limb(a*2^s) (i+1).
Proof.
intros X Y S;unfold masked;rewrite YkRY,<-YkyK by exact S.
unfold word_or;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite small_word by(apply(Yb4p _ _ 64 eq_refl);[exact(Ykh _)|exact(Ykh _)]).
rewrite YkyN,YkyO,X,Y,N.land_ones;[reflexivity|rewrite X;apply YkxP|exact S].
Qed.
Lemma YkyQ a s(x:word 64):w2n x=limb a 0 ->s<=32 ->w2n(masked(word_lsl x s))=limb(a*2^s)0.
Proof.
intros X S;unfold masked;rewrite YkRY,YkyJ,YkyN,X; [reflexivity|rewrite X;apply YkxP|exact S].
Qed.
Lemma YkyR a m s(x:word 64):0<m ->a<radix32^m ->w2n x=limb a(m-1) ->s<=32 ->w2n(word_lsr x(32-s))=limb(a*2^s)m.
Proof.
intros M A X S.
assert(Z:limb a m=0)by(unfold limb;rewrite N.div_small by exact A;reflexivity).
pose proof(YkyI a(m-1)s S)as E. replace(m-1+1)with m in E by lia.
rewrite E,Z,N.mul_0_l,N.add_0_l,YkyO,X,N.mod_small;[reflexivity|].
apply N.div_lt_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(YkxP a(m-1));pose proof(N.pow_nonzero 2(32-s)ltac:(discriminate));nia.
Qed.
Import QdQR.
Lemma YkyS d s:d<2^34 ->YkyL(limb d 1)s ->s<=31 ->d*2^s<radix32^2/\ 2^31<=limb(d*2^s)1.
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdQB QdQ5 QdQ4 QdQS Qa0h QdQ6.
Lemma YkyT(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n(x*y)%w=w2n x*w2n y.
Proof.
intros X Y;rewrite<-(n2w_w2n x)at 1;rewrite<-(n2w_w2n y)at 1;rewrite word_mul_n2w.
apply small_word;unfold radix32,wrap in*;nia.
Qed.
Definition joined(x y:word 64):=word_or(word_lsl x 32) (word_or y(n2w 0)).
Lemma digit_join(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n(joined x y)=w2n x*radix32+w2n y.
Proof.
intros X Y. unfold joined,word_or. change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite YkyN by(try assumption;lia).
rewrite N.lor_comm,pack_lanes by exact Y.
rewrite small_word by(unfold radix32,wrap in*;nia);unfold radix32;lia.
Qed.
Definition YkyU hi(x t v q r:word 64):=trial radix32 hi(w2n x) (w2n t) (w2n v) (w2n q) (w2n r).
Lemma YkyV(x y z t v:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->w2n t<radix32 ->w2n v<radix32 ->w2n z*radix32+w2n y<radix32*w2n t+w2n v ->w2n t<=w2n z ->YkyU(w2n z*radix32+w2n y)x t v(n2w 4294967295) (joined z y-n2w 4294967295*t)%w.
Proof.
intros X Y Z T V H G. unfold YkyU.
assert(P:w2n(n2w 4294967295:word 64)=radix32-1)by reflexivity.
assert(L:w2n(n2w 4294967295:word 64)<radix32)by reflexivity.
rewrite sub_value,digit_join,YkyT,P;try assumption.
- apply Ykwx;unfold radix32 in*;lia.
- rewrite YkyT,digit_join,P by assumption;unfold radix32 in*;lia.
Qed.
Lemma YkyW(x k q v:word 64):w2n x<radix32 ->w2n k<=w2n q ->w2n q<radix32 ->w2n v<radix32 ->let p:=(q*v)%w in let t:=(x-k-masked p)%w in let next:=(word_lsr p 32-word_asr t 32)%w in borrow radix32(w2n x) (w2n q*w2n v) (w2n k) (w2n(masked t)) (w2n next) /\ w2n next<=w2n q.
Proof.
intros X K Q V p t next;unfold masked at 1;rewrite YkRY,<-YkyT by assumption.
apply(Ykx4 x k p(masked p) (w2n q));try assumption.
- unfold p;rewrite YkyT by assumption;apply N.mul_le_mono_l;unfold radix32 in*;lia.
- apply YkRY.
Qed.
Lemma YkyX hi x t v q r:w2n x<radix32 ->w2n t<radix32 ->w2n v<radix32 ->YkyU hi x t v q r ->w2n r<radix32 ->w2n(joined r x)<w2n(q*v)%w ->YkyU hi x t v(q-n2w 1)%w(r+t)%w/\ w2n(q-n2w 1)%w=w2n q-1.
Proof.
intros X T V H R C. pose proof(proj1(proj2 H))as Q.
rewrite digit_join,YkyT in C by assumption.
destruct(Ykwz _ _ _ _ _ _ _ T R C H)as(P&Step).
assert(E:w2n(q-n2w 1)%w=w2n q-1)by(rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia).
split;[unfold YkyU;rewrite E,sum_value;[exact Step|unfold radix32,wrap in*;lia]|exact E].
Qed.
Definition YkyY hi(x t v q:word 64):=let y:=hi*radix32+w2n x in let d:=w2n t*radix32+w2n v in YYd y d 1(w2n q) (y-w2n q*d).
Lemma YkyZ hi x t v q r:w2n x<radix32 ->w2n v<radix32 ->YkyU hi x t v q r -> (radix32<=w2n r \/ (w2n r<radix32/\ w2n(q*v)%w<=w2n(joined r x))) ->YkyY hi x t v q.
Proof.
intros X V H C;apply(Ykx0 _ _ _ _ _ _ _ V H).
destruct C as[C|(R&C)];[left;exact C|right].
rewrite digit_join,YkyT in C by(try assumption;exact(proj1(proj2 H)));exact C.
Qed.
End QdQT.
Module QdQU.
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QdQB QdQE.
Lemma Ykya p w a i m x:i<m ->m<=17 ->YOn w p a(i+1)m ->w2n x=limb a i ->YOn(stored w(cell p i)x)p a i m.
Proof.
intros L H A X j J K;unfold cell;rewrite YkRW by lia.
destruct(N.eqb_spec i j)as[->|];[exact X|apply A;lia].
Qed.
Definition staged base w a d s i:=cleared base w a d 16/\ YOn w(area base 144) (d*2^s)i 2.
Lemma Ykyb base w a d s i x:i<2 ->staged base w a d s(i+1) ->w2n x=limb(d*2^s)i ->staged base(stored w(cell(area base 144)i)x)a d s i.
Proof.
intros I(((G&U&V)&Q)&T)X;split;[|apply Ykya;auto;lia].
split;[split;[exact G|split]|];intros j L B;rewrite Ykxf by(apply Ykxe;lia);auto.
Qed.
Definition Ykyc base w a d s m i:=staged base w a d s 0/\ YOn w(area base 0) (a*2^s)i(m+1).
Lemma Ykyd base w a d s m i x:i<=m ->m<=8 ->Ykyc base w a d s m(i+1) ->w2n x=limb(a*2^s)i ->Ykyc base(stored w(cell(area base 0)i)x)a d s m i.
Proof.
intros I M((((G&U&V)&Q)&T)&A)X;split;[|apply Ykya;auto;lia].
split;[split;[split;[exact G|split]|]|];intros j L B;rewrite Ykxf by(apply Ykxe;lia);auto.
Qed.
Lemma Ykye(p:word 64):cell p 0=p.
Proof. unfold cell;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Ykyf base w a d s m x:m<=8 ->staged base w a d s 0 ->w2n x=limb(a*2^s)m ->Ykyc base(stored w(cell(area base 0)m)x)a d s m m.
Proof.
intros M A X;apply Ykyd;try assumption;[lia|split;[exact A|intros j J K;lia]].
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdQB QdQE QdQF QdQR QdQA QdQS QdQU.
Definition Ykyg(n:N):spec:=tracked(fun vs _=>vs=[ValWord(n2w n)])200(fun _ w v w'=>w'=w/\ exists s,v=ValWord(n2w s) /\ YkyL n s/\ 30<=s/\ s<=31).
Definition Ykyh d:specs:=[(strlit "nlz32",Ykyg(limb d 1));(strlit "div64by32",tracked YkxL 4000 YkxM)].
Lemma Ykyi F d:1<=limb d 1<=3 ->@specs_ok F(Ykyh d).
Proof. intro P;apply specs_cons;[apply YkyM;lia|apply specs_cons;[apply YkxO|apply specs_nil]]. Qed.
Lemma Ykyj(x y:word 64)s:s<=32 ->wordLang.word_sh ast.Lsr x(w2n(n2w 32-n2w s:word 64)%w)=Some y ->y=word_lsr x(32-s).
Proof.
intros S E. rewrite sub_value in E by(rewrite !small_word by(unfold wrap;lia);lia).
rewrite !small_word in E by(unfold wrap;lia).
unfold wordLang.word_sh in E;replace(dimindex 64<=? 32-s)with false in E by(symmetry;apply N.leb_gt;change(32-s<64);lia).
rewrite Bool.andb_false_r in E;apply(f_equal(fun o=>match o with Some z=>z|None=>y end))in E;symmetry;exact E.
Qed.
Lemma Ykyk i:i<wrap ->(if word_cmp Lower(n2w 0:word 64) (n2w i)then n2w 1 else n2w 0:word 64)=n2w 0 ->i=0.
Proof.
intros L G;apply YzL in G;cbn[word_cmp]in G;rewrite YpC in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap in*;lia);lia.
Qed.
Ltac norm_shifts:=repeat match goal with|H:wordLang.word_sh ast.Lsl _(w2n(n2w ?s))=Some ?z|- _=>rewrite small_word in H by(unfold wrap;lia);apply YkRS in H;[subst z|lia] |H:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply Ykyj in H;[subst z|lia]end.
Lemma Ykyl a i s(x y:word 64):0<i ->w2n x=limb a i ->w2n y=limb a(i-1) ->s<=32 ->w2n(masked(word_or(word_lsl x s) (word_or(word_lsr y(32-s)) (n2w 0))))=limb(a*2^s)i.
Proof. intros I X Y S;pose proof(YkyP a(i-1)s x y);replace(i-1+1)with i in H by lia;auto. Qed.
Definition Ykym E top n(Inv:world->N->Prop) (l:env) (w:world)k:=exists i,i<=n/\ l=upd(strlit "i") (ValWord(n2w i))E/\ k+100*i<=top/\ Inv w(i+1).
Definition Ykyn:panLang.prog 64*panLang.prog 64:=ltac:(let p:=eval cbv[Yh body guestFn_divmnu]in(Yh guestFn_divmnu)in match p with context[Seq(While ?g(Seq ?a(Dec(strlit "ujn") ?sh ?x ?r))) ?t]=>exact(While g(Seq a(Dec(strlit "ujn")sh x r)),t)end).
Definition pair_env base m s j i top low:env:= [(strlit "vsec",ValWord low);(strlit "vtop",ValWord top); (strlit "s",ValWord(n2w s));(strlit "vn",ValWord(area base 144));(strlit "un",ValWord(area base 0)); (strlit "j",ValWord(n2w j));(strlit "i",ValWord i); (strlit "q",ValWord(area base 216));(strlit "r",ValWord(area base 352));(strlit "u",ValWord(area base 424)); (strlit "m",ValWord(n2w m));(strlit "v",ValWord(area base 560));(strlit "n",ValWord(n2w 2))].
Definition pair_ready base a d m s w:=2<=m/\ m<=8/\ a<radix32^m/\ 0<d/\ d<2^34/\ YkyL(limb d 1)s/\ 30<=s/\ s<=31/\ Ykyc base w a d s m 0.
Definition pair_loop a d:=forall base m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop),pair_ready base a d m s w ->k<=6000 -> (forall x,x<=YVI ->kx x) -> (forall v u x,x<=YVI ->wg u=wg w ->YOn u(area base 216) (a/d)0 8 ->kr v u x) ->goes(Ykyh d)38(fst Ykyn) (pair_env base m s(m-2+1) (n2w 0) (YjQ w(area base 144)1) (YjQ w(area base 144)0))w k kx(fun _ _=>kx) (fun l u x=>kept(Ykyh d)38(snd Ykyn)l u x kx(fun _ _=>kx) (fun _ _=>kx)kr)kr.
Lemma two_digits F a d:pair_loop a d ->two_case F a d.
Proof. intro Core.
destruct(N.le_gt_cases 1(limb d 1))as[L|L];[destruct(N.le_gt_cases(limb d 1)3)as[H|H]|].
2,3:intros ps body sh Decl s w vs kx kr M W Loc Shape((base&m&_&_&_&_&_&_&_&[(E&_)|(_&Top)])&_);[discriminate|lia].
apply(body_ok F(Ykyh d)40 _ _ _ _ _(Ykyi F d(conj L H))YkRe eq_refl).
intros vs w kx kr Sh((base&m&->&Cl&M&N&A&D&B&_)&Hx&Hr);clear Sh.
destruct Cl as((G&U&V)&Q).
unfold guestFn_divmnu,Ykyh,Ykyg,Ykxj;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
{ exfalso;apply First;reflexivity. }
clear First;lwalk;fin Hx.
{ change([ValWord(YjQ w(area base 560)1)]=[ValWord(n2w(limb d 1))]).
rewrite<-(V 1 ltac:(lia)eq_refl),n2w_w2n;reflexivity. }
rewrite G in H0,H1;injection H0 as<-;injection H1 as<-.
match goal with Y:_=w/\ exists s,_|- _=>destruct Y as(->&s&Eq&SC&SL&SU);injection Eq as ->end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye1(Ykym l 3000 1(fun z i=>wg z=wg w/\ staged base z a d s i)))end.
{ exists 1;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[reflexivity|]. split;[unfold cleared,Ykxg;auto|intros j J K;lia]. }
rename G into Global. intros l u k' (i&I&->&Cost&Gu&Inv);enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx.
norm_shifts. exists(i-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(i-1+1)with i by lia. apply Ykyb;[lia|exact Inv|].
destruct Inv as(((_&_&V0)&_)&_).
apply Ykyl;[lia|apply V0;lia|apply V0;lia|lia]. }
apply Ykyk in G;[subst i|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye1(Ykym l 5000(m-1) (fun z i=>wg z=wg w/\ Ykyc base z a d s m i)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(m-1+1)with m by lia.
match goal with|- Ykyc _(stored ?v _ _)_ _ _ _ _=>assert(Y:staged base v a d s 0)end.
{
pose proof(Ykyb base u a d s 0(masked(word_lsl(Ygw u(area base 560))s))eq_refl Inv)as Z.
rewrite Ykye in Z. apply Z. apply YkyQ;[|lia].
destruct Inv as(((_&_&V0)&_)&_);specialize(V0 0 ltac:(lia)eq_refl);unfold YjQ in V0;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in V0;exact V0. }
apply Ykyf;[exact M|exact Y|].
apply YkyR;[lia|exact A|destruct Y as(((_&UU&_)&_)&_);apply UU;lia|lia]. }
intros l' u' k'' (j&J&->&Cost'&Gu'&Inv');enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
exists(j-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu'|]. replace(j-1+1)with j by lia. apply Ykyd;[lia|exact M|exact Inv'|].
destruct Inv' as((((_&UU&_)&_)&_)&_).
apply Ykyl;[lia|apply UU;lia|apply UU;lia|lia]. }
apply Ykyk in G;[subst j|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
rewrite(span_word m 2)by lia.
match goal with|- goes _ _ _ _ ?state ?cost _ _ _ _=>refine(Core base m s state cost kx kr _ _ Hx _)end.
- unfold pair_ready;split;[exact N|split;[exact M|split;[exact A|split;[exact D|split;[exact B|split;[exact SC|split;[exact SL|split;[exact SU|]]]]]]]].
pose proof(Ykyd base u' a d s m 0(masked(word_lsl(Ygw u' (area base 424))s))ltac:(lia)M Inv')as Z.
rewrite Ykye in Z. apply Z;apply YkyQ;[|lia].
destruct Inv' as((((_&UU&_)&_)&_)&_);specialize(UU 0 ltac:(lia)eq_refl);unfold YjQ in UU;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in UU;exact UU.
- unfold after;lia.
- intros r z t Le Keep Ans. apply Hr;[exact Le|]. split.
+rewrite Keep;exact Gu'.
+exists(area base 216);eexists;split;[reflexivity|exact Ans].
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QdQB QdQE QdQH QdQ4 QdQV QdQS.
Definition value_at w p j:=w2n(YjQ w p j).
Definition pair_at w p j:=value_at w p(j+1)*radix32+value_at w p j.
Definition Ykyo base a d j(w:world):=YOn w(area base 144)d 0 2/\ YOn w(area base 0)a 0 j/\ YOn w(area base 216) (a/d)j 8/\ value_at w(area base 0)j<radix32/\ value_at w(area base 0) (j+1)<radix32/\ exists q,YYd a d(radix32^j)q(pair_at w(area base 0)j).
Lemma Ykyp d:d<radix32^2 ->d=limb d 1*radix32+limb d 0.
Proof.
intros D. pose proof(Ykxr d 0)as E. rewrite N.pow_0_r,N.div_1_r in E.
change(0+1)with 1 in E;rewrite(Ykxr d 1),N.div_small in E by exact D.
rewrite N.mul_0_r,N.add_0_r,N.mul_comm,N.add_comm in E;exact E.
Qed.
Lemma Ykyq base a d m s w:pair_ready base a d m s w ->Ykyo base(a*2^s) (d*2^s) (m-1)w.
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
split;[apply YkxP|split;[apply YkxP|]].
exists 0;apply Ykwq;[|].
all:assert(E:a*2^s/radix32^(m-1)=limb(a*2^s) (m-1+1)*radix32+limb(a*2^s) (m-1)).
all:try(rewrite(Ykyp _(N.lt_trans _ _ _ H(proj1(YkyS d s B SC SU))))at 1;unfold limb;rewrite N.pow_0_r,N.div_1_r,N.pow_1_r,N.Div0.div_div,N.pow_add_r,N.pow_1_r;reflexivity).
+rewrite<-E;exact H.
Qed.
Lemma Ykyr base a d j w w' q:Ykyo base a d(j+1)w ->YOn w' (area base 144)d 0 2 ->YOn w' (area base 0)a 0 j ->YOn w' (area base 216) (a/d) (j+1)8 ->value_at w' (area base 0)j<radix32 ->value_at w' (area base 0) (j+1)<radix32 ->value_at w' (area base 216)j=q ->YYd(pair_at w(area base 0) (j+1)*radix32+value_at w(area base 0)j)d 1 q(pair_at w' (area base 0)j) ->Ykyo base a d j w'.
Proof.
intros(_&U&_&_&_&p&P)V U' Q' X Y Z D.
unfold value_at in D. rewrite U in D by lia.
destruct(YkxQ _ _ _ _ _ _ _ P D)as(Next&Val).
split;[exact V|split;[exact U'|split;[|split;[exact X|split;[exact Y|eexists;exact Next]]]]].
intros i I J. destruct(N.eq_dec i j)as[->|];[rewrite Val;exact Z|apply Q';lia].
Qed.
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdQB QdQT QdQ5 QdQ4 QdQS.
Definition difference(x k q v:word 64):=(x-k-masked(q*v)%w)%w.
Definition Ykys x k q v:=masked(difference x k q v).
Definition Ykyt(x k q v:word 64):= (word_lsr(q*v)%w 32-word_asr(difference x k q v)32)%w.
Lemma Ykyu(x y z u v q:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->w2n u<radix32 ->w2n v<radix32 ->w2n q<radix32 ->YkyY(w2n z*radix32+w2n y)x v u q ->let a:=Ykys x(n2w 0)q u in let k:=Ykyt x(n2w 0)q u in let c:=Ykys y k q v in let h:=Ykyt y k q v in(z-h)%w=n2w 0/\ w2n a<radix32/\ w2n c<radix32/\ YYd((w2n z*radix32+w2n y)*radix32+w2n x) (w2n v*radix32+w2n u)1(w2n q) (w2n c*radix32+w2n a).
Proof.
intros X Y Z U V Q D a k c h.
destruct(YkyW x(n2w 0)q u X(N.le_0_l _)Q U)as[A K].
destruct(YkyW y k q v Y K Q V)as[C H].
destruct(Ykx1 radix32 _ _ _ _ _ _ _ _ _ _ eq_refl Z U V A C D)as[E R].
split;[|split;[exact(proj1 A)|split;[exact(proj1 C)|exact R]]].
change(w2n z=w2n h)in E. apply word_eq_w2n in E. rewrite E. word_ring.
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdQB QdQE QdQV QdQQ.
Definition finish_state name E q(w0:world)x m0 n top(l:env) (w:world)k:=exists i,m0<=i/\ i<=n/\ l=upd name(ValWord(n2w i))E/\ k+100*(n-i)<=top/\ wg w=wg w0/\ YOn w q x 0 8.
Lemma finish_division base a d m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop)i t v:2<=m ->m<=8 ->0<d ->a<radix32^m ->radix32<=d ->YOn w(area base 216) (a*2^s/(d*2^s))0 8 ->k<=17*round_price+8000 -> (forall x,x<=YVI ->kx x) -> (forall r u x,x<=YVI ->wg u=wg w ->YOn u(area base 216) (a/d)0 8 ->kr r u x) ->kept(Ykyh d)38(snd Ykyn) (pair_env base m s 0 i t v)w k kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros M U D A R Q K Hx Hr. rewrite YkyH in Q by(try apply N.pow_nonzero;lia).
unfold Ykyh,pair_env,Ykyn;cbn[snd]. lwalk;fin Hx.
rewrite span_word by lia.
match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(Ye1(finish_state(strlit "j")e(area base 216)w(a/d) (m-1)m(17*round_price+9000)))end.
{ exists(m-2+1);split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l u k' (j&L&J&->&Cost&Gw&Qw);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw|]]]]].
intros z Z Y;rewrite YkRW by lia;destruct(N.eqb_spec j z);[subst z|apply Qw;lia].
assert(E:a/d<radix32^j).
{ apply N.div_lt_upper_bound;[lia|]. apply N.lt_le_trans with(m:=radix32^m);[exact A|].
apply N.le_trans with(m:=radix32^(N.succ j));[apply N.pow_le_mono_r;[discriminate|lia]|].
rewrite N.pow_succ_r';apply N.mul_le_mono_r;exact R. }
unfold limb;rewrite N.div_small by exact E;reflexivity. }
clear G;lwalk;fin Hx.
match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(Ye1(finish_state(strlit "i")e(area base 216)w(a/d)0 2(17*round_price+11000)))end.
{ exists 0;split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l' u' k'' (j'&L'&J'&->&Cost'&Gw'&Qw');enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j'+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw'|]]]]].
intros z Z Y. rewrite(Ykxf u' (area base 352)j' _(area base 216)z)by(apply Ykxe;lia). apply Qw';lia. }
clear G;lwalk;fin Hx;apply Hr;[unfold YVI,after;lia|exact Gw'|exact Qw'].
Qed.
End QdQY.
Module QdQZ.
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdQB QdQE QdQF QdQV QdQW QdQY.
Definition round_body:=match fst Ykyn with While _ p=>p|_=>Skip end.
Definition rounds base a d m s w0(l:env) (w:world)k:=exists j i,j<m/\ wg w=wg w0/\ l=pair_env base m s j i(YjQ w(area base 144)1) (YjQ w(area base 144)0) /\ Ykyo base(a*2^s) (d*2^s)j w/\ k+round_price*j<=17*round_price+7900.
Definition one_pair a d:=forall base m s w0 j i w k(kx:N->Prop) (kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop),pair_ready base a d m s w0 ->0<j ->j<m ->wg w=wg w0 ->Ykyo base(a*2^s) (d*2^s)j w ->k+round_price*j<=17*round_price+7900 -> (forall x,x<=YVI ->kx x) ->kept(Ykyh d)37 round_body(pair_env base m s j i(YjQ w(area base 144)1) (YjQ w(area base 144)0))w(after k 4)kx kb(rounds base a d m s w0)kr.
Lemma all_pairs a d:one_pair a d ->pair_loop a d.
Proof.
intros Step base m s w k kx kr Ready K Hx Hr.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
unfold Ykyn;cbn[fst snd].
apply(Ye1(rounds base a d m s w)).
{ exists(m-2+1),(n2w 0);split;[lia|split;[reflexivity|split;[reflexivity|split]]].
- replace(m-2+1)with(m-1)by lia;exact(Ykyq _ _ _ _ _ _ Ready).
- unfold round_price;lia. }
intros l u k' (j&i&J&Gu&->&Win&Pay).
apply kept_turn;[change(kx(after k' 4));fin Hx|unfold pair_env;reduce;split;intro G].
- apply more_left in G;[|unfold wrap;lia].
apply(Step base m s w j i u k' kx);assumption.
- apply Ykyk in G;[subst j|unfold wrap;lia].
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as(_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;change(2^31<=0)in L;lia. }
destruct Win as(_&_&Q&_).
refine(finish_division base a d m s u(after k' 4)kx kr i(YjQ u(area base 144)1) (YjQ u(area base 144)0)N M D A R Q _ Hx _).
+unfold after;lia.
+intros r z t Le Keep Ans;apply Hr;[exact Le|rewrite Keep;exact Gu|exact Ans].
Qed.
Theorem two_from_round F a d:one_pair a d ->two_case F a d.
Proof. intro S;apply two_digits,all_pairs;exact S. Qed.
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QdQB QdQT QdQ4 QdQE QdQW QdQX.
Definition Ykyv w p i x:=stored w(cell p i)x.
Definition Ykyw base w j a c q:=let un:=area base 0 in let qp:=area base 216 in Ykyv(Ykyv(Ykyv(Ykyv w un j a)un(j+1)c)qp j q)un(j+2) (n2w 0).
Lemma Ykyx w p i j c:i<=16 ->j<=16 ->YjQ(Ykyv w p i c)p j=if i=?j then c else YjQ w p j.
Proof. exact(YkRW w p i j c). Qed.
Lemma Ykyy w base x y i j c:x+8*i<1024 ->y+8*j<1024 ->x+8*i<>y+8*j ->YjQ(Ykyv w(area base x)i c) (area base y)j=YjQ w(area base y)j.
Proof. intros;apply Ykxf;apply Ykxe;assumption. Qed.
Lemma Ykyz base a d j w(lo hi q:word 64):j<8 ->Ykyo base a d(j+1)w ->w2n lo<radix32 ->w2n hi<radix32 ->YYd(pair_at w(area base 0) (j+1)*radix32+value_at w(area base 0)j)d 1(w2n q) (w2n hi*radix32+w2n lo) ->Ykyo base a d j(Ykyw base w j lo hi q).
Proof.
intros J Win L H D.
assert(E:forall i k,i<>k -> (i=?k)=false)by(intros;apply N.eqb_neq;assumption).
pose proof Win as(V&U&Q&_).
assert(A:value_at(Ykyw base w j lo hi q) (area base 0)j=w2n lo).
{ unfold Ykyw,value_at. rewrite Ykyx by lia.
rewrite E,Ykyy by lia.
rewrite !Ykyx by lia. rewrite E,N.eqb_refl by lia;reflexivity. }
assert(C:value_at(Ykyw base w j lo hi q) (area base 0) (j+1)=w2n hi).
{ unfold Ykyw,value_at. rewrite Ykyx by lia.
rewrite E,Ykyy by lia.
rewrite Ykyx,N.eqb_refl by lia;reflexivity. }
apply(Ykyr _ _ _ _ _ _(w2n q)Win).
- intros i I Y;unfold Ykyw;rewrite !Ykyy by lia;apply V;lia.
- intros i I Y;unfold Ykyw. rewrite Ykyx by lia.
rewrite E,Ykyy by lia.
rewrite !Ykyx by lia. repeat rewrite E by lia. apply U;lia.
- intros i I Y;unfold Ykyw;rewrite Ykyy,Ykyx by lia.
rewrite E,!Ykyy by lia;apply Q;lia.
- rewrite A;exact L.
- rewrite C;exact H.
- unfold Ykyw,value_at;rewrite Ykyy,Ykyx,N.eqb_refl by lia;reflexivity.
- unfold pair_at at 2;rewrite C,A;exact D.
Qed.
Lemma Ykz0 base a d j w(q:word 64):j<8 ->d<radix32^2 ->Ykyo base a d(j+1)w ->let un:=area base 0 in let vn:=area base 144 in let x:=YjQ w un j in let y:=YjQ w un(j+1)in let z:=YjQ w un(j+1+1)in let u:=YjQ w vn 0 in let v:=YjQ w vn 1 in w2n q<radix32 ->YkyY(pair_at w un(j+1))x v u q ->let a0:=Ykys x(n2w 0)q u in let k:=Ykyt x(n2w 0)q u in let c:=Ykys y k q v in let h:=Ykyt y k q v in(z-h)%w=n2w 0/\ Ykyo base a d j(Ykyw base w j a0 c q) /\ YjQ(Ykyw base w j a0 c q)vn 0=u/\ YjQ(Ykyw base w j a0 c q)vn 1=v.
Proof.
intros J B Win un vn x y z u v Q E a0 k c h.
pose proof Win as(V&U&_&Y&Z&_).
assert(X:w2n x<radix32)by(unfold x,un;rewrite U by lia;apply YkxP).
assert(A:w2n u=limb d 0)by(apply V;lia).
assert(C:w2n v=limb d 1)by(apply V;lia).
destruct(Ykyu x y z u v q X Y Z ltac:(rewrite A;apply YkxP)ltac:(rewrite C;apply YkxP)Q E)as(T&L&H&D).
split;[exact T|]. split.
- apply Ykyz;[exact J|exact Win|exact L|exact H|].
rewrite A,C,<-Ykyp in D by exact B;exact D.
- unfold Ykyw,vn;split;rewrite !Ykyy by lia;reflexivity.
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdQB QdQT QdQ5 QdQS QdQE QdQW QdQV QdQZ QdQA.
Definition estimating E w0 hi x top low bound(l:env) (w:world)k:=exists q r g,w=w0/\ YkyU hi x top low q r/\ (g=false ->YkyY hi x top low q) /\ l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\ k+60*(w2n q+(if g then 1 else 0))<=bound.
Lemma ixs j: (n2w j+n2w 2:word 64)%w=n2w(j+1+1) /\ (n2w j+n2w 2-n2w 1:word 64)%w=n2w(j+1) /\ (n2w j+n2w 2-n2w 2:word 64)%w=n2w j.
Proof.
rewrite<-!word_add_n2w. replace(n2w 2:word 64)with(n2w 1+n2w 1:word 64)%w by reflexivity.
repeat split;word_ring.
Qed.
Definition after_trial:panLang.prog 64:=ltac:(let p:=eval cbv[round_body Ykyn fst]in round_body in match p with context[Dec(strlit "k") ?sh ?x ?r]=>exact(Dec(strlit "k")sh x r)end).
Definition estimated_env base m s h i w q r:env:= [(strlit "again",ValWord(n2w 0));(strlit "rhat",ValWord r); (strlit "qhat",ValWord q);(strlit "ujn2",ValWord(YjQ w(area base 0)h)); (strlit "ujn1",ValWord(YjQ w(area base 0) (h+1))); (strlit "ujn",ValWord(YjQ w(area base 0) (h+1+1)))]++pair_env base m s h i(YjQ w(area base 144)1) (YjQ w(area base 144)0).
Definition discard_trial l:=drop_name(strlit "ujn") (drop_name(strlit "ujn1") (drop_name(strlit "ujn2") (drop_name(strlit "qhat") (drop_name(strlit "rhat") (drop_name(strlit "again")l))))).
Definition after_estimate a d:=forall base m s w0 h i w k(kx:N->Prop) (kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop)q r cost,pair_ready base a d m s w0 ->h+1<m ->wg w=wg w0 ->Ykyo base(a*2^s) (d*2^s) (h+1)w ->k+round_price*(h+1)<=17*round_price+7900 -> (forall x,x<=YVI ->kx x) ->cost<=k+257698043000 ->w2n q<radix32 ->YkyY(pair_at w(area base 0) (h+1)) (YjQ w(area base 0)h) (YjQ w(area base 144)1) (YjQ w(area base 144)0)q ->kept(Ykyh d)37 after_trial(estimated_env base m s h i w q r)w(after cost 4)kx kb(fun l=>rounds base a d m s w0(discard_trial l))kr.
Theorem one_exact a d:after_estimate a d ->one_pair a d.
Proof. intro Finish.
intros base m s w0 j i w k kx kb kr Ready P J Gw Win Pay Hx.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(YkyS d s B SC SU)as(Bound&Top).
assert(Room:k+round_price<=17*round_price+7900)by(unfold round_price in*;lia).
assert(Hx':forall x,x<=k+round_price ->kx x)by(intros;apply Hx;unfold YVI,round_price in*;lia).
remember(j-1)as h. assert(j=h+1)by lia;subst j;clear Heqh.
pose proof Win as(V&U&_&Y&Z&p&R).
set(x:=YjQ w(area base 0)h).
set(y:=YjQ w(area base 0) (h+1)).
set(z:=YjQ w(area base 0) (h+1+1)).
set(t:=YjQ w(area base 144)1).
set(v:=YjQ w(area base 144)0).
change(w2n y<radix32)in Y. change(w2n z<radix32)in Z.
assert(X:w2n x<radix32)by(unfold x;rewrite U by lia;apply YkxP).
assert(T:w2n t<radix32)by(unfold t;rewrite V by lia;apply YkxP).
assert(VV:w2n v<radix32)by(unfold v;rewrite V by lia;apply YkxP).
assert(Hi:w2n z*radix32+w2n y<radix32*w2n t+w2n v).
{ unfold t,v;rewrite !V by lia. rewrite(N.mul_comm radix32),<-Ykyp by exact Bound. exact(proj1 R). }
destruct(ixs h)as(Ix&Iy&Iz).
unfold round_body,Ykyn,Ykyh,pair_env;cbn[fst].
lwalk;try solve[apply Hx';unfold after,round_price;lia].
all:replace(h+1-1)with h in*by lia;rewrite ?Ix,?Iy,?Iz in*;fold x y z t v in H2|- *.
2,3:apply YzL in H2;cbn[word_cmp]in H2;rewrite YpC in H2;apply Bool.negb_false_iff,N.ltb_lt in H2.
2:{ exists z,y,t;split;[reflexivity|exact(conj H2(conj Y T))]. }
1:apply YsW in H2;cbn[word_cmp]in H2;rewrite YpC in H2;apply Bool.negb_true_iff,N.ltb_ge in H2;fold z in Sh;apply YkRS in Sh;[subst w1|reflexivity].
2:match goal with H:YkxM _ _ _ _|- _=>destruct H as(u1&u2&u3&q0&r0&Eq&Ret&->&QR);injection Eq as<- <- <-;injection Ret as E;try rewrite E end.
all:match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(Ye1(estimating e w(pair_at w(area base 0) (h+1))x t v(k+257698043000)))end.
1:{ exists(n2w 4294967295),(joined z y-n2w 4294967295*t)%w,true.
split;[reflexivity|split;[exact(YkyV x y z t v X Y Z T VV Hi H2)|]].
split;[discriminate|split;[reflexivity|]].
change(w2n(n2w 4294967295:word 64))with 4294967295;unfold after;lia. }
2:{ assert(QR':YkyU(pair_at w(area base 0) (h+1))x t v q0 r0).
{ apply Ykwy;[exact T|exact X| |exact QR]. change(w2n z*radix32+w2n y<radix32*w2n t).
change(w2n z<w2n t)in H2;unfold radix32 in*;lia. }
exists q0,r0,true;split;[reflexivity|split;[exact QR'|split;[discriminate|split;[reflexivity|]]]].
pose proof(proj1(proj2 QR'))as Q;unfold radix32 in Q;unfold after;lia. }
all:intros env1 wm1 cost1(q&r&g&->&Tr&End&->&Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
1-6:repeat match goal with|E:wordLang.word_sh ast.Lsl _ _=Some ?o|- _=>apply YkRS in E;[subst o|reflexivity] |E:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply YsW in E;cbn[word_cmp]in E;rewrite YpC in E;apply N.ltb_lt in E|E:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YzL in E;cbn[word_cmp]in E;rewrite YpC in E;apply N.ltb_ge in E end.
1,4:lazymatch goal with C:w2n _<w2n(?q*_)%w,R0:w2n ?r<w2n(n2w 4294967296) |- _=>destruct(YkyX _ _ _ _ _ _ X T VV Tr R0 C)as(Tr'&Drop);assert(Nq:w2n q<>0)by(intro Eq;rewrite YkyT,Eq,N.mul_0_l in C by(try exact VV;exact(proj1(proj2 Tr)));lia);exists(q-n2w 1)%w,(r+t)%w,true;split;[reflexivity|split;[exact Tr'|split;[discriminate|split;[reflexivity|rewrite Drop;unfold after;lia]]]]end.
1-4:match goal with T0:YkyU _ _ _ _ ?q ?r|- _=>exists q,r,false end;split;[reflexivity|split;[exact Tr|split;[|split;[reflexivity|unfold after;lia]]]].
1-4:intros _;apply(YkyZ _ _ _ _ _ _ X VV Tr);first[left;assumption|right;split;assumption].
all:destruct g;[discriminate G|specialize(End eq_refl)].
all:refine(Finish base m s w0 h i w k kx _ kr q r cost1 Ready J Gw Win Pay Hx _(proj1(proj2 Tr))End);lia.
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QDY QES QdQS QdQE QdQX QdQV QdQa QdQb.
Definition borrow_env base m s h w q r i b:env:= (strlit "k",ValWord b)::estimated_env base m s h(n2w i)w q r.
Definition borrow_loop base m s h w q r k(l:env) (u:world)cost:=let un:=area base 0 in let vn:=area base 144 in let x:=YjQ w un h in let y:=YjQ w un(h+1)in let v:=YjQ w vn 0 in let t:=YjQ w vn 1 in let low:=Ykys x(n2w 0)q v in let b1:=Ykyt x(n2w 0)q v in let high:=Ykys y b1 q t in let b2:=Ykyt y b1 q t in let w1:=Ykyv w un h low in let w2:=Ykyv w1 un(h+1)high in(l=borrow_env base m s h w q r 0(n2w 0) /\ u=w/\ cost<=k+257698043100) \/ (l=borrow_env base m s h w q r 1 b1/\ u=w1/\ cost<=k+257698043300) \/ (l=borrow_env base m s h w q r 2 b2/\ u=w2/\ cost<=k+257698043500).
Theorem after_correct a d:after_estimate a d.
Proof.
intros base m s w0 h i w k kx kb kr q r cost Ready J Gw Win Pay Hx C Q End.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(YkyS d s B SC SU)as(Bound&Top).
assert(Room:k+round_price<=17*round_price+7900)by(unfold round_price in*;lia).
assert(Hx':forall x,x<=k+round_price ->kx x)by(intros;apply Hx;unfold YVI,round_price in*;lia).
unfold after_trial,estimated_env,pair_env,discard_trial;cbn[List.app].
lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
apply(Ye1(borrow_loop base m s h w q r k)).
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
pose(low:=Ykys(YjQ w(area base 0)h) (n2w 0)q(YjQ w(area base 144)0)).
pose proof(Ykyx w(area base 0)h(h+1)low ltac:(lia)ltac:(lia))as R1.
rewrite(proj2(N.eqb_neq h(h+1))ltac:(lia))in R1.
pose proof(Ykyy w base 0 144 h 1 low ltac:(lia)ltac:(lia)ltac:(lia))as R2.
unfold YjQ in R1,R2;unfold low in R1,R2;rewrite R1,R2.
right;right;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- pose proof(Ykz0 base(a*2^s) (d*2^s)h w q ltac:(lia)Bound Win Q End)as Post.
cbv zeta in Post;destruct Post as(TT&Win'&V0&V1).
lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
+rewrite TT in H;exfalso;apply H;reflexivity.
+rewrite TT,word_add_n2w.
exists h,(n2w 2);split;[lia|split;[exact Gw|split]].
*match type of V0 with YjQ ?u _ _=_=>transitivity(pair_env base m s h(n2w 2) (YjQ u(area base 144)1) (YjQ u(area base 144)0))end;[rewrite V0,V1;reflexivity|reflexivity].
*split;[exact Win'|unfold after,round_price in*;lia].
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY Qs5 QBG QB4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdQP QdQc QdQb QdQZ.
Theorem sharp_blob_price F: @Yb9 F YE(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Proof. apply blob_from_two. intros a d _ _ _. apply two_from_round,one_exact,after_correct. Qed.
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4 QDY QES QdJ8 QdIm QbQ Qa4y Qmj QyA Qa0B QtV QJ Qi2 QrO QaHG Qbf Qpn QdJ7 QdJe QdJN.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJf QcL Qgf QdQd.
  Definition blob_price:N:=6000000000000100.
Definition Ykz1:=List.fold_left YkOG(List.map strlit["calculate_excess_blob_gas";"validate_header"]) (YkYo|+ (strlit "calculate_blob_gas_price",blob_price)).
Local Transparent Yi guestAst.
Lemma Ykz2:Yk4(strlit "calculate_blob_gas_price") [(strlit "excess_blob_gas",One)] (Yh guestFn_calculate_blob_gas_price)quad.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Lemma Ykz3 F:@Yds F(YaN Ykz1).
Proof. unfold Ykz1;apply YkOJ;exact(YlM _ _ _ _ _ _(YkYp F)Ykz2(@sharp_blob_price F)). Qed.
Definition Ykz4:N:=10883585092138164305554.
Example blob_header_checked:YaN Ykz1(strlit "validate_header")=Some Ykz4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ykz1.
Definition Ykz5 f:=if bool_decide(f=strlit "validate_header")then Some Ykz4 else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else Yc3B f.
Definition Ykz6 vh si ph eb f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else Ykz5 f.
Definition Ykz7 f:=if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))then Some(0,[f])else option_map Y2S(Ykz5 f).
Definition Ykz8 vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else Yan1 si ph eb f.
  Definition Ykz9:N:=8514195507562038337002448.
Example blob_attempt_structure:fine_open_quote Ykz7(Yh guestFn_run_attempt)=Some(Ykz9,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ykz5.
Lemma YkzA vh si ph eb f:YUz(Ykz8 vh si ph eb) (Ykz7 f) (Ykz6 vh si ph eb f).
Proof.
unfold Ykz7,Ykz6;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yamm;intros t[= <-];unfold open_value,Ykz8,Yan1;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem YkzB vh si ph eb:Ydp(Ykz6 vh si ph eb) (Yh guestFn_run_attempt)=Some(Ykz9+vh+si+ph+eb).
Proof.
pose proof(Yamr _ _ _(YkzA vh si ph eb)_ _ blob_attempt_structure)as Eq.
rewrite Eq;change(Some(Ykz9+(si+(ph+(vh+(eb+0)))))=Some(Ykz9+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent Ykz5.
Lemma YkzC F:@Yds F Ykz5.
Proof.
intros f args p sh n D;unfold Ykz5;destruct(bool_decide(f=strlit "validate_header"))eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-];exact(Ykz3 F _ _ _ _ _ D blob_header_checked). }
destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(headers_work F)as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact(database_work F). }
exact(Yc3C _ _ _ _ _ D).
Qed.
Local Opaque Ykz5 Ykz9.
Theorem YkzD {F} root(start:state 64 F)vh si ph eb:YbY root start YAy vh ->YbY root start(Yh guestFn_state_init)si ->YbY root start(Yh guestFn_payload_header)ph ->YbY root start(Yh guestFn_execute_block)eb ->YbY root start(Yh guestFn_run_attempt) (Ykz9+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(YMW root start _(Ykz6 vh si ph eb)_ _ _(YSz _) (YkzB vh si ph eb)).
intros f ps p sh n D;unfold Ykz6;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
intros Price;apply Ydz;exact(YkzC _ _ _ _ _ _ D Price).
Qed.
Theorem YkzE vh:Yjy YAy vh ->phase_ok Attempt(Ykz9+vh).
Proof. intro V;refine(Ybk _ _ _(Yad _ _ Ygd V));intros input ctxt s0 k(_&Vh);cbv zeta;intros a b c A B C;exact(YkzD _ _ vh a b c Vh A B C). Qed.
End QdQe.
Module QdQf.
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
Import QfA.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q6R Q75 QWJ Qa6 Qgn QfR QtJ QbL Q9A Qmz Qbw QaS Qcv.
Definition YTZ(gs:fmap varname(v 64)):N:=match FLOOKUP gs(strlit "heap_ptr")with|Some(Val(panSem.Word p))=>if w2n p<=?w2n Yy then w2n Yy-w2n p else w2n Yy+400|_=>w2n Yy+400 end.
Theorem YkzF {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yz1,s)=(Some(panSem.Return ret),t) ->YTZ(globals t)+400<=YTZ(globals s).
Proof.
intros C E.
destruct(Yhc _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path&R&_&Bind).
destruct(Ysl _ _ _ _ _ Path _ _ Bind)as(last&End&Mem);rewrite E in End;injection End as<-.
pose proof(YbDX _ _ _ _ _ Path C ltac:(vm_compute;reflexivity))as Same.
pose proof(eq_trans(YlT _ _ _ _ R)C)as Ca.
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
change(extra.OPT_MMAP(eval a) [Const(n2w 400)])with(Some[ValWord(n2w 400:word 64)])in Bind;cbn beta iota in Bind.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Bind].
destruct(clock a=?0)eqn:Tick;[discriminate Bind|];rewrite fix_clock_evaluate in Bind.
destruct(evaluate(b,_))as[[r|]mid]eqn:Call;[destruct r|];try discriminate Bind.
destruct(_&&_)%bool eqn:Sh;[|discriminate Bind].
destruct(evaluate(YRj,_))as[r last]eqn:Tail;injection Bind as -> <-.
rewrite Ca in L.
destruct(Yeb _ _ _ _ _ _ _ _ Yez L)as(n&Eq&Arg& ->).
injection Eq as<-.
destruct(YdX(set_locals ls(dec_clock a))mid(n2w 400)_ Ca Arg Call)as(p&Hp&Room&Upper&_&_&G).
assert(A:YaK(w2n(Yab p(n2w 400))) (globals mid)).
{ exists(Yab p(n2w 400));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|exact Upper]]. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in Tail end.
assert(C1:code first=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)Ca).
destruct(Yh2 YRj first last _ ret C1 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)A Tail)as(h&Ptr&Grow&Hi).
unfold YTZ;unfold heap_key in Same.
change(FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord p))in Hp.
rewrite(f_equal snd Mem:globals t=globals last),Ptr,<-Same,Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Hi).
change(w2n(n2w 400:word 64))with 400 in Room.
destruct(w2n p<=?w2n Yy)eqn:Le;[apply N.leb_le in Le;specialize(Room Le)|];lia.
Qed.
Definition decoder:=Yh guestFn_decode_transaction.
Definition wrapper_call:=match decoder with Dec _ _ _(Dec _ _ _(Seq c _))=>c|_=>Skip end.
Local Lemma YkzG {F} (s t:state 64 F) :code s=Yi ->evaluate(wrapper_call,s)=(None,t) ->exists ret,FLOOKUP(locals t)(strlit "tx")=Some ret/\YTZ(globals t)+400<=YTZ(globals s).
Proof.
intros C E;unfold wrapper_call,decoder,Yh,guestFn_decode_transaction in E;cbn[body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
assert(D:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(Yz1,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D L)as ->.
destruct(evaluate(Yz1,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;try destruct r;try discriminate E.
- destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-.
exists v;split;[cbn[set_kvar set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(YkzF(set_locals ls(dec_clock s))z v C Call)].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_&&_)%bool in E;[|discriminate E];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(eval _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;discriminate E.
Qed.
Import Qa4.
Local Lemma YkzH {F} dst tag key h f args: @Yai3 F h -> @Yai3 F(Call(Some(Some dst,Some(tag,(key,h))))f args).
Proof.
intros IH st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
- destruct dst;destruct(negb _)in E;[injection E as<- _;exact I|];destruct(is_valid_value _ _ _ _)in E;injection E as<- _;exact I.
- destruct(bool_decide _)in E;[|injection E as<- _;exact I];destruct(FLOOKUP _ _)in E;[|injection E as<- _;exact I].
destruct(_&&_)%bool in E;[exact(IH _ _ _ E)|injection E as<- _;exact I].
Qed.
Local Lemma YkzI {F} id e:@Yai3 F(Raise id e).
Proof. intros a b r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _)in E;[destruct(eval _ _)in E;[destruct(_&&_)%bool in E|]|];injection E as<- _;exact I. Qed.
Theorem YkzJ {F}(s t:state 64 F)ret:code s=Yi ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->YTZ(globals t)+400<=YTZ(globals s).
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(y&z&_&B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(st0:=st)in*end.
change(evaluate(Seq wrapper_call(panLang.Return(Var Local(strlit "tx"))),st0)=(Some(panSem.Return ret),z))in B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(wrapper_call,st0))as[[r|]v]eqn:Call.
{ injection B as ->_;assert(H:@Yai3 F wrapper_call)by(apply YkzH;apply YkzI);exact(False_rect _(H st0 v _ Call)). }
rename B into Tail.
destruct(YkzG st0 v M Call)as(rv&Assigned&Growth).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Assigned in Tail;destruct(_<=? _)in Tail;[injection Tail as -> <-|discriminate Tail].
exact Growth.
Qed.
End QdQf.
Module QdQg.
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
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QdQf QaS Qni Qa4y Qbt QdJf Qap.
Lemma YkzK gs:YTZ gs<=w2n Yy+400.
Proof.
unfold YTZ;destruct(FLOOKUP _ _)as[[[p]| |]|];try lia;destruct(_<=?_);lia.
Qed.
Lemma YkzL gs gs':YTZ gs<w2n Yy+400 -> (forall low,YaK low gs ->YaK low gs') ->YTZ gs'<=YTZ gs.
Proof.
unfold YTZ;destruct(FLOOKUP gs _)as[[[p]| |]|]eqn:H;try lia.
destruct(w2n p<=?w2n Yy)eqn:Le;[apply N.leb_le in Le|lia].
intros _ Keep;destruct(Keep(w2n p) (ex_intro _ p(conj H(conj(N.le_refl _)Le))))as(h&P&L&U).
rewrite P;cbn[ValWord];rewrite(proj2(N.leb_le _ _)U);lia.
Qed.
Definition row_tail:=match snd YamX with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma YkzM {F}(s t:state 64 F)res: (res=None \/res=Some panSem.Continue) ->code s=Yi ->evaluate(snd YamX,s)=(res,t) ->YTZ(globals t)+400<=YTZ(globals s).
Proof.
intros Resume C E.
unfold YamX,YAy,Yh,guestFn_is_valid_versioned_hashes in E;cbn[body snd]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|destruct Resume as[->| ->];discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|destruct Resume as[->| ->];discriminate E];destruct(clock s=?0)eqn:Tick;[destruct Resume as[->| ->];discriminate E|].
rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try solve[destruct Resume as[->| ->];discriminate E].
destruct(_&&_)%bool in E;[|destruct Resume as[->| ->];discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[r last]eqn:Body end.
injection E as -> <-.
assert(D:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decoder,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(YkzJ(set_locals ls(dec_clock s))z _ C R)as Grow.
change(YTZ(globals z)+400<=YTZ(globals s))in Grow.
change(YTZ(globals last)+400<=YTZ(globals s)).
assert(Kept:YTZ(globals last)<=YTZ(globals z)).
{ apply YkzL;[pose proof(YkzK(globals s));lia|].
intros low Old.
lazymatch type of Body with evaluate(_,?st)=_=>set(first:=st)in Body end.
assert(C1:code first=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R)C).
exact(YNV row_tail first last low res C1 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Old Body ltac:(destruct Resume as[->| ->];exact I)). }
lia.
Qed.
Definition decoder_rows:N:=7381977.
Definition YkzN:=While(fst YamX) (snd YamX).
Theorem YkzO F:@Yb9 F YE YkzN(YE YkzN+(YE YkzN+YkYt)*decoder_rows).
Proof.
intros s r t k M E Good Work.
set(rank:=fun u:state 64 F=>1+YTZ(globals u)/400).
assert(B:k<=YE YkzN+(YE YkzN+YkYt)*rank s).
{ unfold YkzN.
eapply(Yn7 YE(fst YamX) (snd YamX) (fun st j=>mapped st/\j=rank st)YkYt); [|exact(conj M eq_refl)|exact E|exact Good|exact Work].
intros st j w res u(Map& ->)G Nz Tick Step NT.
split;[intros h;exact(YkYv F(dec_clock st)res u h Map Step NT)|].
unfold rank;destruct res as[exit|];[destruct exit|];try lia.
all:exists(rank u);split.
1,3:match type of Step with _=(?kind,_)=>pose proof(YkzM(dec_clock st)u kind ltac:(first[left;reflexivity|right;reflexivity]) (proj1 Map)Step)as Growth end;change(YTZ(globals u)+400<=YTZ(globals st))in Growth;unfold rank;lia.
all:exact(conj(YI _(dec_clock st)_ _ Step Map)eq_refl). }
eapply N.le_trans;[exact B|apply N.add_le_mono_l,N.mul_le_mono_l].
unfold rank,decoder_rows;pose proof(YkzK(globals s))as U;change(w2n Yy)with 2952790016 in U;lia.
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
Import QaR Qe9 QbZ Qap QT QN Qbt QdY Qs5 QBG QB4 QDY QES QdJ8 QdJA QdIm Qa4y Qmj QyA Qa0B QtV QJ Qi2 QrO QaHG Qbf QdJ7 QdJe QdJN.
Open Scope N_scope.
Open Scope hol_string_scope.
Import QdJf QdQg.
Definition YkzP(g:exp 64)(b:prog 64):=Some((YE(While g b)+YkYt)*decoder_rows).
Definition YkzQ:N:=20339536947229909112476646587150.
Example heap_versioned_checked:normal_quote_using YkzP(fun _=>None)YAy=Some YkzQ.
Proof. vm_compute;reflexivity. Qed.
Theorem YkzR F:@Yb9 F YE YAy YkzQ.
Proof.
refine(@YBK F YkzP(fun _=>None)_ YAy YkzQ _ heap_versioned_checked);[intros f args p sh k D H;discriminate H|].
unfold YAy,Yh;cbn[guestFn_is_valid_versioned_hashes body loop_obligations];split;[|repeat split].
intros extra E;apply some_value' in E;subst extra;exact(YkzO F).
Qed.
Definition YkzS f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some YkzQ else if bool_decide(f=strlit "validate_header")then Some YkYx else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else Yc3B f.
Definition YkzT si ph eb f:=if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else YkzS f.
Definition YkzU f:=if bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init")then Some(0,[f])else option_map Y2S(YkzS f).
Definition YkzV:N:=101152278653741003748579600718163.
Example heap_attempt_structure:fine_open_quote YkzU(Yh guestFn_run_attempt)=Some(YkzV,List.map strlit["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YkzS.
Lemma YkzW si ph eb f:YUz(Yan1 si ph eb) (YkzU f) (YkzT si ph eb f).
Proof.
unfold YkzU,YkzT;destruct(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yamm;intros t[= <-];unfold open_value,Yan1;rewrite ?E,?P;cbn[fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem YkzX si ph eb:Ydp(YkzT si ph eb) (Yh guestFn_run_attempt)=Some(YkzV+si+ph+eb).
Proof.
pose proof(Yamr _ _ _(YkzW si ph eb)_ _ heap_attempt_structure)as Eq.
rewrite Eq;change(Some(YkzV+(si+(ph+(eb+0))))=Some(YkzV+si+ph+eb));f_equal;lia.
Qed.
Local Transparent YkzS.
Lemma YkzY F:@Yds F YkzS.
Proof.
intros f args p sh n D;unfold YkzS;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:A.
{ apply bool_decide_spec in A;subst f;intros[= <-];destruct attempt_decls as(_&_&_&V);rewrite V in D;injection D as _<- _;exact(YkzR F). }
destruct(bool_decide(f=strlit "validate_header"))eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-];exact(YkYp F _ _ _ _ _ D slot_header_checked). }
destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(headers_work F)as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact(database_work F). }
exact(Yc3C _ _ _ _ _ D).
Qed.
Local Opaque YkzS YkzV.
Theorem YkzZ {F} root(start:state 64 F)si ph eb:YbY root start(Yh guestFn_state_init)si ->YbY root start(Yh guestFn_payload_header)ph ->YbY root start(Yh guestFn_execute_block)eb ->YbY root start(Yh guestFn_run_attempt) (YkzV+si+ph+eb).
Proof.
intros Si Ph Eb;refine(YMW root start _(YkzT si ph eb)_ _ _(YSz _) (YkzX si ph eb)).
intros f ps p sh n D;unfold YkzT;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
intros Price;apply Ydz;exact(YkzY _ _ _ _ _ _ D Price).
Qed.
Import QcL Qgf.
Theorem Ykza:phase_ok Attempt YkzV.
Proof. refine(Ybk _ _ _ Ygd);intros input ctxt s0 k _;cbv zeta;intros a b c A B C;exact(YkzZ _ _ a b c A B C). Qed.
End QdQh.
Module QdQi.
Import Qbe Qay Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qby.
Import Parameters.
Import Qa7 Qbg QG QQ QaY QY QaW.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ Qan QeB Qcg.
Import alignment.
Import extra.
Import option.
Import Qcc Qas Qt8.
Import asm.
Import list.
Import alist.
Import QcY Qjb.
Import ffi.
Import QLe Qez QIT.
Import QjQ.
Import QSv QXV QYL QYE Qun QSB QZk QV2 QeD QKM QZl QvC QYZ QSn.
Import QZB.
Import QPS QVL QVv QYU QOZ QZP Qjb QZ5 QUG Qvs Qrg QbY Qac QaJ QeV QeB QdB Qab QdG QeW QdW QaP QT Qag QU Qcc Qan Qme QQ Qaf Qc4 QJ QN QjO QEK Qau Qcq Qit QZ Qaa Qas QG QY Qa8 Qai QaT Qav Qa7 Qs9 Qq7 Qum Qbg.
Import HostMemory.
Import Qe3 Qt8 QPS QZ2.
Import QVi QdIW.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Definition Ykzb(p:prog 64):bool:=match p with panLang.Call _ f _=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition Ykzc(f:mlstring):bool:=negb(existsb(fun g=>bool_decide(f=strlit g)) ["process_withdrawals";"process_transaction";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"run_attempt";"main";"verify_stateless_new_payload";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"]).
Example inc_scope:List.forallb(YaF Ykzb Ykzc)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition wrest:=match wb with Seq _ q=>q|_=>panLang.Skip end.
Example wb_shape:wb=Seq Qc4.fresh_tx_call wrest.
Proof. reflexivity. Qed.
Definition wtail:=Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0))).
Example wrest_shape:exists e1 e2,wrest=Dec(strlit "nwd")One e1(Dec(strlit "wd")One e2(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(While withdrawal_guard withdrawal_iteration)wtail))) /\ e1=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]) /\e2=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]).
Proof. do 2 eexists;repeat split;reflexivity. Qed.
Example inc_free:excludes_site Ykzb Ykzc Qc4.fresh_tx_call=true/\ excludes_site Ykzb Ykzc(While withdrawal_guard withdrawal_iteration)=true/\excludes_site Ykzb Ykzc(Yh guestFn_incorporate_tx_into_block)=true/\Ykzb withdrawal_merge=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma no_inc {F}(s u:state 64 F)p:code s=Yi ->excludes_site Ykzb Ykzc p=true ->reached p s withdrawal_merge u ->False.
Proof. intros C E R;pose proof(YaU _ _ inc_scope p s _ u C E R)as Bad;rewrite(proj2(proj2(proj2 inc_free)))in Bad;discriminate Bad. Qed.
Lemma Ykzd:FLOOKUP Yi(strlit "incorporate_tx_into_block")=Some([],(Yh guestFn_incorporate_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykze {F}(s u:state 64 F):code s=Yi ->reached wtail s withdrawal_merge u ->u=s.
Proof.
intros C R;destruct(seq_head _ _ _ _ _ R)as[(E&_)|[In|(t&E&Later)]].
- discriminate E.
- destruct(YNA _ _ _ _ _ In)as[(_&E)|(b&ls&rt& (vs&A&L&T) &Deep)];[exact E|exfalso].
rewrite C in L;unfold lookup_code in L;rewrite Ykzd in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
refine(no_inc _ _ _ _(proj1(proj2(proj2 inc_free)))Deep);exact C.
- exfalso;refine(no_inc _ _ _(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq withdrawal_merge panLang.Skip)s) (seq_right_run _ _ _ _ E)))_ Later);vm_compute;reflexivity.
Qed.
Theorem Ykzf input ctxt s0 k u lower bo arr pl rows n bs cell nibu en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YiM u ->reached YiM u withdrawal_merge en ->lower<=clock en ->Ya u(strlit "pl")pl ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->FLOOKUP(globals u)YaG=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->w2n YG<=w2n pl ->w2n nibu+64<=w2n pl ->w2n bs+80<=w2n(YD bs) ->YbT u bo arr pl rows n bs cell ->exists s idx w buf pins directory floor,reached QG.entry_call start wb s/\reached wb s withdrawal_merge en/\w_bs w=bs/\ withdrawal_tables en bo arr idx w/\system_builder_geometry en(w_bs w)(w_ts w)arr buf floor/\ Ya3 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ Ywf en(w_ts w)pins/\map fst pins=[24;32;48] /\ withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\ FLOOKUP(globals en)YaG=Some(ValWord nibu) /\w2n nibu+64<=floor/\w2n YG<=floor.
Proof.
intros D start U P AtCall Path Cut Pl CSp CellBs Nu NibC Spl NibPl BeforeKey CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:lower<=clock u)by(pose proof(Yay _ _ _ _ Path);lia).
destruct(YS7 YeYJ YiM start u lower withdrawal_after_block_record M Base U P AtCall Tu)as(b0&out&_&Out&_&CallSite).
destruct(YNA _ _ _ _ _ Path)as[(E&_)|(pc&ls&sh& (vs&Args&Look&Tick) &R)];[discriminate E|].
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
match type of R with reached _ ?st _ _=>set(s:=st)in*end.
assert(AtBody:reached YiM u wb s).
{ eapply reached_child;[apply reached_root|econstructor;exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact Tick]]]. }
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(Yyf u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Pls:Ya s(strlit "pl")pl)by reflexivity.
assert(Csx:code s=Yi)by exact(proj1 Mu).
pose proof(R:reached wb s withdrawal_merge en)as Way;rewrite wb_shape in Way.
destruct(seq_head _ _ _ _ _ Way)as[(E&_)|[In|(mid&New&Rest)]];[discriminate E|exfalso;exact(no_inc _ _ _ Csx(proj1 inc_free)In)|].
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(CutM:lower<=clock mid)by(pose proof(Yay _ _ _ _ Rest);lia).
assert(Cut0':lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ New);lia).
destruct(Yg0M start s mid lower bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(Ytx start s mid lower M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yl;apply Older;rewrite Yo by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yig _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
  assert(Key:w_buf w=YD bs).
{ assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Init&_).
destruct withdrawal_key_checks as(BadW&Kw).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' &Bs' &Sk').
pose proof(YJ _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_&_&_&_&Kst&Tall&_).
destruct sys_cut_checks as(_&Kt&Ball&_).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(Yai _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs')))by(rewrite(proj2(Yai _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(reached_trans _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(Yai _ _ Tall _ _ _ _(proj1 Mu)Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At,Rest.
destruct(YkNC _ _ _ _ _ _ _ Rest)as[(E&_)|(cnt&ReadN&G1&Rest1)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ At G1)as A1.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(YkNC _ _ _ _ _ _ _ Rest1)as[(E&_)|(ptr&ReadP&G2&Rest2)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ A1 G2)as A2.
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(YkNC _ _ _ _ _ _ _ Rest2)as[(E&_)|(i&Zv&G3&Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as<-.
pose proof(reached_child _ _ _ _ _ _ A2 G3)as A3.
match type of Rest3 with reached _ ?st _ _=>set(b:=st)in*end.
assert(Cbx:code b=Yi)by exact(YJ _ _ Csx _ _ A3).
destruct(seq_head _ _ _ _ _ Rest3)as[(E&_)|[In|(en' &Loop&Later)]];[discriminate E|exfalso;exact(no_inc _ _ _ Cbx(proj1(proj2 inc_free))In)|].
assert(Cex:code en'=Yi)by exact(YJ _ _ Cbx _ _(reached_child _ _ _ _ _ _(reached_root(Seq(While withdrawal_guard withdrawal_iteration)panLang.Skip)b) (seq_right_run _ _ _ _ Loop))).
pose proof(Ykze _ _ Cex Later)as<-.
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YBR mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaT|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaT]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye6a input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(reached_trans _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)YaG=Some(ValWord nibu))by(rewrite(proj2(Yai _ _(proj1 nibble_key_checked)YiM u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)LocalLoop));exact Nu).
destruct(YeDu start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor M Base Fresh U P Cut0' New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yap _ _ Fixed(_,s)(YJ _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydx Qc4.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:YFf mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(YeBe mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yg09 b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y7o bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(MergeSite:reached wb s withdrawal_merge en)by exact R.
pose proof(reached_trans _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
pose proof Cut as LoopCut.
assert(Complete:Yg09 en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg0X bo arr idx w pl rows n keybuf cell directory floor ltac:(lia)Before Fit ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here Initial Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)Loop LoopCut). }
assert(We:Yg03 suffix stop en bo arr idx w).
{ apply(Yg0K suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)Loop LoopCut). }
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye4W en w suffix stop Source)as(pins&Offsets&Pin).
assert(Nib0:FLOOKUP(globals en)YaG=Some(ValWord nibu))by(rewrite(proj2(Yai _ _(proj1 nibble_key_checked)YiM u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)CallerMerge));exact Nu).
pose proof Complete as((Wen& (Gen&_)) &Cen).
assert(MergeKey:FLOOKUP(globals en)Ybv=Some(ValWord keybuf))by(rewrite(YeAk s en _(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
destruct(Y9m en bo arr idx w Wen(YMG input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite))as(KeyId&KeyLow&KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
exists s,idx,w,keybuf,pins,directory,floor.
split;[exact(reached_trans _ _ _ _ _ _ Out Site)|split;[exact R|split;[exact(eq_sym Eq)|]]].
refine(conj Wen(conj Geo(conj Gen(conj Pin(conj Offsets(conj Cen(conj Nib0(conj _ _))))))));lia.
Qed.
End QdQi.
Module QdQj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl Qcq QZ QQ QG QJ Qaf QY Qab QU QT QN Qag QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QX2 Qj9 QcX Qai Qan QcY Qah.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QYi QX3 QcX QXj QZL QVL QVv QV2 Qks Qjb QeD Qeg QbV Qcz QEK Qai Qag Qfy Qav8 QUq Qas.
Import alignment.
Import QavC QjQ QdB Qf5 QeN Qeu Qiy QUf.
Theorem Ykzg input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Yba en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybv=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock z ->reached Yba en Ybs b ->reached Ybs b Ycz x ->reached Ycz x index_body u -> (forall aw,Ya x(strlit "aw")aw ->Yl x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya3 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywf u(w_ts w)pins ->Yrr u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcW u hp directory segments records zones ->Ymr u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->YcL segments records zones buf 64 ->Yw3 directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\ Ya3 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ Yrr z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones/\ YcW z top directory more records zones/\ Ymr z top(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)more records zones/\ (forall a,YFD(w_ts w)cell pins a ->memory z a=memory u a) /\ YL9 u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ Cs _ _ Root)as Ce;pose proof(YJ _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybv=Some(ValWord buf)).
{ rewrite(YeAk body u _ Ce Full),<-(YeAk body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaG Ytq Yba=true)Hit));exact Nib. }
destruct(Y9m en bo arr idx w W(YMG input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(YeD6 input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val hp directory segments records zones floor D(reached_trans _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi Off G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(YeBG start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
- exact Cut.
Qed.
End QdQj.
Module QdQk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 QaL Qae Qa0 Qdi QbC QaT Qbl Qcq QZ QQ QG QJ Qaf QY Qab Qac QU QT QN QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QX2 Qj9 QcX Qai Qan QcY Qah.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qaw QYi QX3 QcX QXj QVL QVv QeD Qeg QbV Qcz Qkn QEK Qai QUq QGx Qfy QZX Qas QUS QZK QCN QZh QMw QZL.
Import alignment.
Import Qxu QZb QZY QUf QZZ QQd Qcy QcA QWZ Qay QdB Qf5 Qiy Qeu QjQ.
Import Qj7 QN QT QJ Qaf QU QY QZ Qar4 QaL Qarv QMw Qeg QWU QaT Qa0 QEK Qfy QaM Qkn Qcz Qab QZh QGx Qsz QCN Qe3 QdIZ QdQj.
Open Scope N_scope.
Lemma timed_account_calls {F} lower root(s:state 64 F)P:code s=Yi ->YkNj lower root s P(YuJ YPg) ->YkNj lower root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Cut Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Cut Live). }
unfold YuJ in Reader;apply existsb_exists in Reader as(name&In&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name[strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:Yj fin=Yj en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item);exact(YGg(Yh guestFn_htab_item)eq_refl en fin _(YJ _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_memeq);exact(YZw en fin _(YJ _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq);exact(YGg(Yh guestFn_u256_eq)eq_refl en fin _(YJ _ _ C _ _ Visit)Ev).
Qed.
Theorem Ykzh input ctxt s0 k body en b first mid w pl rows n bo arr idx buf cell pins nib lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Yba en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybv=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached Yba en Ybs b ->Yj b=Yj en ->reached Ybs b(While outer_guard Ycz)first ->Yj first=Yj b ->evaluate(While outer_guard Ycz,first)=(None,mid) ->lower<=clock mid ->Ya3 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywf en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->Yqk mid/\ Ya3 mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B B0 Here Entry Loop Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YJ _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
pose proof(YJ _ _ C _ _ B)as Cb.
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybq en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yao b tx 16(Yq item))by(change(Yao(Yj b)tx 16(Yq item));rewrite B0;exact Slot).
assert(Peer:YSl en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
destruct(Y9m en bo arr idx w W(YMG input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YD bs))in KeyLow.
change(w2n(YD bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YD bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YD bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya3 y bs pl rows n bo arr tx log builder/\Ywf y tx pins/\ YSl y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yj first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yj en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:timed_frame lower Ybs b Q Ycz).
{ intros x out r It Body Good Time Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ pose proof(YeBC b x tx(Yq item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YJ _ _ Cb _ _ It)as Cx.
refine(checked_timed_frame lower Ycz x Q Cx(fun _=>false)account_scan_writer(timed_account_calls lower _ x Q Cx _)ltac:(intros q X;discriminate X)Ycz ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Time Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run WriterTime(Gu&Pu&Present&Cell&Current).
unfold YuJ in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yj u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\Yp1 h parts records zones more rs zs/\ YcW result top directory more rs zs/\Ymr result top bs pl rows n bo arr tx log builder more rs zs/\ Ya3 result bs pl rows n bo arr tx log builder/\ Yrr result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFD tx cell pins a ->memory result a=memory u a) /\YL9 u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YMG input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeBo u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeBP input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeBe u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(Ykzg input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P WriterTime B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YPg map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yst).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yst List.In];tauto. }
refine(YeCp start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yac _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeDO start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yq q=Yq item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yq item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(Ye9r x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya9 x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye4V u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yj result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(Ye9e h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeDP h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(timed_frame_loop lower Ybs b Q outer_guard Ycz Step first mid None Here Loop Logic.I Cut Start)as Out.
destruct Out as(Gm&Pins&_&Value&_).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Yqk mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
exact(conj Empty Gm).
Qed.
End QdQk.
Module QdQl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ QbV Qcz Qkn QiD Qfy QXC Qab QdIW QdIi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Ltac Yiz H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in destruct(YkNC _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem Ykzi {F}(inc st:state 64 F):code inc=Yi ->reached Yba inc Ytn st ->exists b first z outer,reached Yba inc Ybs b/\ Yj b=Yj inc/\reached Ybs b(While outer_guard Ycz)first/\Yj first=Yj b/\ evaluate(While outer_guard Ycz,first)=(None,z) /\eval z Ye64=Some outer/\st=set_var(strlit "outer")outer z/\reached Ybs b YbB z.
Proof.
intros Ci Path;destruct site_marks as(_&N1&N2).
destruct(YNA _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(Ytn=Yba)in E;rewrite<-E in N1;rewrite prep_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct incorporation_split as(q&Sq&Xq).
assert(Enter:reached Yba inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Yba inc Ybs b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkNF t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YNA _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(Ytn=Ybs)in E;rewrite<-E in N2;rewrite prep_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybs b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct builder_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yiz In4 Enter2. Yiz In4 Enter2. Yiz In4 Enter2. Yiz In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yj first=Yj b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkNF _ _ _ Cf YkNE In5). }
destruct(YkNC _ _ _ _ _ _ _ In5)as[(E&_)|(outer&Vo&_&In6)].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
assert(Cz:code z=Yi)by exact(none_code _ _ _ Cf Ez).
assert(Same:st=set_var(strlit "outer")outer z).
{ destruct prep_split as(e&r&Sp&Xr);rewrite Sp in In6.
destruct(seq_head _ _ _ _ _ In6)as[(_&E)|[In7|(w&Ew&In7)]].
- exact E.
- destruct(YkND _ _ _ _ _ _ In7)as[E _];discriminate E.
- exfalso;rewrite<-Sp in In7;exact(YkNF _ _ _(none_code _(set_var(strlit "outer")outer z)_ Cz Ew)Xr In7). }
exists b,first,z,outer;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split;[exact Vo|split;[exact Same|refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2]]]]]]].
Qed.
Local Ltac Y0D H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in destruct(YkNC _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem Ykzj {F}(inc st:state 64 F):code inc=Yi ->reached Yba inc YgE st ->exists b first z,reached Yba inc Ybs b/\ Yj b=Yj inc/\reached Ybs b(While outer_guard Ycz)first/\Yj first=Yj b/\ evaluate(While outer_guard Ycz,first)=(None,z) /\reached Ybs b YbB z/\reached YbB z YgE st.
Proof.
intros Ci Path;destruct scan_site_marks as(_&N1&N2).
destruct(YNA _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YgE=Yba)in E;rewrite<-E in N1;rewrite scan_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct scan_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Yba inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Yba inc Ybs b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkNx t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YNA _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YgE=Ybs)in E;rewrite<-E in N2;rewrite scan_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybs b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct scan_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Y0D In4 Enter2. Y0D In4 Enter2. Y0D In4 Enter2. Y0D In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yj first=Yj b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkNx _ _ _ Cf scan_loop_scope In5). }
exists b,first,z;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact In5.
Qed.
End QdQl.
Module QdQm.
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
Import QeB.
Import alignment.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QYL.
Import QZl SiteTracker QdEO.
Import QZB.
Import QPS QZP QZ5 QUG Qvs Qrg QbY QaJ QeV QeB QdB Qab QdG QeW QdW QaP QT Qme QJ QN QEK Qau Qcq Qit Qas QG QY Qa8 Qai QaT Qs9 Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QZ2.
Import QVi QdIW.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdFv QdEP Qic QdQi QdQk QdIi QdQl QY QcO QbV Qcz Qcq Qrg QdFj Qaq Qfy QMw QdEk.
Local Opaque evaluate.
Theorem Ykzk input ctxt s0 k high u inc b first mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start high ->YA QG.entry_call start high ->YbR start high ->Yfx start(high+1) ->reached QG.entry_call start wb u ->reached wb u Yba inc ->reached Yba inc Ybs b ->Yj b=Yj inc ->reached Ybs b(While outer_guard Ycz)first ->Yj first=Yj b ->evaluate(While outer_guard Ycz,first)=(None,mid) ->high+1<=clock mid ->Yqk mid/\ exists bs pl rows n bo arr tx log builder,Ya3 mid bs pl rows n bo arr tx log builder.
Proof.
intros D start U0 P0 Seeds Txs At Path Build Frame Visit Entry Loop Cut.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
pose proof(Yay _ _ _ _ Path)as T4.
destruct withdraw_once as(Once&Lex&Mark&Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(YkBn start u _ _ _ Once Lex Mark C At)as(bb&caller&args&ls&rt&Rb&R&Site&Enter& ->).
rewrite Shape in R,Site.
change(clock inc<=clock caller-1)in T4.
destruct(Yk7c bb(strlit "process_withdrawals")YiM caller args eq_refl R Site)as(z1&v1&h&t0&E1&V&E2&E3&Lh&Lt&R1).
pose proof(Yay _ _ _ _(Yaa _ _ _ _ R1))as T5.
destruct(Yk5e input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&nib&Pl&Bs&Cat&Ch&Done).
destruct(Yk5m input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")YiM caller args(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs&Ms&Pls&Nu&Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof Done as[((b1&_&_&_&_&Sw&Low&Sp&_) &_)_ _ _ KeyLo _ _ _ NibC NibPl _ _].
assert(Ent:reached YiM caller wb(set_locals ls(dec_clock caller))).
{ unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
destruct(Ykzf input ctxt s0 k caller high bo arr pl rows n bs cell nib inc D U0 P0 Rs(reached_trans _ _ _ _ _ _ Ent Path)ltac:(lia)Pls Sw Low Nu NibC Sp NibPl KeyLo Cu)as(s&idx&w&buf&pins&directory&floor&Root&To&Eq&W& [KB _ _ Arr Al Hi _] &Group&Pin&Off&Catalog&Nib&NibFloor&SpongeFloor).
destruct(Ykzh input ctxt s0 k s inc b first mid w pl rows n bo arr idx buf cell pins nib high directory floor D Root To W KB Arr Al Hi Sw ltac:(rewrite Eq;exact Low)Nib NibC Off U0 P0 Build Frame Visit Entry Loop ltac:(lia)Group Pin Catalog NibFloor SpongeFloor)as(E&G).
split;[exact E|do 9 eexists;exact G].
Qed.
End QdQm.
Module QdQn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qbg QiD Qfy QaW Qab QdIW QdIi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdQi QdQl QSB Qat1.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Example wd_prep_cut:forallb(cut_entry Ykzb prep_mark Yth)(functions guestAst)=true/\ Yfu Ykzb prep_mark Yth wb=true/\ Yfu Ykzb prep_mark Yth Ytn=false/\ YeM Ykzb wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_scan_cut:forallb(cut_entry Ykzb scan_mark Yth)(functions guestAst)=true/\ Yfu Ykzb scan_mark Yth wb=true/\ Yfu Ykzb scan_mark Yth YgE=false/\ YeM Ykzb wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
End QdQn.
Module QdQo.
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
Import Qj7 QN QT QJ QU QZ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qar4 QaL QEK Qarv QMw Qeg.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWU QaT Qa0 QEK Qfy QB8 QXC QaM QiD Qab QdIW Qcq Qau QbC Qa8.
Lemma from_return_only {F}(s t:state 64 F)e q:reached(panLang.Return e)s q t ->q=panLang.Return e/\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque Yi evaluate.
Lemma Ykzl {F}(z:state 64 F)outer bs pl rows n bo arr tx log builder:Yqk z ->Ya3 z bs pl rows n bo arr tx log builder ->eval z Ye64=Some outer ->Ye5m(set_var(strlit "outer")outer z) (strlit "outer")0.
Proof.
intros M(hp&old&fresh&_&_&_&_&_&_&Ts&_&Rows&_& (Items&_) &_)V.
destruct(Ybq z tx tx_rows fresh(Build_record_table 32 20 24 8)Rows ltac:(cbn;tauto))as(pre&r&post&Is&Row).
assert(Rdy:YaD z hp r).
{ refine(proj1(Items r _));rewrite Is;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity. }
destruct Row as((_&Cell) &_).
destruct M as(tx0&tab&T0& (_&Sl) &Zero).
rewrite Ts in T0;injection T0 as<-.
change(Yl z tx 32=Word(Yq r))in Cell;rewrite Cell in Sl;injection Sl as<-.
destruct Rdy as(_&_&_&_&_&_&_&_&Cases).
assert(Slot:Yao z(Yq r)24(n2w 0)).
{ split;[|exact Zero]. destruct Cases as[(Lay&_)|(pos&next& (( (Lay&_) &_) &_))];destruct Lay as(_&_&_&_&_&_&_&_&_& (Dom&_) &_);exact Dom. }
assert(Out:outer=ValWord(Yq r)).
{ unfold Ye64 in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yl in Cell;change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Cell in V;injection V as<-;reflexivity. }
subst outer;exists(Yq r),(n2w 0);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact Slot|vm_compute;exact(N.le_refl 0)].
Qed.
Lemma Ykzm {F} (s t:state 64 F)g p q:eval s g=Some(ValWord(n2w 0)) ->reached(While g p)s q t ->q=While g p.
Proof.
intros Zero Path. enough(q=While g p/\ t=s)by tauto.
induction Path as[|a v c u Path IH Step];[auto|].
destruct IH as[-> ->];inversion Step;subst;match goal with H:eval s g=Some(ValWord ?w) |- _=>first[constr_eq H Zero;fail 1|rewrite Zero in H;injection H as<-;contradiction]end.
Qed.
Lemma Ykzn {F}(s t:state 64 F):Yqk s ->reached YbB s YgE t ->False.
Proof.
intros(tx&tab&Ts&Slot&Count)Run;rewrite storage_tail_shape in Run.
destruct(YkNC _ _ _ _ _ _ _ Run)as[(E&_)|(v&Read&_&Prep)];[discriminate E|].
change(eval s(field_load "ts" 32)=Some v)in Read;rewrite(Ye4H s "ts" tx 32 tab Ts Slot)in Read;injection Read as<-.
rewrite prep_shape in Prep.
destruct(seq_head _ _ _ _ _ Prep)as[(E&_)|[At|(mid&AssignCap&Tail)]];[discriminate E|apply YkND in At as(E&_);discriminate E|].
rewrite evaluate_eqn in AssignCap;cbn[Ye5z evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];assert(O:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold Ye5y in LoadedValue;cbn[eval]in LoadedValue;rewrite(Ybg _ _ _(n2w 24)O)in LoadedValue.
change(mem_load One(tab+n2w 24)%w(memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yl in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as<-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as<-|discriminate AssignCap].
destruct(seq_head _ _ _ _ _ Tail)as[(E&_)|[At|(last&Reset&Finish)]];[discriminate E|apply YkND in At as(E&_);discriminate E|].
destruct(seq_head _ _ _ _ _ Finish)as[(E&_)|[At|(x&_&End)]];[discriminate E| |apply from_return_only in End as(E&_);discriminate E].
assert(Zero:eval last outer_guard=Some(ValWord(n2w 0))).
{ rewrite evaluate_eqn in Reset;cbn[Ye60 evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as<-|discriminate Reset].
cbn[outer_guard Qasa.Y4R eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ykzm _ _ _ _ _ Zero At)as Eq;discriminate Eq.
Qed.
End QdQo.
Module QdQp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qav Qbg QbV Qcz Qfy Qab QdIW QdIi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdL4 QdQi.
Import lemmas.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Definition wd_m(p:prog 64):bool:=match p with|Seq(panLang.Call _ f[panLang.Load _(Op _[Var Global g;panLang.Const k]);_])_=>bool_decide(f=strlit "htab_union_into" /\ g=strlit "bs" /\ k=n2w 24) |_=>false end.
Definition wd_sub f:=negb(bool_decide(f=strlit "merge_tx_into_block")) &&negb(bool_decide(f=strlit "incorporate_tx_into_block")) &&Ykzc f.
Example wd_merge_cut:forallb(cut_entry Ykzb wd_m wd_sub)(functions guestAst)=true/\ Yfu Ykzb wd_m wd_sub wb=true/\ Yfu Ykzb wd_m wd_sub merge_program=false/\ forallb(YaF wd_m wd_sub)(functions guestAst)=true/\ excludes_site wd_m wd_sub Ybs=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Import Qur.
Example Ykzo:exists left right,merge_program=Seq left right/\excludes_site wd_m wd_sub left=true/\excludes_site wd_m wd_sub right=true.
Proof. do 2 eexists;split;[reflexivity|vm_compute;split;reflexivity]. Qed.
Theorem Ykzp {F}(inc st:state 64 F):code inc=Yi ->reached Yba inc merge_program st ->exists b t,reached Yba inc Ybs b/\ Yj b=Yj inc/\evaluate(Ybs,b)=(None,t) /\ Yj st=Yj t/\clock st<=clock t.
Proof.
intros Ci Path;destruct wd_merge_cut as(_&_&_&Closed&No).
destruct(YNA _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)];[discriminate E|].
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
assert(Enter:reached Yba inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached Yba inc Ybs b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
assert(Mark:wd_m merge_program=true)by reflexivity.
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
- rewrite E in Mark;discriminate Mark.
- pose proof(YaU _ _ Closed _ _ _ _ Cb No In3);congruence.
- exists b,t;split;[exact Build|split;[reflexivity|split;[exact Et|]]].
pose proof(none_code _ _ _ Cb Et)as Ct.
destruct(seq_head _ _ _ _ _ Later)as[(E&_)|[Next|(last&El&End)]].
+rewrite E in Mark;discriminate Mark.
+destruct(YNA _ _ _ _ _ Next)as[(E&_)|(p&ls' &rt' & (vals&_&Look&_) &Edge)];[discriminate E|].
assert(Ep:p=merge_program).
{ unfold lookup_code in Look;rewrite Ct,merge_root_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _;reflexivity|discriminate Look]. }
assert(Ce:code(set_locals ls'(dec_clock t))=Yi)by exact Ct.
destruct Ykzo as(l&r&Eq&X&Y).
rewrite Ep in Edge;rewrite Eq in Edge at 1.
destruct(seq_head _ _ _ _ _ Edge)as[(_& ->)|[Left|(m&Run&Right)]].
*split;[reflexivity|cbn[set_locals dec_clock set_clock clock];lia].
*pose proof(YaU _ _ Closed _ _ _ _ Ce X Left);congruence.
*pose proof(YaU _ _ Closed _ _ _ _(none_code _ _ _ Ce Run)Y Right);congruence.
+pose proof(YaU _ _ Closed(panLang.Return(panLang.Const(n2w 0)))_ _ _(none_code _ _ _ Ct El)eq_refl End);congruence.
Qed.
End QdQp.
Module QdQq.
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
Import Qj7 QN QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qar4 QEK Qarv QMw Qeg.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWU QaT Qa0 QEK Qfy QaM Qab QdIW Qcq Qau QbC QaK Qbh Qa8.
Lemma from_return_only {F}(s t:state 64 F)e q:reached(panLang.Return e)s q t ->q=panLang.Return e/\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque Yi evaluate.
Import Qw1 Qay Qhj QbG QcP QaK.
  Definition Ykzq(bs:word 64):word 64:=n2w(w2n(YD bs)-64).
Theorem Ykzr {F}(s:state 64 F)bs pl rows n bo arr tx log builder:Ya3 s bs pl rows n bo arr tx log builder ->exists hp old fresh,YhU s hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)bs tx(Ykzq bs)old fresh/\ List.Forall2(YaV s tx)tx_rows fresh/\ (forall r,List.In r fresh ->YaD s hp r).
Proof.
intros(hp&old&fresh&Ptr&Al&Lim&_&_&Bs&Ts&Old&Tx&Nd&Group&Fit).
set(owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx)in*.
assert(Key:owns(YD bs)64)by(left;right;right;right;left;left;left;split;reflexivity).
destruct(Fit _ _ Key)as(Lo&_&Hi).
assert(End:w2n(Ykzq bs)+128=w2n(YD bs)+64).
{ unfold Ykzq;rewrite w2n_n2w,N.mod_small;[lia|change(w2n(YD bs)-64<2^64);pose proof(w2n_lt(YD bs))as Bound;change(w2n(YD bs)<2^64)in Bound;lia]. }
exists hp,old,fresh;split.
2:{ split;[exact Tx|intros r R;apply(proj1(proj1 Group r(List.in_or_app _ _ _(or_intror R))))]. }
unfold YhU;split;[exact Ptr|];split;[exact Al|];split;[exact Lim|];split;[exact Bs|];split;[exact Ts|];split;[exact Old|].
split.
- intros spec In;destruct(Ybq s tx tx_rows fresh spec Tx In)as(pre&r&post&Is&Row).
exists r;split;[rewrite Is;apply List.in_or_app;right;left;reflexivity|exact Row].
- split;[intros r R;apply(proj1(proj1 Group r(List.in_or_app _ _ _(or_introl R))))|].
split;[exact(Y6H s hp owns _ Group)|];split;[exact Nd|];split.
+intros q In b len c k(-> & ->)Seg;unfold Ydl;rewrite End.
replace(w2n(YD bs)+64-w2n(YD bs))with 64 by lia.
exact(proj2(proj1 Group q In)_ _ _ _ Key Seg).
+split;[exact Fit|];split;[exact Lo|];split;[lia|];split;[lia|].
split;[left;left|right];split;reflexivity.
Qed.
End QdQq.
Module QdQr.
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
Import Qj7 QN QT QJ Qaf Qav QU QY QZ Qbp.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qar4 QEK QMw QdL4.
Definition Ykzs(p:prog 64):bool:=match p with|Dec k _(panLang.Load One(Op _[Var Local j;_]))_=>bool_decide(k=strlit "cap" /\j=strlit "outer") |_=>false end.
Example outer_cap_closed:forallb(YaF Ykzs Ydzg)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Selected.
Variable site:prog 64.
Hypothesis selected:Ykzs site=true.
Lemma Ykzt {F}(s dest:state 64 F)p q:reached(Seq p q)s site dest ->code s=Yi ->excludes_site Ykzs Ydzg p=true ->exists t,reached(Seq p q)s q t/\reached q t site dest.
Proof.
intros R C Closed;destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[exfalso;pose proof selected as Mark;rewrite<-Bad in Mark;discriminate Mark|].
inversion E;subst.
- pose proof(YaU _ _ outer_cap_closed _ _ _ _ C Closed Rest)as Bad;rewrite selected in Bad;discriminate Bad.
- exists t;split;[eapply reached_child;[apply reached_root|exact E]|exact Rest].
Qed.
Lemma Ykzu {F}(s dest:state 64 F)name sh e q:reached(Dec name sh e q)s site dest ->Ykzs(Dec name sh e q)=false ->exists v,eval s e=Some v/\reached q(set_var name v s)site dest.
Proof.
intros R No;destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[exfalso;pose proof selected as Mark;rewrite<-Bad,No in Mark;discriminate Mark|].
inversion E;subst;eauto.
Qed.
Theorem Ykzv {F}(s dest:state 64 F):code s=Yi ->(forall st,reached body s YUs st ->Yqk st) ->site=merge_stage ->reached body s site dest ->forall cap,eval dest(panLang.Load One(Op asm.Add[Var Local(strlit "outer");panLang.Const(n2w 24)]))=Some cap ->cap=ValWord(n2w 0).
Proof.
intros C Zero Same R;assert(Start:reached body s body s)by(apply reached_root).
do 5(let middle:=fresh "middle" in destruct(Ykzt _ _ _ _ R(YJ _ _ C _ _ Start)eq_refl)as(middle&To&Rest);pose proof(reached_trans _ _ _ _ _ _ Start To)as Next;clear R To Start;rename Next into Start,Rest into R).
destruct(Zero _ Start)as(ts&tab&Ts&Slot&Count).
destruct(Ykzu _ _ _ _ _ _ R eq_refl)as(v&Read&A).
lazymatch type of Start with reached _ _ _ ?st=>change(eval st(field_load "ts" 32)=Some v)in Read end.
rewrite(Ye4H _ "ts" ts 32 tab Ts Slot)in Read;injection Read as<-.
destruct(Ykzu _ _ _ _ _ _ A eq_refl)as(b&_&B).
intros cap LoadedValue.
rewrite Same in B.
destruct(Ya5 _ _ _ _ B)as[(_& <-)|(piece&u&E&Into)].
2:{ exfalso;pose proof(reached_child _ _ _ _ _ _(reached_root _ _)E)as Visit.
assert(Cu:code u=Yi)by(eapply YJ;[|exact Visit];exact(YJ _ _ C _ _ Start)).
inversion E;subst;lazymatch type of Into with reached ?p _ _ _=>pose proof(YaU _ _ outer_cap_closed p _ _ _ Cu eq_refl Into)as Bad;discriminate Bad end. }
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with Ya ?st _ _=>change(mem_load One(tab+(n2w 24+n2w 0))%w(memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yl in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as<-.
reflexivity.
Qed.
End Selected.
Theorem Ykzw {F}(s:state 64 F):code s=Yi ->(forall st,reached body s YUs st ->Yqk st) ->outer_entries s 0.
Proof.
intros C Zero u v R Read;exists(n2w 0);split;[exact(Ykzv merge_stage eq_refl s u C Zero eq_refl R v Read)|reflexivity].
Qed.
End QdQr.
Module QdQs.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat Qau QZ QJ Qaf QQ QY QbY Qab Qiz Qay Qhj QN QT QaX Qxa QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC Qat Qbl Qay Qaa QaT Qau Qhj QJ Qeg.
Import alignment.
Import Q0X.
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
Import QN QT QQ QaP Qaa Qh5 Qeg QJ Qaf Qba QmM QG Qhl Qgv QY Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoi Qoj QZ.
Import QaZ Qqz Qat QwA QZG QZg QaN3 Qnx Qj7 QRq QpS Qa0 Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw1 Qb9G Q0V QwA QbL QGI.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp8:=(Yh guestFn_htab_get).
Import Qb9L Qb9M.
Import Qb9N.
Import Qb9O QMw QdCR Qaa Qarv.
Theorem Ykzx {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec ow:mapped initial ->reached QG.entry_call initial(Yym off)s ->List.In bspec(block_rows++[YaJ]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->YhU s hp owns bs ts arr old others ->(Yl s ts 32=panSem.Word ow/\Yl s ow 24=panSem.Word(n2w 0)) ->evaluate(Yym off,s)=(None,t) ->exists h old',w2n hp<=w2n h/\YhU t h owns bs ts arr old' others/\(Yl t ts 32=panSem.Word ow/\Yl t ow 24=panSem.Word(n2w 0)).
Proof.
intros M At Ib Ob It Ot Wd Off T(Co&Zero)Run.
destruct(Yf3B initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)as(h&pre&dst&post&a&Eold&Sdst&G&T2&Keep&Dom&Byte).
pose proof T as(H&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
set(peers:=pre++post++others).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &_&_)).
assert(Aqt:Yq qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++YdP dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(Yf30 s t hp owns bs ts arr old others peers ts 72 32 T OT ltac:(lia)Keep);exact Co|].
pose proof(Yk1O s hp qt(proj1(proj1 Grp qt(List.in_or_app _ _ _(or_intror Iqt)))))as(_&Bound).
rewrite<-Aqt in Zero|-*;unfold Yl in Zero|-*.
erewrite Keep;[exact Zero|right;exists qt;split;[unfold peers;rewrite !List.in_app_iff;tauto|exact(header_segment qt)]|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QdQr QdL4 Qbp Qav.
Theorem Ykzy {F}(initial x:state 64 F)hp owns bs ts arr old others:mapped initial ->reached QG.entry_call initial merge_program x ->YhU x hp owns bs ts arr old others ->Yqk x ->outer_entries x 0.
Proof.
intros M A0 T0(ts' &ow&Ts' & (Dom&Ptr) &Zero).
pose proof T0 as(_&_&_&_&Ts&_);rewrite Ts in Ts';injection Ts' as<-.
assert(F0:Yl x ts 32=panSem.Word ow/\Yl x ow 24=panSem.Word(n2w 0))by auto.
apply Ykzw;[exact(YJ _ _(proj1 M)_ _ A0)|].
intros dest D0.
destruct(Ye4K _ _ _ _ D0(YJ _ _(proj1 M)_ _ A0)eq_refl)as(u1&R1&To1&D1).
assert(V1:reached QG.entry_call initial(Yym 24)x)by(eapply reached_child;[exact A0|apply seq_left_run]).
destruct(Ykzx initial _ _ _ owns bs ts arr _ others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)ow M V1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 R1)as(h1&o1&L1&T1&F1).
pose proof(reached_trans _ _ _ _ _ _ A0 To1)as A1.
destruct(Ye4K _ _ _ _ D1(YJ _ _(proj1 M)_ _ A1)eq_refl)as(u2&R2&To2&D2).
assert(V2:reached QG.entry_call initial(Yym 8)u1)by(eapply reached_child;[exact A1|apply seq_left_run]).
destruct(Ykzx initial _ _ _ owns bs ts arr _ others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)ow M V2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 R2)as(h2&o2&L2&T2&F2).
pose proof(reached_trans _ _ _ _ _ _ A1 To2)as A2.
destruct(Ye4K _ _ _ _ D2(YJ _ _(proj1 M)_ _ A2)eq_refl)as(u3&R3&To3&D3).
assert(V3:reached QG.entry_call initial(Yym 40)u2)by(eapply reached_child;[exact A2|apply seq_left_run]).
destruct(Ykzx initial _ _ _ owns bs ts arr _ others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)ow M V3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 R3)as(h3&o3&L3&T3&F3).
pose proof(reached_trans _ _ _ _ _ _ A2 To3)as A3.
destruct(Ye4K _ _ _ _ D3(YJ _ _(proj1 M)_ _ A3)eq_refl)as(u4&R4&To4&D4).
assert(V4:reached QG.entry_call initial(Yym 16)u3)by(eapply reached_child;[exact A3|apply seq_left_run]).
destruct(Ykzx initial _ _ _ owns bs ts arr _ others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)ow M V4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 R4)as(h4&o4&L4&T4&F4).
pose proof(reached_trans _ _ _ _ _ _ A3 To4)as A4.
destruct(Ye4K _ _ _ _ D4(YJ _ _(proj1 M)_ _ A4)eq_refl)as(u5&R5&To5&D5).
assert(V5:reached QG.entry_call initial(Yym 48)u4)by(eapply reached_child;[exact A4|apply seq_left_run]).
destruct(Ykzx initial _ _ _ owns bs ts arr _ others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)ow M V5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 R5)as(h5&o5&L5&T5&F5).
pose proof(reached_trans _ _ _ _ _ _ A4 To5)as A5.
destruct(Ya5 _ _ _ _ D5)as[(_& <-)|(p&u&E&Rest)].
- exists ts,ow;split;[exact(proj1(proj2(proj2(proj2(proj2 T5)))))|].
split;[split;[rewrite(YbJ _ _ _ _(reached_trans _ _ _ _ _ _ To1(reached_trans _ _ _ _ _ _ To2(reached_trans _ _ _ _ _ _ To3(reached_trans _ _ _ _ _ _ To4 To5)))));exact Dom|exact(proj1 F5)]|exact(proj2 F5)].
- inversion E;subst;pose proof(YaU _ _(proj1 storage_decl_checks)_ _ _ _(YJ _ _(proj1 M)_ _(reached_child _ _ _ _ _ _ A5 E)) (proj2 storage_decl_checks)Rest)as Bad;discriminate Bad.
Qed.
End QdQs.
Module QdQt.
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
Import Qj7 QN QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qar4 QEK Qarv QMw Qeg.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWU QaT Qa0 QEK Qfy QaM Qab QdIW QQ Qcq Qau Qa8.
Local Opaque Yi evaluate.
Import Qw1 Qay Qhj QdQq QdQs QdL4 QdL9 QG Qb4 Qac.
Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:mapped initial ->reached QG.entry_call initial merge_program x ->Ya3 x bs pl rows n bo arr tx log builder ->Yqk x ->Ybr x merge_program 812197114648575819775.
Proof.
intros M A Tables Empty.
destruct(Ykzr x bs pl rows n bo arr tx log builder Tables)as(hp&old&fresh&Top&_).
pose proof(Ykzy initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(YkjN initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
exact(merge_counted_work x 3145727 0(path_mapped _ _ _ _ M A)ltac:(vm_compute;reflexivity)Sites Zero).
Qed.
End QdQt.
Module QdQu.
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
Import QU Qab QaM QaX QaP Qau QaCn ProtectedGlobal Qaz.
Import QN QT QQ QJ Qe4 Qfy Qgf.
Open Scope N_scope.
Import QN QT QQ QJ Qe4 Qfy QdJ4 QdJ5 Qgf.
Open Scope N_scope.
Import QbY QdJ4 QdJ6 Qi2 FrameIterationWork.
Import QU QQ ProtectedGlobal Qaz QbZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa8 Qau QT QU QQ QN Qhl Qab QaT QJ.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QaP.
Import QbL QaM.
Import Qb4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QTf QEK Qaaq.
Theorem Ykzz {F}(s:state 64 F)bo arr idx w addr:mapped s ->withdrawal_tables s bo arr idx w ->Ya s(strlit "addr")addr ->Qb4.Ybr s(Yh guestFn_destroy_storage)8000000000000.
Proof.
intros M W A.
destruct(Yd3D _ _ _ _ _ W)as(tx&tab&Ts& (_&Slot) &Root).
apply(YkU7 s 0 M);[|vm_compute;reflexivity].
exists tx,tab,addr;exact(conj Ts(conj Slot(conj A(or_introl Root)))).
Qed.
End QdQu.
Module QdQv.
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
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qs8 QaT QaP QaZT QbO QaZU Qa8 Qau QEK QdQ QhD Qit Qaak Qaal Qac Qaap QDH QSv Qaaq Qbc QdQu QdIW QgO Qh6 Qqf Qav Qcf Qb4.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Definition Yl00 f:=in_list YjOx f&&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).
Example wd_closed:forallb(YaF Yls Yl00)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_no {F} p(s t:state 64 F):code s=Yi ->excludes_site Yls Yl00 p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(YaU _ _ wd_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Theorem Yl01 {F}(s e:state 64 F)bo arr idx w addr val:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->reached commit s clear_storage e ->Qb4.Ybr e clear_storage 8000000000000.
Proof.
intros M S Lo Hi A V Run.
destruct(Ykhs _ _(proj1 M)Run)as(key&Key).
refine(Ykzz e bo arr idx w key(path_mapped _ _ _ _ M Run)_ Key).
destruct(seq_head _ _ _ _ _ Run)as[(Bad&_)|[Lft|(u&Write&Rest)]];[discriminate Bad|avoid_wd(proj1 M)Lft|].
pose proof(Yd3M s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached(DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0)_ _ _=>destruct(step_call key0 sh0 f0 xs0 tail0 u Yls clear_storage e ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rest)as[(body&ls&rt&Ent&At)|(pc&ls&sh&v&mid& (vs&Args&L&_) &Call&_&_&Tail)]end.
{ pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)Ent)as E;change(body=Yh guestFn_acct_is_empty)in E;subst body;avoid_wd(proj1 Mu)At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
set(b:=set_var(strlit "e")v(set_locals(locals u)mid))in Tail.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(Yd3F bo arr idx w u b Mem G D B U)).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad&_)|[Test|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YI _ _ _ _ E Mb))Done].
destruct(reached_step _ _ _ _ Test)as[(Bad&_)|(q&x&Edge&Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached(if ?cond then _ else _)_ _ _=>destruct cond;[|avoid_wd(proj1 Mb)Later]end.
destruct(YNA _ _ _ _ _ Later)as[(Bad&_)|(body&ls1&rt&Ent&At)];[discriminate Bad|].
pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mb)Ent)as Eq;change(body=Yh guestFn_destroy_account)in Eq;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad&_)|[First|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YI _(set_locals ls1(dec_clock b))_ _ E Mb))Done].
destruct(YNA _ _ _ _ _ First)as[(Bad&_)|(bb&ls2&rt2&Ent2&At2)];[discriminate Bad|].
destruct(Ykhq(set_locals ls1(dec_clock b))_ _ _ _(proj1 Mb)Ent2)as(-> &_).
destruct(YjOv(set_locals ls2(dec_clock(set_locals ls1(dec_clock b))))_ _(proj1 Mb)At2 ltac:(vm_compute;reflexivity))as(_& ->).
exact Up.
Qed.
End QdQv.
Module QdQw.
Import QcF Qas.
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
Import Qcmj Qcmf QbOj Qaak QEK Qai QG Qaf Qcb Qah Qit QSv QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmk QdQv Qh6 QgO QGf Qbs QTy Qqf Qav Qcf QY.
Local Abbreviation getter:=(Yh guestFn_get_account).
Definition wd_writer_ready {F}(s:state 64 F)addr:= (forall en loaded value,reached credit_body s getter en ->Yj en=Yj s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy) ->forall x,reached credit_body s writer_commit x ->exists en loaded value hp next,reached credit_body s getter en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(getter,en)=(Some(panSem.Return value),loaded) /\ Ya x(strlit "addr")addr/\Ya x(strlit "a")hp/\fresh_output loaded x hp next/\table_heap_frame loaded x hp next.
Definition wd_reach:=Eval vm_compute in Yn3 credit_body.
Example wd_paths:forallb(Ytg[strlit "modify_state_commit"]Yls(no_destroy wd_reach))(functions guestAst)=true/\ excludes_site Yls(no_destroy wd_reach)credit_body=true/\ forallb(YaF other_commit(in_list wd_reach))(functions guestAst)=true/\ excludes_site other_commit(in_list wd_reach)credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_call:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem wd_credit_destroys input ctxt s0 k out s bo arr idx w ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out credit_body s ->withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->wd_writer_ready s ca ->cheap_destroys credit_body s.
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
pose proof(Qcf.entry_body _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit_body)in Id;subst b0.
pose proof(YbD _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qav.YaU _ _ Sites credit_body s x0 x(proj1 M)Root Ac)as Not;unfold other_commit in Not.
assert(Inv:QBp.invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> &_);reflexivity).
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
unfold lookup_code in Lookup';rewrite(YJ _ _(proj1 M)_ _ Ac),wd_call in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;split;reflexivity. }
destruct Fresh as[H N Al Span Names Dom Byte Keep _].
assert(After:withdrawal_tables x bo arr idx w).
{ refine(Yd2x z x bo arr idx w hp top(proj1(Read g z val Visit E Arg Get))H N Al Span _ Dom Byte _).
- intros key I;apply Names;intro Eq;subst key;cbn in I;intuition discriminate.
- intros a Old _;exact(table_older_words _ _ _ _ Frame a Old). }
intros e Path r t j Run Ok Work.
apply(N.le_trans j 8000000000000);[|apply N.le_add_r].
exact(Yl01 u e bo arr idx w ca hp(path_mapped _ _ _ _ M At) (YBR x u _ _ _ _ eq_refl After)Lo HiKey(proj1 A)(proj2 A)Path r t j Run Ok Work).
Qed.
End QdQw.
Module QdQx.
Import QcVJ Qss QDr.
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
Import QSS Qbkz Qbfg Qbf6 QdA Q1A Qas QT QU QQ QbM Qac QJ Qab QcR6 Qmq Qfp Qpf QnN QN QG.
Open Scope N_scope.
Import Qlf QjE Qau QJ QIS QJk QcF Qqf QFH.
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
Import QT QaM QQ Qac Qab QJ Qae Qbs Qad QN.
Import QTy QaO QU QGf QBp Qaj9 QajA.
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
Import QfI Qh6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QdLI.
  Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation copy:=(YdbA(strlit "a")).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yl02(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->Ya s(strlit "a")hp ->w2n hp+56<=2952790016 ->reached T s writer_commit u ->changed_copy hp s u.
Lemma Yl03:Yl02(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1&s1&E&Later)];[apply changed_copy_refl|exfalso].
pose proof(Qav.YaU _ _ ProofBatch0156.QdLI.commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>exact(Qcf.entry_body _ _ _ _ _ _(proj1 M)H)end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E].
Qed.
Lemma Yl04:Yl02(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b&ls&rt&En&In)|(b&ls&rt&v&m&En&Run&Sh&_&In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qav.YeP _ _ ProofBatch0156.QdLI.commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(Qav.YaU _ _ ProofBatch0156.QdLI.commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs&_&L&_);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(@YtZ F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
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
refine(changed_copy_trans hp s m2 u C3(Yl03 F m2 u hp(YI _ _ _ _ Run2 Mx)_ Room I2)).
unfold Ya;rewrite(copy_pointer _ _ _ C3);exact Ptr.
Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:Yl02 T.
Local Abbreviation body:=(writer_body T).
Theorem Yl05 {F}(s w:state 64 F)addr:mapped s ->Ya s(strlit "addr")addr -> (forall en loaded value,reached body s getter en ->Yj en=Yj s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy) ->reached body s writer_commit w ->exists en loaded value hp next,reached body s getter en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(getter,en)=(Some(panSem.Return value),loaded) /\ Ya w(strlit "addr")addr/\Ya w(strlit "a")hp/\fresh_output loaded w hp next/\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,QJ.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter/\Ya(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs&Args&Lookup&_);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
destruct(Qbw.Yeb _ _ _ _ _ _ _ _(proj1 ProofBatch0156.Qh6.writer_callees)Lookup)as(x&E&Name& ->).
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
destruct(YdbC before copied(strlit "a")hp Mb Heap Align Cap Copy)as(Ptr&Fit&NamesCopy&Frame&HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy(seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n Yy)with 2952790016 in Limit;lia).
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Later)as[Names Dm By La Lp _ _ Other].
assert(Address:Ya w(strlit "addr")addr).
{ unfold Ya;rewrite La,(Ybf(strlit "addr")copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr. }
assert(Account:Ya w(strlit "a")hp)by(unfold Ya;rewrite Lp;exact Ptr).
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
assert(High:forall a,2952790016<=w2n a ->memory w a=memory before a).
{ intros a Sa;rewrite(Other a)by(right;lia);exact(HighCopy a Sa). }
exists(set_locals ls(dec_clock s)),loaded,value,hp,(Yab hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj AddrIn(conj ReadRun(conj Address(conj Account(conj _ _))))))).
- constructor;cbn[set_locals dec_clock globals memory].
+exact OldPtr.
+change(Yn w(Yab hp(n2w 56)));unfold Yn;rewrite Names;exact Next.
+exact Al.
+exact Span.
+intros key Ne;change(FLOOKUP(globals w)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+exact(eq_trans Dm Domain).
+exact(eq_trans By Byte).
+intros a _ Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
+exact High.
- constructor.
+exact OldPtr.
+change(Yn w(Yab hp(n2w 56)));unfold Yn;rewrite Names;exact Next.
+exact Al.
+exact Span.
+change(FLOOKUP(globals w)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+change(FLOOKUP(globals w)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+exact(eq_trans Dm Domain).
+exact(eq_trans By Byte).
+intros a Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
Qed.
End Path.
  Definition Yl06 {F}:=@Yl05 create_rest Yl04 F.
End QdQx.
Module QdQy.
Import QcF Qas.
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
Import Qcmf QbOj QEK Qai QG Qcb Qah Qit QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmk QdQv Qh6 QgO QGf Qbs QTy.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QdQw QdQx.
Theorem wd_cheap_create input ctxt s0 k out s bo arr idx w ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out credit_body s ->withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
refine(wd_credit_destroys input ctxt s0 k out s bo arr idx w ca D Out Site Input Order Lo HiKey Akey U P _).
intros Pos x R;exact(Yl06 s x ca M Akey Pos R).
Qed.
End QdQy.
Module QdQz.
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
Import Qcmf QbOj QEK Qai QG Qaf Qcb Qit QSv QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmk QbOy QhE QaM QaIk QY QdQy QgO QJ.
Theorem wd_row_create input ctxt s0 k out s bo arr idx w rows j count ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(YgU rows(n2w j)44) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->QJ.entry_call s(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock s)).
Proof.
intros D start Out Site State Order Lo Size Active Row U P(vs&Args&L&Tick).
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YJ _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybg s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch goal with|- cheap_destroys _ ?e=>set(en:=e)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YAB;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact Tick]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
exact(wd_cheap_create input ctxt s0 k out en bo arr idx w addr D Out Path(complete_tables_at_frame_layout s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P).
Qed.
End QdQz.
Module QdR0.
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
Import Qbc QT QU QQ Qaf QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmf QbOj QEK Qai QG Qaf Qcb Qah Qit QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmk QbOy QhE QaM QaIk QY QdQy QgO QJ.
Import QdQz SiteTracker QrD QeL Qbc Qcf.
Definition wd_caller {F}(en:state 64 F):=forall ls rt,QJ.entry_call en(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock en)).
Theorem wd_iter_create input ctxt s0 k out s t bo arr idx w rows j n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->lreach withdrawal_iteration s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Run))as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))as C.
destruct(QrD.lreach_dec _ _ _ _ _ _ _ Run)as[(Bad&_)|(raw&V&B1)];[discriminate Bad|].
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(YuY s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(QrD.lreach_dec _ _ _ _ _ _ _ B1)as[(Bad&_)|(amt&_&B2)];[discriminate Bad|].
lazymatch type of B2 with lreach _ ?YQs _ _=>set(b:=YQs)in*end.
destruct(QeL.Yl9 _ _ _ _ _ _ _ _ B2)as[(Bad&_)|(pc&ls&rt&val&mid& (vs&Args&Look&_) &Get&_&Tail)];[discriminate Bad|].
assert(Cb:code b=Yi)by exact C.
rewrite Cb in Look;pose proof(Yb3 8(strlit "u256_mul")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock b))mid _ Cb Get)as Data.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
destruct(QeL.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Left|(last&_&Right)]];[discriminate Bad| |pose proof(Qcf.lreach_sub _ _ _ _ Right)as Bad;cbn in Bad;intuition discriminate].
destruct(QeL.YFz _ _ _ _ _ _ Left)as(_& ->).
intros ls1 rt1 Enter;refine(wd_row_create input ctxt s0 k out _ bo arr idx w rows j n ls1 rt1 D Out At _ Order Lo Span Live _ U P Enter).
- lazymatch goal with|- withdrawal_complete_tables_layout ?g _ _ _ _=>refine(complete_tables_at_frame_layout mid g bo arr idx w eq_refl _)end.
exact(complete_tables_same_layout bo arr idx w b _ Mem G Dom Byte(complete_tables_at_frame_layout s b _ _ _ _ eq_refl W)).
- unfold Ya,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdR0.
Module QdR1.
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
Import Qcmf QbOj QEK Qai QG Qcb Qit QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmk QbOy Qdx QaM QaIk QdO QdQy QJ.
Import QdQz SiteTracker QrD QeL.
Import QdR0 QZx QdL3.
Theorem wd_loop_create input ctxt s0 k out bo arr idx w rows n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s -> (withdrawal_complete_tables_layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->lreach(While withdrawal_guard withdrawal_iteration)s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Order Lo Size Cap U P initial t j0 Site0 W0 Rows0 I0 N0 B0 Run.
set(I:=fun x=>reached Yas out(While withdrawal_guard withdrawal_iteration)x/\ withdrawal_complete_tables_layout x bo arr idx w/\Ya x(strlit "wd")rows/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n).
assert(Base:I initial)by(exact(conj Site0(conj W0(conj Rows0(conj N0(ex_intro _ j0(conj I0 B0))))))).
assert(Step:forall x y r flag,I x ->eval x withdrawal_guard=Some(ValWord flag) ->flag<>n2w 0 ->clock x<>0 ->evaluate(withdrawal_iteration,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->I y).
{ intros s mid r flag(Site&W&Rows&Nw&j&Iw&Bound)G Nz Tick Body[->| ->].
2:{ pose proof(YfF withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;contradiction. }
pose proof(Yc8K s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out Here((complete_tables_at_frame_layout)s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(Yhy(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(Yhy(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(Yhy(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))|].
split;[exact Mid|split;[exact Array|split;[exact Count|exists(j+1);split;[exact Inc|lia]]]]. }
destruct(Ykiu _ _ _ I _ _ Base Step Run)as[(Bad&_)|(s&flag& (Site&W&Rows&Nw&j&Iw&Bound) &G&Nz&Tick&Lex)];[discriminate Bad|].
pose proof(Yc8K s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
exact(wd_iter_create input ctxt s0 k out(dec_clock s)t bo arr idx w rows j n D Out Here(complete_tables_at_frame_layout s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Lex).
Qed.
End QdR1.
Module QdR2.
Import Qbe Qai Qaa.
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
Import Qaw QZ QeB.
Import alignment.
Import extra.
Import option.
Import Qcc Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QSv QYL QYE Qun QSB QZk QZl QvC QYZ.
Import QZB.
Import QPS QZP QZ5 QUG Qvs Qrg QbY Qac QeV QeB QdB Qab QdG QeW QdW QaP QT QU Qcc Qme QQ Qaf Qc4 QJ QN QjO QEK Qau Qit QZ Qaa Qas QG QY Qa8 Qai QaT Qs9 Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QZ2 QXG Qg2.
Import QVi QdIW.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQi QdR1 QdR0 SiteTracker QrD QeL Qcf Qg2 QbOy.
Theorem wd_local_credit input ctxt s0 k u bo arr pl rows n bs cell en s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YiM u ->reached YiM u wb s ->Yj s=Yj u ->Ya s(strlit "pl")pl ->YbT u bo arr pl rows n bs cell ->YcO u bs ->lreach wb s withdraw_credit_call en ->wd_caller en.
Proof.
intros D start U P AtCall AtBody Frame Pls CatU LinkU Way.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:0<=clock u)by lia.
destruct(YS7 YeYJ YiM start u 0 withdrawal_after_block_record M Base U P AtCall Tu)as(b0&out&_&Out&_&CallSite).
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(Yyf u s bo arr pl rows n bs cell Mu Frame CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Csx:code s=Yi)by exact(YJ _ _(proj1 Mu)_ _ AtBody).
rewrite wb_shape in Way.
destruct(QeL.lreach_seq _ _ _ _ _ Way)as[(E&_)|[In|(mid&New&Rest)]];[discriminate E|apply QeL.YFz in In as(Bad&_);discriminate Bad|].
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg0M start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(Ytx start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yl;apply Older;rewrite Yo by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yig _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At,Rest.
destruct(QrD.lreach_dec _ _ _ _ _ _ _ Rest)as[(E&_)|(cnt&ReadN&Rest1)];[discriminate E|].
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(QrD.lreach_dec _ _ _ _ _ _ _ Rest1)as[(E&_)|(ptr&ReadP&Rest2)];[discriminate E|].
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(QrD.lreach_dec _ _ _ _ _ _ _ Rest2)as[(E&_)|(i&Zv&Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as<-.
match type of Rest3 with lreach _ ?st _ _=>set(b:=st)in*end.
destruct(QeL.lreach_seq _ _ _ _ _ Rest3)as[(E&_)|[In|(last&_&Later)]];[discriminate E| |pose proof(Qcf.lreach_sub _ _ _ _ Later)as Bad;cbn in Bad;intuition discriminate].
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b).
{ assert(A1:=reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ ReadN eq_refl)).
assert(A2:=reached_child _ _ _ _ _ _ A1(dec_run _ _ _ _ _ _ ReadP eq_refl)).
assert(A3:=reached_child _ _ _ _ _ _ A2(dec_run(strlit "i")One(panLang.Const(n2w 0))_(set_var(strlit "wd")(ValWord rows)(set_var(strlit "nwd")(ValWord n)mid)) (ValWord(n2w 0))eq_refl eq_refl)).
eapply reached_child;[exact A3|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YBR mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaT|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaT]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye6a input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(LinkM:Yiwv b w).
{ apply(Yoa mid b(w_bs w)eq_refl);rewrite<-Eq.
apply(Yix5 s mid bs base mid_heap ltac:(lia)ltac:(rewrite Eq,Ts;lia)H Hm ltac:(rewrite Ts;lia)Dom Byte(fun a L E=>Older a ltac:(lia)ltac:(lia)));exact(Yoa u s bs Frame LinkU). }
exact(wd_loop_create input ctxt s0 k out bo arr idx w rows(w2n n)D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb LinkM)Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)In).
Qed.
End QdR2.
Module QdR3.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK.
Import ast.
Import QagL QaP QagM QagN QagO Qagp.
Import Qagq Qcr9 QcrB Qcr2 Qcr8 Qcr5.
Import QcrC Qcr1 Qcr0.
Import SiteTracker QJ Qagp Qagq.
Import QcC Qav QTJ QdQi QbOy.
Local Abbreviation enc:=(Yh guestFn_process_withdrawals).
Local Abbreviation bl:=(Yh guestFn_create_ether).
Definition Yl07(p:prog 64):bool:=match p with|DecCall a _ f[Var Local k] (Seq(panLang.Call _ g _) (DecCall j _ h _ _))=>bool_decide(a=strlit "a" /\ f=strlit "get_account" /\ k=strlit "addr" /\ g=strlit "acct_copy" /\ j=strlit "nb" /\ h=strlit "u256_add") |_=>false end.
Definition Yl08(f:funname):=bool_decide(f=strlit "create_ether").
Definition Yl09(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>Yl08 f|_=>false end.
Definition Yl0A f:=Ykzc f.
Example wc_checks:forallb(Yrn Yl07 Yl08)(functions guestAst)=true/\ forallb(YaF(Yip Yl07(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip Yl07(fun _=>false))(fun _=>true)enc=true/\ forallb(YaF Yl09 Yl0A)(functions guestAst)=true/\ forallb(YaF(fun _=>false)Yl0A)(functions guestAst)=true/\ excludes_site(fun _=>false)Yl0A enc=true/\ List.filter Yl09(Qcf.subs enc)=[withdraw_credit_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yl0B {F}(s t:state 64 F):code s=Yi ->reached enc s bl t ->exists u ls rt,lreach enc s withdraw_credit_call u/\ QJ.entry_call u(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]bl ls rt/\t=set_locals ls(dec_clock u).
Proof.
intros C At;destruct wc_checks as(D&P&Top&T&Fm&H&Only).
destruct(Ygi Yl07(fun _=>false)Yl08 D P enc s t bl C Top eq_refl At eq_refl)as(p&u&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
unfold Yl08 in N;apply bool_decide_spec in N;subst f.
assert(Mk:Yl09 p=true)by(destruct p;try contradiction;destruct Here as(-> &_);reflexivity).
pose proof(YNS Yl09 Yl0A enc s p u T Fm H C Path Mk)as Lex.
assert(I:List.In p(List.filter Yl09(Qcf.subs enc)))by(apply List.filter_In;split;[exact(Qcf.lreach_sub _ _ _ _ Lex)|exact Mk]).
rewrite Only in I;destruct I as[<-|[]];destruct Here as(_& <-).
exists u,ls,rt;auto.
Qed.
End QdR3.
Module QdR4.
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
Import QdY Qfb Qik Qga Qoe Qlx Qn1 QkI QXO QgO QJ QQ QN QT Qb4.
Open Scope N_scope.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Definition wd_clear:=[(strlit "destroy_storage",Ykhk)].
Definition wd_cost P(p:prog 64):option N:=option_map Qfb.rc(Qga.cost(Qfb.known(YbW P)sharp_rows)Yey 40 p[]).
Definition wd_credit_quote:=wd_cost wd_clear credit_body.
Definition wd_credit_price:N:=186512071819953123387.
Example wd_credit_check:wd_cost wd_clear credit_body=Some wd_credit_price.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:List.Forall(Ya0 root start)P ->wd_cost P p=Some n ->YbY root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(Qga.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as<-|discriminate Q].
exact(Qga.YakI root start YoV Yey YGc Yken sharp_rows _ 40 _ o(YP5 F) (YEk _ _ _ G)C).
Qed.
Local Opaque wd_cost.
Lemma wd_create {F}(s:state 64 F):mapped s ->cheap_destroys credit_body s ->Ybr s credit_body wd_credit_price.
Proof.
intros M D.
assert(G:List.Forall(Ya0 credit_body s)wd_clear).
{ constructor;[|constructor].
intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-.
intros u r t k At _;exact(D u At r t k). }
intros r t k;exact(wd_cost_sound credit_body s wd_clear credit_body wd_credit_price G wd_credit_check s r t k(reached_root _ _)M).
Qed.
End QdR4.
Module QdR5.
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
Import QeB.
Import alignment.
Import extra.
Import option.
Import Qcc Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QYL.
Import QZl SiteTracker QdEO.
Import QZB.
Import QPS QZP QZ5 QUG Qvs Qrg QbY QaJ QeV QeB QdB Qab QdG QeW QdW QaP QT QU Qcc Qme QJ QN QEK Qau Qit Qas QG Qa8 Qai QaT Qs9 Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QZ2 Qg2.
Import QVi QdIW.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdFv QdEP Qic QdQi QdIi QdQl QcO Qrg QdFj Qaq Qfy QdEk.
Local Opaque evaluate.
Import Qcc.
Theorem Yl0C input ctxt s0 k high u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start high ->YA QG.entry_call start high ->YbR start high ->Yfx start(high+1) ->reached QG.entry_call start wb u ->high+1<=clock u ->exists bo arr pl rows n bs cell,Ya u(strlit "pl")pl/\YbT u bo arr pl rows n bs cell/\YcO u bs.
Proof.
intros D start U0 P0 Seeds Txs At Cut.
destruct withdraw_once as(Once&Lex&Mark&Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(YkBn start u _ _ _ Once Lex Mark C At)as(bb&caller&args&ls&rt&Rb&R&Site&Enter& ->).
rewrite Shape in R,Site.
change(high+1<=clock caller-1)in Cut.
destruct(Yk7c bb(strlit "process_withdrawals")YiM caller args eq_refl R Site)as(z1&v1&h&t0&E1&V&E2&E3&Lh&Lt&R1).
pose proof(Yay _ _ _ _(Yaa _ _ _ _ R1))as T5.
destruct(Yk5e input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&nib&Pl&Bs&Cat&Ch&Done).
destruct(Yk5m input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")YiM caller args(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs&Ms&Pls&Nu&Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof(proj1(proj2(proj2(proj1(proj1 Cs)))))as Link.
exists bo,arr,pl,rows,n,bs,cell.
split;[|split;[exact(Yyf caller(set_locals ls(dec_clock caller))bo arr pl rows n bs cell Ms eq_refl Cu)|exact(Yoa caller(set_locals ls(dec_clock caller))bs eq_refl Link)]].
unfold YN in Site;cbn in Site;destruct Site as(_& <-).
destruct Enter as(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pls;rewrite Pls in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-;reflexivity|discriminate Look].
Qed.
End QdR5.
Module QdR6.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ Qf4 Qe4 QiD Qfy Qgf QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YER Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi Qav.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab Qb4 QQ.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qac SiteTracker.
Import QgO Qav QcF.
Definition Yl0D(f:mlstring):bool:=negb(named(List.map strlit["clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"destroy_account";"destroy_storage";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"increment_nonce";"modify_state_commit";"move_ether";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_selfdestruct";"op_staticcall";"process_create_message";"process_message";"process_message_call";"run_frames";"set_account_balance";"set_code";"set_delegation";"start_child"])f).
Import FrameIterationWork QXO QTf.
Definition Yl0E:=[strlit "process_transaction";strlit "process_unchecked_system_transaction";strlit "process_withdrawals"].
Example top_paths:forallb(Ytg Yl0E Yls Yl0D)(functions guestAst)=true/\ excludes_site Yls Yl0D QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition Yl0F(start e:S):=exists h,reached QG.entry_call start YR h/\reached YR h clear_storage e.
Definition outside_price(start:S)p(s:S):=forall e,reached p s clear_storage e ->Yl0F start e \/Qb4.Ybr e YKK Ykhk.
Definition outside_body(start:S)p:=forall s,reached QG.entry_call start p s ->outside_price start p s.
Definition Yl0G(start:S):=outside_price start QG.entry_call start.
Theorem Yl0H start:mapped start ->outside_body start(Yh guestFn_process_transaction) ->outside_body start(Yh guestFn_process_unchecked_system_transaction) -> (forall s,reached QG.entry_call start wb s ->cheap_destroys wb s) ->Yl0G start.
Proof.
intros M Tx Sys Wd e Path.
destruct(YnS Yl0E Yls Yl0D(proj1 top_paths)_ _ _ _(proj1 M) (proj2 top_paths)Path ltac:(vm_compute;reflexivity))as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QcF.YbD _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold Yl0E,named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | |discriminate];apply bool_decide_spec in N;subst f.
- pose proof(QdEk.YXb x _ args b ls rt(Yh guestFn_process_transaction)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Tx _ Body e Inside).
- pose proof(QdEk.YXb x _ args b ls rt(Yh guestFn_process_unchecked_system_transaction)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Sys _ Body e Inside).
- pose proof(QdEk.YXb x _ args b ls rt(Yh guestFn_process_withdrawals)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
right;exact(Wd _ Body e Inside).
Qed.
End QdR6.
Module QdR7.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qaw QcE Qb7 Qf4 Qe4 QbS QiD Qfy QcK QcL Qgf QuH Qxp QVt Q4w.
Open Scope N_scope.
Import QcO QbS.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YER Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi Qav Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab QQ.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qcc Qg2 Qac SiteTracker Qrg Qaq.
Import QgO Qav QcF Qdk QeT.
Definition Yl0I:=[strlit "create_ether"].
Definition Yl0J(f:mlstring):bool:=named(List.map strlit["_decode_step";"_decode_witness_node";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"_rlp_validate_items_body";"add_balance_change";"add_code_change";"add_nonce_change";"add_storage_write";"alloc";"bal_ensure_account";"bal_list_remove_idx";"bal_remove_change";"bswap64";"compact_to_nibbles";"create_ether";"decode_account_from_leaf";"decode_witness_to_mpt";"get_code";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_del";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";"htab_new";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"htab_union_into";"idx_start_account";"idx_start_storage";"incorporate_tx_into_block";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"lst_new";"lst_push";"lst_upsert_idx";"memcpy";"memeq";"memzero";"merge_tx_into_block";"mpt_fail";"mul64x64";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"nodedb_lookup";"process_withdrawals";"record_pre_state_read";"remove_storage_write";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"st_le32";"st_le64";"state_fresh_tx";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_eq";"u256_from_be";"u256_mul";"update_builder_from_tx";"ws_account_leaf";"ws_get_account_optional";"ws_get_code";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"])f.
Example wd_paths:forallb(Ytg Yl0I Yls Yl0J)(functions guestAst)=true/\ excludes_site Yls Yl0J wb=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem Yl0K:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->cheap_destroys wb sys).
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k((D&Un) &Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yi4 2 _ _ _ _ Root)as R.
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(Yl0C input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold YeT in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Yf6(set_clock k s0)M0 B(Yf7 _(proj1 M0)Sites0))as(U0&P0).
destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkBn _ sys _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&At&Site&Enter&Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call(set_clock k s0)YiM caller)by exact(reached_trans _ _ _ _ _ _ Rb(Yaa _ _ _ _ At)).
assert(Body:reached YiM caller wb sys).
{ rewrite Eq;unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:Yj sys=Yj caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(YdT 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:Yj caller=Yj(YdT 2 sys))by exact(eq_sym Frame).
refine(cheap_through Yl0I Yl0J wb sys(proj1 wd_paths)(proj2 wd_paths)C _).
intros f q x args1 b ls1 rt1 N Ac Here En.
unfold Yl0I,named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Root Ac))as Mx.
pose proof(QdEk.YXb x _ args1 b ls1 rt1(Yh guestFn_create_ether)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as Ebody;subst b.
pose proof(QcF.YbD _ _ _ _ _ _ _ _ _ Ac Here En)as Path.
set(st:=set_locals ls1(dec_clock x))in*.
destruct(Yl0B sys st C Path)as(en&locals&ret&L&Ent&Esite).
pose proof(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl(Yyf _ _ _ _ _ _ _ _ _ Ms Back Prior) (Yoa _ _ _ Back Link)L locals ret Ent)as Cheap.
rewrite Esite;exact Cheap.
Qed.
End Facts.
End QdR7.
Module QdR8.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qf4 Qe4 QiD Qfy QcK QcL Qgf QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YER Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi SiteTracker.
Import QgO QcF Qdk QeT.
Import FrameIterationWork Qa4 QXO QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Lemma Yb4D(start s:S)p u:reached QG.entry_call start driver s ->reached driver s p u ->p=driver \/p=Seq Yb8 stop \/p=Yb8 \/p=stop \/exists h,reached QG.entry_call start YR h/\reached YR h p u.
Proof.
intros Root Path;induction Path as[|q t p u Before IH Child];[now left|].
destruct IH as[->|[->|[->|[->|(h&At&Way)]]]].
- change(child_run(Dec(strlit "go")One(Const(n2w 1)) (Seq Yb8 stop))t p u)in Child.
inversion Child;subst;right;left;reflexivity.
- inversion Child;subst;[right;right;left|right;right;right;left];reflexivity.
- unfold Yb8 in Child;inversion Child;subst.
+right;right;right;right;exists(dec_clock t);split;[exact(reached_trans _ _ _ _ _ _ Root(reached_child _ _ _ _ _ _ Before Child))|apply reached_root].
+right;right;left;reflexivity.
- inversion Child.
- right;right;right;right;exists h;exact(conj At(reached_child _ _ _ _ _ _ Way Child)).
Qed.
Lemma outside_driver start:outside_body start driver.
Proof.
intros s Root e Way;left;destruct(Yb4D start s _ _ Root Way)as[E|[E|[E|[E|J]]]];try discriminate E;exact J.
Qed.
Theorem Yl0L:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_transaction)) ->covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_unchecked_system_transaction)) ->covered_starts(fun _ _ s0 k=>Yl0G(set_clock k s0)).
Proof.
intros Tx Sys;refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _ Tx(Yad _ _ Sys(Yl0K Ycw YeF))))).
intros input ctxt s0 k((M&_) &T&S0&W);exact(Yl0H _ M T S0 W).
Qed.
End QdR8.
Module QdR9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import QT QN QdC Qhh Qab.
Import lemmas.
Import SourceSemantics.
Import QT QN Qj4 QbL QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qhh.
Import Base.
Import Parameters.
Import panSem.
Import QiP Qhh QT Qav QaW QcC QaH Qab Qaq QJ Qc9 Qcd QN QG.
Import QdC QcHJ QaX.
Import panLang.
Open Scope N_scope.
Local Abbreviation Yh3:= (Yh guestFn_frame_start).
Local Definition startup_name(f:funname) :=bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue") |_=>false end.
Local Definition startup_call_mark p:=Yb6R(strlit "frame_start")p.
Local Definition startup_tail_mark p:=Yb6U p||YhpG p.
Local Example startup_origins_checked:YAU startup_body_mark Ymt startup_name/\ YAU startup_call_mark startup_tail_mark Ymt/\ excludes_site(Yip startup_body_mark Ymt)(fun _=>true)QG.entry_call=true/\ excludes_site(Yip startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true/\ startup_body_mark QG.entry_call=false/\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>startup_name f|_=>false end.
Local Example only_startup_call:List.forallb startup_call_mark(YeM invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark Yh3=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:YhpG p=true ->p=Qhh.YY5.
Proof.
unfold YhpG;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call&Zero).
apply Yb6V in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.
Local Definition prologue_name(f:funname) :=bool_decide(f=strlit "frame_prologue").
Local Definition prologue_mark(p:prog 64) :=match p with Seq _(Dec k _ _(Seq(If _(Dec v _ _ _)_)_)) =>bool_decide(k=strlit "msg")&&bool_decide(v=strlit "v") |_=>false end.
Local Definition invokes_prologue(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>prologue_name f|_=>false end.
Local Definition prologue_call:prog 64:=match Yh3 with Dec _ _ _(Dec _ _ _(Seq c _))=>c|_=>panLang.Skip end.
Local Example prologue_origins_checked:YAU prologue_mark Ymt prologue_name/\ excludes_site(Yip prologue_mark Ymt)(fun _=>true)QG.entry_call=true/\ prologue_mark QG.entry_call=false/\prologue_mark prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example only_prologue_call:YeM invokes_prologue QG.entry_call=[prologue_call].
Proof. vm_compute;reflexivity. Qed.
Local Example prologue_route_checked:unique_route[declaration_tail;declaration_tail;seq_first]invokes_prologue Yh3 prologue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem Yl0M {F}(start entry:state 64 F):code start=Yi ->reached QG.entry_call start Yh3 entry ->exists caller,Yj entry=Yj caller/\clock entry+1<=clock caller/\ (reached QG.entry_call start Yce caller \/ (reached QG.entry_call start Qhh.YY5 caller/\reached Qhh.YY5 caller Yh3 entry)).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0&P0) & (D1&P1) &E0&E1&Off0&Off1).
destruct(Ygi _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit startup_body_checked)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]); [discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Tick:clock(set_locals ls(dec_clock s))+1<=clock s).
{ destruct Enter as(vs&_&_&Nz);change(clock s-1+1<=clock s);lia. }
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc3 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply Yb6V in Exact.
change(p=start_call)in Exact;subst p.
destruct(Ygi _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At eq_refl)as(parent&pre&Path&InTail& [Tail|(g&a&l&r&Bad&_)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Yb6Y in Root;subst parent.
exists s;split;[reflexivity|split;[exact Tick|left]].
change(child_run(Seq start_call YpL)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|split;[exact Tick|right]].
unfold Qhh.YY5 in InTail.
inversion InTail;subst;split;[exact Path|].
eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Edge].
Qed.
Import Qbx.
Theorem Yl0N {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start prologue en ->exists entry,reached QG.entry_call start Yh3 entry/\ Yj en=Yj entry/\clock en+1<=clock entry/\reached Yh3 entry prologue en.
Proof.
intros Code Visit.
destruct prologue_origins_checked as((D0&P0) &E0&Off0&Mk).
destruct(Ygi _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit Mk)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_prologue p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc3 invokes_prologue _ _ _ _ Code At Mark)as Member.
rewrite only_prologue_call in Member;destruct Member as[<-|[]].
destruct(YeW _ _ _ _ _ _ prologue_route_checked Code At)as(entry&Origin&Follow).
assert(Same:Yj s=Yj entry/\clock s=clock entry).
{ destruct Follow as(b1&u1&B1&R1&b2&u2&B2&R2&b3&u3&B3&R3&_& <-).
cbn in B1;injection B1 as<-;cbn in B2;injection B2 as<-;cbn in B3;injection B3 as<-.
cbn[Yh guestFn_frame_start body]in R1.
inversion R1;subst;clear R1;inversion R2;subst;clear R2;inversion R3;subst;split;reflexivity. }
destruct Enter as(vs&_&_&Nz).
exists entry;split;[exact Origin|split;[exact(proj1 Same)|]].
split;[rewrite<-(proj2 Same);change(clock s-1+1<=clock s);lia|].
exact(reached_child _ _ _ _ _ _(YdH _ _ _ _ _ Follow)Edge).
Qed.
End QdR9.
Module QdRA.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qf4 Qe4 QiD Qfy Qgf QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YER Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi Qav.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab QQ.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qac SiteTracker.
Import QgO Qav QcF.
Import FrameIterationWork Qa4 QXO QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qhh QdR8.
Definition Yl0O(p:prog 64):bool:=match p with|Seq(panLang.Call(Some(None,None))f[])(panLang.Return(Const _))=>bool_decide(f=strlit "frame_start")|_=>false end.
Definition before_child(f:mlstring):bool:=negb(named(List.map strlit["generic_call";"generic_create";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_staticcall";"start_child"])f).
Example child_paths:forallb(Ytg[strlit "run_frames"]Yl0O before_child)(functions guestAst)=true/\ excludes_site Yl0O before_child QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma child_price(start s:S):mapped start ->reached QG.entry_call start YY5 s ->outside_price start YY5 s.
Proof.
intros M R e At.
destruct(YnS _ _ _(proj1 child_paths)_ _ _ _(proj1 M) (proj2 child_paths)R ltac:(vm_compute;reflexivity))as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QdEk.YXb x _ args b ls rt driver(path_mapped _ _ _ _ M Ac)En ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
exact(outside_driver start _(QcF.YbD _ _ _ _ _ _ _ _ _ Ac Here En)e(reached_trans _ _ _ _ _ _ Inside At)).
Qed.
End QdRA.
Module QdRB.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qf4 Qe4 QiD Qfy Qgf QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YER Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi Qav.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab QQ.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qac SiteTracker Qaq.
Import QgO Qav QcF.
Import FrameIterationWork Qa4 QXO QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QbEl Qcf QdR8.
Definition harmless f:=Yl0D f&&negb(named(List.map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"verify_stateless_new_payload"])f).
Lemma Yl0P:forallb(YaF Yls harmless)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition routes p names:=forallb(fun q=>negb(Yls q))(Qcf.subs p) &&forallb(fun f=>harmless f||named names f)(Qcf.callees p).
Local Opaque harmless Yls.
Definition route_price(start:S)p(s:S)f:=forall q x args b ls rt,lreach p s q x ->YN q f args ->QJ.entry_call x f args b ls rt ->outside_price start b(set_locals ls(dec_clock x)).
Lemma destroy_matches:Yls clear_storage=true.
Proof. vm_compute;reflexivity. Qed.
Theorem outside_routes start p s names:mapped s ->routes p names=true -> (forall f,named names f=true ->route_price start p s f) ->outside_price start p s.
Proof.
intros M R K e Visit;unfold routes in R;apply andb_true_iff in R as[No Calls].
destruct(YfVH _ _ _ _ Visit)as[L|(q&x&f&args&b&ls&rt&L&H&E&Rest)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite destroy_matches in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YKG _ _ _ _(lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|N];[|exact(K f N q x args b ls rt L H E e Rest)].
pose proof(Ydb _ _ _ _(proj1 M)L)as C.
pose proof(YeP _ _ Yl0P x f args b ls rt C E A)as Ex.
pose proof(YaU _ _ Yl0P b(set_locals ls(dec_clock x))_ _ C Ex Rest)as Z.
rewrite destroy_matches in Z;discriminate.
Qed.
Definition outside_writer start p f:=forall s,reached QG.entry_call start p s ->route_price start p s f.
Lemma delegate_body start p s f b:mapped start ->reached QG.entry_call start p s -> (exists ps sh,FLOOKUP Yi f=Some(ps,(b,sh))) ->outside_body start b ->route_price start p s f.
Proof.
intros M R D K q x args bd ls rt L H E.
pose proof(reached_trans _ _ _ _ _ _ R(Yaa _ _ _ _ L))as A.
pose proof(QdEk.YXb x f args bd ls rt b(path_mapped _ _ _ _ M A)E D)as X;subst bd.
exact(K _(QcF.YbD _ _ _ _ _ _ _ _ _ A H E)).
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
End QdRB.
Module QdRC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdg QbP QcC QaEr Qaf Qaq QaW QaH Qak Qaj QaEv.
Local Opaque evaluate Yi guestAst.
Lemma Yl0Q {F}(s t:state 64 F)v:evaluate(YbAR,s)=(Some(panSem.Return v),t) ->Yx t=Yx s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem Yl0R {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Ya1 en ->exists prep,reached QG.entry_call start preparation prep/\reached preparation prep Ya1 en/\Yx en=Yx prep.
Proof.
intros C Site;destruct depth_origins as((D&P) &Only).
destruct(Ygi _ _ _ D P QG.entry_call start en Ya1 C eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:YbqW p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc3 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(YkS _ _ _ _ _ A C Seen eq_refl)as(u5&P5&X5).
destruct(YkS _ _ _ _ _ B C P5 eq_refl)as(u6&P6&X6).
destruct(YkS _ _ _ _ _ D1 C P6 eq_refl)as(u7&P7&X7).
destruct(YkS _ _ _ _ _ E C P7 eq_refl)as(u8&P8&X8).
exists u8;split;[exact P8|];split.
- eapply reached_child;[|exact Edge].
eapply reached_child;[|exact X5].
eapply reached_child;[|exact X6].
eapply reached_child;[|exact X7].
eapply reached_child;[apply reached_root|exact X8].
- change(Yx s=Yx u8).
assert(G5:Yx s=Yx u5)by(unfold YbAW in X5;inversion X5;subst;reflexivity).
assert(G6:Yx u5=Yx u6)by(unfold YbAX in X6;inversion X6;subst;reflexivity).
assert(G7:Yx u6=Yx u7).
{ pose proof(YJ _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAR,One)))by(vm_compute;reflexivity).
unfold Y84 in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Yl0Q _ _ _ H)end. }
assert(G8:Yx u7=Yx u8)by(inversion X8;subst;reflexivity).
now rewrite G5,G6,G7,G8.
Qed.
End QdRC.
Module QdRD.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qaw QcE Qb7 Qf4 Qe4 QbS QiD Qfy QcK QcL Qgf QuH QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO QbS QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YER Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi Qav QcC Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab Qb4 QQ.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qac SiteTracker.
Import QgO Qav QcF Qdk QeT.
Import FrameIterationWork Qa4 QXO QTf QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdR8 Q1F QdRB QdRC QaH Qdg QxB QczJ QcSY.
Definition Yl0S(f:funname):=bool_decide(f=strlit "destroy_storage").
Lemma Yl0T:forallb(Yrn Yls Yl0S)(functions guestAst)=true/\ forallb(YaF(Yip Yls(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip Yls(fun _=>false))(fun _=>true)QG.entry_call=true/\ Yls QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yl0U(start e:S):mapped start ->reached QG.entry_call start clear_storage e ->Y3u e ->Qb4.Ybr e YKK Ykhk.
Proof.
intros M R(tx&tab&Ts& (_&Slot) &Root).
destruct Yl0T as(D&P&Top&Off).
destruct(Ygi Yls(fun _=>false)Yl0S D P QG.entry_call start e clear_storage(proj1 M)Top Off R destroy_matches)as(p&u&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
unfold Yl0S in N;apply bool_decide_spec in N;subst f.
destruct(Ykhq u _ _ _ _(YJ _ _(proj1 M)_ _ Path)En)as(_&a&A).
refine(YkU7 e inner_limit(path_mapped _ _ _ _ M R)_ ltac:(vm_compute;reflexivity)).
exists tx,tab,a;refine(conj Ts(conj Slot(conj _(or_introl Root))));rewrite E;exact A.
Qed.
Theorem Yl0V:covered_starts(fun _ _ s0 k=>YiO9(set_clock k s0)1).
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)YeF)).
intros input ctxt s0 k((D&Facts) &Meter&_).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
exact(proj2(YjRU input ctxt s0 k 0 D U1 P1 Res(fun _=>conj Sys Tx))(N.le_0_l _)).
Qed.
Theorem Yl0W:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)Ya1).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yl6 1 _ Yl0V))).
intros input ctxt s0 k((M&_) &Writers)depth Site.
destruct(Yl0R _ _(proj1 M)Site)as(prep&At&Step&Same).
refine(outside_routes _ Ya1 depth[strlit "set_delegation"] (path_mapped _ _ _ _ M Site)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
intros q x args b ls rt L H E e R.
pose proof(Yaa _ _ _ _ L)as Lex.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Lex))as Mx.
pose proof(QdEk.YXb x _ args b ls rt YcA Mx E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
pose proof(QcF.YbD _ _ _ _ _ _ _ _ _ Lex H E)as V.
destruct(Writers _ _ _(Yi4 1 _ _ _ _ At)(Yi4 1 _ _ _ _ Step)Same(Yi4 1 _ _ _ _ V))as(_&_&_&Empty&_).
right;refine(Yl0U _ _ M(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ V R))_).
exact(Empty _(Yi4 1 _ _ _ _ R)ltac:(change(1<=clock e+1);lia)).
Qed.
End QdRD.
Module QdRE.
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
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qat Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ.
Import Q7Z Q7f QaM ProtectedGlobal Qak QEm.
Import Qkp Q8J QHm Qiz Qp9 Q8l Qbo Q7u QaV.
Import extra.
Import Q5r Qbc QaXf QdP SiteTracker QxR QeX Qh1 QbL Qcb.
Import Qb2z Qb2j Qbs QbXr QaE Qdj QcEp Qb33 QRA Qs6 Qey QcV QVw Qb2y QbXR.
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Definition Yl0X(flag:bool)(p:prog 64):bool:=match p with|Seq(panLang.Call(Some(None,None))f _)_=>bool_decide(f=edit_name flag) |_=>false end.
Section Edit.
Variable flag:bool.
Local Abbreviation cut:= (before_mark(Yl0X flag)Yqg).
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f:=bool_decide(f=edit_name false) ||bool_decide(f=edit_name true) ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YQt allowed cut=true/\ (keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true.
Proof. destruct flag;vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=(if flag&&negb balance then[edit_args balance]else[]) /\ FLOOKUP Yi(edit_name balance)=Some(edit_params balance,(YrG balance,One)).
Proof. destruct flag,balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance(caller:state 64 F)args body ls rt key:code caller=Yi ->args=edit_args balance ->Ya caller(strlit "sender")key ->QJ.entry_call caller(edit_name balance)args body ls rt ->body=YrG balance/\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C ->S(vs&A&Look&Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold Ya in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as<-|discriminate A].
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as<-;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Theorem Yl0Y target(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path(Yl0X flag)target e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b) -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall balance u v r,reached Yf4 price(YrG balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YrG balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YP<=w2n bo -> (forall b len a,regions b len ->YC b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory v a=memory u a) ->watch u ->watch v) -> (forall u v r,reached Yf4 price YsD u ->evaluate(YsD,u)=(Some(panSem.Return r),v) -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(YAD _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAa _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YYM start price lower bo M(Yac _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|exact(Wdata u v(f_equal(@memory _ _)Fr)Wu)]. split;[change(YcK bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(Yil tx storage(Yj v));rewrite Fr;exact Eu. }
assert(Calls:YlE cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yaa _ _ _ _ At)as R;pose proof(YeX cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y7j(Yl0X flag)Yqg s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yj z)eq_refl).
pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(Yf2 _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct(flag&&negb balance)%bool;[destruct Actual as[Eq|[]]|contradiction].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaP _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B; [exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YsD,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split;[|exact(Wprice en z val Inner Exec High Wu)]. exact(conj Lz(conj Cz(Yekw bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split;[|exact(Wdata en z(f_equal fst Data)Wu)]. split;[exact Lz|split;[exact Cz|]];unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yj last)e(eq_sym Last)).
refine(Y1a _ s pair(proj1 Ms)YQt allowed Calls _ _(proj1 edits_checked)s last _(lr0 _ _)Before Logic.I(Frame s(Yj s)eq_refl(conj Init StartW))).
intros p Sp;apply Ydrb;exact(Ycqw cut s pair p Sp).
Qed.
End Edit.
End QdRE.
Module QdRF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qat Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 Qbj QT QaJ.
Import QRK QaM ProtectedGlobal Qak QEm.
Import Qkp Q8I Q8J QHm Qiz Q0I Q8l QU6 Q7u Q9J Qbw.
Import extra.
Import Qb2o Qb2y SiteTracker QbL Qcb.
Import Qb2z Qb30 QxO.
Local Abbreviation mark:=(Yfv "acct").
Import Qb33 QdRE.
Section Site.
Variable flag:bool.
Variable target:prog 64.
Local Example shape_checks:first_before mark(Yl0X flag)YtI=Some second_account_site/\ arithmetic_prefix mark YtI=true/\spine_slot mark(strlit "sender")YtI=true/\ second_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]Yqg.
Proof. destruct flag;vm_compute;repeat split;reflexivity. Qed.
Import Qb32 QVw Qdj.
Theorem Yl0Z input ctxt s0 k out p e lower key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YtI p ->caller_path(Yl0X flag)target e YtI p ->lower<=clock e ->Ya p(strlit "sender")key ->exists bound,reached YtI p Yqg bound/\ caller_path(Yl0X flag)target e Yqg bound/\ Ya bound(strlit "sender")key/\ forall bs pl rows n bo arr tx log buf c dir floor(regions:word 64->N->Prop),w2n YG<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->query_owned regions key ->YcK bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->YcK bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\ (forall b len a,regions b len ->YC b len a ->memory bound a=memory p a) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yil tx storage p ->Yil tx storage bound.
Proof.
intros D start U P Out Site Path Cut Sender.
destruct shape_checks as(First&Pure&Slots&Shape).
destruct(Yw0 mark(Yl0X flag)_ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y9u _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yyx _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YRu(Yl0X flag)target e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]Yqg eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YFA input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx Key High Q Layout Scan].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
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
assert(Ee:Yil tx storage en).
{ change(Yil tx storage s);unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;specialize(High b len I);lia)Low Tx Key U P Ls Ce Q Name Run ltac:(lia)Below Above Ee).
Qed.
End Site.
End QdRF.
Module QdRG.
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
Import Qagc QT Qaan QU QQ Qac QJ Qab Qbk QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qagd QdM Qbk Qaa QbXR QCO Qh6 QdQv QgO QdIW Qav Qqf.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition Yl0a f:=copy_allow f||in_list point_reach f.
Example edit_closed:forallb(YaF Yls Yl0a)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yl0b {F} p(s t:state 64 F):code s=Yi ->excludes_site Yls Yl0a p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(YaU _ _ edit_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Theorem Yl0c {F} root(start b t:state 64 F)balance hp:mapped start ->reached root start(YgNz balance)b ->Yn b hp ->w2n hp<=w2n Yy ->YgO1 b balance ->reached(YgNz balance)b clear_storage t ->exists mid,reached root start YxN mid/\reached YxN mid clear_storage t/\ YdTy b mid hp(Yab hp(n2w 56)) /\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yy/\ Ya mid(strlit "a")hp/\ FLOOKUP(locals mid)(strlit "addr")=FLOOKUP(locals b)(strlit "addr").
Proof.
intros M R H Hi Amount Run;pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(seq_head _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Copy&Rest)]];[discriminate Bad|exfalso;refine(Yl0b _ _ _(proj1 Mb)_ Bad);vm_compute;reflexivity|].
destruct(YdU0 b u hp Mb H Hi Copy)as(A&Room&G&Old).
destruct(seq_head _ _ _ _ _ Rest)as[(Bad&_)|[Bad|(mid&Put&Commit)]];[discriminate Bad|exfalso;refine(Yl0b _ _ _(proj1(YI _ _ _ _ Copy Mb))_ Bad);destruct balance;vm_compute;reflexivity|].
assert(Width:forall v,eval u(YgNx balance)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v Ev;destruct balance.
- destruct(Ydi b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
change(FLOOKUP(locals u)(strlit "amount")=Some v)in Ev;rewrite Bind in Ev;cbn[YE8]in Ev;rewrite FLOOKUP_UPDATE in Ev.
specialize(Amount eq_refl v Ev);lia.
- pose proof(YgO0 u _ _ v Ev);lia. }
set(off:=YgNw balance);assert(Small:off<=8)by(unfold off,YgNw;destruct balance;lia).
assert(At:w2n(hp+n2w off)%w=w2n hp+off)by(apply Yo;pose proof(w2n_lt Yy);lia).
destruct(YNo _ _ u mid None _ 32(Ybg u _ hp(n2w off)A)ltac:(rewrite At;pose proof(w2n_lt Yy);lia)Width Put)as(Gm&Writes).
exists mid;split;[eapply reached_child;[eapply reached_child;[exact R|apply seq_right_run;exact Copy]|apply seq_right_run;exact Put]|].
split;[exact Commit|split].
2: { split;[exact Room|].
destruct(Ydi b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
pose proof(proj1(YeUt u mid _ _ Put))as L.
split;[unfold Ya;rewrite L;exact A|rewrite L,Bind;cbn[YE8];rewrite FLOOKUP_UPDATE;reflexivity]. }
split;[rewrite Gm;exact G|].
intros a Low;rewrite Writes;[apply Old;exact Low|left;lia].
Qed.
End QdRG.
Module QdRH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qat Qay Qas Qab QU Qad Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QJz Qbj QT QaJ.
Import QaM QwH ProtectedGlobal Qak QEm.
Import QHm Qiz Q9J Qbw.
Import extra.
Import SiteTracker QbL Qcb.
Import QbXR Qaan QbXS QxO Qbs QVw Qb32 QgO QaJ QdRG Qh6 QdIW Qcf QY.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem Yl0d input ctxt s0 k out s t lower balance bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out(YrG balance)s -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->reached(YrG balance)s clear_storage t ->lower<=clock t ->exists mid,reached(YrG balance)s YxN mid/\ reached YxN mid clear_storage t/\ YcK bs pl rows n bo arr tx log buf regions mid/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\ (forall b len a,regions b len ->YC b len a ->memory mid a=memory s a) /\ Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yil tx storage s ->Yil tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(YrG balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(step_call(strlit "a")One(strlit "get_account") [Var Local(strlit "addr")] (YgNz balance)s Yls clear_storage t ltac:(destruct balance;vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Run)as[(pc&ls&rt&Ent&At0)|(pc&ls&rt&value&z&Ent&Get&Shape&Ret&Rest)].
{ pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Ms)Ent)as E;change(pc=Yh guestFn_get_account)in E;subst pc.
exfalso;refine(Yl0b _(set_locals ls(dec_clock s))_(proj1 Ms)_ At0);vm_compute;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Self(bound_run _ _ _ _ _ _ _ _ _ Ent))as Enter.
pose proof(reached_child _ _ _ _ _ _ Self(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Get Shape Ret))as Next.
destruct Ent as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with reached _ ?st _ _=>set(b:=st)in*end.
destruct(YFA input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(Yay _ _ _ _ Rest)as Rem;change(clock t<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))as(Lz&Cz&Kz).
assert(Amount:YgO1 b balance).
{ intros Bal x X;apply(YgO4 start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(Yl0c _ s b t balance h Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yab h(n2w 56))in*.
assert(Ht:Yn mid top)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbj.reached_byte_order _ _ _ _ At);symmetry;exact(Qbj.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid;split;[exact At|split;[exact Commit|split]].
- exact(Y18 b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+intros base len a Inside W. destruct W as[Left Right].
destruct(Bounds h Hp base len Inside)as(_&_&Hi).
rewrite(Old a ltac:(lia));exact(Kz base len a Inside(conj Left Right)).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(Yekw bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QdRH.
Module QdRI.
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
Import Qh7 Qdj Qhx.
Import lemmas.
Import QaD.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qs8 QaE QaT Qa0 QaP QaZT QbO QaZU Qa8 Qau QEK QdQ QhD Qit Qaak Qaal Qaap QZ QDH QSv Q1F Qaaq Qbc QhJ QdIW QgO Qh6 Qqf Qcf.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEK QhD QaE Qit QdQ QbC Qa0 QZ QaL.
Open Scope N_scope.
Import Qau QbO Qbh Qa8 QdB QQ.
Import Parameters.
Import Ast.
Import QJC QT Qab QN QJ QU Qay QaT QDH QaD Qa0.
Import extra.
Import QcEn Q1F Qdj QSv QaD QhJ QcEo QdQv.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Theorem Yl0e(s e:state 64 F)val:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->query_owned extra key ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor extra storage s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->reached commit s clear_storage e ->Y3u e.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q(Lu&Cu&J&Cap&Sl&Rt)A V Run.
destruct(seq_head _ _ _ _ _ Run)as[(Bad&_)|[Lft|(u&Write&Rest)]];[discriminate Bad|avoid_wd(proj1 M)Lft|].
destruct(Yd3K s u(strlit "set_account") (Var Local(strlit "addr")) (Var Local(strlit "a")) (Yh guestFn_set_account)key val(proj1 M)ltac:(vm_compute;reflexivity)A V Write)as(en0&fin0&rv0&Exec0&K0&Val0&Entry0&Exit0).
assert(Me0:mapped en0)by(change(mapped(Yj en0));rewrite Entry0;exact M).
destruct(YaE(YFd TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en0 fin0 rv0 eq_refl Exec0)as(u0&Put0&End0).
pose proof(eq_trans Exit0(Ykd _ _ _ _ End0))as Out0.
destruct(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage s en0 Entry0(conj Lu(conj Cu(conj J(conj Cap(conj Sl Rt))))))as(L0&C0&J0&Cap0&Sl0&Rt0).
destruct(ordinary_sender_write_call en0 u0 bs pl rows n bo arr tx log buf cell dir floor extra(Var Local(strlit "addr"))(Var Local(strlit "a"))key val Me0 L0 C0 Low Past Tx Floor Cell Buf Code J0 Cap0 K0 Val0 Q Put0)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl0)as(Sv&Root).
pose proof(YI _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached(DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0)_ _ _=>destruct(step_call key0 sh0 f0 xs0 tail0 u Yls clear_storage e ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rest)as[(body&ls&rt&Ent&At)|(pc&ls&sh&v&mid& (vs&Args&L&_) &Call&_&_&Tail)]end.
{ pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)Ent)as E;change(body=Yh guestFn_acct_is_empty)in E;subst body;avoid_wd(proj1 Mu)At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
set(b:=set_var(strlit "e")v(set_locals(locals u)mid))in Tail.
pose proof Lv as((h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybq _ _ _ _ _ Tr InPeer)as(xs&q0&ys&Eq& (Access&Field) &_).
assert(Up:Y3u b).
{ exists tx,storage;unfold Yao,Yep,Yl;change(globals b=globals u)in G;change(memory b=memory u)in Mem;change(memaddrs b=memaddrs u)in D.
rewrite G,Mem,D;change(FLOOKUP(globals(Yj u))(strlit "ts")=Some(ValWord tx) /\ (memaddrs(Yj u)(tx+n2w 32)%w/\memory(Yj u)(tx+n2w 32)%w=Word storage) /\memory(Yj u)(storage+n2w 56)%w=Word(n2w 0)).
rewrite Out0;refine(conj Ts(conj(conj Access Sv)_));exact(eq_trans Root Rt0). }
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad&_)|[Test|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YI _ _ _ _ E Mb))Done].
destruct(reached_step _ _ _ _ Test)as[(Bad&_)|(q&x&Edge&Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached(if ?cond then _ else _)_ _ _=>destruct cond;[|avoid_wd(proj1 Mb)Later]end.
destruct(YNA _ _ _ _ _ Later)as[(Bad&_)|(body&ls1&rt&Ent&At)];[discriminate Bad|].
pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mb)Ent)as Eq1;change(body=Yh guestFn_destroy_account)in Eq1;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad&_)|[First|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YI _(set_locals ls1(dec_clock b))_ _ E Mb))Done].
destruct(YNA _ _ _ _ _ First)as[(Bad&_)|(bb&ls2&rt2&Ent2&At2)];[discriminate Bad|].
destruct(Ykhq(set_locals ls1(dec_clock b))_ _ _ _(proj1 Mb)Ent2)as(-> &_).
destruct(YjOv(set_locals ls2(dec_clock(set_locals ls1(dec_clock b))))_ _(proj1 Mb)At2 ltac:(vm_compute;reflexivity))as(_& ->).
exact Up.
Qed.
End SenderCommit.
End QdRI.
Module QdRJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qas Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ.
Import Q7Z Q7f QaM ProtectedGlobal Qak QEm.
Import Q8J QHm Qiz Qp9 Q7u.
Import extra.
Import Qb2y Q5r SiteTracker QbL Qcb.
Import QbXR Qbs QVw QcEo QbXr Qun QdRH QdRI QdRG QdIW Qh6 QaJ Qcf Q1F.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem Yl0f input ctxt s0 k out price s t lower balance bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price(YrG balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->Yil tx storage s ->reached(YrG balance)s clear_storage t ->lower<=clock t ->Y3u t.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yl0d input ctxt s0 k out s t lower balance bs pl rows n bo arr tx log buf cell dir floor key regions D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut)as(mid&Visit&Commit&Lm&Cm&Words&A& (copied&V) &Root).
destruct(YYM start price lower bo M(Yac _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(Yay _ _ _ _ Run);lia)Bo)as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(Ywd input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(reached_trans _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(seq_head _ _ _ _ _ Commit)as[(Bad&_)|[Call|(u&Exec&Done)]];[discriminate Bad| |exfalso;refine(Yl0b _ _ _(proj1(YI _ _ _ _ Exec Mm))_ Done);vm_compute;reflexivity].
destruct(YNA _ _ _ _ _ Call)as[(Bad&_)|(body&ls&rt&Ent&At)];[discriminate Bad|].
pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mm)Ent)as E;change(body=Yh guestFn_modify_state_commit)in E;subst body.
destruct Ent as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A,V;rewrite A,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Arg:Ya(set_locals ls(dec_clock mid))(strlit "addr")key/\Ya(set_locals ls(dec_clock mid))(strlit "a")copied).
{ unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <-;split;reflexivity. }
exact(Yl0e bs pl rows n bo arr tx log buf cell dir floor regions key storage(set_locals ls(dec_clock mid))t copied Mm ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage mid(set_locals ls(dec_clock mid))eq_refl(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))) (proj1 Arg) (proj2 Arg)At).
Qed.
End QdRJ.
Module QdRK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qau Qay Qas Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QUb.
Import Q7Z Q7f QRK QaM ProtectedGlobal Qak QEm.
Import Qkp.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Qp9 Q0I Q55 QU6 Q7u.
Import extra.
Import Qb2o Qb2y Q5r SiteTracker QbL Qcb.
Import Qb2z Qb2j.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Import Qb30 QcEq QcEv QcEx QVw QbXr QcEt QcEy QdRF QdRE QdRJ Qb33 Q1F.
Definition edit_f(flag:bool):=if flag then strlit "set_account_balance" else strlit "increment_nonce".
Definition edit_x(flag:bool):list(exp 64):=if flag then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Theorem Yl0g flag target body ls rt t input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 p ->caller_path(Yl0X flag)target e Yf4 p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->reached Yf4 p body(set_locals ls(dec_clock e)) ->QJ.entry_call e(edit_f flag)(edit_x flag)body ls rt ->reached body(set_locals ls(dec_clock e)) (Yh guestFn_destroy_storage)t ->lower<=clock t ->Y3u t.
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above(Lp&Cp&Ep)PathB Ent Destroy TimeT.
destruct(YRu(Yl0X flag)target e p(strlit "price")(Comb[One;One;One;One]) (strlit "check_transaction")Yaew YtI eq_refl Path)as(pc&ls0&rt0&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yak p _ _ _ _ _ _ _ _ C ProofBatch0076.Qb30.check_decl Look)as ->.
set(en:=set_locals ls0(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qb30.Yele p vs check ls0 rt0 C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt0);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value D U P Out Here Run ltac:(lia)SB ltac:(lia)Code Floor Tx Buf Low Fit Q Se Lp Ce Above Ep)as(Lz&Cz&Ez).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
assert(Re:reached Yf4 p YtI bound)by(eapply reached_child;[apply reached_root|exact Edge]).
assert(Cb:withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Sb:Ya bound(strlit "sender")key)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender).
assert(High:forall b len,regions b len ->w2n bs<=w2n b)by(intros b len[[_ Hi]|[-> ->]];lia).
destruct(Yl0Z flag target input ctxt s0 k out bound e lower key D U P Out(reached_trans _ _ _ _ _ _ Site Re)Tail Cut Sb)as(q&Seen&Way&Send&Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor regions SB ltac:(lia)Low Buf ltac:(lia)High Q Lz Cb)as(Lq&Cq&_&Saved).
pose proof(Saved storage ltac:(lia)Above Ez)as Eq.
pose proof(reached_trans _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YYM start p lower bo M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root Yf4 p))as(Jp&_);rewrite J in Jp;injection Jp as<-.
destruct(Yl0Y flag target(fun _=>True)input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above High ltac:(auto)ltac:(auto)ltac:(auto) (conj Lq(conj Cq Eq))Logic.I)as((Le&Ce' &Ee) &_).
assert(Name:Ya e(strlit "sender")key).
{ unfold Ya;rewrite(QU6.Yyx _ _ _ _ _(strlit "sender")Way ltac:(destruct flag;vm_compute;reflexivity));exact Send. }
pose proof(YJ _ _ C _ _(cut_path_reaches _ _ _ _ _ Path))as CodeE.
destruct(QcEq.sender_edit_entry flag e(edit_x flag)body ls rt key CodeE eq_refl Name Ent)as(-> &Addr).
set(ent:=set_locals ls(dec_clock e))in*.
exact(Yl0f input ctxt s0 k out p ent t lower flag bs pl rows n bo arr tx log buf c dir floor key storage regions D U P Out Site PathB Bo(proj1(Names _ _ PathB))ltac:(intros en1 nib At1 Nib NB b len O;specialize(High b len O);lia)SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Addr Le(withdrawal_scan_catalog_frame e ent _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ce')Above Ee Destroy TimeT).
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
Import QbR9 QcGi QEm QaM Qfv Qdu Qab QJ Qaq Qao Qbs QN QT Qak QbL QaH Qkm QlD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SiteTracker QdDY.
Import QdRE QdRK Q2a Qoy Qey.
Section Edit.
Variable flag:bool.
Local Abbreviation f:=(edit_f flag).
Fixpoint edit_spine(p:prog 64):bool:=match p with|Seq a b=>if Yl0X flag p then negb(mentions f b)else negb(mentions f a)&&edit_spine b|Dec _ _ _ b=>edit_spine b|DecCall _ _ g _ b=>negb(bool_decide(g=f))&&edit_spine b|_=>false end.
Lemma Yl0h {F}(en e:state 64 F)p q args:edit_spine p=true ->lreach p en q e ->YN q f args ->exists tail,caller_path(Yl0X flag)(Seq(panLang.Call(Some(None,None))f args)tail)e p en.
Proof.
revert en;induction p;intros en Check At Here;cbn[edit_spine]in Check;try discriminate Check.
all:lazymatch type of At with|lreach(Seq ?a ?b)_ _ _=>destruct(Yl0X flag(Seq a b))eqn:H in Check; [apply negb_true_iff in Check;destruct(lreach_seq _ _ _ _ _ _ _ At Here)as[First|(z&Run&Bad)]; [|rewrite(Yk3h _ _ _ _ _ _ Bad Here)in Check;discriminate];unfold Yl0X in H;destruct a;try discriminate H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end;destruct(lreach_plain _ _ _ _ _ First)as(-> & ->);destruct Here as(-> & ->);exists b;apply at_mark;exact H|apply andb_true_iff in Check as(No&Next);apply negb_true_iff in No;destruct(YD3 _ _ _ _ _ _ _ At Here No)as(z&Run&Rest);destruct(IHp2 z Next Rest Here)as(tail&Way);exists tail;eapply after_seq;eassumption] |lreach(Dec _ _ _ _)_ _ _=>destruct(lreach_dec _ _ _ _ _ _ _ _ _ At Here)as(v&Read&Sh&Rest);destruct(IHp _ Check Rest Here)as(tail&Way);exists tail;eapply after_dec;[reflexivity|exact Read|exact Sh|exact Way] |lreach(DecCall _ _ _ _ _)_ _ _=>apply andb_true_iff in Check as(No&Next);destruct(Ygc _ _ _ _ _ _ _ _ At)as[(-> &_)|(pc&ls&rt&val&mid&Call&Run&Sh&Rt&Rest)]; [destruct Here as(-> &_);apply negb_true_iff in No;assert(X:bool_decide(f=f)=true)by(apply bool_decide_spec;reflexivity);congruence|destruct(IHp _ Next Rest Here)as(tail&Way);exists tail;eapply after_bind;[reflexivity|exact Call|exact Run|exact Sh|exact Rt|exact Way]]end.
Qed.
End Edit.
Section Site.
Variable flag:bool.
Local Abbreviation f:=(edit_f flag).
Lemma Yi8b {F}(en e:state 64 F)q args:lreach Yaf en q e ->YN q f args ->exists mid tail,evaluate(Qc4.fresh_tx_call,en)=(None,mid) /\args=edit_x flag/\ caller_path(Yl0X flag)(Seq(panLang.Call(Some(None,None))f args)tail)e(Ydn false)mid.
Proof.
intros Path Here.
assert(All:allcalls f Yaf=[edit_x flag])by(destruct flag;vm_compute;reflexivity).
pose proof(Yf2 _ _ _ _ _ _ Path Here)as A;rewrite All in A;destruct A as[Eq|[]].
rewrite Yh83 in Path.
destruct(YD3 _ _ _ _ _ _ _ Path Here ltac:(destruct flag;vm_compute;reflexivity))as(mid&Run&Rest).
destruct(Yl0h flag mid e(Ydn false)q args ltac:(destruct flag;vm_compute;reflexivity)Rest Here)as(tail&Way).
exists mid,tail;exact(conj Run(conj(eq_sym Eq)Way)).
Qed.
End Site.
End QdRL.
Module QdRM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qas Qab QaP.
Import panLang.
Import Qaw QT QaJ.
Import Q7Z Q7f QRK QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp Q8J QHm Qiz Qp9.
Import extra.
Import Qb2y Q5r SiteTracker QbL Qcb.
Import QcG2 Qpj QQK QcFo QbS QgF Qbg QaW QXx QcEh QRK QHm QqP QG QJ QN QT QQ QY Qaw Qah Qai QaJ Qak QbY Qc4 Qab Qoy Qiz Qas QaM.
Import Parameters.
Import Qas QG QN QT QJ QQ QY.
Import QHm Qak Qoy Qc4 Qai QbS QcGL.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdRE QdRK QcF Q1F.
Section Site.
Variable flag:bool.
Local Example edit_price_path:first_before(Yfv "price")(Yl0X flag)(Ydn false)=Some Yf4.
Proof. destruct flag;vm_compute;reflexivity. Qed.
  Theorem Yl0i tail body ls rt t input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygx first bo arr pl rows n bs ws in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init) -> (forall u v r,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->reached QG.entry_call start Yaf en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path(Yl0X flag) (Seq(panLang.Call(Some(None,None))(edit_f flag)(edit_x flag))tail)e(Ydn false)m ->lower<=clock e ->mapped first ->Yob start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->QJ.entry_call e(edit_f flag)(edit_x flag)body ls rt ->reached body(set_locals ls(dec_clock e)) (Yh guestFn_destroy_storage)t ->lower<=clock t ->Y3u t.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Ent Destroy TimeT.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycm _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhn7 _ _ Fresh);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YhlV start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(Yw0(Yfv "price") (Yl0X flag)_ _ _ _ _ Path edit_price_path)as(p&Head&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhn8 input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydn false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
set(target:=Seq(panLang.Call(Some(None,None))(edit_f flag)(edit_x flag))tail)in*.
assert(To:reached Yf4 p body(set_locals ls(dec_clock e))).
{ eapply QcF.YbD with(f:=edit_f flag)(args:=edit_x flag)(rt:=rt);[eapply reached_child;[exact(cut_path_reaches _ _ _ _ _ Tail)|apply seq_left_run]|split;reflexivity|exact Ent]. }
exact(Yl0g flag target body ls rt t input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage D U P Ro Site Tail Time BoP J Sponge ltac:(lia)Arr Fl ltac:(lia)Low Size Code Fit Qs Sender Above(conj Ls(conj C Empty))To Ent Destroy TimeT).
Qed.
End Site.
End QdRM.
Module QdRN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcc QG QdW Qb8 Qai1 QQ Qah QJ QN QT Qac QU Qaw Qai Qan Qab QaM.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import QoW QbY QaX QG QQ QN QT QJ QaJ Qai Qac.
Import alignment.
Import QdW.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QaA Qak QQ Qdm Qgy QaX QG.
Import SourceSemantics.
Import Qah QaT QG Qaw QU Qan Qac Qak QaX Qb8.
Import words alignment.
Import QdB Qan QaT Qau QaP.
Import ProtectedGlobal QEm.
Import SiteTracker QbL.
Import QqP Qxa Qb8 QlD Qb3W QcGQ Qc7 QoW QVe QaR QaX Q4l QG QJ QN QT QU QQ Qac Qaw Qah Qai QaJ QbY Qcc Qab Qiz Qas QHm QaM Qak.
Import QoW QJ0 QSO QdW.
Open Scope N_scope.
  Theorem Yl0j input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf sc ->lower<=clock sc ->exists b sys bo arr pl rows n bs cell,reached QG.entry_call start YaO b/\lower<=clock b/\ reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys/\lower<=clock sys/\ globals sys=globals b/\memory sys=memory b/\ FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\ w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbT b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
destruct(YIM start sc M Site)as(init&head&ordinal&ls0&val&last&Seen&ToEn&_).
pose proof(Yay _ _ _ _ ToEn)as Ti.
destruct(YhnW input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia)ltac:(lia))as(b&bret&h&hret&Rb&_&Beacon&_&_&Ch&Hist&Ci&_).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S&A).
pose proof Beacon as Run;rewrite A in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid0&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Yh guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as Eq;subst pc.
assert(Rsys:reached YaO b(Yh guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached YaO b YjV b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(Ykz _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(Yay _ _ _ _ Rsys)as Tsb.
destruct(YhnT input ctxt s0 k b _ lower D Rb Rsys ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&cell&Ws&Pl&Sp&Lo&Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End QdRN.
Module QdRO.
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
Import QT Qag Qan QaJ QQ Qac QJ QY QN Qak Qiz.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaH QY Qab Qak Qac QaJ Qan Qay Qby QaD QgV QmJ Qb8 QbY QdW Qa7 Qcg QdG QeW QfQ Qiz Qp9 QXx Qpj QQK QHn QTW Qk7 Qre QwX QHL Qt9 Q2L Q9x QHG QcHv QLJ QcHx QcHy QcHz QcI0 Qc3c.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QK4 QcI1 QcI2 QkT Qc3d QcCj QdRN QbXy QcCW.
Definition Yl0k(start en:state 64 HostMemory.HostMemory)lower:=exists b bo arr pl rows n bs ws,let guard:=Ygx b bo arr pl rows n bs ws in(forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init) /\ (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v) /\ (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) /\ mapped b/\Yob start b bo arr/\w2n ws+8<=w2n bs/\ w2n YG<=w2n bs/\w2n bs+80<=w2n bo/\w2n bo<=w2n arr/\w2n(YD bs)+64<=w2n arr+128/\guard en.
Theorem Yl0l input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhg start(lower+1) ->reached QG.entry_call start Yaf en ->lower+1<=clock en ->Yl0k start en(lower+1).
Proof.
intros D start U P Res64 Ren Time.
assert(Res:Yhqv(fun ws=>w2n YG<=w2n ws)start(lower+1)).
{
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res64 b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhRj input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgPC Yk7 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(YhgY input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>YhgE Yk7 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
}
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
destruct(Yl0j input ctxt s0 k en(lower+1)D U P Ren Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YeiN input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YeiQ input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9x input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(YhnZ input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yevp input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Ygx b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YPu b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&BodyGap&Spans).
destruct(YXZ start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tbb.
destruct(YYg input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yai _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydx Yo6=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YD bs)+52<=w2n bo).
{ destruct(Ym4 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YD bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ym4 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yai _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydx Yo6=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YD bs))by lia.
assert(KBo24:w2n(YD bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjV,b)=(None,bret) ->lower+1<=clock bret -> (Ygx b bo arr pl rows n bs ws b/\YkB b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygx b bo arr pl rows n bs ws bret/\YkB bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaO b YjV b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y4Q input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YJ _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YJ _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached Ylt b Yju h ->evaluate(YgI,h)=(None,hret) ->lower+1<=clock hret -> (Ygx b bo arr pl rows n bs ws h/\YkB h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygx b bo arr pl rows n bs ws hret/\YkB hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yju h YgI h).
{ change(reached(Seq YgI YhV)h YgI h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y4Q input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YJ _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yet YfC)init ->lower+1<=clock init ->Ygx b bo arr pl rows n bs ws init/\YkB init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhqe input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yew4 b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yew1 start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx b bo arr pl rows n bs ws init/\YkB init bs bo)by(intros init R;pose proof(JointAt init R(Yew1 start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:YhqP start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(Yfo start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yaf x ->lower+1<=clock x ->Ygx b bo arr pl rows n bs ws x/\YkB x bs bo).
{ intros x Rx Tx.
exact(Yew3 start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Ygx b bo arr pl rows n bs ws u ->Ygx b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
exists b,bo,arr,pl,rows,n,bs,ws.
refine(conj Init(conj Body(conj(fun iter T R=>proj1(Spans iter T R))(conj(path_mapped _ _ _ _ M Rb)(conj Seed(conj Low(conj Sponge(conj BsBo(conj BoArr(conj _(proj1(StateAt en Ren Time)))))))))))). lia.
Qed.
End QdRO.
Module QdRP.
  Import Qbs QaH QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 Qbv QU ProtectedGlobal.
Import Parameters.
Import QG QQ QY Qbx QbH QaX Qa5.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL QdV Qfv QfG Qao.
Import Qem.
Import extra.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qcf QcF.
Import QhQ Qa3 Qa6 Qgq Qbb Qpk Qhl.
Import QfR Qgn Qgb QCk QBa QvO.
Import QTP QaNa QGe Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas Qbx Qau Qbs QN QT QJ QU QG QQ QY QbH QaX QaT Qab QbL QdV.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbL QdV QN QT QJ QU QG QQ QY QbH QaX QaT Qab QNp QY2 Qb0x.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Import QaX Qa5 Qbv QGe Qgq QdV QcU QcoR QY7 Qcx9.
Definition Yl0m(start:state 64 HostMemory.HostMemory)msg site q sc els e u ls rt val mid c:=In site[YhS;YcQ] /\q=site/\reached QG.entry_call start site sc/\Ya sc(strlit "m")msg/\ QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]YhK els One/\ e=set_locals els(dec_clock sc) /\reached site sc YhK e/\Ya e(strlit "msg")msg/\ follows_route Ypn YhK e YdR u/\follows_route[seq_first;conditional_yes]YdR u create_branch u/\ reached QG.entry_call start create_branch u/\reached YdR u create_branch u/\Ya u(strlit "msg")msg/\ QJ.entry_call u(strlit "account_deployable")YEs(Yh guestFn_account_deployable)ls rt/\ evaluate(Yh guestFn_account_deployable,set_locals ls(dec_clock u))=(Some(panSem.Return val),mid) /\ reached create_branch u QcU.creation_body c/\Yj c=Yj mid/\clock c<=clock mid/\ Ya c(strlit "msg")msg/\reached QG.entry_call start QcU.creation_body c.
Theorem Yl0n(start c:state 64 HostMemory.HostMemory):mapped start ->reached QG.entry_call start QcU.creation_body c ->exists msg site sc els e u ls rt val mid,Yl0m start msg site site sc els e u ls rt val mid c.
Proof.
intros Map Rc;pose proof(proj1 Map)as C.
destruct(Yj29 _ _ _ _ _ start c creation_callers C Rc)as(p&v&m&lc&In0&Rv&Mv&Mc&Ec&Eqc&VC).
destruct In0 as[<-|[]].
rename m into msg.
destruct(YeW _ _ _ _ start v create_route_checked C Rv)as(e&Re&Steps).
destruct(Yj29 _ _ _ _ _ start e route_callers C Re)as(site&sc&m&els&In2&Rsc&Msc&Me&Enter&Ee&CE).
pose proof(YcSo _ _ _ _(strlit "msg")e v create_route_checked ltac:(vm_compute;reflexivity)(YJ _ _ C _ _ Re)Steps)as Lm.
assert(m=msg)by(unfold Ya in Mv,Me;rewrite Mv,Me in Lm;injection Lm as E0;exact(eq_sym E0)).
subst m.
change(follows_route(Ypn++[seq_first;conditional_yes;binding_tail;seq_second])YhK e creation_call v)in Steps.
destruct(YHl _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVP e u p(YJ _ _ C _ _ Re)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdR u)by exact(reached_trans _ _ _ _ _ _ Re(YdH _ _ _ _ _ Prefix)).
pose proof(YHl[seq_first;conditional_yes][binding_tail;seq_second]YdR u creation_call v Suffix)as(q&b&Pick&Rest).
pose proof Pick as Shape;rewrite(proj2 YrY)in Shape.
destruct Shape as(q1&u1&D1&E1&q2&u2&D2&E2&Q&T);cbn[descend]in D1,D2;injection D1 as<-;injection D2 as<-;subst q u2.
assert(b=u)by(inversion E1;subst;inversion E2;subst;reflexivity).
subst b.
pose proof(YdH _ _ _ _ _ Pick)as Inner.
pose proof(reached_trans _ _ _ _ _ _ Ru Inner)as Rb.
destruct Rest as(cont&z& [= <-] &Bind&f&y& [= <-] &Guard&_&T);subst y.
change(child_run create_branch u YKN z)in Bind;change(child_run YKN z creation_call v)in Guard.
destruct(Yl0 _ _ _ _ _ _ _ _ u z YbWR(YJ _ _ C _ _ Rb)Bind)as(pc&ls&rt&val&mid&EnterD&RunD& ->).
assert(Tail:reached create_branch u creation_call v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Guard]).
unfold YKN in Guard;inversion Guard;subst.
lazymatch goal with E:evaluate(If YCT Ytv panLang.Skip,_)=(None,_) |- _=>apply YbWQ in E;subst end.
pose proof(Qcf.entry_body u _ _ _ _ _(YJ _ _ C _ _ Rb)EnterD)as Body;change(pc=Yh guestFn_account_deployable)in Body;subst pc.
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya in Mv|- *;cbn[set_var set_locals locals]in Mv;rewrite FLOOKUP_UPDATE in Mv;exact Mv).
exists msg,site,sc,els,(set_locals els(dec_clock sc)),u,ls,rt,val,mid.
unfold Yl0m.
assert(Late:clock(set_locals lc(dec_clock(set_var(strlit "dep")val(set_locals(locals u)mid))))<=clock mid)by(change(clock mid-1<=clock mid);lia).
repeat match goal with|- _/\ _=>split end;try assumption;try reflexivity.
exact(reached_trans _ _ _ _ _ _ Tail VC).
Qed.
End QdRP.
Module QdRQ.
    Import QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaw QbS QcF QVh QEO QJ QT6 QGy QwE QQR.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qaw Qah QQ QaH QfG QyC Qai QJ Qab QO1 QcB Qj5 QbS Qfv QY QN QG Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao.
Import alignment.
Import QSJ QcvO Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QwE QRs Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj.
Import Qcvv.
Import QcvP Qcvw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcvy Qcvz QjB QcPg QfY QJ5 QRs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 QlH.
Import Qau QYg.
Import QcwY QcwZ Qcwa Qcx7 Qcx8 QcvA QSJ Qcvw QaX QY7 Qnq Qic QkT Qbx QaJ QRp.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcx9 QY7 QcU.
    Import QcxV Qcx4 QcwY Qcx8 QnI Qln Qau QcxW QaM Qqs QcxS QcxU QSJ QcxZ.
Local Opaque evaluate Yi guestAst.
  Import QdRP Qww Q1F.
Theorem Yl0o input ctxt s0 k lower(c:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YmD start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->lower+1+1<=clock c ->reached QG.entry_call start QcU.creation_body c ->exists sc bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base,YNw start(lower+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base.
Proof.
intros D start U P Systems Txs Rest TimeP R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yl0n start c M R)as(msg&site&sc&els&e&u&lsd&rtd&val&mid&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc).
assert(ToP:reached site sc QcU.creation_body c).
{ exact(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Pick)DC))). }
pose proof(Yay _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YLN input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YJ1 input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YCZ start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid0&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YjNf input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P(fun m0 Hm=>YQO input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm) (Y3N input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry&WarmC&ReadsC).
exists sc,bo,arr,pl,rows,n,bs,ws,msg,tx,log,buf,dir,floor,fence,first,packet,stop,base;exact Entry.
Qed.
Import QcK QcL Qdk QeT QuH QcE Qb7 Qai QbS Qaw.
Theorem Yl0p:covered_starts(fun _ _ s0 k=>forall c,reached QG.entry_call(set_clock k s0)QcU.creation_body c ->Y3u c).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 3 _ Ycw)(Yl6 3 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&_)c Root.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+3)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Ycm _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
destruct(Yl0o input ctxt s0(k+3)1(YdT 3 c)D U2 P2 Sys Tx Res ltac:(change(3<=clock c+3);lia) (Yi4 3 _ _ _ _ Root))as(sc&bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&base&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&Cold&_) &_).
exact(Yemk _ _ _ Cold).
Qed.
End QdRQ.
Module QdRR.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QQ QJ QY Qf4 Qe4 QiD Qfy QcK QcL Qgf QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO Qic QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YER Ytn Yin.
Import QdQm QdQn QdQl QdQo QdIi QdIW QdQi Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp QdQt QCN Qab QMw QQ.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qac SiteTracker Qaq.
Import QgO QcF Qdk.
Import FrameIterationWork Qa4 QXO QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdR8 QdRB QdRC QaH Qdg QxB QdRD QdRQ QdDY Qkm Qqf Qaj QaL Qdj QZ.
Local Abbreviation creation:=(Yh guestFn_process_create_message).
Lemma creation_direct_memory(c x:S)q args:mapped c ->lreach creation c q x ->YN q(strlit "destroy_storage")args ->Yx x=Yx c.
Proof.
intros M L H.
cbv[Yh guestFn_process_create_message body]in L.
destruct(Qkm.Ygc _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&u&E&Run&_&_&Lex)].
{ destruct H as[Bad _];discriminate Bad. }
pose proof(QdEk.YXb c _ _ b ls rt YbAR M E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
destruct(QdDY.lreach_dec _ _ _ _ _ _ _ _ _ Lex H)as(v&_&_&Tail).
destruct(QdDY.lreach_seq _ _ _ _ _ _ _ Tail H)as[First|(z&_&Later)].
- destruct(QdDY.lreach_plain _ _ _ _ _ First)as(_& ->).
exact(Yl0Q _ _ _ Run).
- pose proof(QdDY.Yk3h _ _ _ _ _ _ Later H)as Bad;vm_compute in Bad;discriminate.
Qed.
Theorem direct_creation_destroy:covered_starts(fun _ _ s0 k=>outside_writer(set_clock k s0)creation(strlit "destroy_storage")).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw Yl0p)).
intros input ctxt s0 k((M&_) &Empty)c R q x args b ls rt L H E e Rest.
pose proof(path_mapped _ _ _ _ M R)as Mc.
pose proof(creation_direct_memory _ _ _ _ Mc L H)as Same.
pose proof(Yaa _ _ _ _ L)as Lex.
pose proof(YJ _ _(proj1 Mc)_ _ Lex)as Cx.
destruct(Ykhq x args b ls rt Cx E)as(-> &_).
destruct(YjOv(set_locals ls(dec_clock x))clear_storage e Cx Rest ltac:(vm_compute;reflexivity))as(_& ->).
pose proof(reached_trans _ _ _ _ _ _ R(QcF.YbD _ _ _ _ _ _ _ _ _ Lex H E))as Site.
right;refine(Yl0U _ _ M Site _).
destruct(Empty c R)as(tx&tab&Ts& (Access&Slot) &Root).
assert(G:globals x=globals c)by exact(f_equal snd Same).
assert(A:memory x=memory c)by exact(f_equal fst Same).
assert(Ad:memaddrs x=memaddrs c)by exact(eq_trans(proj2(path_mapped _ _ _ _ Mc Lex))(eq_sym(proj2 Mc))).
exists tx,tab;change(FLOOKUP(globals x)(strlit "ts")=Some(ValWord tx) /\ Yao x tx 32 tab/\Yep x tab).
unfold Yao,Yep,Yl;rewrite G,Ad,A;exact(conj Ts(conj(conj Access Slot)Root)).
Qed.
End QdRR.
Module QdRS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR9 QcGi QEm QaM QcU QdV Qfv Qdu Qaj Qab Qbc QQ Qac QJ Qaq Qao Qbs QN QT QU Qak QbL QaH Q1F Qww Qkm QlA QlD QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcGj SiteTracker QdDY.
Local Abbreviation increment:=(Yuw(strlit "increment_nonce")[Var Local(strlit "target")]).
Local Abbreviation clear:= (Yuw(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear Yhnw)).
Theorem Yl0q {F}(en site:state 64 F)msg tx fence q args:mapped en ->Ya en(strlit "msg")msg ->storage_before en tx fence ->lreach creation_body en q site ->YN q(strlit "increment_nonce")args ->exists z,reached creation_body en Yhnw z/\ evaluate(Yuw(strlit "mark_account_created")[Var Local(strlit "target")],z)=(None,site) /\ reached creation_body en(Seq increment Yfp)site/\ args=[Var Local(strlit "target")] /\ Yx z=Yx en/\memaddrs z=memaddrs en/\be z=be en/\ forall key,Yl en msg 32=Word key ->Ya z(strlit "target")key.
Proof.
intros M Msg Storage Path Here.
change(lreach(DecCall(strlit "snapshot")One(strlit "state_snapshot") []target_decl)en q site)in Path.
destruct(Ygc _ _ _ _ _ _ _ _ Path)as[(-> &_)|(p&ls&rt&value&mid&Ent&Snap&S1&S2&DecPath)].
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
destruct(QdDY.lreach_dec _ _ _ _ _ _ _ _ _ DecPath Here)as(v&Read&Sh&SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(YfD v(eq_sym Sh)). }
destruct Word as(w& ->);set(caller:=set_var(strlit "target")(ValWord w)d)in*.
assert(Rc:reached creation_body en(Seq clear Yhnw)caller)by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(QdDY.YD3 _ _ _ _ _ _ _ SeqPath Here eq_refl)as(z&Clear&Rest).
assert(Rz:reached creation_body en Yhnw z)by(eapply reached_child;[exact Rc|econstructor;exact Clear]).
unfold Yhnw in Rest.
destruct(QdDY.YD3 _ _ _ _ _ _ _ Rest Here eq_refl)as(marked&ExecuteMark&Next).
destruct(QdDY.lreach_seq _ _ _ _ _ _ _ Next Here)as[Plain|(y&_&Bad)].
2:{ pose proof(QdDY.Yk3h _ _ _ _ _ _ Bad Here)as X;vm_compute in X;discriminate. }
destruct(QdDY.lreach_plain _ _ _ _ _ Plain)as(-> & ->).
destruct Here as[_ Eq];subst args.
assert(AtMark:reached creation_body en(Seq increment Yfp)marked)by(eapply reached_child;[exact Rz|econstructor;exact ExecuteMark]).
destruct(Y6i caller z _ _ Clear)as(pc&env&sh&v&fin& (argv&Actual&Lookup&Ck) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Md)Fn Lookup)as ->.
assert(Empty:storage_before(set_locals env(dec_clock caller))tx fence).
{ refine(YEq en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(YRv(set_locals env(dec_clock caller))fin v Md(Yemk _ tx fence Empty)Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1&_&B1&_).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact ExecuteMark|split;[exact AtMark|split;[reflexivity|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]]]].
intros key Cell;assert(Nd:Ya d(strlit "msg")msg)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(YJV d(strlit "msg")32 w Read)as(ptr&Named&ReadCell).
unfold Ya in Nd,Named;rewrite Nd in Named;injection Named as<-.
change(Yl mid msg 32=Word w)in ReadCell;unfold Yl in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(Yl en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as<-.
unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdRS.
Module QdRT.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQE Qbw QgL QbfY Qas QZ QT QU QD4 Qdv QPT QcGj QlD Qan Qah QaE QaM QQ QcU QdV Qac Qai QbR9 Qkm QJ QcTW QcTi Qmq QT1 QcPf Qfp Qs4 QDh Qj5 QY QN Qdf QG Qay Qco QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Import Qlf QjE Qcl5.
Import QdRS Qh6 QdLI QgO QdLM SiteTracker Qa7 Qaq.
Lemma nonce_locals ls rt(key:word 64):lookup_code Yi(strlit "increment_nonce") [ValWord key]=Some(Yh guestFn_increment_nonce,(ls,rt)) ->FLOOKUP ls(strlit "amount")=None/\ FLOOKUP ls(strlit "h")=None.
Proof.
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Decl;destruct(_&&_)%bool;[|discriminate].
intros[= <- <-];split;vm_compute;reflexivity.
Qed.
Theorem priced_creation_nonce stamp input ctxt initial k(entry marked:S)q args b ll rt msg bs pl rows n bo arr tx log buf fence first owns world kb X st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YeH st ->reached YeH st creation_body entry ->Ya entry(strlit "msg")msg ->YDn entry bs tx log msg fence first owns ->Yaw entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+59<=w2n tx ->w2n YG<=w2n bs ->lreach creation_body entry q marked ->YN q(strlit "increment_nonce")args ->QJ.entry_call marked(strlit "increment_nonce")args b ll rt ->Yda stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->cheap_destroys b(set_locals ll(dec_clock marked)).
Proof.
intros D start U P Init Route Msg(((Storage&_) &Key) &Names&_&_&Place&_)Links BL LX Gap Sponge Path Here Enter Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Init)Route)as M.
destruct(Yl0q _ _ _ _ _ _ _ M Msg Storage Path Here)as(z&AtZ&Execute&AtMark& -> &Data&Dom&Byte&Named).
clear Path Here.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(Yhnk entry z bs tx msg fence first owns Data Dom Byte Key)as(key&extra&Field&Gr&Operand).
assert(Target:Yl entry msg 32=Word key)by(unfold Yl in*;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al&Low).
pose proof(Y6a z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:Yda stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(YuB stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:Ybu z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_&item&address&L&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(YIp entry z Data Dom Byte Links)as W.
pose proof(YvB z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(W bs tx B T)as(Order&Fields&_).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(Y6i z marked _ _ Execute)as(pc&ls&sh&rv&fin& (argv&Actual&Lookup&Tick) &Body&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock z))in*.
destruct(YoH z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te&Ke).
pose proof(YiS1 stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(YUF en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf&Keep&_).
pose proof(Yci en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in*.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
pose proof Enter as(vs&Act&Look&_).
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(Yeb _ _ _ _ _ _ _ _ Decl Look)as(w& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as<-.
set(u:=set_locals ll(dec_clock m))in*.
assert(V:reached creation_body entry(Yh guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(YoH fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu&Ku).
pose proof(proj1(YmB creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)V Names))as J.
assert(Amount:amount_shaped u).
{ split;[|split].
- intros v L;change(FLOOKUP ll(strlit "amount")=Some v)in L;rewrite(proj1(nonce_locals _ _ _ Look))in L;discriminate.
- intros v L;change(FLOOKUP ll(strlit "h")=Some v)in L;rewrite(proj2(nonce_locals _ _ _ Look))in L;discriminate.
- exact(code_hash_word input ctxt initial k _ u D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ Route V))). }
exact(attempt_writer_destroys stamp nonce_rest account_reach(fun _=>false)nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through)))X world kb input ctxt initial k st u key 0 bs pl rows n bo arr tx log buf msg fence first D Init(reached_trans _ _ _ _ _ _ Route V)U P Mm Amount Tu Arg(or_intror Ku)J Sponge(fun _ _ _=>N.le_0_l _) (pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
End QdRT.
Module QdRU.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQE QgL Qas QT QD4 QlD QaE QaM QcU QdV QbR9 Qkm QJ QcTW QcTi Qmq Qagk Qfp Qs4 QDh Qj5 QY QN QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Import Qlf QjE Qcl5.
Import Qh6 QdLM SiteTracker.
Import QdRT QdRB QdRQ QdRP QcxU QcK QcL Qdk QeT QuH QcE Qb7 QbS Qaw QaX Qbx.
Theorem covered_creation_nonce:covered_starts(fun _ _ s0 k=>outside_writer(set_clock k s0)creation_body(strlit "increment_nonce")).
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw) (Yad _ _(Yl6 3 _ Ycw)(Yl6 3 _ YeF)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+3)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Ycm _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
destruct(Yl0o input ctxt s0(k+3)1(YdT 3 c)D U2 P2 Sys Tx Res ltac:(change(3<=clock c+3);lia) (Yi4 3 _ _ _ _ Root))as(sc&bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry).
destruct Entry as(_&Sp&Pl&_& (BL&Lb&Ba&Atx&_) &_&Key&_&_&_&Msg&Seed&Links&_& (ws0&kb&X&Old) &_).
destruct(YYL bs pl rows n bo arr tx log buf msg fence first ws0 kb X(YdT 3 c)Old)as(stamp&Pin).
destruct(Yf6(set_clock k s0)M0 B(Yf7 _(proj1 M0)Sites0))as(U0&P0).
destruct(Yl0n _ _ M0 Root)as(m&site&sc0&els&en&u&ls&sh&val&mid&_&_&Rsc&_&_&_&CE&_&Steps&Pick&_&_&_&_&_&DC&_).
destruct(YdUV _ _(proj1 M0)(reached_trans _ _ _ _ _ _ Rsc CE))as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Pick)DC)))as Route.
assert(LX:w2n log+YP<=w2n tx)by lia.
right;exact(priced_creation_nonce stamp input ctxt s0 k c x q args b ll rt msg bs pl rows n bo arr tx log buf fence first base ws0 kb X st D U0 P0 Init Route Msg(Yhpg(YdT 3 c)c _ _ _ _ _ _ _ eq_refl Seed) (YIp(YdT 3 c)c eq_refl eq_refl eq_refl Links)BL ltac:(lia)ltac:(lia)ltac:(lia)L H E(pinned_frame stamp(YdT 3 c)c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Pin)e R).
Qed.
End QdRU.
Module QdRV.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ Qf4 Qe4 QiD Qfy QcK QcL Qgf QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YER Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi SiteTracker.
Import QgO QcF Qdk.
Import FrameIterationWork Qa4 QXO QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdR8 QdRB QaH QxB QdRD QdRR QdRU.
Definition Yl0r p f:=covered_starts(fun _ _ s0 k=>outside_writer(set_clock k s0)p f).
Local Abbreviation tx:=(Yh guestFn_process_transaction).
Theorem Yl0s:Yl0r(Yh guestFn_frame_prologue)(strlit "move_ether") ->Yl0r(Yh guestFn_process_create_message)(strlit "create_finish") ->Yl0r tx(strlit "clear_account_preserving_balance") ->Yl0r tx(strlit "increment_nonce") ->Yl0r tx(strlit "create_ether") ->Yl0r tx(strlit "set_account_balance") ->covered_starts(fun _ _ s0 k=>Yl0G(set_clock k s0)).
Proof.
intros Move Finish Clear Nonce Credit Balance.
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_message_call))).
{ refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _ Move(Yad _ _ Finish(Yad _ _ Yl0W(Yad _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k((M&_) &V&F&D&N&C).
pose proof(route_process_message _ M(route_frame_start _ M(route_frame_prologue _ M V))D)as P.
exact(route_process_message_call _ M(route_process_create_message _ M F P N C)P). }
apply Yl0L.
- refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _ Call(Yad _ _ Clear(Yad _ _ Nonce(Yad _ _ Credit Balance)))))).
intros input ctxt s0 k((M&_) &P&C&N&E&B);exact(route_process_transaction _ M C P N E B).
- refine(Ybk _ _ _(Yad _ _ Ycw Call)).
intros input ctxt s0 k((M&_) &P);exact(route_process_unchecked_system_transaction _ M P).
Qed.
End QdRV.
Module QdRW.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ Qf4 Qe4 QiD Qfy Qgf QvS Qy4 QwR QVt Q4w QXI.
Open Scope N_scope.
Import QcO Qic QdJ2.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YER Ytn Yin.
Import QdQm QdQn QdQl QdQo QdIi QdIW QdQi Qav.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp QdQt QCN Qab QMw.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi SiteTracker Qaq.
Import QgO Qav QcF.
Import FrameIterationWork Qa4 QXO QdR6 QdR7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdR8 QdRB QaH QxB QdRD QdRQ QcU QdDY Qkm.
Local Abbreviation creation:=(Yh guestFn_process_create_message).
Import QdBW.
Local Abbreviation ending:=(strlit "create_finish").
Lemma Yl0t(c x:S)q args:lreach creation c q x ->YN q ending args ->exists u,reached creation c Yjc u/\lreach Yjc u q x.
Proof.
intros L H;cbv[Yh guestFn_process_create_message body]in L.
destruct(Qkm.Ygc _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&u&E&Run&Sh&Shape&Lex)].
{ destruct H as[Bad _];discriminate. }
destruct(QdDY.lreach_dec _ _ _ _ _ _ _ _ _ Lex H)as(v&Read&Good&Tail).
destruct(QdDY.YD3 _ _ _ _ _ _ _ Tail H eq_refl)as(w&Clear&A).
destruct(QdDY.YD3 _ _ _ _ _ _ _ A H eq_refl)as(y&Mark&B).
destruct(QdDY.YD3 _ _ _ _ _ _ _ B H eq_refl)as(z&Inc&C).
destruct(Qkm.Ygc _ _ _ _ _ _ _ _ C)as[(-> &_)|(p&loc&sh&child&last&En&Child&Hc&Hs&End)].
{ destruct H as[Bad _];discriminate. }
exists(set_var(strlit "child")child(set_locals(locals z)last));split;[|exact End].
apply Yaa;cbv[Yh guestFn_process_create_message body].
eapply lrs;[|eapply l_cont;[exact En|exact Child|exact Hc|exact Hs]].
eapply lrs;[|eapply l_seqr;exact Inc].
eapply lrs;[|eapply l_seqr;exact Mark].
eapply lrs;[|eapply l_seqr;exact Clear].
eapply lrs;[|eapply l_dec;[exact Read|exact Good]].
eapply lrs;[apply lr0|eapply l_cont;eassumption].
Qed.
Definition finish_names:=[strlit "set_code"].
Definition Yl0u f:=harmless f||bool_decide(f=strlit "create_finish")||bool_decide(f=strlit "set_code").
Example finish_closed:forallb(Ytg finish_names Yls Yl0u)(functions guestAst)=true/\ excludes_site Yls Yl0u Yjc=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Abbreviation setter:=(Yh guestFn_set_code).
End QdRW.
Module QdRX.
Import QdBL QSj QVH QWR Qhx Qyq Q4A Q2U QaC Qas QSX QXN QfG Qaa QcF QVh QEO QJ Qlh QT6 QGy QwE QQR Qdv QcO QWq Qb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ QZ QT Qa2 QU Qbj QaG Qah QQ QaH Qdg QfG QyC Qac Qai Qlh QhN QJ Qab Qaj QO1 QcB Qj5 Qfv QY QN QG Qae Qbs Qba Qco QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QX6 Qao.
Import alignment.
Import QSJ QcvO Q2V QQR Qad QaE QwE QL9 QRs Q37 QWk Q3B Qxj QcvP QcvT QclO Qcli Q1l Qcx3 Qcm1 Qcx2 Qc7 Qch QcwX Qcx4 Qcx5 Qcx1 Qcm0 Qcx6 QnI Qnq Qms Qfh Qln Qau Qa8 QaC Qaa QbI Qav Qfj Qfe QaS QaK Qcwa Qcvy Qcvw Qcx7 Qd1C Qcvz Qckt Qclc Qckc Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qqs Qan Qa3 Qcks.
Import Qd1E Qd1F Qcd8 Qcd0 QEO Qcwb Qdg Qlh QaG Qd1G QeP Qcgu QzJ.
  Import QaEv QSj Qcvy QcxS QcxU QcxY QcxZ QcyH QcxP QdAx Qd66.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example depth_floor_checks:check_marks[]Ya1=true/\Yg5 Ya1=true/\excludes_site YmH YmR Ya1=true.
Proof. vm_compute;auto. Qed.
  Import Qckt Qcks QdBK QdBB QdB9 Qcvz Qfp QJ5 Q0s Qau Qckn.
Theorem Yl0v input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p depth finish h done last:S)child v ret bank:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->reached QG.entry_call start YaA p ->YAK start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAJ start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->YDl p dir arr tx owns ->reached preparation p Ya1 depth ->Yx depth=Yx p ->evaluate(Ya1,depth)=(YdN true v,finish) ->cut<=clock finish ->reached YaA p YkP h ->Yj h=Yj finish ->Ya h(strlit "msg")msg ->Ya h(strlit "prep_reservoir")bank ->evaluate(YkP,h)=(Some(panSem.Return ret),done) ->Yj last=Yj done ->QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\YGm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last/\Yyl last msg.
Proof.
intros D start U P Rp Orders Open ReadsP To Entry Body Cut Hh Hf MsgH Bank Handle End.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof(path_mapped _ _ _ _ Mp Hh)as Mh.
destruct Open as(Origin&Names& (Layout&Link&Handles&Linked&Msg&_) &Live&Fields& (Env&Empty&Zero&Place) &Fee&Bag).
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&Digit&KeyBo&KeyArr&ArrBuf&BufTx&Lim).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(LogTx:w2n log+YP<=w2n tx)by lia.
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;apply Protect;left;exact I).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
assert(StateP:created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p)by exact(conj Live(conj Fields(conj Fee(conj Bag Active)))).
pose proof(reached_trans _ _ _ _ _ _(YsQ p)To)as Depth.
pose proof(reached_trans _ _ _ _ _ _ Rp Depth)as Rd.
pose proof(path_mapped _ _ _ _ Mp Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
destruct(created_state_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p depth Pack Region Room BsLog LogTx Mp Entry Dom Byte StateP)as(LiveD&FieldsD&FeeD&BagD&ActiveD).
pose proof(f_equal fst Entry:memory depth=memory p)as MemD.
pose proof(f_equal snd Entry:globals depth=globals p)as GlD.
destruct(YGi start depth(proj1 M)Rd)as(_&rec&Cur&Order).
pose proof Layout as(_&_&rec1&Cur1&Gap).
assert(rec1=rec)by(rewrite GlD,Cur1 in Cur;now injection Cur).
subst rec1.
assert(Cap:w2n rec<=w2n(child+n2w 112)%w).
{ destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(SrcD:Qyq.wrapper_packet_origin start cut Ya1 depth msg packet).
{ destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Depth))))))). }
destruct(QcxP.creation_depth_live input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth finish true v child(w2n rec)D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)BsLog LogTx ltac:(lia)SrcD Rd Order Cap Rec Body Cut Room Span Protect ActiveD ltac:(unfold Yl;rewrite MemD;exact Env)ltac:(unfold Yl;rewrite MemD;exact Empty)ltac:(unfold Yl;rewrite MemD;exact Zero) (YI9 p depth msg ltac:(unfold Yl;now rewrite MemD)Place)BsKey KeyLog FeeD(proj1(proj1 FeeD))BagD LiveD FieldsD)as(_& (LiveF&_) & ((Links&Journal) &St) &_&_&FrameMsg&Band).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish h Hf LiveF)as LiveH.
assert(LinksH:Yaw h)by exact(Ycc finish h Hf Links).
assert(NamesH:YbF h log)by exact(Names _ _ Hh).
assert(NamesF:YbF finish log).
{ destruct NamesH as(A&B);rewrite(f_equal(@globals _ _)Hf:globals h=globals finish)in A,B;exact(conj A B). }
assert(ActiveT:Yam finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(Yex finish bs tx msg fence first _ owns(proj1(proj1 LiveF))Sub).
destruct(YjNC finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ActiveT Src LogTx NamesF St Journal)as(address&Fresh).
pose proof Fresh as(prior& (rn&State) &Below).
assert(Rows:Ysg finish bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior)by(exists rn,[];exact State).
pose proof(f_equal(@globals _ _)Hf:globals h=globals finish)as Gh.
pose proof(f_equal(@memory _ _)Hf:memory h=memory finish)as MemH.
assert(Limit:YzR h dir(w2n tx)).
{ destruct ReadsP as(parts&records&zones&ix&Frozen&Pieces).
pose proof Frozen as(hf&DirF&_).
pose proof(proj1 DirF)as Pf.
pose proof(proj1(proj1 Live))as(hc&_&_&_&Phc&_&HcHi&_).
assert(HfHi:w2n hf<=w2n Yy)by(pose proof(eq_trans(eq_sym Pf)Phc)as Eh;injection Eh as ->;exact HcHi).
pose proof(proj1(proj1 LiveF))as(top&_&_&_&Ptop&_).
assert(Grow:w2n hf<=w2n top).
{ assert(A0:YaK(w2n hf)(globals depth))by(rewrite GlD;exists hf;split;[exact Pf|change(w2n hf<=w2n Yy)in HfHi;lia]).
destruct depth_floor_checks as(X&Y&Z).
destruct(YjNR Ya1 depth finish _ _(proj1 Md)X Y Z A0 Body Logic.I)as(q&Pq&Lq&_).
pose proof(eq_trans(eq_sym Ptop)Pq)as Eq0;injection Eq0 as<-;exact Lq. }
assert(TopH:Yn h top)by(unfold Yn;rewrite Gh;exact Ptop).
apply(YhZs h dir(w2n tx)parts records zones ix).
refine(YOw p h dir _ _ _ _ _ hf top Frozen Mp Pf TopH Grow(YbJ _ _ _ _ Hh) (reached_byte_order _ _ _ _ Hh)_ _ _).
- exact(YjNJ YaA YkP p h(strlit "bal_accounts")ltac:(cbn;tauto)ltac:(cbn;tauto) (proj1 Mp)Hh).
- exact(YjNJ YaA YkP p h(Yag false)ltac:(cbn;tauto)ltac:(cbn;tauto) (proj1 Mp)Hh).
- intros b len Pc a C;destruct(Pieces b len ltac:(exists hf;exact(conj Pf Pc)))as(Ow&Lo&Hi&_).
rewrite MemH,<-MemD;apply Band;split;[destruct C;lia|split;[destruct C;lia|exists b,len;exact(conj Ow C)]]. }
assert(Data:replay_data bo arr pl rows n bs msg tx log buf dir fence first h).
{ split;[exact LinksH|split;[exact Limit|split]].
- apply YitT;exact(YCm finish h tx log Hf Journal).
- exists address,prior;exact(conj(YKk finish h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf Rows)Below). }
assert(Ev:YF h child).
{ unfold YF;rewrite Gh.
rewrite(YbN _ _(@YnJ _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body);exact ActiveD. }
destruct(YjZs start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Protect Room Geo h done child bank ret Mh Rec Ev MsgH Bank Data Handle LiveH)as(LiveE&LinksE).
destruct(Yjwb bo arr pl rows n bs msg tx log buf address fence first h done child bank ret floor Mh Rec Ev MsgH Bank LinksH Geo(YjwY _ _ _ _ _ _ _ _ _ _ _ _ _ finish h Hf Fresh)Handle)as(EmptyRows&LastCell).
split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns done last End LiveE)|].
split.
2:{ refine(YI9 p last msg _ Place).
change(Yl(Yj last)msg 32=Yl p msg 32);rewrite End.
change(Yl done msg 32=Yl p msg 32);rewrite LastCell.
unfold Yl;rewrite MemH,<-MemD;exact(FrameMsg 32 ltac:(lia)). }
refine(Yjws done last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Geo End _).
split;[split;[exact LinksE|exact(Yjwu done _ _ _ _ _ _ _ _ _ _ _ _ _ BsKey EmptyRows(proj1(proj2 LiveE)))]|].
split;[exact(proj1 LiveE)|].
destruct FieldsD as(_&_&_&dst&Addr&Query).
exists dst,owns;split;[|exact(conj(proj1(proj1 LiveE))Query)].
rewrite LastCell;unfold Yl;rewrite MemH;exact(eq_trans(FrameMsg 32 ltac:(lia))Addr).
Qed.
End QdRX.
Module QdRY.
Import QN.
Import FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfJ QQ QaH Qab Qlr QcB Qnp QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbq QaR Qa4 Qab Qao Qha.
Import HostMemory.
Import Qcb3 Qyc QwE QRa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcd3.
Import Qcd5.
Import QclZ Qclb Qckt Qcks Qcko QceP Qf1 QhP QfY Qccz Qas QaC QbU Qdv Qay QZ QbN Qclc Qnp.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation Data:=(YGm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbX bs tx log bo arr floor.
Lemma Yl0w(s:S):mapped s ->w2n bs<=w2n(YD bs) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->terminal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s(fun t=>Yl t msg 32=Yl s msg 32).
Proof.
intros M Low Base(Heads&_)Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq Ga E Cut Epi Root.
destruct(Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq E Cut Epi Root)as(key&HeadWord&Now).
destruct(Heads pre Hist On Tick)as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof Active as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &_) &_&_&Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_&_&_&_&_&_&Caller&_).
pose proof(proj1 X)as(EvHead&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(K:Yl ep msg 32=Yl a msg 32).
{ eapply YivP;[exact owns|exact Geo|exact Ma|exact(Ycc pre a Eq Caller)|exact(Ygs bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))|exact Epi]. }
unfold Yl in*;rewrite(YNY ep b Root),K,(f_equal(@memory _ _)Eq:memory a=memory pre),Now;exact(eq_sym HeadWord).
Qed.
Theorem Yl0x(s t:S)rv:mapped s ->w2n bs<=w2n(YD bs) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yl t msg 32=Yl s msg 32.
Proof.
intros M Low Base Live Sites Heads Key Run Cut.
exact(ordinary_terminal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t rv(fun v=>Yl v msg 32=Yl s msg 32)M Live Sites ltac:(intros x y E W;unfold Yl;now rewrite(f_equal(@memory _ _)E:memory y=memory x)) (Yl0w s M Low Base Heads Key)Run Cut).
Qed.
End Driver.
End QdRY.
Module QdRZ.
Import Qaa QN.
Import FrameIterationWork QJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qb6L QbK QaG QQ QaH Qaz Qab Qlr QsB Qb6H QcB Qnp QN Qap Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbq QaR Qa4 Qab Qao Qap Qaz Qha.
Import HostMemory.
Import Qcb3 Qyc QwE QRa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcd3.
Import Qcd5.
Import QclZ Qckt Qcks Qcko QceP QhP QfY Qccz Qas Qdv QZ Qclc Qclb Qao Qnp.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation Data:=(YGm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbX bs tx log bo arr floor.
Theorem Yl0y(s t:S)rv:mapped s ->Data s ->YA2 s \/YBJ s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->Yl t msg 32=Yl s msg 32.
Proof.
intros M Initial Early Run.
set(W:=fun u:S=>Yl u msg 32=Yl s msg 32).
assert(Same:forall x y,Yj y=Yj x ->W x ->W y).
{ intros x y Eq;unfold W,Yl;now rewrite(f_equal(@memory _ _)Eq:memory y=memory x). }
destruct(YaC YE driver s)as(k&Work).
destruct Early as[Stopped|Ready].
{ destruct(proj2(YevT s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(Same s t E eq_refl).
- apply(Same fin t Back);unfold W,Yl;rewrite(YNY ep fin Root);exact(Same s ep E eq_refl). }
refine(proj2(Yevh s t rv k W M Ready Run Work Same _ _ eq_refl)).
- intros x y Mx Root;unfold W,Yl;now rewrite(YNY _ _ Root).
- intros en last err v Eq Arg Body Pre.
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yj en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(Yj en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Yux en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
pose proof(proj1(proj1(proj2 Initial)))as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&MF&FH&_);change(w2n hp<=scratchStart)in Max.
unfold W,Yl;rewrite Words by(rewrite Yo by(pose proof(w2n_lt hp);lia);lia);exact Pre.
Qed.
End Driver.
End QdRZ.
Module QdRa.
Import Qcle QdRY QdRZ Qf7 Qcaf.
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
Import SourceSemantics Parameters.
Import panLang.
Import QZ QcPg QjB QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcb3 QbU QaC Qcb4 Qig Qrr QoV Qq8 QoQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas Qdv Qan FrameIterationWork Qa4 QaR QQ QaH Qai QJ QqQ Qok Qlr Qnt QhP Qha QiW QoF Qrb Qp1 QjB QcB QN Qgu QG Qa3 Qay.
Import Qqn QpG QcO QfY Qq3 Qou Qhn Qbq Qac QT QnY QoI Qo1 Qrz Qjw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qqs Qccz QwE Qig.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqR QqI QqF QqG Qya Qd3 Qcd5 Qau Qyc Qcd3 QceP Qb6L Qb6H Qcg3 QoJ QYg Qnq Qckc Qcld Qclc Qckt.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation GW start wide:=(QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Local Abbreviation Data:=(YGm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem Yl0z input ctxt s0 k(s t:S)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->YgO start driver s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->w2n(YD bs)+64<=w2n arr+128 ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbX bs tx log bo arr floor -> (forall x,reached driver s Yb8 x ->YbF x log) ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t -> (~YA2 s ->~YBJ s ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start s) -> (forall wide:word 64->N->Prop, (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) -> (YA2 s \/YBJ s ->Data s) ->Data t/\Yl t msg 32=Yl s msg 32.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before.
split.
- exact(reserved_root_data lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before).
- pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(YA2 s \/YBJ s))as[Early|Later].
{ exact(Yl0y bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Room s t rv Map(Before Early)Early Run). }
assert(A:~YA2 s)by tauto.
assert(B:~YBJ s)by tauto.
assert(BKey:w2n bs<=w2n(YD bs)).
{ pose proof(proj1(proj1 Live))as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_).
pose proof(YlH bs ltac:(lia));lia. }
destruct(reserved_active_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))as(wide&Incl&Base&W&Heads).
assert(Key:last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s).
{ intros pre a b ep Prefix Hist On Tick Pre AtA Done0 Eq E Cut0 Epi Root.
destruct(proj1 Heads pre Hist On Tick)as((_&_& (_&WordAt) &_) &_).
destruct(Init A B)as(_&_&_&_&_&Dest&_).
destruct Dest as[(key&_&_&Field)|(_&key&w&Field&_)];exists key;exact(conj Field(eq_trans WordAt Field)). }
exact(Yl0x start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(Base _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map BKey Base W(Sites wide Base Heads)Heads Key Run Cut).
Qed.
End Driver.
End QdRa.
Module QdRb.
Import QdRa.
Import panLang.
Import QcjO Qya QceP QceM Qcd5 Qb6L Qb6H Qcjg Qcjc Qiz QcjR Qcjh QJ Qfv Qcji Q37 QRs Qcjj Qcd0 QaH QwE Qas Qcjk Qgu Qckb QckV Qd3 Qan Qay Qcjf QEO Qt8 QQN QT6 QGy Qdv QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qab QY QQ Qfv QfG QaH Qj5 QaC QbU Qas QZ Qac Qbs Qai QT QN QaT Qau QcB.
Import HostMemory.
Import QbKQ QRa Qyc QcjN Qcb3 Q7m QcWr QcfZ Qcdh Qcdi Qckc Qcku Qckx Qcki QU4 Qmq QJ5 Qfp Qpf Qxj QaX Qdv Qcl4 QcF Qcl5 QaH Qcl6 QclX QGy.
Import QcGj QEm QaM Qckw Qclh QclW Qclt Qqs Qclx Qclz Qms Qcm5 Qclk QnI Qcm6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem Yl10 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after head finish:S)out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->YbX bs tx log bo arr floor -> (forall p s,reached YaA after p s ->YbF s log) ->YgO start YaA after ->reached QG.entry_call start YaA after ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->reached YaA after driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start head -> (~YA2 head ->~YBJ head ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start head) ->process_cache_exit start finish bs arr tx msg fence first packet/\ ((YA2 head \/YBJ head ->Qckt.YGm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more head) ->Qckt.YGm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more finish/\Yl finish msg 32=Yl head msg 32).
Proof.
intros D start M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog Geo JournalAt AfterOrigin AtAfter Before Protect DriverAt DriveBody DriveCut LiveHead Drive.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ AtAfter DriverAt))as HeadMap.
destruct AfterOrigin as(output&InitOut&FromOut).
assert(Sites:forall wide:word 64->N->Prop, (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head).
{
clear Protect;intros wide Protect HeadInputs.
assert(Publish:forall en,reached driver head Qcu.finish_body en ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower YrE).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(YZS input ctxt s0 k lower Qcu.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo) (JournalAt _ _ Hit)_(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit))) (reached_trans _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(HeapPublish:forall en,reached driver head Qcu.finish_body en ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(history_setter_heap bs arr tx msg fence first)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(history_publication_heap input ctxt s0 k lower Qcu.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo) (JournalAt _ _ Hit)_(ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit))) (reached_trans _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(LowPublish:forall en,reached driver head Qcu.finish_body en ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(YikV start bs)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(reached_trans _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(YikW input ctxt s0 k lower e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo) (JournalAt _ _ Hit) (ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut Hit))) (reached_trans _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(conj Rx Lx)). }
refine(ordinary_cache_from_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(Protect _ _(or_intror(conj eq_refl eq_refl)))Before head input ctxt s0 k finish out D eq_refl U P NibOrder Sponge ltac:(lia) (ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt))) (fun p st Hit=>JournalAt p st(reached_trans _ _ _ _ _ _ DriverAt Hit))M Seeds(reached_trans _ _ _ _ _ _ AtAfter DriverAt)DriveBody DriveCut HeadMap _ KeyLog ltac:(pose proof(Geo)as(_&LBound&_);lia) (Geo) (ordinary_head_adapter start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head HeadMap(Geo) (Protect _ _(or_intror(conj eq_refl eq_refl)))Before Publish HeapPublish LowPublish(fun b len R=>Protect b len(or_introl R))ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)HeadInputs)).
exact Protect.
}
split.
refine(ordinary_reserved_return lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out D M(reached_trans _ _ _ _ _ _ AtAfter DriverAt) (ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt)))U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo) (fun st Hit=>JournalAt _ st(reached_trans _ _ _ _ _ _ DriverAt Hit))Before Protect LiveHead DriveBody DriveCut Drive Sites).
refine(Yl0z lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out D M(reached_trans _ _ _ _ _ _ AtAfter DriverAt) (ex_intro _ output(conj InitOut(reached_trans _ _ _ _ _ _ FromOut DriverAt)))U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo) (fun st Hit=>JournalAt _ st(reached_trans _ _ _ _ _ _ DriverAt Hit))Before Protect LiveHead DriveBody DriveCut Drive Sites).
Qed.
End QdRb.
