From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0004 ProofBatch0010 ProofBatch0119 ProofBatch0014 ProofBatch0120 ProofBatch0017 ProofBatch0154 ProofBatch0025 ProofBatch0155 ProofBatch0158 ProofBatch0162 ProofBatch0170 ProofBatch0001 ProofBatch0003 ProofBatch0028 ProofBatch0002 ProofBatch0011 ProofBatch0007 ProofBatch0012 ProofBatch0013 ProofBatch0032 ProofBatch0040 ProofBatch0021 ProofBatch0029 ProofBatch0044 ProofBatch0024 ProofBatch0023 ProofBatch0034 ProofBatch0052 ProofBatch0070 ProofBatch0039 ProofBatch0041 ProofBatch0047 ProofBatch0005 ProofBatch0020 ProofBatch0043 ProofBatch0019 ProofBatch0018 ProofBatch0087 ProofBatch0145 ProofBatch0146 ProofBatch0068 ProofBatch0009 ProofBatch0035 ProofBatch0083 ProofBatch0015 ProofBatch0077 ProofBatch0156 ProofBatch0161 ProofBatch0164 ProofBatch0166 ProofBatch0157 ProofBatch0163 ProofBatch0159 ProofBatch0056 ProofBatch0055 ProofBatch0054 ProofBatch0036 ProofBatch0049 ProofBatch0038 ProofBatch0046 ProofBatch0037 ProofBatch0042 ProofBatch0050 ProofBatch0053 ProofBatch0022 ProofBatch0051 ProofBatch0057 ProofBatch0062 ProofBatch0074 ProofBatch0058 ProofBatch0063 ProofBatch0069 ProofBatch0059 ProofBatch0065 ProofBatch0064 ProofBatch0071 ProofBatch0075 ProofBatch0061 ProofBatch0026 ProofBatch0066 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0085 ProofBatch0093 ProofBatch0090 ProofBatch0089 ProofBatch0129 ProofBatch0128 ProofBatch0138 ProofBatch0067 ProofBatch0115 ProofBatch0114 ProofBatch0103 ProofBatch0130 ProofBatch0076 ProofBatch0124 ProofBatch0116 ProofBatch0125 ProofBatch0144 ProofBatch0091 ProofBatch0045 ProofBatch0081 ProofBatch0126 ProofBatch0160 ProofBatch0084 ProofBatch0136 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0165 ProofBatch0078 ProofBatch0060 ProofBatch0134 ProofBatch0139 ProofBatch0137 ProofBatch0135 ProofBatch0140 ProofBatch0073 ProofBatch0080 ProofBatch0118 ProofBatch0141 ProofBatch0142 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0150 ProofBatch0113 ProofBatch0111 ProofBatch0106 ProofBatch0072 ProofBatch0117 ProofBatch0095 ProofBatch0088 ProofBatch0100 ProofBatch0101 ProofBatch0097 ProofBatch0082 ProofBatch0108 ProofBatch0096 ProofBatch0123 ProofBatch0092 ProofBatch0098 ProofBatch0102 ProofBatch0099 ProofBatch0121 ProofBatch0122 ProofBatch0086 ProofBatch0127 ProofBatch0143 ProofBatch0109 ProofBatch0169 ProofBatch0167 ProofBatch0104 ProofBatch0105 ProofBatch0132 ProofBatch0133 ProofBatch0131 ProofBatch0079 ProofBatch0112 ProofBatch0168 ProofBatch0094.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations Parameters SourceAllocation.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia Relations ZArith List.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QdnL.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Import QrR QcJV QdJR QdOl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdnK.
Definition YlVg:specs:=[(strlit "auth_payload_len",priced(fun _=>2000) (fun vs v=>True/\YlVe vs v));(strlit "rlp_list_header_len",Yfq 200)].
Lemma YlVh F:@specs_ok F YlVg.
Proof.
destruct Ykpy as(D1&D2&D3&D4&D5&D6&D7).
unfold YlVg.
apply specs_cons;[apply both_ok;[change(@spec_ok F(strlit "auth_payload_len")(Yfq 2000));refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|apply YlVf]|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|apply specs_nil].
Qed.
Definition YlVi:N:=2000000000000.
Theorem YlVj F:@Yb9 F YF(Yh guestFn_auth_list_payload_len)YlVi.
Proof.
refine(Yhx9 YlVg 30 _[strlit "recs";strlit "n"]_(YlVh F)_).
intros vs w kx L Hx;destruct vs as[|b[|n[|? ?]]];try discriminate L;clear L.
unfold YlVi in Hx.
destruct b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_auth_list_payload_len,YlVg;walk;try solve[apply Hx;nums].
1:apply(Ye0(fun l _ a=>exists i p,l=[(strlit "i",ValWord(n2w i));(strlit "total",ValWord p);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 40)%w 120 i/\a<=100+5000*i)).
1:{ exists 0;eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i&p& -> &Ch&Co);pose proof(Ykpu(b+n2w 40)%w 120 i eq_refl Ch)as Top;unfold Yhb in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:True/\ YlVe _ _|- _=>destruct D as(_&D);cbn[YlVe]in D;exact(Ykq3 _ 120 i _ eq_refl eq_refl Ch(Ykq5 _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QdnL.
Module QdnM.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Import QrR QcJV QdJR QdOl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdX7.
Lemma word_assoc(a b c:word 64):(a+(b+c))%w=((a+b)+c)%w.
Proof. rewrite<-(n2w_w2n a),<-(n2w_w2n b),<-(n2w_w2n c),!word_add_n2w;f_equal;lia. Qed.
Definition YlVk:N:=2000000000000.
Theorem YlVl F:@Yb9 F YF(Yh guestFn_access_list_payload_len)YlVk.
Proof.
refine(Yhx9 list_specs 30 _[strlit "recs";strlit "n"]_(list_specs_ok F)_).
intros vs w kx L Hx;destruct vs as[|b[|n[|? ?]]];try discriminate L;clear L.
unfold YlVk in Hx.
destruct b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_access_list_payload_len,list_specs;walk;try solve[apply Hx;nums].
1:apply(Ye0(fun l _ a=>exists i p,l=[(strlit "i",ValWord(n2w i));(strlit "total",ValWord p);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 16)%w 24 i/\a<=100+1000*i)).
1:{ exists 0;eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i&p& -> &Ch&Co);pose proof(Ykpu(b+n2w 16)%w 24 i eq_refl Ch)as Top;unfold Yhb in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
rewrite word_assoc in H;exact(Ykq3 _ 24 i _ eq_refl eq_refl Ch(Ykq5 _ _ _) (cell_place _ H)). }
all:stuck Hx.
Qed.
End QdnM.
Module QdnN.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Import QrR QcJV QdJR QdOl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdnL QdnM.
Definition list_specs:specs:=[(strlit "access_list_payload_len",Yfq 2000000000000);(strlit "auth_list_payload_len",Yfq 2000000000000);(strlit "auth_payload_len",Yfq 2000); (strlit "tx_put_u256",Yfq 13100);(strlit "rlp_encode_word",Yfq 390);(strlit "rlp_list_header_len",Yfq 200);(strlit "rlp_encode_list_header",Yfq 390); (strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yss(w2n n)|_=>0 end) (fun vs v=>YMW vs v/\Ykpv vs v))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
destruct Ykpy as(D1&D2&D3&D4&D5&D6&D7).
unfold list_specs.
apply specs_cons;[exact(YuY F _ _ _ _ _ D1(YlVl F))|].
apply specs_cons;[exact(YuY F _ _ _ _ _ D2(YlVj F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(YuY F _ _ _ _ _ D4(Ykpz F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D7 _);vm_compute;reflexivity|].
apply specs_cons;[exact(Ykpx F)|apply specs_nil].
Qed.
Definition grants_price:N:=18000000000000.
Theorem grants_work F:@Yb9 F YF(Yh guestFn_tx_put_authorizations)grants_price.
Proof.
refine(Yhx9 list_specs 30 _[strlit "dst";strlit "recs";strlit "n"]_(list_specs_ok F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold grants_price in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_authorizations,list_specs;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(Ye0(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "total",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 32)%w 120 i/\a<=2000000010000+60000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(Ykpu(b+n2w 32)%w 120 i eq_refl Ch)as Top;unfold Yhb in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 32)%w|- _=>exact(Ykq3 _ 120 i _ eq_refl eq_refl Ch(Ykq5 _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
Definition access_price:N:=5300000000000000000000.
Theorem access_work F:@Yb9 F YF(Yh guestFn_tx_put_access_list)access_price.
Proof.
refine(Yhx9 list_specs 60 _[strlit "dst";strlit "recs";strlit "n"]_(list_specs_ok F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold access_price in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,list_specs;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(Ye0(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 16)%w 24 i/\a<=2000000010000+4000000000000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(Ykpu(b+n2w 16)%w 24 i eq_refl Ch)as Top;unfold Yhb in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with|- goes _ _(While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_)_ ?t _ _ _ _=>assert(Start:t<=a+3000)by nums;revert Start;generalize t;intros t0 Start;apply(Ye0(fun l _ e=>exists j p q,l=[(strlit "j",ValWord(n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4); (strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j/\e<=t0+2000*j)); [exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]|];intros l u' e(j&p' &q' & -> &Ch' &Co');pose proof(Ykpu keys 32 j eq_refl Ch')as Top';unfold Yhb in Top' end.
reduce;split;[apply Hx;nums|split;intro G';walk].
all:try solve[apply Hx;nums].
- match goal with S:_/\Ykpv[_;_;panSem.Val(Word(n2w 32))]_|- _=>destruct S as[_ S];unfold Ykpv in S;specialize(S ltac:(vm_compute;discriminate))end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|nums]].
refine(Ykq3 _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _|- _=>refine(Ykq4 _ _ S _)end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 16)%w|- _=>exact(Ykq3 _ 24 i _ eq_refl eq_refl Ch(Ykq5 _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QdnN.
Module QdnO.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Import QrR QcJV QdJR QdOl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdnL QdnM.
Definition list_specs:specs:=[(strlit "access_list_payload_len",Yfq 2000000000000);(strlit "auth_list_payload_len",Yfq 2000000000000);(strlit "auth_payload_len",Yfq 2000); (strlit "tx_put_u256",Yfq 13100);(strlit "rlp_encode_word",Yfq 390);(strlit "rlp_list_header_len",Yfq 200);(strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YAC vs)v)); (strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yss(w2n n)|_=>0 end) (fun vs v=>YMW vs v/\Ykpv vs v))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
destruct Ykpy as(D1&D2&D3&D4&D5&D6&D7).
unfold list_specs.
apply specs_cons;[exact(YuY F _ _ _ _ _ D1(YlVl F))|].
apply specs_cons;[exact(YuY F _ _ _ _ _ D2(YlVj F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(YuY F _ _ _ _ _ D4(Ykpz F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[exact(YhwD F)|].
apply specs_cons;[exact(Ykpx F)|apply specs_nil].
Qed.
Ltac cursor_nums:=repeat match goal with|H:written _ _ _ _|- _=>cbn[written YAC YEB]in H;destruct H as(? & ? & ?) |H:YMW _ _/\ _|- _=>destruct H as(H&_);cbn[YMW]in H;destruct H as(? & ? & ? & ? & ?)end;unfold Yco,wrap in*;repeat rewrite sum_value in*by(unfold wrap;lia);nums.
Definition access_price:N:=20000000000000.
Theorem access_work F:@Yb9 F YF(Yh guestFn_tx_put_access_list)access_price.
Proof.
refine(Yhx9 list_specs 60 _[strlit "dst";strlit "recs";strlit "n"]_(list_specs_ok F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold access_price in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,list_specs;walk;try solve[apply Hx;cursor_nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(Ye0(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 16)%w 24 i/\a<=2000000010000+400*w2n p/\w2n p<=Yco+100))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|split;cursor_nums]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co&Pc);pose proof(Ykpu(b+n2w 16)%w 24 i eq_refl Ch)as Top;unfold Yhb in Top.
reduce;split;[apply Hx;cursor_nums|split;intro G;walk].
all:try solve[apply Hx;cursor_nums].
match goal with|- goes _ _(While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_)_ ?t _ _ _ _=>assert(Start:t<=a+3000)by cursor_nums;revert Start;generalize t;intros t0 Start;apply(Ye0(fun l _ e=>exists j p q,l=[(strlit "j",ValWord(n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4); (strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j/\e<=2000000009000+400*w2n p/\w2n p<=Yco+100)); [exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|split;cursor_nums]]|];intros l u' e(j&p' &q' & -> &Ch' &Co' &Pc');pose proof(Ykpu keys 32 j eq_refl Ch')as Top';unfold Yhb in Top' end.
reduce;split;[apply Hx;cursor_nums|split;intro G';walk].
all:try solve[apply Hx;cursor_nums].
- match goal with S:_/\Ykpv[_;_;panSem.Val(Word(n2w 32))]_|- _=>pose proof(proj2 S)as Source;unfold Ykpv in Source;specialize(Source ltac:(vm_compute;discriminate))end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|split;cursor_nums]].
refine(Ykq3 _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _|- _=>refine(Ykq4 _ _ S _)end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|split;cursor_nums]].
match goal with D:ordinaryDomain(_+_+n2w 16)%w|- _=>exact(Ykq3 _ 24 i _ eq_refl eq_refl Ch(Ykq5 _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QdnO.
Module QdnP.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QaP QJ QaT Qke QbX QaEw QhS Qab.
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
Import Qe7 QfA Qbb Qao Qa6 QuP Qab QbY QaR QfC QN QT.
Import FrameIterationWork QJ Qbq.
Import QdW Qfc Qii Qf5 QnI QkB Qgr Qxz QdKD QdJC QdJc QdJR QdOl QdOp QfV QcL QdnN QdnO QdOq QGY.
Open Scope N_scope. Open Scope hol_string_scope.
Definition signing_step(l:list(mlstring*N))f:=match FLOOKUP Yi f with None=>l|Some(_,(p,_))=>match YmK(YiL l)2 p with Some n=>(f,n)::l|None=>l end end.
Import QdnL QdnM.
Definition signing_plan:=List.map strlit["tx_encode_bound";"tx_encode_generic";"encode_transaction";"tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";"recover_sender";"recover_sender_with_chain_id"].
Definition signing_seed:=(strlit "tx_put_access_list",access_price)::(strlit "tx_put_authorizations",grants_price)::(strlit "auth_list_payload_len",YlVi)::(strlit "access_list_payload_len",YlVk)::Yrj.
Definition signed_list:=Eval vm_compute in List.fold_left signing_step signing_plan signing_seed.
Lemma signed_list_checked:List.fold_left signing_step signing_plan signing_seed=signed_list.
Proof. vm_cast_no_check(eq_refl signed_list). Qed.
Section Over.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque Yi YkrD YmK YiL.
Lemma signing_step_ok l f:List.Forall(Ya9 root start)l ->List.Forall(Ya9 root start) (signing_step l f).
Proof.
intro G;unfold signing_step;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact G].
destruct(YmK _ 2 p)as[n|]eqn:Q;[|exact G].
apply List.Forall_cons;[|exact G];intros ps0 p0 sh0 D0;cbn[fst snd]in*;rewrite D in D0;injection D0 as<- <- <-.
exact(YUn root start _ 2(Yz1 _ _ l G)p n Q).
Qed.
Theorem signed_list_ok:List.Forall(Ya9 root start)Yrj ->List.Forall(Ya9 root start)signed_list.
Proof.
intros G;rewrite<-signed_list_checked.
apply(Ypf signing_step(List.Forall(Ya9 root start))signing_step_ok signing_plan signing_seed).
constructor;[|constructor;[|constructor;[|constructor;[|exact G]]]].
- intros ps p sh D;vm_compute in D;injection D as _<- _;exact(YdP root start _ _(access_work F)).
- intros ps p sh D;vm_compute in D;injection D as _<- _;exact(YdP root start _ _(grants_work F)).
- intros ps p sh D;vm_compute in D;injection D as _<- _;exact(YdP root start _ _(YlVj F)).
- intros ps p sh D;vm_compute in D;injection D as _<- _;exact(YdP root start _ _(YlVl F)).
Qed.
End Over.
Eval vm_compute in List.map snd(List.firstn 15 signed_list).
End QdnP.
Module QdnQ.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QaP QJ QaT Qke QbX QaEw QhS Qab.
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
Import Qe7 QfA Qbb Qao Qa6 QuP Qab QbY QaR QfC QT.
Import FrameIterationWork QJ Qbq.
Import QdW Qfc Qii Qf5 QnI QkB Qgr QdKD QdJC QdJc QdJR QdOl QdOp QcL QdnO QGY.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdnP QFx QdTv.
Definition YlVm:= (strlit "destroy_storage",YiB)::signed_list.
Definition YlVn:=List.map strlit["destroy_account";"modify_state_commit";"clear_account_preserving_balance";"create_ether";"increment_nonce";"move_ether";"set_account_balance";"set_code";"create_finish";"frame_prologue";"frame_start"].
Definition YlVo:=Eval vm_compute in List.fold_left signing_step YlVn YlVm.
Lemma marked_checked:List.fold_left signing_step YlVn YlVm=YlVo.
Proof. vm_cast_no_check(eq_refl YlVo). Qed.
Theorem YlVp {F:Type} (root:prog 64)(start:state 64 F):cheap_destroys root start ->List.Forall(Ya9 root start)Yrj ->List.Forall(Ya9 root start)YlVo.
Proof.
intros A G;rewrite<-marked_checked.
apply(Ypf signing_step(List.Forall(Ya9 root start)) (signing_step_ok root start)YlVn YlVm).
constructor;[|exact(signed_list_ok root start G)].
intros ps p sh D;vm_compute in D;injection D as _<- _.
intros u o v h R _;exact(A u R o v h).
Qed.
Eval vm_compute in List.map snd(List.firstn 12 YlVo).
End QdnQ.
Module QdnR.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QaP QJ QaT Qke QbX QaEw QhS Qab.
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
Import Qe7 QfA Qbb Qao Qa6 QuP Qab QbY QaR QfC QT.
Import FrameIterationWork QJ Qbq.
Import QdW Qfc Qii Qf5 QnI QkB Qgr QdKD QdJC QdJc QdJR QdOl QdOp QcL QdnO QdOq QGY.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdnP QdTv QdnQ.
Definition YlVq:=List.map strlit["refill_frame_state_gas";"frame_halt";"frame_exception";"frame_start"].
Definition YlVr:=Eval vm_compute in List.fold_left signing_step YlVq YlVo.
Lemma YlVs:List.fold_left signing_step YlVq YlVo=YlVr.
Proof. vm_cast_no_check(eq_refl YlVr). Qed.
Definition Yia:=Yh guestFn_frame_start.
Eval vm_compute in List.map(fun x=>YiL YlVr(strlit x)) ["frame_prologue";"frame_start";"frame_exception";"frame_halt";"refill_frame_state_gas"].
Theorem YlVt {F:Type} (root:prog 64)(start:state 64 F):cheap_destroys root start ->List.Forall(Ya9 root start)Yrj ->List.Forall(Ya9 root start)YlVr.
Proof.
intros A G;pose proof(YlVp root start A G)as L.
rewrite<-YlVs.
exact(Ypf signing_step(List.Forall(Ya9 root start)) (signing_step_ok root start)YlVq YlVo L).
Qed.
End QdnR.
Module QdnS.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QaP QJ QG QaT Qke QbX QaEw QhS QaA Qab.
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
Import QN QT QG Qe7 QfA QcN QcO Qgr QJ QcL QfM.
Import QdOq QdPH Qki QkB QJ1 QdKj QcN Qgr QJ Qxb.
Import Q2J QcO FrameIterationWork QsT QtJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Import QGY QkB Qxu Qki QGR Qde0.
  Theorem delegation_paid_lower:YkhX ->covered_starts(fun _ _ s0 k=>YbF lean_rate QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)Qdan.capped_flat).
Proof.
intro G;refine(Ybn _ _ _(Qdan.capped_delegation G)).
intros input ctxt s0 k D y At My Hy.
refine(YNC QdaJ.auth_byte lean_rate y _ _ _ _ My Hy(D y At My Hy));vm_compute;[discriminate|reflexivity].
Qed.
Import Qdn0.
Definition YlVu:=(strlit "state_restore",QdXd.capped_restore_price)::QdnR.YlVr.
Definition low_seed:list(mlstring*N):=[(strlit "run_frames",open_frames_total);(strlit "set_delegation",Qdan.capped_flat)].
Definition low_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (YiL YlVu)low_seed chain_names with Some l=>l|None=>[]end.
Lemma low_rows_are:row_table[] (YiL YlVu)low_seed chain_names=Some low_rows.
Proof. vm_cast_no_check(eq_refl(Some low_rows)). Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem low_rows_ok:List.Forall(Ya9 root start)YlVu ->YbF lean_rate root start(Yh guestFn_run_frames)open_frames_total ->YbF lean_rate root start(Yh guestFn_set_delegation)Qdan.capped_flat ->Ycu lean_rate root start(Ybu low_rows).
Proof.
intros G R D;refine(YksG lean_rate root start[] (YiL YlVu)chain_names(Yz1 root start YlVu G) (List.Forall_nil _)low_seed low_rows _ low_rows_are).
refine(Yz8 lean_rate root start[(strlit "set_delegation",Qdan.capped_flat)]_ _ _ _);[refine(Yz8 lean_rate root start[]_ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof Yfth as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End Low.
Theorem low_lists:Yjq YCP YCf ->YHH ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in List.Forall(Ya9 QG.entry_call start)Yrj/\forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ycu lean_rate(Yh guestFn_process_unchecked_system_transaction)sys(Ybu low_rows)).
Proof.
intros A C;pose proof(YlVW Qddb.first_heads_database A C)as R.
pose proof(delegation_paid_lower(Yki0(Y2T(Yh guestFn_set_delegation)_ _ A)C))as D.
refine(Ybn _ _ _(Yae _ _(YksX A C)(Yae _ _ R(Yae _ _ D(Yae _ _ QdXd.state_restore_covered QdnJ.YlVd))))).
intros input ctxt s0 k(G&Hr&Hd&Undo&Cheap);cbv zeta;pose proof(YksR _ _ G)as L;split;[exact L|].
intros sys Rx;refine(low_rows_ok _ _ _(Qka.YiE _ _ _ _ _ _ _ Rx Hr) (Qka.YiE _ _ _ _ _ _ _ Rx Hd)).
apply List.Forall_cons;[refine(QdPU.put_given _ _ _ _ _ _(QdPU.Yktl _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply QdnR.YlVt;[exact(Cheap sys Rx)|].
refine(List.Forall_impl _ _ L);intros a;exact(QdPU.Yktm _ _ _ _ Rx a).
Qed.
Print Qdan.capped_flat.
End QdnS.
Module QdnT.
  Import Qbs QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QG QbN Qak Qaj QY Qgj QaX Qaq.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QaJ QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qr3 QdR Qfp Qfx Qao.
Import Qcf Qet.
Import extra.
Import option.
Import QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker Qhx.
Import asm.
Import list.
Import alist.
Import QcK Q5G.
Import QcB Qc7 QhK QfQ QnK Qa3 Qa6 Qgm Qbb Qhi.
Import QfC Qgv Qf1 QBb QCX Qvv.
Import Q8X QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QaJ QN1 QKQ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qat QQm Qau Qbs QN QT QJ QU QG QY QaX QaT Qab QbJ Qr3 QdR.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbJ Qr3 QN QT QJ QU QG QY QaT Qab QaJ QN1 QZY Qb0z Qmi QxH QcQM Qgm QdR QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qaq QcB Qcf QaI QG Qak Qaj.
Import asm.
Import panLang.
Import Qc7 Qhx Qaf QU QhK QfQ QbJ QaN Qaj QdR QbN QnK QaJ QaI.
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
Import QG QbN Qaj.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qfp Qfx Qcf.
Import extra.
Import option.
Import Qhx.
Import asm.
Import list.
Import alist.
Import Q5G QhK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcf QaI QG Qaj.
Import asm.
Import Qhx QU QhK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QhK QaI.
Import QbN.
Import Qaq QbJ.
Import Qcf QcB Qgm.
Import Qhx.
Import QCX.
Import QnK Q8X Q5G Qbs QN QT QJ Qaf QU QG Qaj QY QaX QaT QaJ Qab Qau Qr3 QdR Qfp Qfx Qat QfQ.
Import ffi.
Import QY QaX QaT.
Import Qab Qau.
Import QKQ QN1.
Import Qat.
Import Qaq QcB Qcf QaI Qak Qc7 Qhx QhK QfQ QbJ QaN Qaj QdR QbN QnK QN QT QJ Qaf QU QG Qb11 QcCm QaJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaI QG Qaj.
Import asm.
Import QU QfQ QbN Qaf.
Import Parameters.
Import QaX Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJ QdR Qfp Qcf.
Import extra.
Import option.
Import list.
Import QcB Qgm.
Import Qfx Qhx.
Import QCX.
Import QnK QdR Q8X Q5G QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QtL Qp8 QG QU Qab QiG Qlj Qat QN QT QdR QaX QjA QJ Qaf.
Import QhC QtE Qgm QnV QY.
Import QaJ.
Import finite_map alist.
Import QN QT QJ Qaf Qaq QcB Qcf QaI QG Qak Qaj.
Import asm.
Import Qc7 Qhx Qaf QU QhK QfQ QaN QnK QdR QaX Qa3 Qa6 Qgm Qaj Qbb QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QN QT QU.
Import FrameIterationWork Qer QfQ.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qaj Qab Qc7 QaI Qcf Qaf QG.
Import SourceSemantics.
Import Qak Qaq QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI QnK.
Import QhK Qhx Qc7 Qdu Qaq QY Qy8 QdR QbN QcT8 Qa3 QU Qfg QcTC QcoH Qcy8 Qgm QaX QYQ QI3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YlVv {F}(start x:state 64 F):code start=Yi ->reached Yag start Yce x ->exists s z,clock x<=clock s/\ reached Yag start prepared s/\evaluate(Yq9,z)=(None,x) /\Yx z=Yx s/\exists w,Ya z(strlit "snapshot")w/\reached prepared s Yce x.
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Ygd _ _ _ D P Yag start x Yce Code eq_refl eq_refl X eq_refl)as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YBs _ _ _ _ Edge)as T1;pose proof Edge as Ea.
apply YbN0 in Mark;subst p;unfold YbMr in Edge;inversion Edge;subst.
destruct(Ygd _ _ _ D1 P1 Yag start z YbMr Code eq_refl eq_refl At eq_refl)as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YBs _ _ _ _ Step)as T2;pose proof Step as Eb.
apply YbN1 in Mark;subst p.
assert(Mem:Yx z=Yx v/\exists w,Ya z(strlit "snapshot")w).
{ unfold YbMs in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One|- _=>destruct(YfC a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YJ _ _ Code _ _ R)B)end. }
destruct(Ygd _ _ _ D2 P2 Yag start v YbMs Code eq_refl eq_refl R eq_refl)as(p&s&Prep&Before& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YBs _ _ _ _ Before)as T3;pose proof Before as Ec.
apply YbN2 in Mark;subst p;assert(Route:reached prepared s Yce x)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Ec]|exact Eb]|exact Ea]);rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
exists s,z;split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|].
split;[assumption|split;[assumption|split;[exact(proj1 Mem)|]]].
destruct Mem as(_&w&W);exists w;exact(conj W Route).
Qed.
Theorem YlVw {F} mark fn body arg sites(start en:state 64 F):YbRr mark fn body arg sites ->code start=Yi ->reached Yag start body en ->rooted mark Ymm=true -> (forall x p,reached Yag start p x ->invokes_name fn p=true ->List.In p(YUw fn)) ->exists p s m ls,List.In p sites/\reached Yag start p s/\Ya s arg m/\Ya en(strlit "msg")m/\ QJ.entry_call s fn[Var Local arg]body ls One/\en=set_locals ls(dec_clock s) /\reached p s body en.
Proof.
intros((D&P) &Header&_&_&Fn&Only&Args)C R Rt Sel;unfold rooted in Rt;apply andb_true_iff in Rt as(Initial&Off);apply negb_true_iff in Off.
destruct(Ygd _ _ _ D P Yag start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YbRn in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Sel _ _ At Marked)as Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;pose proof Enter as Whole;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YJ _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[pose proof L as L0;injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfC v(eq_sym Sh))as(m& ->).
eexists p,s,m,_;split;[exact Member|split;[exact At|split;[exact V|split;[|split;[exact Whole|exact(conj eq_refl Path)]]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Section Route.
Context {F:Type} (start sys:state 64 F) (C0:code start=Yi) (Top:reached QG.entry_call start Yag sys).
Lemma sys_code:code sys=Yi.
Proof. exact(YJ _ _ C0 _ _ Top). Qed.
Theorem YlVx(x:state 64 F):reached Yag sys Yce x ->exists p s z,reached Yag sys YaA p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\ reached Yag sys prepared s/\evaluate(Yq9,z)=(None,x) /\Yx z=Yx s/\ exists w,Ya z(strlit "snapshot")w/\reached prepared s Yce x.
Proof.
intros At;pose proof sys_code as C.
destruct(YlVv sys x C At)as(s&z&Tx&Rs&Store&Same&W).
destruct(Yl2A start sys C0 Top s Rs)as(x0&u&en&zz&ret&_&_&_&_&_&_&_&_&Ru&Prep).
destruct(Yl23 start sys C0 Top YbN8 YPI u after_open_site(proj1(proj2 preparation_origins))Ru eq_refl eq_refl)as(p&Rp&Edge).
assert(E:u=p).
{ inversion Edge as[| |a b s1 u1 Ev| | | | | | |];subst;[rewrite evaluate_eqn in Ev;injection Ev as E0;exact(eq_sym E0)]. }
subst u.
assert(Ct:YPI=YaA)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite Ct in Rp.
exists p,s,z;exact(conj Rp(conj Prep(conj Tx(conj Rs(conj Store(conj Same W)))))).
Qed.
Theorem YlVy(x:state 64 F)msg:reached Yag sys root_open x ->Ya x(strlit "msg")msg ->exists en,reached Yag sys Ycl en/\Ya en(strlit "msg")msg/\Yx x=Yx en/\reached Ycl en root_open x.
Proof.
intros Site Msg;destruct root_parent_chain as(A&B&D&G).
destruct(Yl23 start sys C0 Top _ _ _ _ A Site eq_refl eq_refl)as(s1&At1&E1).
destruct(Yl23 start sys C0 Top _ _ _ _ B At1 eq_refl eq_refl)as(s2&At2&E2).
destruct(Yl23 start sys C0 Top _ _ _ _ D At2 eq_refl eq_refl)as(s3&At3&E3).
destruct(Yl23 start sys C0 Top _ _ _ _ G At3 eq_refl eq_refl)as(en&At&E).
assert(Path:reached Ycl en root_open x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run(Seq YbQQ YbQO)en YbQO s3)in E.
inversion E;subst;match goal with R:evaluate(YbQQ,_)=(None,_) |- _=>apply YbQU in R;subst end.
unfold YbQO in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
unfold YbQN in E2;inversion E2;subst;unfold YbQM in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem YlVz(x:state 64 F):reached Yag sys Yce x ->exists p s o ls rt child t msg,reached Yag sys YaA p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\ (exists z,evaluate(Yq9,z)=(None,x) /\Yx z=Yx s/\exists w,Ya z(strlit "snapshot")w) /\ reached Yag sys root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfJ ls rt/\ evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\ exists en site w lw,reached Yag sys Ycl en/\Ya en(strlit "msg")msg/\Yx o=Yx en/\ List.In site[Yfn;YrI(strlit "process_message")] /\reached Yag sys site w/\ Ya w(strlit "msg")msg/\en=set_locals lw(dec_clock w) /\reached site w Ycl en/\reached Ycl en YaA p/\reached YaA p Yce x.
Proof.
intros At;pose proof sys_code as C.
destruct(YlVx x At)as(p&s&z&Rp&Prep&Tx&Rs&Store&Same& (snap&W0&Px0)).
pose proof(ex_intro(fun w=>Ya z(strlit "snapshot")w)snap W0)as W.
assert(PX:reached YaA p Yce x).
{ eapply reached_trans;[|exact Px0]. eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Prep]. }
assert(Ct:YPI=YaA)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite<-Ct in Rp.
destruct(Yl23 start sys C0 Top YbN9 root_open p YPI(proj2(proj2 preparation_origins))Rp eq_refl eq_refl)as(o&Ro&Edge).
assert(OP:reached root_open o YaA p)by(rewrite<-Ct;eapply reached_child;[apply reached_root|exact Edge]).
pose proof(YJ _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(YecJ o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN9 YPI=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst.
match goal with Sh:shape_of ?v=One|- _=>destruct(YfC v Sh)as(child& ->)end.
match goal with Ev:evaluate(YfJ,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?u),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>rename Ev into Run;set(t:=u)in*;set(rt0:=rt)in*;set(ls0:=ls)in*end.
destruct(YlVy o msg Ro Msg)as(en&Ren&Men&Gen&EO).
destruct(YlVw _ _ _ _ _ sys en process_callers C Ren eq_refl(Yl22 start sys C0 Top _))as(site&w&msg0&lw&In&Rw&Mw&Me&_&Gw&WE).
unfold Ya in Men,Me;rewrite Men in Me;injection Me as<-.
rewrite Ct in Rp.
eexists _,s,o,ls0,rt0,child,t,msg.
split;[exact Rp|split;[exact Prep|split;[exact Tx|split;[exists z;exact(conj Store(conj Same W))|]]]].
split;[exact Ro|split;[eassumption|split;[exact Run|split;[reflexivity|split;[exact Msg|]]]]].
exists en,site,w,lw;exact(conj Ren(conj Men(conj Gen(conj In(conj Rw(conj Mw(conj Gw(conj WE(conj(reached_trans _ _ _ _ _ _ EO OP)PX))))))))).
Qed.
End Route.
Theorem YlW0(start sys x:state 64 HostMemory.HostMemory):code start=Yi ->reached QG.entry_call start Yag sys ->reached Yag sys Yce x ->exists p msg o ls rt child t en, (Y9q start x p msg \/Yaoy start x p msg) /\ reached QG.entry_call start root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfJ ls rt/\ evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\ reached Yag sys Ycl en/\Ya en(strlit "msg")msg/\Yx o=Yx en/\clock x<=clock p/\clock p<=clock en.
Proof.
intros C Top At.
pose proof(YJ _ _ C _ _ Top)as Cs.
destruct(YlVz start sys C Top x At)as(p&s&o&ls&rt&child&t&msg&Rp&Prep&Tx&Snapshot&Ro&Ent&Run&Ep&Msg&en&site&w&lw&Ren&Men&Gen&In&Rw&Mw&Een&WPen&EP&PX).
assert(Up:forall q u,reached Yag sys q u ->reached QG.entry_call start q u)by(intros q u R;exact(reached_trans _ _ _ _ _ _ Top R)).
exists p,msg,o,ls,rt,child,t,en.
split.
2:{ exact(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Ren(conj Men(conj Gen(conj(Yay _ _ _ _ PX)(Yay _ _ _ _ EP)))))))))). }
destruct Snapshot as(z&Store&Same&Snap).
destruct In as[<-|[<-|[]]].
- left;exists s,z,o,ls,rt,child,t,w,lw;rewrite<-Een.
exact(conj(Up _ _ Rp)(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(conj PX(Up _ _ Rw)))))))))))))))))).
- right.
destruct(Yl24 start sys C Top _ _ _ _ w ordinary_route_checked Rw eq_refl)as(e&Re&Route).
destruct(YlVw _ _ _ _ _ sys e route_callers Cs Re eq_refl(Yl22 start sys C Top _))as(c&sc&m&els&In2&Rc&Mc&Me&Enter&Ee&CE).
destruct In2 as[<-|[<-|[]]];[exfalso;exact(Yl29 start sys C Top sc Rc)|].
exists s,z,o,ls,rt,child,t,w,lw,sc,els;rewrite<-Ee,<-Een.
exact(conj(Up _ _ Rp)(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(conj PX(conj(Up _ _ Rc)(conj(ex_intro _ m Mc)(conj Enter Route)))))))))))))))))))).
Qed.
End QdnT.
Module QdnU.
  Import Qbs QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 QU ProtectedGlobal Qav.
Import Parameters.
Import QG QbN Qak Qaj QY Qgj QaX Qaq.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qr3 QdR Qfp Qfx Qdj Qao.
Import Qet.
Import extra.
Import option.
Import QbY QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5G.
Import QcB QhK QfQ Qa3 Qa6 Qgm Qbb Qhi.
Import QfC Qgv Qf1 QBb QCX Qvv.
Import Q8X QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qat Qav Qau Qbs QN QT QJ QU QG QY QaX QaT Qab QbJ Qr3 QdR.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbJ Qr3 QN QT QJ QU QG QY QaT Qab QN1 QZY Qb0z Qmi QxH Qgm QdR QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav Qaq QcB QaI QG Qak Qaj.
Import asm.
Import panLang.
Import Qaf QU QhK QfQ QbJ QaN Qaj QdR QbN QaI.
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
Import QG QbN Qaj.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qfp Qfx.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5G QhK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG Qaj.
Import asm.
Import QU QhK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QhK QaI.
Import QbN.
Import Qaq QbJ.
Import QcB Qgm.
Import QCX.
Import Q8X Q5G Qbs QN QT QJ Qaf QU QG Qaj QY QaX QaT Qab Qau Qr3 QdR Qfp Qfx Qat QfQ.
Import ffi.
Import QY QaX QaT.
Import Qab Qau.
Import QKQ QN1.
Import Qat.
Import Qav Qaq QcB QaI Qak QhK QfQ QbJ QaN Qaj QdR QbN QN QT QJ Qaf QU QG Qb11 QcCm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaI QG Qaj.
Import asm.
Import QU QfQ QbN Qaf.
Import Parameters.
Import QaX Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJ QdR Qfp.
Import extra.
Import option.
Import list.
Import QcB Qgm.
Import Qfx.
Import QCX.
Import QdR Q8X Q5G QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QtL Qp8 QG QU Qab QiG Qat QN QT QdR QaX QjA QJ Qaf.
Import QhC QtE Qgm QnV QY.
Import finite_map alist.
Import QN QT QJ Qaf Qav Qaq QcB QaI QG Qak Qaj.
Import asm.
Import Qaf QU QhK QfQ QaN QdR QaX Qa3 Qa6 Qgm Qaj Qbb QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QN QT QU.
Import FrameIterationWork Qer QfQ.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qaj Qab QaI Qaf QG.
Import SourceSemantics.
Import Qak Qaq QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qaq QY Qy8 QdR QcT8 Qa3 QU Qfg QcoG QcTC QcoH Qcy8 Qgm QaX QYQ QI3.
Import QdnT SiteTracker QE7 QEQ QeN QTB Qckw Qdj QbN QcB Qav QN QJ.
Import Qd1V.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition prep_mark(p:prog 64):bool:=match p with|If _(DecCall _ _ f[] (Dec _ _ _(Dec _ _ _(panLang.Call(Some(_,Some(_,_)))_ _))))_=>bool_decide(f=strlit "state_snapshot")|_=>false end.
Lemma YlW1:YqB prep_mark after_open_site.
Proof. unfold YqB;vm_compute;repeat split;reflexivity. Qed.
Fixpoint leaves(p:prog 64):bool:=match p with|Raise _ _=>true|panLang.Return _=>true|Seq a b=>leaves a||leaves b|If _ a b=>leaves a&&leaves b|_=>false end.
Lemma leaves_sound {F} p:leaves p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;intro L;try discriminate L;intros s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:A;[discriminate E|].
apply orb_true_iff in L as[L|L];[exact(IHp1 L _ _ A)|exact(IHp2 L _ _ E)].
- apply andb_true_iff in L as(L1&L2).
destruct(eval s e)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(IHp1 L1 _ _ E)|exact(IHp2 L2 _ _ E)].
- repeat(let x:=lazymatch type of E with context[match ?x with _=>_ end]=>x end in destruct x);discriminate E.
- repeat(let x:=lazymatch type of E with context[match ?x with _=>_ end]=>x end in destruct x);discriminate E.
Qed.
Definition YlW2:=match YkN with Seq a _=>a|_=>panLang.Skip end.
Definition YlW3:=match YkN with Seq _ b=>b|_=>panLang.Skip end.
Definition YlW4:=match YlW2 with If g _ _=>g|_=>Const(n2w 0)end.
Definition YlW5:=match YlW2 with If _ a _=>a|_=>panLang.Skip end.
Example handler_shape:YkN=Seq YlW2 YlW3/\YlW2=If YlW4 YlW5 panLang.Skip/\leaves YlW5=true/\ excludes_site Yitp restore_free YlW2=true.
Proof. split;[reflexivity|split;[reflexivity|split;vm_compute;reflexivity]]. Qed.
Definition YlW6:=match YlW3 with Seq a _=>a|_=>panLang.Skip end.
Definition YlW7:=match YlW3 with Seq _ b=>b|_=>panLang.Skip end.
Example tail_shape:YlW3=Seq YlW6 YlW7/\excludes_site Yitp restore_free YlW7=true/\ (exists a d,YlW6=panLang.Call d(strlit "state_restore")a/\match d with Some(_,Some _)=>False|_=>True end).
Proof. split;[reflexivity|split;[vm_compute;reflexivity|]]. do 2 eexists;split;[reflexivity|exact Logic.I]. Qed.
Lemma YlW8 {F}(h w:state 64 F):evaluate(YlW2,h)=(None,w) ->w=h.
Proof.
intro E;destruct handler_shape as(_&S&Lv&_);rewrite S,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval h YlW4)as[[[v]| |]|];try discriminate E.
destruct(negb _)in E;[exfalso;exact(leaves_sound _ Lv _ _ E)|rewrite evaluate_eqn in E;injection E as<-;reflexivity].
Qed.
Lemma YlW9 {F}(h u:state 64 F)q:code h=Yi ->lreach YkN h q u ->Yitp q=true ->u=h.
Proof.
intros C R Mk;destruct handler_shape as(S&_&_&Ex);destruct tail_shape as(T&Er& (a&d&Q&Pl)).
rewrite S in R.
destruct(tseq _ _ _ _ _ _ _(lr0 _ _)R)as[(-> &_)|[Rl|(w&Ev&_&Rr)]];[discriminate Mk| |].
{ exfalso;pose proof(YaS _ _ Yitq _ _ _ _ C Ex(Yaa _ _ _ _ Rl));congruence. }
apply YlW8 in Ev;subst w;rewrite T in Rr.
destruct(tseq _ _ _ _ _ _ _(lr0 _ _)Rr)as[(-> &_)|[Rl|(w&Ev&Rq&Rx)]];[discriminate Mk| |].
2:{ exfalso;pose proof(YaS _ _ Yitq _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Ev)C)Er(Yaa _ _ _ _ Rx));congruence. }
rewrite Q in Rl;destruct(lreach_first _ _ _ _ Rl)as[(_& ->)|(p&x&Edge&_)];[reflexivity|].
exfalso;inversion Edge;subst;exact Pl.
Qed.
Example prep_scope:forallb(YaG(fun _=>false)restore_free)(functions guestAst)=true/\ excludes_site(fun _=>false)restore_free preparation=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition restore_body_mark(p:prog 64):=match p with|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n") |_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example restore_origin:List.forallb(Yrh restore_body_mark restore_fn)(functions guestAst)=true/\ List.forallb(YaG(Yij restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yij restore_body_mark(fun _=>false))(fun _=>true)preparation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlWA {F}(p x:state 64 F):code p=Yi ->reached preparation p(Yh guestFn_state_restore)x ->exists depth finish h exn,reached preparation p Ya0 depth/\Yx depth=Yx p/\ evaluate(Ya0,depth)=(Some(Exception(strlit "EvmErr")exn),finish) /\ reached preparation p YkN h/\Yl h=Yl finish/\Yl x=Yl h.
Proof.
intros C R;destruct restore_origin as(D&P0&P1);destruct prep_scope as(Cl&Cr).
destruct(Ygd _ _ _ D P0 preparation p x _ C P1 eq_refl R eq_refl)as(q&u&At&_& [Bad|(f&args&ls&rt&Fn&Here&_& ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mk:Yitp q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YOy _ _ _ _ _ _ Yitq Cl Cr C At Mk)as Rl.
clear R At Here;rewrite(proj1 prep_shape)in Rl.
destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)Rl)as[(-> &_)|(w&G&_&Ra)];[discriminate Mk|].
pose proof(branch_run Yb9y Y8H panLang.Skip p w G)as Branch.
destruct(negb _)eqn:Sel;[|destruct(lreach_first _ _ _ _ Ra)as[(-> &_)|(? & ? &Bad&_)];[discriminate Mk|inversion Bad]].
assert(Arm:reached preparation p Y8H p)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
unfold Y8H in Ra.
destruct(tdec _ _ _ _ _ _ _ _ _ _(lr0 _ _)Ra)as[(-> &_)|(b&ls1&rt1&val&mid&En&Ev&Sh&L1&Rb)];[discriminate Mk|].
assert(Mem:Yx mid=Yx p).
{ destruct En as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl(set_locals ls1(dec_clock p))mid _ C Ev). }
pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cm;change(code mid=code p)in Cm.
pose proof(reached_trans _ _ _ _ _ _ Arm(Yaa _ _ _ _ L1))as At1.
unfold YbA1 in Rb.
destruct(tdecl _ _ _ _ _ _ _ _ _(lr0 _ _)Rb)as[(-> &_)|(v1&_&L2&Rc)];[discriminate Mk|].
pose proof(reached_trans _ _ _ _ _ _ At1(Yaa _ _ _ _ L2))as At2.
unfold YbA0 in Rc.
destruct(tdecl _ _ _ _ _ _ _ _ _(lr0 _ _)Rc)as[(-> &_)|(v2&_&L3&Rd)];[discriminate Mk|].
pose proof(reached_trans _ _ _ _ _ _ At2(Yaa _ _ _ _ L3))as At3.
clear At1 At2 L1 L2 L3 Rb Rc.
unfold YKu in Rd,At3.
destruct(lreach_first _ _ _ _ Rd)as[(-> &_)|(q1&h&Edge&Rh)];[discriminate Mk|].
pose proof(reached_child _ _ _ _ _ _ At3(Yur _ _ _ _ Edge))as Ah.
inversion Edge;subst.
lazymatch goal with En:entry_call _ _ _ ?bd _ _,Ex:evaluate(?bd,_)=(Some(Exception _ ?e),?fin) |- _=>rename En into Enter;rename Ex into Raised;set(finish:=fin)in*;set(ex:=e)in*end.
pose proof Enter as(vs2&_&Look2&_).
assert(Fn2:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya0,One)))by(vm_compute;reflexivity).
lazymatch type of Look2 with lookup_code(code ?st)_ _=_=>assert(C3:code st=Yi)by exact(eq_trans Cm C);pose proof(Yak st _ _ _ _ _ _ _ _ C3 Fn2 Look2)as Eb end.
subst.
lazymatch type of Rh with lreach _ ?hh _ _=>assert(Ch:code hh=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Raised)C3)end.
pose proof(YlW9 _ _ _ Ch Rh Mk)as ->.
pose proof(YbI _ _ _ _ _ _ _ _ _ At3 ltac:(split;reflexivity)Enter)as Ad.
do 3 eexists;exists ex;split;[exact Ad|split;[exact Mem|split;[exact Raised|split;[exact Ah|split;reflexivity]]]].
Qed.
Section Opening.
Context {F:Type} (start sys:state 64 F) (C0:code start=Yi) (Top:reached QG.entry_call start Yag sys).
Theorem YlWB(p:state 64 F):reached Yag sys preparation p ->exists o ls rt child t msg,reached Yag sys YaA p/\reached YaA p preparation p/\ reached Yag sys root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfJ ls rt/\ evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\ exists en site w lw,reached Yag sys Ycl en/\Ya en(strlit "msg")msg/\Yx o=Yx en/\ List.In site[Yfn;YrI(strlit "process_message")] /\reached Yag sys site w/\ Ya w(strlit "msg")msg/\en=set_locals lw(dec_clock w) /\reached site w Ycl en/\reached Ycl en YaA p.
Proof.
intros At;pose proof(sys_code start sys C0 Top)as C.
assert(Rp:reached Yag sys YPI p).
{ destruct(Yl23 start sys C0 Top prep_mark after_open_site p preparation YlW1 At eq_refl eq_refl)as(u&Ru&Edge).
assert(E1:u=p).
{ unfold after_open_site in Edge;inversion Edge;subst;try reflexivity.
all:exfalso;lazymatch goal with Eb:prepared=preparation|- _=>pose proof(f_equal prep_mark Eb)as Bad;vm_compute in Bad;discriminate Bad end. }
subst u.
destruct(Yl23 start sys C0 Top YbN8 YPI p after_open_site(proj1(proj2 preparation_origins))Ru eq_refl eq_refl)as(v&Rv&Next).
assert(E2:p=v).
{ inversion Next as[| |a b s1 u1 Ev| | | | | | |];subst;[rewrite evaluate_eqn in Ev;injection Ev as E0;exact(eq_sym E0)]. }
subst v;exact Rv. }
assert(PP:reached YaA p preparation p).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(Ct:YPI=YaA)by(rewrite(proj1 child_tail_shapes);reflexivity).
destruct(Yl23 start sys C0 Top YbN9 root_open p YPI(proj2(proj2 preparation_origins))Rp eq_refl eq_refl)as(o&Ro&Edge).
assert(OP:reached root_open o YaA p)by(rewrite<-Ct;eapply reached_child;[apply reached_root|exact Edge]).
pose proof(YJ _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(YecJ o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN9 YPI=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst.
match goal with Sh:shape_of ?v=One|- _=>destruct(YfC v Sh)as(child& ->)end.
match goal with Ev:evaluate(YfJ,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?u),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>rename Ev into Run;set(t:=u)in*;set(rt0:=rt)in*;set(ls0:=ls)in*end.
destruct(YlVy start sys C0 Top o msg Ro Msg)as(en&Ren&Men&Gen&EO).
destruct(YlVw _ _ _ _ _ sys en process_callers C Ren eq_refl(Yl22 start sys C0 Top _))as(site&w&msg0&lw&In&Rw&Mw&Me&_&Gw&WE).
unfold Ya in Men,Me;rewrite Men in Me;injection Me as<-.
rewrite Ct in Rp.
eexists o,ls0,rt0,child,t,msg.
split;[exact Rp|split;[exact PP|]].
split;[exact Ro|split;[eassumption|split;[exact Run|split;[reflexivity|split;[exact Msg|]]]]].
exists en,site,w,lw;exact(conj Ren(conj Men(conj Gen(conj In(conj Rw(conj Mw(conj Gw(conj WE(reached_trans _ _ _ _ _ _ EO OP))))))))).
Qed.
End Opening.
Definition YlWC(start p:state 64 HostMemory.HostMemory)msg:=exists o ls rt child t w lw,reached QG.entry_call start root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfJ ls rt/\ evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Ya w(strlit "msg")msg/\ Ya(set_locals lw(dec_clock w))(strlit "msg")msg/\Yx o=Yx(set_locals lw(dec_clock w)) /\ reached Yfn w Ycl(set_locals lw(dec_clock w)) /\ reached Ycl(set_locals lw(dec_clock w))YaA p/\ reached QG.entry_call start Yfn w.
Theorem YlWD(start sys p:state 64 HostMemory.HostMemory):code start=Yi ->reached QG.entry_call start Yag sys ->reached Yag sys preparation p ->reached QG.entry_call start YaA p/\reached YaA p preparation p/\ exists msg,YlWC start p msg \/exists child,Yjci start p msg child.
Proof.
intros C Top At.
pose proof(YJ _ _ C _ _ Top)as Cs.
destruct(YlWB start sys C Top p At)as(o&ls&rt&child&t&msg&Rp&PP&Ro&Ent&Run&Ep&Msg&en&site&w&lw&Ren&Men&Gen&In&Rw&Mw&Een&WPen&EP).
assert(Up:forall q u,reached Yag sys q u ->reached QG.entry_call start q u)by(intros q u R;exact(reached_trans _ _ _ _ _ _ Top R)).
split;[exact(Up _ _ Rp)|split;[exact PP|exists msg]].
destruct In as[<-|[<-|[]]].
- left;exists o,ls,rt,child,t,w,lw;rewrite<-Een.
exact(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(Up _ _ Rw))))))))))).
- right;exists child.
destruct(Yl24 start sys C Top _ _ _ _ w ordinary_route_checked Rw eq_refl)as(e&Re&Route).
destruct(YlVw _ _ _ _ _ sys e route_callers Cs Re eq_refl(Yl22 start sys C Top _))as(c&sc&m&els&In2&Rc&Mc&Me&Enter&Ee&CE).
destruct In2 as[<-|[<-|[]]];[exfalso;exact(Yl29 start sys C Top sc Rc)|].
exists o,ls,rt,t,w,lw,sc,els;rewrite<-Ee,<-Een.
exact(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(conj(Up _ _ Rc)(conj Enter Route)))))))))))).
Qed.
End QdnU.
Module QdnV.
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
Import Qg1 Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC Qfc FrameIterationWork.
Import QCw.
Import QiX QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 QdMC Qii QdJL QdMG.
  Import QdYC QdYT QdYi Qnx QnI QdJW QaN Qa69 Qbp Qa6Y.
Definition fee_rate:N:=90000000000000.
Definition pair_plan:=QdYi.take_cost trial_text(YFQ,YG4) (Row 400 "bls_pairing_exec" [top;(0,920);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdYi.cost_good F trial_text(trial_text_ok F)).
split;[exact YQ7|exact YSk].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,920))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YFQ YG4 400(before_mark charge_cut blue_pair) [].
Import QdXq.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@Qbu.Yb9 F YF(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YFQ YG4 400(before_mark charge_cut blue_pair) []2329 s YQ7 YSk front_ok M(knows_none F s)r t k).
Qed.
Import QiX QdPm.
Definition pair_debit:prog 64:=match charge_tail with Seq head _=>head|_=>panLang.Skip end.
Definition pair_after:prog 64:=match charge_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition debit_price:=Eval vm_compute in tier fee_rate tail_table no_loops 100[]pair_debit.
Print debit_price.
Lemma debit_ok:tier fee_rate tail_table no_loops 100[]pair_debit=Some 39.
Proof. vm_compute;reflexivity. Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(pair_debit,s)=(None,t)->knows s at_k)->Yeh fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YQ7|exact YSk]. }
destruct(classic(exists u,evaluate(pair_debit,s)=(None,u)))as[(u&U)|No].
- specialize(K u U);exact(YkkN fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
- change(Yeh fee_rate s(Seq pair_debit pair_after) (1+(39+86))).
refine(QiX.at_seq _ _ _ _ _ _ _ _).
+exact(YkkN fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat pair_debit[]39 s debit_ok(reached_child _ _ _ _ _ _(reached_root(Seq pair_debit pair_after)s)(seq_left_run _ _ _))M H(knows_none F s)).
+intros u U;exfalso;apply No;eauto.
Qed.
End QdnV.
Module QdnW.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QJ Qa3W QQ QaN.
Import extra.
Import Qa3W Qa2Y QjF Qa6.
Import lemmas.
Import Qa6 Qaz.
Import alignment.
Import QqB Qbb Qa5B Qa2j.
Import QaN QJ Qam QN.
Import Qa6m QU QT QQ Qaj.
Import Classical.
Import Qac.
Import Base Classical.
Import QbY QT QN QQ QJ QTe QaN Qa2j Qa5o Qa5B QU Qa5n Qn1.
Import Qc2 Qao QlW QZ Qam MessageFields.
Import panSem.
Import QN QT QU Qam QZ Qaj QQ Qaz QaN Qfr Qa1 QJ Qn1 Qc2 Qac Qa6p.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdnV QdYT QdYs QdXn Qfc QdW QdYr.
Import ListNotations.
Definition bls_amount:exp 64:=Op asm.Add[Panop Mul[Const(n2w 32600);Var Local(strlit "k")];Const(n2w 37700)].
Lemma successful_bls {F}(s t:state 64 F)ev gas n:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->Ya s(strlit "k")(n2w n) ->n<=11184810 ->evaluate(pair_debit,s)=(None,t) ->n<=919.
Proof.
intros C V G Cap K Lim Run.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[bls_amount],s)=(None,t))in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
assert(A:eval s bls_amount=Some(ValWord(n2w(32600*n+37700)))).
{ cbn[bls_amount eval extra.OPT_MMAP];unfold Ya in K;rewrite K.
change(Some(ValWord(((n2w 32600:word 64)*n2w n)+(n2w 37700+n2w 0))%w)=Some(ValWord(n2w(32600*n+37700)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
rewrite C,YaTE in Look;injection Look as<- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>pose proof(YT7 entry(YfK(strlit "ev")64)_ v(YdJ entry _ ev 64 V)Loaded)as DM;pose proof(Ye1 entry ev 64 gas V DM G)as Gas;destruct(YZe entry mid ev gas(n2w(32600*n+37700))ret V eq_refl Gas Call0)as(after&_&Paid)end.
rewrite w2n_n2w,N.mod_small in Paid;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->globals caller=globals s/\ (forall t,evaluate(pair_debit,caller)=(None,t)->knows caller at_k).
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(Yb5D _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YT7 s(YfK(strlit "ev")112)_ v(YdJ s _ ev _ Ev)Read).
pose proof(Ye1 s ev 112 msg Ev DM Msg)as M.
pose proof(YXB _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5D _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YT7 st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybh st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybh st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(YXB _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlDT _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb51 _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdYs.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlDT _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(YXB _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yx in Keep;injection Keep as Mem Gl;exact Gl.
- intros t Paid.
assert(C:code caller=Yi).
{ exact(proj1(path_mapped blue_pair s charge_tail caller Map(YPy _ _ _ _ _ Path blue_pair s(reached_root _ _)))). }
rewrite(Here _ Hit)in C.
unfold Yx in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite<-Gl in Ev.
unfold Yj in Gas;rewrite<-Mem in Gas.
assert(Lim:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
pose proof(successful_bls _ t ev gas(w2n n/384)C Ev Gas Cap eq_refl Lim Paid)as Small.
intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(YdD x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdnW.
Module QdnX.
Import Qac.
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
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR Qc6 QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC Qfc FrameIterationWork.
Import QCw.
Import QiX QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 Qii QdJL Qa6p.
  Import QdYC QdYT QnI QTe QaN Qbp Qa6Y QdnW QdnV QdXn QbY QaA.
Lemma path_result_globals {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last) /\globals last=globals t.
Proof.
intro Path;induction Path;intros r t E;[exists t;auto|..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as(vs&Args&Look&Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) &&bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
Qed.
Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yeh fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3P _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(YBm fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(YaD YF charge_tail u)as(j&J).
destruct(Yao6 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YPy _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qc6.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End QdnX.
Module QdnY.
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
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU Qyh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw.
Import QiX Qln QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 QdMC QdJW Qii QdJL Qa6g Qa6p QdYB QdMG.
  Import QdnX QdYT QdnV QdYn.
Definition lean_rate:N:=90000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->Yw6 root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YCW root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Yb8 Yfe)sharp_rows.
Definition curves:rows_fun:=known YFQ YG4.
Definition digits:rows_fun:=least base_rows(known(fst Y7q) (snd Y7q)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yeh lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YkkN lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->Yeh lean_rate s p n) ->Ycq lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Ycq lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4775);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbU:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbU:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:Yei(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:Yei(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:Yei(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Definition point_rows:=least base_rows(known(fst YlDR)(snd YlDR)).
Lemma check_p256:Yei(grown point_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:Yei(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
  Definition pre_new:N:=Eval vm_compute in match walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body with Some n=>n|None=>0 end.
Lemma new_computed:Yei(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yi1 root start Yfe Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YFQ YG4 YQ7 YSk)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F Y7q).
{ exact(YlDA F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Definition blue_funded:Prop:=QdZP.YlDr root start/\ forall s,reached root start blue_pair s->mapped s->QdXn.frame_values s.
Lemma grown_hold:blue_funded->List.Forall(Ycq lean_rate root start)grown_rows.
Proof.
intros[Msm Blue];unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YeG _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YeG _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YeG _ _ check_ripemd)).
- refine(grown_holds root start _ _ _ _ decl_p256 _(YeG _ _ check_p256)).
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
exact(known_ok F _ _(proj1(YlDS F))(proj2(YlDS F))).
- refine(row_from root start _ _ _ decl_g1 _);intros s Re M H.
exact(QGR.YNC QdZN.fee_rate lean_rate s(QdZH.msm true)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(QdZO.YlDq true s M H(Msm true s Re M))).
- refine(row_from root start _ _ _ decl_g2 _);intros s Re M H.
exact(QGR.YNC QdZN.fee_rate lean_rate s(QdZH.msm false)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(QdZO.YlDq false s M H(Msm false s Re M))).
- refine(row_from root start _ _ _ decl_pairs _);intros s Re M H.
exact(blue_paid s M H(Blue s Re M)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YeG _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Ycq lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->YbF lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
Definition pairs_funded:Prop:=blue_funded/\ forall s,reached root start YmG s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->YbF lean_rate root start run_body pre_new.
Proof.
intros[Blue V];refine(run_from _ _(List.Forall_cons _ _(grown_hold Blue)) (YeG _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YBm lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdnY.
Module QdnZ.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QaR QbY.
Import Qc6 QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import Qq0 Qii QdJL QdnY.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdc8 QdcC QdcD.
Import list.
Import extra.
Import alist finite_map.
Import QU.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation top:=(0,2^64-1).
Definition wide_args:list rng:=[top;top;top;(0,1024);top].
Definition min_state:state2:=List.fold_left(take trial_text) [Row 10 "min" [(32,32);top]] (Qa5U.YLE,[]).
Definition modexp_rows(T:rows_fun):rows_fun:=fun f args=>if andb(YeA f(strlit "buffer_read")) (fits args wide_args)then Some(wide_read,top)else if YeA f(strlit "min")then known(fst min_state) (snd min_state)f args else T f args.
Definition modexp_quote:=trace lean_rate(modexp_rows digits)no_loops 100[] (Yh guestFn_pre_modexp).
Definition modexp_short:N:=Eval vm_compute in match modexp_quote with Some n=>n|None=>0 end.
Print modexp_short.
Lemma modexp_checked:modexp_quote=Some modexp_short.
Proof. vm_cast_no_check(eq_refl(Some modexp_short)). Qed.
Lemma wide_size {F} (s:state 64 F)vs ps body sh:FLOOKUP Yi(strlit "buffer_read")=Some(ps,(body,sh)) ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged wide_args vs ->body=Yh guestFn_buffer_read/\exists sz,Ya s(strlit "size")sz/\w2n sz<=1024.
Proof.
intros D Loc Sh Rg;rewrite YlIr in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yh guestFn_buffer_read=body)as E2.
rewrite<-E1 in Loc,Sh;split;[exact(eq_sym E2)|clear D E1 E2].
pose proof(List.Forall2_length Rg)as Ln.
destruct vs as[|v0[|v1[|v2[|v3[|v4[|v5 vs]]]]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? _ R2];inversion_clear R2 as[|? ? ? ? _ R3];inversion_clear R3 as[|? ? ? ? R4 _].
assert(W:exists sz,v3=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 3 l panLang.One)Sh)as Q;cbn in Q;destruct v3 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz& ->);exists sz;split;[|destruct R4 as(_&R4);exact R4].
unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Local Opaque trace digits known fits.
Lemma modexp_rows_hold {F} root(start:state 64 F)T:holds root start T ->holds root start(modexp_rows T).
Proof.
intros Th f args out Q;unfold modexp_rows in Q.
destruct(andb _ _)eqn:Hit.
- injection Q as<-;apply andb_true_iff in Hit as(Nm&Ft);pose proof(YkeN _ _ Nm)as ->.
intros ps body sh D s vs At M Loc Sh Rg r t k E Nt W.
destruct(wide_size s vs ps body sh D Loc Sh(fits_sound _ _ _ Ft Rg))as(-> &sz&Sz&Le).
split;[exact(YlIO s sz M Sz Le r t k E Nt W)|intros v _;apply top_all].
- clear Hit;destruct(YeA f(strlit "min"));[|exact(Th f args out Q)].
refine(fine_rows root start(known(fst min_state) (snd min_state))_ f args out Q).
assert(G:good F min_state).
{ unfold min_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Qa5U.YarW F)|constructor]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Theorem modexp_short_holds:Ycq lean_rate root start(strlit "pre_modexp",([],modexp_short)).
Proof.
refine(row_from root start _ _ _ decl_modexp _);intros s Re M H.
exact(trace_ok lean_rate(modexp_rows digits)no_loops root start(modexp_rows_hold root start digits(digits_hold root start Given)) (no_loops_hold root start)100%nat _[]_ s modexp_checked Re M H(knows_none F s)).
Qed.
End Prices.
End QdnZ.
Module Qdna.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QaR QbY.
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import Qq0 Qii QdJL QdnY.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdcD.
Import list.
Import extra.
Import alist finite_map.
Local Opaque evaluate Yi guestAst source_work.
  Definition blake_quote:=trace lean_rate base_rows no_loops 100[] (Yh guestFn_pre_blake2f).
Definition blake_short:N:=Eval vm_compute in match blake_quote with Some n=>n|None=>0 end.
Print blake_short.
Lemma blake_checked:blake_quote=Some blake_short.
Proof. vm_cast_no_check(eq_refl(Some blake_short)). Qed.
Lemma decl_blake:FLOOKUP Yi(strlit "pre_blake2f")=Some([],(Yh guestFn_pre_blake2f,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque trace base_rows.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Theorem blake_short_holds:Ycq lean_rate root start(strlit "pre_blake2f",([],blake_short)).
Proof.
refine(row_from root start _ _ _ decl_blake _);intros s Re M H.
exact(trace_ok lean_rate base_rows no_loops root start(base_hold root start Given) (no_loops_hold root start)100%nat _[]_ s blake_checked Re M H(knows_none F s)).
Qed.
End Prices.
End Qdna.
Module Qdnb.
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
Import Qgr QaR Qb5 QbY.
Import Qc6 QJ.
Import Qfc FrameIterationWork Qbe.
Import QiX QdW Qf5 QcL.
Import words.
Import Qq0 Qii QdJL Qa6g Qa6p QdnY QdXn QdXq.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbY Qap QT QN QQ Qbu.
Open Scope N_scope.
Import Qb5 Qbe QJ QqT Qa6g QTe Qa2u QaN QbQ Qa6o Qa6p QU QHK QdW Qfc QsF Qdc7 QdcD.
Import list.
Import extra.
Import alist finite_map.
Local Opaque evaluate Yi source_work.
  Local Abbreviation few_check_price:=QdcH.YlJE.
Local Abbreviation few_check_work:=QdcH.YlJI.
Definition zero_row:row:=(strlit "memzero",([(0,2^64-1);(0,32)],(36+65*(32/8+7),(0,2^64-1)))).
Lemma zero_row_fine F:row_fine F zero_row.
Proof.
intros ps body sh D s vs M Loc Sh Rg;unfold zero_row in D,Rg|-*;cbn[fst snd]in D,Rg|-*;rewrite YlI3 in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yh guestFn_memzero=body)as E2.
rewrite<-E1 in Loc,Sh;rewrite<-E2;clear D E1 E2.
pose proof(List.Forall2_length Rg)as Ln;destruct vs as[|v0[|v1[|v2 vs]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? R2 _].
assert(W:exists sz,v1=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 1 l panLang.One)Sh)as Q;cbn in Q;destruct v1 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz& ->);destruct R2 as(_&Le);cbn[snd]in Le.
intros r t k E Nt W;split;[|intros v _;apply top_all].
refine(N.le_trans _ _ _(Yhvf s sz M _ _ r t k E Nt W) (short_scan 36 65 _ _ Le)).
- unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change wrap with 18446744073709551616;lia.
Qed.
Definition post_quote:=option_map rc(body_price YAd[zero_row]100 YJW[]).
Definition tight_post:N:=Eval vm_compute in match post_quote with Some n=>n|None=>0 end.
Print tight_post.
Lemma post_checked:match body_price YAd[zero_row]100 YJW[]with Some o=>rc o=?tight_post|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Import QdXp.
Local Opaque YZr YlC7 body_price price YAd YaN.
Lemma tight_post_work {F}:@Yb9 F YF YJW tight_post.
Proof. intros s r t k M;exact(body_from_known YAd[zero_row]100 YJW[]tight_post s(@Y2i F) (List.Forall_cons _(zero_row_fine F) (List.Forall_nil _))post_checked M(knows_none F s)r t k). Qed.
Definition tight_wrapper_price:N:=YMD+YF Yxz+few_check_price+tight_post.
Eval vm_compute in tight_wrapper_price.
Theorem tight_wrapper_work {F} root(start s:state 64 F):reached root start YmG s ->mapped s ->YlBi s ->Ybr s YmG tight_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YF Yxz+(few_check_price+tight_post)).
assert(Suffix:forall u,caller_path Y9j Yxz u YmG s ->mapped u ->Ybr u Yxz suffix).
{ intros u Path Mu.
pose proof(YPy _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(Ybr u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb3w YJW) (YF Yxz+(few_check_price+tight_post))).
apply(Yb56 _ _ _ _ _ few_check_price tight_post _ Mu).
- intros body ls rt Entry.
destruct(YlBg _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact tight_post_work. }
pose proof(Yb3c _ _ _ _ YMD suffix s r t k checker_cut(@YeF F _ Y2i _ _ prefix_price)ltac:(unfold suffix,YMD,few_check_price;lia)Suffix M E NT W).
unfold tight_wrapper_price,suffix in*;lia.
Qed.
Theorem tight_pairs_work {F} root(start s:state 64 F):reached root start YmG s ->mapped s ->QdXn.frame_values s ->Ybr s YmG tight_wrapper_price.
Proof. intros R M V;exact(tight_wrapper_work root start s R M(QdXn.YlBo s M V)). Qed.
  Theorem tight_pair_holds {F} (root:prog 64) (start:state 64 F):(forall s,reached root start YmG s ->mapped s ->QdXn.frame_values s) ->Ycq lean_rate root start(strlit "pre_alt_bn128_pairing_check",([],tight_wrapper_price)).
Proof.
intro V;refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YBm lean_rate s _ _ pair_floor M H(tight_pairs_work root start s Re M(V s Re M))).
Qed.
End Qdnb.
Module Qdnc.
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
Import Qlj Qau Qa7 QaP QaN QJ Qab Qw9 QiG.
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
Import Qh6 Qtm QDb Qmi QzZ QGd QMq QfD QAM Qpl QOJ QtM QSE Que QkH.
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
Import QN QaN Qpl QcU QJ Qab QVT QtM QOJ Qh6 Qtm QfD Q7A Q4H QHI QBQ Que Qlj Qpb QkH Qd3m Qd3l Qd3d QSV QUF QdCB Qfg.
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
Import Q7H Q2M QKZ Qc3e QkH QUK Q6c Q97 QSV.
Import Qbs QER QaP Qdr QN QJ QaT Qau Qat Qab ProtectedGlobal QT Q7R Q6X QaN QD1 Q8x Q8y QHG QiG Qpl Q0d Q69 Qb2q Qb30 Q47 SiteTracker QbJ Qb31 Qb32 Qb35 QXx QcF3 Q8z Qp8 Qw9 QAM Qlj Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP Qb3Y QcGS Q5S QcGd QcG6 Qpb QcG3 QcG5 QavO Qavb Qa7 Qhl Qc4 QgU Qfq QcEv QbXZ QcGN QcHp QcEz QcFd QWH QiY QcGC Qro Qap QaR.
Import QaX Q5u QVQ Qb13 Qh6 QUF QdOi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOn QdOo QdOm QdOr QcL QfM QdPH Qgr QbX QdPU QdSY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Section Deep.
  Variables(mark:prog 64->bool) (price:prog 64->N) (plain:prog 64->option N) (prices rate:mlstring->option N) (fuel:nat).
Fixpoint has_loop(p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>has_loop q|Seq a b=>has_loop a||has_loop b|If _ a b=>has_loop a||has_loop b|DecCall _ _ _ _ q=>has_loop q|_=>false end.
Fixpoint deep_quote(p:prog 64):option N:=if mark p then Some(price p)else if has_loop p then match p with|Seq a b=>plus(Some 1) (plus(deep_quote a) (deep_quote b)) |If _ a b=>match deep_quote a,deep_quote b with Some x,Some y=>Some(YF p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YF p)) (deep_quote b) |DecCall key sh f args b=>plus(Some(YF p)) (plus(match YkUq prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (deep_quote b)) |_=>None end else row_quote plain prices rate fuel p.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YNA:forall p n,plain p=Some n ->Yb0 root start p n.
Hypothesis YIA:Yik root start prices.
Hypothesis rate_ok:Ycu C root start rate.
Hypothesis Yl9G:forall p,mark p=true ->YbF C root start p(price p).
Theorem deep_quote_ok:forall p n,deep_quote p=Some n ->YbF C root start p n.
Proof.
fix IH 1;intros p n Q.
destruct(mark p)eqn:Mk;[assert(price p=n)as<-by(destruct p;cbn[deep_quote]in Q;rewrite Mk in Q;injection Q as<-;reflexivity);exact(Yl9G p Mk)|].
destruct(has_loop p)eqn:Hl.
2:{ refine(row_quote_ok plain prices rate C root start YNA YIA rate_ok fuel p n _);destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;exact Q. }
destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;try discriminate Q.
- apply YgF in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q)).
- apply YgF in Q as(x&y& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(deep_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(deep_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(paid_if C _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- apply YgF in Q as(x&y& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkUp C _ _ _ _ _ _ _ _ _(YZa C prices rate root start YIA rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(Qwz.YkUt C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb));intros ps body rt D;exact(YIA _ _ _ _ _ D Qa).
Qed.
End Deep.
End Qdnc.
Module Qdnd.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qak Qw9 QiG.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qtm Qmi QzZ QMq QaV QSE Que.
Import Lia.
Import Ast HostMemory.
Import QG QN QQ QaN QcU Qak QJ Qab Qtm Q7A QHI QBQ Que Qun Qfg.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qbs QaP Qdr QG QaT Qau Qat Qab ProtectedGlobal QaN QD1 QHG QiG Qb30 SiteTracker QbJ Qp8 Qw9 Qlf QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 QaV QdOn QdOo QdOm QdOr QdOq QkB Qgr Qak QbX QdPU QdSY QT QQ QN QbY QaA QJ Qe3 QaO Qc6 QcL QfM QdPH Qjf Qap.
Import QdcJ QdW1 Qka QI3 QdYE QdXn Qcf QaI Qfp Qa6g QN QdnU.
Import panSem.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma reached_first_step {F} root(start:state 64 F)q u:reached root start q u -> (q=root/\u=start) \/exists p1 s1,child_run root start p1 s1/\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|exact(reached_child _ _ _ _ _ _ R1 Step)].
Qed.
  Definition start_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f[]) (Seq(panLang.Call _ _ _)_)=>bool_decide(f=strlit "frame_start")|_=>false end.
Definition YlWE(p:prog 64):bool:=if prep_mark p then true else start_mark p.
Lemma YlWF:YeI prep_mark QG.entry_call=[preparation] /\YeI start_mark QG.entry_call=[Yce] /\ prep_mark Yce=false/\prep_mark preparation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YlWG c l p:=exit_price(YIt[]c)c(Ybu l)p.
Fixpoint way_rows c(l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>match FLOOKUP Yi f with Some(_,(p,_))=>match YlWG c l p with Some n=>way_rows c((f,n)::l)fs|None=>None end|None=>None end end.
Definition undo_row:mlstring*N:=(strlit "state_restore",QIy.YIM).
Definition pair_row:mlstring*N:=(strlit "pre_alt_bn128_pairing_check",Qdnb.tight_wrapper_price).
Definition YlWH:=List.map strlit["run_precompile";"frame_prologue";"frame_start"].
  Definition YlWI(l:list(mlstring*N)):=List.filter(fun a=>negb(bool_decide(fst a=strlit "state_restore")))l.
Definition prep_quote base seed:=YlWG(YiL(undo_row::base)) (YlWI seed)preparation.
Lemma YlWJ g m l f:Ybu((g,m)::l)f=if bool_decide(g=f)then Some m else Ybu l f.
Proof. unfold Ybu;cbn[List.find fst];destruct(bool_decide(g=f));reflexivity. Qed.
Lemma YlWK g m l:YlWI((g,m)::l)=if bool_decide(g=strlit "state_restore")then YlWI l else(g,m)::YlWI l.
Proof. unfold YlWI;cbn[List.filter fst];destruct(bool_decide(g=strlit "state_restore"));reflexivity. Qed.
Lemma YlWL l f n:Ybu(YlWI l)f=Some n ->Ybu l f=Some n.
Proof.
induction l as[|[g m]l IH];[trivial|].
rewrite YlWK,YlWJ;destruct(bool_decide(g=strlit "state_restore"))eqn:G.
- intro Q;destruct(bool_decide(g=f))eqn:H;[exfalso|exact(IH Q)].
apply bool_decide_spec in H,G;subst f g;clear IH;induction l as[|[g m0]l IH];[discriminate Q|].
rewrite YlWK in Q;destruct(bool_decide(g=strlit "state_restore"))eqn:G;[exact(IH Q)|].
rewrite YlWJ,G in Q;exact(IH Q).
- rewrite YlWJ;destruct(bool_decide(g=f));[trivial|exact IH].
Qed.
Definition YlWM base seed:=match way_rows(YiL(pair_row::base))seed YlWH with Some l=>YlWG(YiL(pair_row::base))l start_call|None=>None end.
Definition YlWN base seed:=plus(Some 1) (plus(YlWM base seed) (YlWG(YiL base)seed YpA)).
Definition YlWO a b base seed:=Qdnc.deep_quote YlWE(fun p=>if prep_mark p then a else b) (YIt[] (YiL base)) (YiL base) (Ybu seed)400%nat Ycl.
Section Row.
Context {F:Type} (C:N).
Local Opaque exit_price YIt Ybu YiL.
Theorem YlWP root(start:state 64 F)c names:Yik root start c ->forall l m,Ycu C root start(Ybu l) ->way_rows c l names=Some m ->Ycu C root start(Ybu m).
Proof.
intros E;induction names as[|f fs IH];intros l m R Q;cbn[way_rows]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(YlWG c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(Yz8 C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(YlJh _ c(Ybu l)C root start(YSQ root start[]c E(List.Forall_nil _))E R p n W).
Qed.
Lemma YlWQ root(start:state 64 F)c l p n:Yik root start c ->Ycu C root start(Ybu l) ->YlWG c l p=Some n ->YbF C root start p n.
Proof. intros E R W;exact(YlJh _ c(Ybu l)C root start(YSQ root start[]c E(List.Forall_nil _))E R p n W). Qed.
Lemma YlWR root(start:state 64 F)q z r:reached root start q z ->Ycu C root start r ->Ycu C q z r.
Proof. intros At R f ps p sh n D Q;exact(YiE _ _ _ _ _ _ _ At(R f ps p sh n D Q)). Qed.
Lemma YlWS root(start:state 64 F)q z base:reached root start q z ->List.Forall(Ya9 root start)base ->List.Forall(Ya9 q z)base.
Proof. intros At G;refine(List.Forall_impl _ _ G);intros a;exact(Yktm _ _ _ _ At a). Qed.
Lemma YlWT(s:state 64 F)p q a b:mapped s ->has_heap s ->Yeh C s p a -> (forall u,evaluate(p,s)=(None,u) ->mapped u ->has_heap u ->Yeh C u q b) ->Yeh C s(Seq p q) (1+(a+b)).
Proof.
intros M H P Q.
intros r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:El;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(P _ _ _ El Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaD YF q u)as[h Hw];rewrite Hw in W.
destruct(P _ _ _ El ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(YI _ _ _ _ El M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma launch_pairs(s:state 64 F):panSem.code s=Yi -> (forall en,reached Yce s(Yh guestFn_frame_start)en ->Yl en=Yl s ->pairs_ok(Yh guestFn_frame_start)en) ->forall u,reached start_call s YmG u ->frame_values u.
Proof.
intros C0 All u R.
destruct(reached_first_step _ _ _ _ R)as[(Bad&_)|(p1&s1&Edge&Rest)];[discriminate Bad|].
assert(Path:reached Yce s p1 s1)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Edge]).
unfold start_call in Edge;inversion Edge;subst.
lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&_&Look&_)end.
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C0 Fn Look)as ->.
exact(All _ Path eq_refl u Rest).
Qed.
Theorem YlWU base seed a b n root(x:state 64 F):panSem.code x=Yi -> (forall p u q,reached root x q u ->List.In q(YeI p QG.entry_call) \/p q=false) ->List.Forall(Ya9 root x)base ->Ycu C root x(Ybu seed) -> (forall p,reached root x preparation p ->Yb0 preparation p(Yh guestFn_state_restore)QIy.YIM) -> (forall s en,reached root x Yce s ->reached Yce s(Yh guestFn_frame_start)en ->Yl en=Yl s ->pairs_ok(Yh guestFn_frame_start)en) ->prep_quote base seed=Some a ->YlWN base seed=Some b ->YlWO a b base seed=Some n ->YbF C root x Ycl n.
Proof.
intros C0 Sel G R Undo Pairs Qa Qb Q.
pose proof(Yz1 root x base G)as E.
refine(Qdnc.deep_quote_ok YlWE _ _ _(Ybu seed)400%nat C root x(YSQ root x[] (YiL base)E(List.Forall_nil _))E R _ Ycl n Q).
intros p Mk s Rs Ms Hs;destruct YlWF as(S1&S2&N1&Y1);unfold YlWE in Mk.
destruct(prep_mark p)eqn:Mp.
- destruct(Sel prep_mark s p Rs)as[In|No];[|congruence].
rewrite S1 in In;destruct In as[<-|[]].
assert(Gs:List.Forall(Ya9 preparation s) (undo_row::base)).
{ apply List.Forall_cons;[|exact(YlWS _ _ _ _ _ Rs G)].
intros ps q sh D;cbn[fst undo_row]in D.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-;exact(Undo s Rs). }
exact(YlWQ preparation s _(YlWI seed)preparation a(Yz1 _ _ _ Gs) (fun f ps p sh n D Q=>YlWR _ _ _ _ _ Rs R f ps p sh n D(YlWL seed f n Q))Qa s(reached_root _ _)Ms Hs).
- destruct(Sel start_mark s p Rs)as[In|No];[|congruence].
rewrite S2 in In;destruct In as[<-|[]].
unfold YlWN in Qb;apply YgF in Qb as(one&rest& [= <-] &Qb& ->);apply YgF in Qb as(f&d&Qf&Qd& ->).
change Yce with(Seq start_call YpA).
refine(YlWT s start_call YpA f d Ms Hs _ _).
+assert(Cs:panSem.code s=Yi)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(Gs:List.Forall(Ya9 start_call s) (pair_row::base)).
{ apply List.Forall_cons;[|exact(YlWS _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst pair_row]in D.
assert(Fn:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros u r t k Hu Mu;exact(Qdnb.tight_pairs_work start_call s u Hu Mu(launch_pairs s Cs(fun en=>Pairs s en Rs)u Hu)r t k). }
pose proof(Yz1 _ _ _ Gs)as Es.
unfold YlWM in Qf;destruct(way_rows _ seed YlWH)as[l|]eqn:Ql;[|discriminate Qf].
pose proof(YlWP start_call s _ YlWH Es seed l(YlWR _ _ _ _ _ As R)Ql)as Rl.
exact(YlWQ start_call s _ l start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x YpA u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(YlWQ root x _ seed YpA d E R Qd u Au Mu Hu).
Qed.
End Row.
End Qdnd.
Module Qdne.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 QbjT QY Qbs Qt4 Qlf QvH QHn Qab QT QQ QJ QcQP QcQO QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QcQO QN QG QaT.
Import words alignment.
Import QcQP QT Qcw Qao QQ QJ QcQO QY QN QG Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QQ QY QaX QG Qaw QgU QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT.
Import panSem.
Import Qat QT QQ QJ Qab QN QaT QnN Qao QG Qa7 Qau QbaB QY Qaw.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QQ QJ Qab QcWq QN QG Qa3 Qbs QY QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk QcQO.
Import Qcos QbAW QaO QaP Qao QRs Q4Y QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr.
Import Qu7 QcN QcO Qdq Qfe Qgr QuL QN QT QJ QQ Qkm Qap QaA QY QbJ QcH Qaw Qb6 Qfg Qi6 QuC QbV Q8Z SiteTracker FrameIterationWork Qb8.
Import QbO.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QG QT QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ Qap QJ QaR QfC Qh7 Qa3 Qa5.
Import QaI QaA QbY QQ FrameIterationWork QJy.
Import Qc6 QcL.
Import ListNotations.
Import QMO Qa3 Qu7 Qkm.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Open Scope N_scope.
  Definition YlWV {F}(start:state 64 F):Prop:=forall head u,reached QG.entry_call start driver head ->YmV head ->clock head<>0 ->evaluate(YR,dec_clock(Yc8 head))=(None,u) ->~Ymw u.
Theorem YlWW:covered_starts(fun _ _ s0 k=>YlWV(set_clock k s0)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 3 _ YcE)(Ymk 3 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&_).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts,Meter;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as Bs.
destruct(Ygb(set_clock(k+3)s0)M Bs(Ygc _(proj1 M)Sites))as(U&P).
assert(Eq:set_clock(k+3)s0=YdX 3(set_clock k s0))by reflexivity.
set(late:=set_clock(k+3)s0)in*.
destruct(Ycn _ _ _ U P)as(U1&P1).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
pose proof(proj1(proj2 Above0))as Heads1.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YQc late(0+1))by(intros q Late R;exact(YHZ input ctxt s0(k+3) (0+1)D(Yiv _ _ Setters) (proj1(YmU late 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
intros head u At Done Nz Run Active.
pose proof(Yju 3 _ _ _ _ At)as Hd;rewrite<-Eq in Hd.
pose proof(Y1F 3 _ _ _ _ Run ltac:(discriminate))as Run3.
assert(Dec:YdX 3(dec_clock(Yc8 head))=dec_clock(Yc8(YdX 3 head))).
{ change(set_clock((clock head-1)+3)(Yc8 head)=set_clock((clock head+3)-1)(Yc8 head)).
replace((clock head-1)+3)with((clock head+3)-1)by(clear -Nz;lia);reflexivity. }
rewrite Dec in Run3.
assert(First:Yan Yaq(Yc8(YdX 3 head))=true).
{ unfold Yan;change(eval(Yc8(YdX 3 head))Yaq)with(Some(ValWord(n2w 1:word 64)));cbn.
destruct(clock head+3=?0)eqn:Z;[apply N.eqb_eq in Z;lia|vm_compute;reflexivity]. }
pose proof(Qbr.prefix_next _ _ _(Qbr.prefix_entry(YdX 3 head))First Run3)as Px.
assert(On:Yan Yaq(YdX 3 u)=true).
{ destruct Active as(w&G&W);unfold Yan;change(eval(YdX 3 u)Yaq)with(eval u Yaq);rewrite G.
unfold ValWord;cbv beta iota;destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|].
change(clock(YdX 3 u))with(clock u+3);destruct(clock u+3=?0)eqn:Z;[apply N.eqb_eq in Z;lia|reflexivity]. }
assert(Late:2<=clock(YdX 3 u))by(change(2<=clock u+3);lia).
pose proof(Yj3M input ctxt s0(k+3)0(YdX 3 head) (YdX 3 u)D U1 P1 Roots1 Heads1 Hd Done Px On ltac:(lia))as(_&Same).
pose proof(evaluate_clock _ _ _ _ Run)as Less;change(clock u<=clock head-1)in Less.
apply(f_equal(@clock _ _))in Same;change(clock u+3=clock head+3)in Same;lia.
Qed.
  Definition YlWX terminal:=2+(1+((8+terminal)+2)).
Section Once.
Context {F:Type}(rate terminal:N)(start:state 64 F).
Theorem YlWY root x:YlWV start ->reached QG.entry_call start root x ->YbF rate root x YR terminal ->forall head,reached root x driver head ->mapped head ->has_heap head ->YmV head ->Yeh rate head driver(YlWX terminal).
Proof.
intros Once Top Dear head At M Heap Done.
refine(dec_at rate head(strlit "go")One(panLang.Const(n2w 1))_(Seq Yb7(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yb7 _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
change(Yeh rate(Yc8 head)Yb7(8+terminal)).
assert(Site:reached root x Yb7(Yc8 head)).
{ eapply reached_child;[eapply reached_child;[exact At|eapply dec_run;reflexivity]|exact(seq_left_run _ _ _)]. }
set(s:=Yc8 head)in*.
assert(Heaps:has_heap s)by exact Heap.
assert(Ms:mapped s)by exact M.
intros r t k E NT W.
assert(Idle:forall y h,~Ymw y ->has_heap y ->evaluate(Yb7,y)=(r,t) ->source_work YF Yb7 y=Some h ->h+owed rate r t<=4+rate*room y/\(resumes r=true ->has_heap t)).
{ intros y h Off Hx Ex Hw;pose proof(YkfR y Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end y r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None y)with(rate*room y);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
assert(On:Ymw s)by(exists(n2w 1);split;[reflexivity|intro Bad;vm_compute in Bad;discriminate Bad]).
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
assert(Inside:reached root x YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside Ms Heaps res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaW,J in W;change(YF(While Yaq YR))with 4 in W.
destruct(YaD YF Yb7 u)as[h H].
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9N _ _ _ B)].
change(While Yaq YR)with Yb7 in E,W;rewrite H in W.
change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k.
pose proof(Once head u(reached_trans _ _ _ _ _ _ Top At)Done C B)as Off.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(Idle u h Off Hu E H)as(A&Ha);split;[lia|exact Ha].
Qed.
End Once.
End Qdne.
Module Qdnf.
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
Import QT QN Qa1 Qam QjF QbJ QcE QZ QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QzL QdD QfX Qab QCd QaMV QJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qam Qa1 QT QJ Qab QN QdU.
Import lemmas.
Import Ast.
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QZ QT Qab QN.
Import Qam SiteTracker QjZ Qav Qkz Qaq QdD QJ Qa6 Qw0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkz Qaq QJ Qaf.
Import byte.
Import QmG QFC QrB QpX Qdu Qav QdD QlU Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QFp Qat Qjd QBc QmM QNw QNx QNm QNy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QdU QZ QT QOI Qao QJ Qab QN QG Qra QIx QMD Qch QcK QxH Qaf Qaq QjZ Qkz Qam.
Import SiteTracker Qpv QbO.
Import Qw0 QOc QOu QhM Qjl.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav QdD Qaf Qaq QJ QN QCL Qa2j QacZ.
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
Import QT QN Qa1 Qam QjF QbJ QcE QZ QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QzL QdD QfX Qab QCd QJ.
Import QdkY Q21 QcX Qkm Qw0 QCL SiteTracker.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Definition YlWZ(p:prog 64):bool:=match p with panLang.Return(panLang.Const w)=>bool_decide(w=n2w 1)|_=>false end.
  Fixpoint gives f(p:prog 64):bool:=negb(hasc f p) ||match p with|Seq a b=>negb(hasc f a) &&gives f b||negb(hasc f b) &&(gives f a||falls_through a&&YlWZ b) |If _ a b=>gives f a&&gives f b|Dec _ _ _ q=>gives f q|DecCall _ _ g _ q=>negb(bool_decide(g=f)) &&gives f q|_=>false end.
Definition YlWa(r:option(result 64)):Prop:=match r with None=>False|Some(panSem.Return v)=>v=ValWord(n2w 1)|_=>True end.
Lemma YlWb p:YlWZ p=true ->forall {F}(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YlWa r.
Proof.
intros O F s t r E;destruct p;try discriminate O;cbn[YlWZ]in O;destruct e;try discriminate O;apply bool_decide_spec in O;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as<- _;[reflexivity|exact Logic.I].
Qed.
Theorem YlWc f p:gives f p=true ->forall {F}(s t x:state 64 F)c args r,lreach p s c x ->YN c f args ->evaluate(p,s)=(r,t) ->YlWa r.
Proof.
induction p;intros Ok F sa ta xa ca aa rr L Here E; (cbn[gives]in Ok;lazymatch type of L with lreach ?q _ _ _=>destruct(hasc f q)eqn:Has end;[cbn[negb orb]in Ok|exfalso;exact(Ygf _ _ _ _ _ _ L Here Has)]);try discriminate Ok;destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(q&u&Step&In)].
 
- contradiction Here.
- inversion Step;subst;clear Step.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
lazymatch goal with V:eval ?z _=Some ?v|- _=>rewrite V in E end.
rewrite(proj2(bool_decide_spec _))in E by(symmetry;reflexivity||reflexivity).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as<- <-.
exact(IHp Ok _ _ _ _ _ _ _ In Here Run).
 
- contradiction Here.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
apply orb_true_iff in Ok as[Ok|Ok];apply andb_true_iff in Ok as[O1 O2];apply negb_true_iff in O1.
+inversion Step;subst;[no_such|].
lazymatch goal with V:evaluate(_,_)=(None,_) |- _=>rewrite V in E end.
exact(IHp2 O2 _ _ _ _ _ _ _ In Here E).
+inversion Step;subst;[|no_such].
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end.
apply orb_true_iff in O2 as[O2|O2].
*pose proof(IHp1 O2 _ _ _ _ _ _ _ In Here Run)as Q;destruct r1 as[r1|];[injection E as<- <-;exact Q|contradiction Q].
*apply andb_true_iff in O2 as[O2 O3];pose proof(YiI _ O2 _ _ _ Run)as Q.
destruct r1 as[r1|];[injection E as<- <-;destruct r1;try exact Logic.I;contradiction Q|exact(YlWb _ O3 _ _ _ E)].
 
- contradiction Here.
- apply andb_true_iff in Ok as[O1 O2].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
inversion Step;subst;lazymatch goal with V:eval ?s1 _=Some _|- _=>rewrite V in E end.
cbv beta iota delta[ValWord]in E;destruct(negb _);[exact(IHp1 O1 _ _ _ _ _ _ _ In Here E)|exact(IHp2 O2 _ _ _ _ _ _ _ In Here E)].
 
- cbn[YN]in Here;destruct Here as[-> ->];rewrite(proj2(bool_decide_spec _)eq_refl)in Ok;discriminate Ok.
- inversion Step;subst;clear Step;apply andb_true_iff in Ok as[_ Ok].
lazymatch goal with B1:evaluate(_,_)=(Some(panSem.Return ?v),_),En1:entry_call _ ?g _ _ _ _|- _=>destruct En1 as(vs&Args&Look&Tick);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look in E;rewrite ?fix_clock_evaluate in E;rewrite(proj2(N.eqb_neq _ _)Tick)in E;rewrite B1 in E end.
cbn in E;rewrite ?(proj2(bool_decide_spec _)eq_refl)in E.
repeat(destruct(bool_decide _)in E;[|injection E as<- <-;exact Logic.I]).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as<- <-.
exact(IHp Ok _ _ _ _ _ _ _ In Here Run).
Qed.
Example prologue_gives:gives(strlit "run_precompile")prologue=true.
Proof. vm_compute;reflexivity. Qed.
  Local Abbreviation Yia:=(Yh guestFn_frame_start).
Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Definition YlWd(p:prog 64):bool:=match p with Seq(If(Cmp _(Var Local i)_)_ _)_=>bool_decide(i=strlit "idx") &&hasc(strlit "pre_ecrecover")p|_=>false end.
Definition YlWe:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_precompile"].
Definition no_run f:=negb(in_list YlWe f).
Example run_closed:forallb(YaG YlWd no_run)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example start_single:YlWd run_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma to_run names root {F}(s u:state 64 F):code s=Yi ->excludes_site YlWd(fun f=>named names f||no_run f)root=true ->reached root s run_body u ->exists f c x args b ls rt,named names f=true/\lreach root s c x/\YN c f args/\QJ.entry_call x f args b ls rt/\reached b(set_locals ls(dec_clock x))run_body u.
Proof. intros C O R;exact(Ykq YlWd(named names)no_run run_closed root s _ u C O R start_single). Qed.
Lemma YlWf a f:named[a]f=true ->f=a.
Proof. unfold named;cbn[existsb];intro N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;auto. Qed.
Definition opened {F}(s:state 64 F):=set_var(strlit "done")(ValWord(n2w 0))(set_var(strlit "err")(ValWord(n2w 0))s).
Theorem YlWg {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->exists(entry z before last:state 64 F),Yl entry=Yl s/\code entry=Yi/\ (exists ls rt,QJ.entry_call(opened s)(strlit "frame_prologue")[]prologue ls rt/\entry=set_locals ls(dec_clock(opened s))) /\ ((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\FLOOKUP(locals before)(strlit "done")=Some v/\Yl before=Yl z) \/ (exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\ FLOOKUP(locals handler)(strlit "err")=Some err/\Yl handler=Yl z/\code handler=Yi/\evaluate(Y2w,handler)=(None,before))) /\ evaluate(Y6u,before)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_&&_)%bool eqn:Sh in B2;[|discriminate B2].
destruct(clock _=?0)eqn:Tick in B2;[discriminate B2|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
assert(Inside:exists ls rt,QJ.entry_call(opened s)(strlit "frame_prologue")[]prologue ls rt/\entry=set_locals ls(dec_clock(opened s))).
{ do 2 eexists;split;[exists[];split;[reflexivity|split;[unfold lookup_code;change(code(opened s))with(code s);rewrite C,Fn;rewrite Sh;reflexivity|exact Tick]]|reflexivity]. }
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] =>destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[left;exists v;split;[exact Run|split;reflexivity]|auto]]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y2w in B2 end.
destruct(evaluate(Y2w,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(YiI Y2w eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
Theorem YlWh {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YTX t \/exists en z,(exists ls rt,QJ.entry_call(opened s)(strlit "frame_prologue")[]prologue ls rt/\en=set_locals ls(dec_clock(opened s))) /\ Yl en=Yl s/\ evaluate(prologue,en)=(Some(panSem.Return(ValWord(n2w 0))),z) /\Yl t=Yl z.
Proof.
intros C E;destruct(YlWg _ _ _ C E)as(en&z&before&last&Entry&Code&Inside&Path&Tail&End).
destruct(Yf99 before last ret Tail)as[Stop|(Done&SameTail)].
- left;change(YTX(Yl t));rewrite End;exact Stop.
- destruct Path as[(v&B&Local&Same)|(err&handler&B&Loc&H&Ch&Catch)].
+right;rewrite Done in Local;injection Local as<-;exists en,z;exact(conj Inside(conj Entry(conj B(eq_trans End(eq_trans SameTail Same))))).
+left;destruct(Yh5 handler before err Ch Loc Catch)as(word&ls&u&rv&_&_&Hand&Res).
change(YTX(Yl t));rewrite End,SameTail,Res;exact(YahL _ _ _ Hand).
Qed.
Lemma YlWi {F}(s x:state 64 F)c args:lreach(Yh guestFn_frame_start)s c x ->YN c(strlit "frame_prologue")args ->x=opened s/\args=[].
Proof.
intros L Here;cbn[Yh guestFn_frame_start body]in L.
destruct(YmB _ _ _ _ _ _ _ L)as[(-> &_)|(v&Ev&_&L1)];[contradiction Here|].
destruct(YmB _ _ _ _ _ _ _ L1)as[(-> &_)|(v1&Ev1&_&L2)];[contradiction Here|].
destruct(Yew _ _ _ _ _ L2)as[(-> &_)|[In|(z&_&Bad)]];[contradiction Here| |exfalso;exact(Ygf _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))].
destruct(YZs _ _ _ _ In)as[(-> & ->)|(a&y&Down&Later)].
- cbn[eval]in Ev,Ev1;injection Ev as<-;injection Ev1 as<-;split;[reflexivity|exact(eq_sym(proj2 Here))].
- exfalso;inversion Down;subst;exact(Ygf _ _ _ _ _ _ Later Here ltac:(vm_compute;reflexivity)).
Qed.
Theorem YlWj {F}(s t u:state 64 F)ret:code s=Yi ->reached Yia s run_body u ->evaluate(Yia,s)=(Some(panSem.Return ret),t) ->YTX t.
Proof.
intros C R E;destruct(YlWh s t ret C E)as[Stop|(en&z& (l0&r0&Ent& ->) &Same&Run&_)];[exact Stop|exfalso].
destruct(to_run[strlit "frame_prologue"]Yia s u C ltac:(vm_compute;reflexivity)R)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply YlWf in N;subst f.
pose proof(YJ _ _ C _ _(Yaa _ _ _ _ L))as Cx.
assert(b=prologue)as ->by(rewrite(Qch.entry_body x _ _ _ _ _ Cx En);reflexivity).
destruct(YlWi _ _ _ _ L Here)as(-> & ->).
assert(l0=ls)as ->.
{ destruct Ent as(v1&A1&K1&_),En as(v2&A2&K2&_);rewrite A1 in A2;injection A2 as<-;rewrite K1 in K2;injection K2 as<- _;reflexivity. }
destruct(to_run[strlit "run_precompile"]prologue _ u(Cx:code(set_locals ls(dec_clock(opened s)))=Yi)ltac:(vm_compute;reflexivity)In)as(f&c2&x2&a2&b2&l2&r2&N&L2&Here2&_&_).
apply YlWf in N;subst f.
pose proof(YlWc _ _ prologue_gives _ _ _ _ _ _ L2 Here2 Run)as Bad;cbn[YlWa]in Bad;injection Bad as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Lemma YlWk {F}(s:state 64 F):YTX s ->YmV s.
Proof.
unfold YTX,YmV,Ybb,YfK,Yj;cbn[eval extra.OPT_MMAP].
destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| |]|]eqn:R;try discriminate.
intro E;exists rec;split;[reflexivity|].
cbn in E;destruct(classical_dec _)in E;[|discriminate E].
destruct(memory s _)as[w]eqn:M in E;injection E as ->;first[exact M|rewrite<-M;f_equal;unfold word_add;reflexivity].
Qed.
End Qdnf.
Module Qdng.
Import byte.
Import Qaj QmG QFC QrB QpX Qdu Qav QaV QlU Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QFp Qat Qjd QBc QmM QNw QNx QNm QNy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QdU QZ QT QOI Qao QQ QJ Qab QY QN QG Qra QIx QMD Qch QcK QxH QjZ Qkz.
Import SiteTracker Qpv QbO.
Import Qw0 QOc QOu QhM Qjl.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaj QJ QN QCL Qa2j QacZ Qbo QbE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkz QJ Qaj.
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
Import Qau Qa7 QZ QaP QaN QY QJ Qab QQ Qw9 QiG.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qtm Qmi QzZ QMq QaV QSE Que QY.
Import Lia.
Import Ast HostMemory.
Import QG QN QQ QZ QaN QcU QJ Qab Qtm Q7A QHI QBQ Que Qun Qfg.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qbs QaP Qdr QG QaT Qau Qat QZ Qab ProtectedGlobal Qaj QaN QD1 QHG QiG SiteTracker QbJ Qdc Qp8 Qw9 Qlf QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S Qaz QavO Qavb Qa7 Qhl Qc4 QbE Qbo QgU Qfq QWH QiY QcGC Qro QaR.
Import Qav QaX Q5u QVQ Qb13 QaV QdOn QdOo QdOm QdOr QdOq QkB Qgr QbX QdPU QdSY QT QQ QN QbY QJ QY Qe3 QcL QfM QdPH Qjf.
Import QdcJ QdW1 QI3 QdYE QdYF Qcf QaI Qfp QN QdnU.
Import panSem.
Import Qdnd Qdne Qdnf Qkm SiteTracker Qw0 QCL Qa5 FrameIterationWork QdN2.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
Definition skip_row:mlstring*N:=(strlit "run_precompile",0).
Definition lean_quote base seed:=match way_rows(YiL(skip_row::base))seed[strlit "frame_prologue";strlit "frame_start"]with|Some l=>YlWG(YiL(skip_row::base))l start_call|None=>None end.
Definition tail_quote base n:=YlWG(YiL base) [(strlit "run_frames",n)]YpA.
Definition most(a b:option N):=match a,b with Some x,Some y=>Some(N.max x y)|_,_=>None end.
Lemma most_some a b n:most a b=Some n ->exists x y,a=Some x/\b=Some y/\n=N.max x y.
Proof. destruct a,b;try discriminate;intros[= <-];eauto. Qed.
Definition split_quote base seed terminal:=plus(Some 1) (most(plus(YlWM base seed) (tail_quote base(YlWX terminal))) (plus(lean_quote base seed) (YlWG(YiL base)seed YpA))).
  Definition driver_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "go") &&hasc(strlit "frame_epilogue")p|_=>false end.
Definition driver_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_frames"].
Definition no_driver f:=negb(in_list driver_users f).
Example driver_closed:forallb(YaG driver_mark no_driver)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example driver_inside:match driver with Dec _ _ _ p=>excludes_site driver_mark no_driver p|_=>false end=true/\driver_mark driver=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma driver_once {F}(s e:state 64 F):code s=Yi ->reached driver s driver e ->e=s.
Proof.
intros C R;destruct(Ya4 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof(proj1 driver_inside)as In;pose proof(proj2 driver_inside)as Mk;pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct driver eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaS driver_mark no_driver driver_closed _ _ _ _ Cu In Tail)as Bad;rewrite Mk in Bad;discriminate Bad.
Qed.
Lemma tail_entry {F}(u e:state 64 F):code u=Yi ->reached YpA u driver e ->Yx e=Yx u.
Proof.
intros C R;destruct(Ykq driver_mark(named[strlit "run_frames"])no_driver driver_closed YpA u _ e C ltac:(vm_compute;reflexivity)R(proj2 driver_inside))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply YlWf in N;subst f.
assert(x=u)as ->.
{ change(lreach(Seq drive(panLang.Return(loc "child")))u c x)in L.
destruct(Yew _ _ _ _ _ L)as[(-> &_)|[Way|(z&_&Bad)]];[contradiction Here| |exfalso;exact(Ygf _ _ _ _ _ _ Bad Here eq_refl)].
refine(proj2(plain_call _ _ _ _ _ _ _ Way));exact Logic.I. }
assert(b=driver)as ->by(rewrite(Qch.entry_body u _ _ _ _ _ C En);reflexivity).
pose proof(driver_once(set_locals ls(dec_clock u))e C In)as ->;reflexivity.
Qed.
Lemma done_frame {F}(s t:state 64 F):Yx t=Yx s ->YmV s ->YmV t.
Proof. intros Eq(rec&G&K);pose proof(f_equal fst Eq)as M;pose proof(f_equal snd Eq)as Gl;change(memory t=memory s)in M;change(globals t=globals s)in Gl;exists rec;unfold Yj in*;rewrite M,Gl;auto. Qed.
Theorem call_stops {F}(s u e:state 64 F):code s=Yi ->reached start_call s run_body e ->evaluate(start_call,s)=(None,u) ->YmV u.
Proof.
intros C R E.
destruct(to_run[strlit "frame_start"]start_call s e C ltac:(vm_compute;reflexivity)R)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply YlWf in N;subst f.
assert(Q:c=start_call/\x=s)by(refine(plain_call _ _ _ _ _ _ _ L);exact Logic.I);destruct Q as(-> & ->).
assert(b=Yia)as ->by(rewrite(Qch.entry_body s _ _ _ _ _ C En);reflexivity).
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&p&l1&sh&ret&z&Args&Look&Body&_& ->).
injection Args as<-.
destruct Here as(_&Ar);cbn in Ar;subst args;destruct En as(v2&A2&K2&_);injection A2 as<-.
rewrite K2 in Look;injection Look as<- <- <-.
pose proof(YlWj _ _ _ _(C:code(set_locals ls(dec_clock s))=Yi)In Body)as Stop.
exact(done_frame z _ eq_refl(YlWk z Stop)).
Qed.
Section Row.
Context {F:Type}(C:N).
Local Opaque exit_price YIt Ybu YiL.
Theorem split_launch base seed terminal b start0 root(x s:state 64 F):reached QG.entry_call start0 root x ->YlWV start0 ->YbF C root x YR terminal ->reached root x Yce s ->mapped s ->has_heap s ->List.Forall(Ya9 root x)base ->Ycu C root x(Ybu seed) -> (forall en,reached Yce s(Yh guestFn_frame_start)en ->Yl en=Yl s ->QdYE.pairs_ok(Yh guestFn_frame_start)en) ->split_quote base seed terminal=Some b ->Yeh C s Yce b.
Proof.
intros Top Once Dear Rs Ms Hs G R Pairs Qb.
pose proof(Yz1 root x base G)as E.
unfold split_quote in Qb;apply YgF in Qb as(one&rest& [= <-] &Qb& ->).
apply most_some in Qb as(p1&p2&Q1&Q2& ->).
apply YgF in Q1 as(f&d&Qf&Qd& ->);apply YgF in Q2 as(l&w&Ql&Qw& ->).
change Yce with(Seq start_call YpA)in Rs|-*.
assert(Cs:panSem.code s=Yi)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(More:forall n m,n<=m ->Yeh C s(Seq start_call YpA)n ->Yeh C s(Seq start_call YpA)m).
{ intros n m Le P r t k Ev Nt W;destruct(P r t k Ev Nt W)as(A&B);split;[lia|exact B]. }
destruct(classic(exists e,reached start_call s run_body e))as[(e&Yes)|No].
- apply(More(1+(f+d)));[lia|];refine(YlWT C s start_call YpA f d Ms Hs _ _).
+assert(Gs:List.Forall(Ya9 start_call s) (pair_row::base)).
{ apply List.Forall_cons;[|exact(YlWS _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst pair_row]in D.
assert(Fn:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros u r t k Hu Mu;exact(Qdnb.tight_pairs_work start_call s u Hu Mu(launch_pairs s Cs Pairs u Hu)r t k). }
pose proof(Yz1 _ _ _ Gs)as Es.
unfold YlWM in Qf;destruct(way_rows _ seed YlWH)as[l1|]eqn:Q3;[|discriminate Qf].
pose proof(YlWP C start_call s _ YlWH Es seed l1(YlWR C _ _ _ _ _ As R)Q3)as Rl.
exact(YlWQ C start_call s _ l1 start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
pose proof(call_stops s u e Cs Yes Ev)as Done.
assert(Au:reached root x YpA u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
assert(Gu:List.Forall(Ya9 YpA u)base)by exact(YlWS _ _ _ _ _ Au G).
refine(YlWQ C YpA u _[(strlit "run_frames",YlWX terminal)]YpA d(Yz1 _ _ _ Gu)_ Qd u(reached_root _ _)Mu Hu).
refine(Yz8 C YpA u[] (strlit "run_frames") (YlWX terminal) (Ykts _ _ _)_).
intros ps p rt D;assert(Fn:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros en Ae Me He.
exact(YlWY C terminal start0 root x Once Top Dear en(reached_trans _ _ _ _ _ _ Au Ae)Me He(done_frame u en(tail_entry u en(proj1 Mu)Ae)Done)).
- apply(More(1+(l+w)));[lia|];refine(YlWT C s start_call YpA l w Ms Hs _ _).
+assert(Gs:List.Forall(Ya9 start_call s) (skip_row::base)).
{ apply List.Forall_cons;[|exact(YlWS _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst skip_row]in D.
assert(Fn:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "run_precompile"))=Some run_body)by(vm_compute;reflexivity).
rewrite D in Fn;cbn in Fn;injection Fn as ->.
intros u r t k Hu;exfalso;exact(No(ex_intro _ u Hu)). }
pose proof(Yz1 _ _ _ Gs)as Es.
unfold lean_quote in Ql;destruct(way_rows _ seed _)as[l1|]eqn:Q3;[|discriminate Ql].
pose proof(YlWP C start_call s _ _ Es seed l1(YlWR C _ _ _ _ _ As R)Q3)as Rl.
exact(YlWQ C start_call s _ l1 start_call l Es Rl Ql s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x YpA u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(YlWQ C root x _ seed YpA w E R Qw u Au Mu Hu).
Qed.
Theorem split_row base seed terminal a b n root start0(x:state 64 F):reached QG.entry_call start0 root x ->YlWV start0 ->YbF C root x YR terminal ->panSem.code x=Yi -> (forall p u q,reached root x q u ->List.In q(YeI p QG.entry_call) \/p q=false) ->List.Forall(Ya9 root x)base ->Ycu C root x(Ybu seed) -> (forall p,reached root x preparation p ->Yb0 preparation p(Yh guestFn_state_restore)QIy.YIM) -> (forall s en,reached root x Yce s ->reached Yce s(Yh guestFn_frame_start)en ->Yl en=Yl s ->QdYE.pairs_ok(Yh guestFn_frame_start)en) ->prep_quote base seed=Some a ->split_quote base seed terminal=Some b ->YlWO a b base seed=Some n ->YbF C root x Ycl n.
Proof.
intros Top Once Dear C0 Sel G R Undo Pairs Qa Qb Q.
pose proof(Yz1 root x base G)as E.
refine(Qdnc.deep_quote_ok YlWE _ _ _(Ybu seed)400%nat C root x(YSQ root x[] (YiL base)E(List.Forall_nil _))E R _ Ycl n Q).
intros p Mk s Rs Ms Hs;destruct YlWF as(S1&S2&N1&Y1);unfold YlWE in Mk.
destruct(prep_mark p)eqn:Mp.
- destruct(Sel prep_mark s p Rs)as[In|No];[|congruence].
rewrite S1 in In;destruct In as[<-|[]].
assert(Gs:List.Forall(Ya9 preparation s) (undo_row::base)).
{ apply List.Forall_cons;[|exact(YlWS _ _ _ _ _ Rs G)].
intros ps q sh D;cbn[fst undo_row]in D.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-;exact(Undo s Rs). }
exact(YlWQ C preparation s _(YlWI seed)preparation a(Yz1 _ _ _ Gs) (fun f ps p sh n D Q=>YlWR C _ _ _ _ _ Rs R f ps p sh n D(YlWL seed f n Q))Qa s(reached_root _ _)Ms Hs).
- destruct(Sel start_mark s p Rs)as[In|No];[|congruence].
rewrite S2 in In;destruct In as[<-|[]].
exact(split_launch base seed terminal b start0 root x s Top Once Dear Rs Ms Hs G R(fun en=>Pairs s en Rs)Qb).
Qed.
End Row.
End Qdng.
Module Qdnh.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 QbjT QY Qbs Qt4 Qlf QvH QHn Qab QT QQ QJ QcQP QcQO QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QcQO QN QG QaT.
Import words alignment.
Import QcQP QT Qcw Qao QQ QJ QcQO QY QN QG Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QQ QY QaX QG QgU QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT.
Import panSem.
Import Qat QT QQ QJ Qab QN QaT Qao QG Qa7 Qau QbaB QY.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QQ QJ Qab QcWq QN QG Qa3 Qbs QY QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk QcQO.
Import Qcos QbAW QaO QaP Qao QRs Q4Y QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr.
Import Qgr QN QT QJ QQ Qkm Qap QaA QY QbJ Qfg QuC Q8Z SiteTracker FrameIterationWork Qb8.
Import QbO.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QG QT QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ Qap QJ QaR QfC Qh7 Qa3 Qa5.
Import QaI QaA QbY QQ FrameIterationWork QJy.
Import Qc6 QcL.
Import ListNotations.
Import QMO Qa3 Qkm.
Import Qdne.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Section Once.
Context {F:Type}(rate terminal:N)(start:state 64 F).
Theorem YlWl root x:YlWV start ->reached QG.entry_call start root x ->(forall d,reached root x YR d ->YmV d ->mapped d ->has_heap d ->Yeh rate d YR terminal) ->forall head,reached root x driver head ->mapped head ->has_heap head ->YmV head ->Yeh rate head driver(YlWX terminal).
Proof.
intros Once Top Dear head At M Heap Done.
refine(dec_at rate head(strlit "go")One(panLang.Const(n2w 1))_(Seq Yb7(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yb7 _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
change(Yeh rate(Yc8 head)Yb7(8+terminal)).
assert(Site:reached root x Yb7(Yc8 head)).
{ eapply reached_child;[eapply reached_child;[exact At|eapply dec_run;reflexivity]|exact(seq_left_run _ _ _)]. }
set(s:=Yc8 head)in*.
assert(Heaps:has_heap s)by exact Heap.
assert(Ms:mapped s)by exact M.
intros r t k E NT W.
assert(Idle:forall y h,~Ymw y ->has_heap y ->evaluate(Yb7,y)=(r,t) ->source_work YF Yb7 y=Some h ->h+owed rate r t<=4+rate*room y/\(resumes r=true ->has_heap t)).
{ intros y h Off Hx Ex Hw;pose proof(YkfR y Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end y r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None y)with(rate*room y);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
assert(On:Ymw s)by(exists(n2w 1);split;[reflexivity|intro Bad;vm_compute in Bad;discriminate Bad]).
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
assert(Inside:reached root x YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside(YdDX head(dec_clock s)eq_refl Done)Ms Heaps res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaW,J in W;change(YF(While Yaq YR))with 4 in W.
destruct(YaD YF Yb7 u)as[h H].
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9N _ _ _ B)].
change(While Yaq YR)with Yb7 in E,W;rewrite H in W.
change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k.
pose proof(Once head u(reached_trans _ _ _ _ _ _ Top At)Done C B)as Off.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(Idle u h Off Hu E H)as(A&Ha);split;[lia|exact Ha].
Qed.
End Once.
End Qdnh.
Module Qdni.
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
Import Qap QJ QcL QfM QdPH Qwz.
Open Scope N_scope.
Section Prefix.
Variable fuel:nat.
Variables(charge:N) (plain:prog 64->option N) (prices rate:mlstring->option N).
Fixpoint stop_at(d:nat) (p:prog 64):prog 64:=match d with|O=>p|S i=>match p with Dec _ _ _ q|Seq _ q|DecCall _ _ _ _ q=>stop_at i q|_=>p end end.
Fixpoint prefix_quote(d:nat) (p:prog 64):option N:=match d with|O=>Some charge|S i=>match p with|Seq a b=>plus(Some 1) (plus(row_quote plain prices rate fuel a) (prefix_quote i b)) |Dec _ _ _ b=>plus(Some(YF p)) (prefix_quote i b) |DecCall key sh f args b=>plus(Some(YF p)) (plus(match YkUq prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (prefix_quote i b)) |_=>None end end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YNA:forall p n,plain p=Some n ->Yb0 root start p n.
Hypothesis YIA:Yik root start prices.
Hypothesis rate_ok:Ycu C root start rate.
Theorem prefix_ok d:forall p n,prefix_quote d p=Some n ->YbF C root start(stop_at d p)charge ->YbF C root start p n.
Proof.
induction d as[|i IH];intros p n Q Tail.
{ injection Q as<-;exact Tail. }
destruct p;cbn[prefix_quote]in Q;try discriminate Q.
- apply YgF in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q Tail)).
- apply YgF in Q as(x&y& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
exact(paid_seq C _ _ _ _ _ _(row_quote_ok plain prices rate C root start YNA YIA rate_ok fuel _ _ Qa) (IH _ _ Qb Tail)).
- apply YgF in Q as(x&y& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkUp C _ _ _ _ _ _ _ _ _(YZa C prices rate root start YIA rate_ok _ _ Ca) (IH _ _ Qb Tail)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(Qwz.YkUt C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb Tail));intros ps body rt D;exact(YIA _ _ _ _ _ D Qa).
Qed.
End Prefix.
End Qdni.
Module Qdnj.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QT QLI QE8 QLA QOI Qao QQ QyU QJ Qab QBa QY QN QG QHl QIx QMD QcK QxH QEF QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import QOc QOu Qjl.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN QCL Qa2j QacZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkz QJ.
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
Import Qau Qa7 QaP QaN QY QJ Qab QQ Qw9 QiG QzE.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QuX Qm9 QI2 QXZ QMq Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS QY.
Import Lia.
Import Ast HostMemory.
Import QG QN QQ QaN QcU QJ Qab QzE Q9y QEe QVT Q7T Qrv QcvD QcvE QAv QIC QUE Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET Qun QFD QCf Qd3m Qd3l Qd69 Qd3d Qd2d Q81 Qd9E Qd9F Qd9G Qd9H Q6e Qd0f Qd9C Qd3a Qd94 Qd9I QdBc QdBd QdC0 QdCB QdCC QdDZ Qfg QdDa Qwh.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qbs QaP Qdr QG QaT Qau Qat Qab ProtectedGlobal QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 QdDZ Qd9F QdDa QdPT QdOn QdOo QdOm QdOr QdOq QkB Qgr QdPO QbX QdPU QdSY QT QQ QN QbY QJ QY Qe3 QcL QfM QdPH Qjf Qap.
Import QdcJ QdW1 QI3 QdYE QdYF Qcf QaI Qfp QN.
Import panSem.
Import Qdnd Qdne Qdnf Qkm SiteTracker QCL Qa5 FrameIterationWork QdN2.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Import Qdng Qdnh.
  Definition YlWm base seed:=match way_rows(YiL base)seed YlWH with Some l=>YlWG(YiL base)l start_call|None=>None end.
Definition system_quote base seed terminal:=plus(Some 1) (most(plus(YlWm base seed) (tail_quote base(YlWX terminal))) (plus(lean_quote base seed) (YlWG(YiL base)seed YpA))).
Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
Section Launch.
Context {F:Type} (C:N).
Local Opaque exit_price YIt Ybu YiL.
Theorem YlWn base seed terminal b start0 root(x s:state 64 F):reached QG.entry_call start0 root x ->YlWV start0 -> (forall d,reached root x YR d ->YmV d ->mapped d ->has_heap d ->Yeh C d YR terminal) ->reached root x Yce s ->mapped s ->has_heap s ->List.Forall(Ya9 root x)base ->Ycu C root x(Ybu seed) ->system_quote base seed terminal=Some b ->Yeh C s Yce b.
Proof.
intros Top Once Dear Rs Ms Hs G R Qb.
pose proof(Yz1 root x base G)as E.
unfold system_quote in Qb;apply YgF in Qb as(one&rest& [= <-] &Qb& ->).
apply most_some in Qb as(p1&p2&Q1&Q2& ->).
apply YgF in Q1 as(f&d&Qf&Qd& ->);apply YgF in Q2 as(l&w&Ql&Qw& ->).
change Yce with(Seq start_call YpA)in Rs|-*.
assert(Cs:panSem.code s=Yi)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(More:forall n m,n<=m ->Yeh C s(Seq start_call YpA)n ->Yeh C s(Seq start_call YpA)m).
{ intros n m Le P r t k Ev Nt W;destruct(P r t k Ev Nt W)as(A&B);split;[lia|exact B]. }
destruct(classic(exists e,reached start_call s run_body e))as[(e&Yes)|No].
- apply(More(1+(f+d)));[lia|];refine(YlWT C s start_call YpA f d Ms Hs _ _).
+pose proof(YlWS _ _ _ _ _ As G)as Gs.
pose proof(Yz1 _ _ _ Gs)as Es.
unfold YlWm in Qf;destruct(way_rows _ seed YlWH)as[l1|]eqn:Q3;[|discriminate Qf].
pose proof(YlWP C start_call s _ YlWH Es seed l1(YlWR C _ _ _ _ _ As R)Q3)as Rl.
exact(YlWQ C start_call s _ l1 start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
pose proof(call_stops s u e Cs Yes Ev)as Done.
assert(Au:reached root x YpA u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
assert(Gu:List.Forall(Ya9 YpA u)base)by exact(YlWS _ _ _ _ _ Au G).
refine(YlWQ C YpA u _[(strlit "run_frames",YlWX terminal)]YpA d(Yz1 _ _ _ Gu)_ Qd u(reached_root _ _)Mu Hu).
refine(Yz8 C YpA u[] (strlit "run_frames") (YlWX terminal) (Ykts _ _ _)_).
intros ps p rt D;assert(Fn:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros en Ae Me He.
exact(YlWl C terminal start0 root x Once Top Dear en(reached_trans _ _ _ _ _ _ Au Ae)Me He(done_frame u en(tail_entry u en(proj1 Mu)Ae)Done)).
- apply(More(1+(l+w)));[lia|];refine(YlWT C s start_call YpA l w Ms Hs _ _).
+assert(Gs:List.Forall(Ya9 start_call s) (skip_row::base)).
{ apply List.Forall_cons;[|exact(YlWS _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst skip_row]in D.
assert(Fn:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "run_precompile"))=Some run_body)by(vm_compute;reflexivity).
rewrite D in Fn;cbn in Fn;injection Fn as ->.
intros u r t k Hu;exfalso;exact(No(ex_intro _ u Hu)). }
pose proof(Yz1 _ _ _ Gs)as Es.
unfold lean_quote in Ql;destruct(way_rows _ seed _)as[l1|]eqn:Q3;[|discriminate Ql].
pose proof(YlWP C start_call s _ _ Es seed l1(YlWR C _ _ _ _ _ As R)Q3)as Rl.
exact(YlWQ C start_call s _ l1 start_call l Es Rl Ql s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x YpA u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(YlWQ C root x _ seed YpA w E R Qw u Au Mu Hu).
Qed.
End Launch.
  Section Spine.
Variables(charge:N) (plain:prog 64->option N) (prices rate:mlstring->option N).
Fixpoint way_spine(d:nat) (p:prog 64):option outs:=match d with|O=>Some(Some charge,charge) |S i=>match p with|Seq a b=>lift2 YlJN(exit_quote plain prices rate a) (way_spine i b) |Dec _ _ _ b=>option_map(YlJK(YF p)) (way_spine i b) |DecCall _ _ f _ b=>match YkUq prices rate f with Some n=>option_map(YlJK(YF p+n)) (way_spine i b)|None=>None end|_=>None end end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YNA:forall p n,plain p=Some n ->Yb0 root start p n.
Hypothesis YIA:Yik root start prices.
Hypothesis rate_ok:Ycu C root start rate.
Theorem YlWo d:forall p o,way_spine d p=Some o ->YbF C root start(Qdni.stop_at d p)charge ->YMM C root start p o.
Proof.
induction d as[|i IH];intros p o Q Tail.
{ injection Q as<-;exact(YlJS C _ _ _ _ Tail). }
destruct p;cbn[way_spine]in Q;try discriminate Q;cbn[Qdni.stop_at]in Tail.
- destruct(way_spine i p)as[a|]eqn:Qa;[|discriminate Q];injection Q as<-;exact(YlJZ C _ _ _ _ _ _ _(IH _ _ Qa Tail)).
- destruct(exit_quote _ _ _ p1)as[a|]eqn:Qa;[|discriminate Q];destruct(way_spine i p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YlJU C _ _ _ _ _ _(YlJg plain prices rate C root start YNA YIA rate_ok _ _ Qa) (IH _ _ Qb Tail)).
- destruct(YkUq prices rate _)as[n|]eqn:Qa;[|discriminate Q];destruct(way_spine i p)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YlJa C _ _ _ _ _ _ _ _ _(YZa C prices rate root start YIA rate_ok _ _ Qa) (IH _ _ Qb Tail)).
Qed.
End Spine.
Example launch_depth:Qdni.stop_at 10%nat Ycl=Yce.
Proof. reflexivity. Qed.
Definition YlWp base seed terminal:option N:=match system_quote base seed terminal with|Some b=>option_map worst(way_spine b(YIt[] (YiL base)) (YiL base) (Ybu seed)10%nat Ycl)|None=>None end.
Section Row.
Context {F:Type} (C:N).
Local Opaque exit_price YIt Ybu YiL exit_quote system_quote.
Theorem YlWq base seed terminal n root start0(x:state 64 F):reached QG.entry_call start0 root x ->YlWV start0 -> (forall d,reached root x YR d ->YmV d ->mapped d ->has_heap d ->Yeh C d YR terminal) ->List.Forall(Ya9 root x)base ->Ycu C root x(Ybu seed) ->YlWp base seed terminal=Some n ->YbF C root x Ycl n.
Proof.
intros Top Once Dear G R Q;unfold YlWp in Q.
destruct(system_quote base seed terminal)as[b|]eqn:Qb;[|discriminate Q].
destruct(way_spine _ _ _ _ _ _)as[o|]eqn:Qo;[|discriminate Q];injection Q as<-.
pose proof(Yz1 root x base G)as E.
refine(YlJR C root x Ycl o(YlWo b _ _ _ C root x(YSQ root x[] (YiL base)E(List.Forall_nil _))E R 10%nat Ycl o Qo _)).
rewrite launch_depth;intros s Rs Ms Hs;exact(YlWn C base seed terminal b start0 root x s Top Once Dear Rs Ms Hs G R Qb).
Qed.
End Row.
Check @YlWq.
End Qdnj.
Module Qdnk.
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
Import QcQP QT Qcw Qao QJ QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QaX Qaw QgU QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT.
Import panSem.
Import Qat QT QJ Qab QN QaT Qao Qa7 Qau QbaB Qaw.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QJ Qab QcWq QN Qa3 Qbs QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Import Qcos QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr.
Import QsT QcO Qdq Qfe Qgr Qq4 QN QT QJ QbJ QcH Qaw Qb6 Qfg QuC QbV SiteTracker FrameIterationWork.
Import QdLW QbO QIy.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdBb QdLy QsT QcW.
Theorem YlWr:YmA Yi8(Yh guestFn_state_restore)QIy.YIM.
Proof.
refine(QdLW.budget_inside_late 2 _ _ _ _).
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YeR))).
intros input ctxt s0 k(D&Facts&Meter&_) (result&last&Top&_&Ztime)fin LF.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts,Meter;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as Bs.
destruct(Ygb(set_clock k s0)M Bs(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(evaluate(Yi8,fin))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ LF Top E)as End.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(Yjwf input ctxt s0 k 0 fin D(Y96 _ 0 Meter)U1 P1 LF Late)as(Live&_).
intros x rx t w Path Mx.
exact(QdLy.live_entry_credit x x Mx(Live x Path)eq_refl rx t w).
Qed.
Eval vm_compute in QIy.YIM.
End Qdnk.
Module Qdnl.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import Qc6 QJ QyV QfM.
Import QkB Qki Qfc FrameIterationWork Qbe.
Import QCw QiX QpF QcL Qka.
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
Import Qbb QT Qao QN QQ Qam Qap QaA QZ Qa6 QuP QbY QcX Qab.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import Qc6 QJ QyV QfM.
Import QkB Qki Qfc FrameIterationWork Qbe.
Import QCw QiX QpF QcL Qka QcX QtY Qf5 Quy QMm QL5 QFx QsT QMY QMN Qta QMZ QM0 Qxu.
Open Scope N_scope.
Import Q7B Qkm.
Local Opaque evaluate Yi guestAst source_work normal_quote_using Yb8 YaN Ybq walk known Yfb.
Open Scope N_scope.
  Definition YlWs:=match Ye2 with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YlWt:prog 64:=match Ye2 with If _ a _=>a|_=>panLang.Skip end.
Definition YlWu:prog 64:=match Ye2 with If _ _ b=>b|_=>panLang.Skip end.
Lemma step_shape:Ye2=If YlWs YlWt YlWu/\YlWt=Assign Local(strlit "done") (panLang.Const(n2w 1)) /\ YlWs=panLang.Cmp NotEqual(Ybb(strlit "cur_cont")32) (panLang.Const(n2w 0)).
Proof. repeat split;reflexivity. Qed.
Lemma YlWv {F} (s:state 64 F)v:YmV s ->eval(YaX s)YlWs=Some v ->v=ValWord(n2w 1).
Proof.
intros(rec&Cur&Cell)V;rewrite(proj2(proj2 step_shape))in V.
assert(A:eval(YaX s)(YfK(strlit "cur_cont")32)=Some(ValWord(rec+n2w 32)%w))by(apply YdJ;exact Cur).
assert(Ld:forall w,eval(YaX s)(Ybb(strlit "cur_cont")32)=Some w ->w=ValWord(n2w 1)).
{ intros w L;unfold Ybb in L;cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f]in L.
destruct(is_wf_shape _ _)in L;try discriminate L;destruct(classical_dec _)in L;try discriminate L.
injection L as<-;change(Val(Yj s rec 32)=ValWord(n2w 1));rewrite Cell;reflexivity. }
cbn[eval]in V;destruct(eval(YaX s)(Ybb(strlit "cur_cont")32))as[w|]eqn:L;[|discriminate V].
rewrite(Ld w eq_refl)in V;injection V as<-;reflexivity.
Qed.
Lemma same_some {A} (a b:A):Some a=Some b ->a=b.
Proof. intro E;injection E;auto. Qed.
Lemma one_on:negb(bool_decide((n2w 1:word 64)=n2w 0))=true.
Proof. destruct(bool_decide((n2w 1:word 64)=n2w 0))eqn:Z;[exfalso;apply bool_decide_spec in Z;vm_compute in Z;discriminate Z|reflexivity]. Qed.
Lemma YlWw:YF(If YlWs YlWt YlWu)+YF(Assign Local(strlit "done")(panLang.Const(n2w 1)))<=28.
Proof. vm_compute;discriminate. Qed.
Lemma set_room {F} (s:state 64 F)k v:room(set_var k v s)=room s/\(has_heap s ->has_heap(set_var k v s)).
Proof. split;[reflexivity|intro H;exact H]. Qed.
Lemma YlWx {F} C(s:state 64 F):has_heap s ->Yeh C s(Assign Local(strlit "done")(panLang.Const(n2w 1))) (YF(Assign Local(strlit "done")(panLang.Const(n2w 1)))).
Proof.
intros H r t k E Nt W;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite YaW in W;cbn[work_layer]in W;injection W as<-.
destruct(is_valid_value _ _ _)in E;injection E as<- <-.
- destruct(set_room s(strlit "done")(Val(panSem.Word(n2w 1))))as(R&K);split;[cbn[owed resumes];repeat match goal with|-context[room ?u]=>lazymatch u with s=>fail|_=>change(room u)with(room s)end end;lia|intros _;exact(K H)].
- split;[cbn[owed resumes];lia|discriminate].
Qed.
Lemma done_select {F} C(s:state 64 F):YmV s ->has_heap s ->Yeh C(YaX s)Ye2 28.
Proof.
intros D H r t k E Nt W;destruct step_shape as(Sh&Arm&_);rewrite Sh in E,W;pose proof YlWw as Few.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W.
destruct(eval(YaX s)YlWs)as[v|]eqn:V.
- pose proof(YlWv s v D V)as Ev;subst v;cbn[ValWord]in E,W;rewrite one_on in E,W;cbn iota beta in E,W.
rewrite<-?YaW in W;rewrite Arm in E,W.
destruct(YaD YF(Assign Local(strlit "done")(panLang.Const(n2w 1)))(YaX s))as[j J];rewrite J in W.
rewrite Arm in Few;assert(Wk:YF(If YlWs(Assign Local(strlit "done")(panLang.Const(n2w 1)))YlWu)+j=k)by exact(same_some _ _ W);clear W;subst k.
destruct(YlWx C(YaX s)(proj2(set_room s(strlit "done")(ValWord(n2w 0)))H)_ _ _ E Nt J)as(X&Y).
split;[lia|exact Y].
- injection E as<- <-;injection W as<-;split;[cbn[owed resumes];lia|discriminate].
Qed.
Definition YlWy:N:=Eval vm_compute in 28+revert_exit_flat.
Definition done_exit:N:=Eval vm_compute in 2+(1+YlWy).
Print done_exit.
Definition YlWz {F} C(start:state 64 F)b:=forall s,reached QG.entry_call start YR s ->YmV s ->mapped s ->has_heap s ->Yeh C s YR b.
Theorem YlX0:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->covered_starts(fun _ _ s0 k=>YlWz lean_rate(set_clock k s0)done_exit).
Proof.
intros Sm Given;refine(Ybn _ _ _(Yae _ _(Yae _ _ Given(Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ Qddx.hot_environment(Yae _ _ YZK undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At Dw M H.
specialize(G s At).
assert(Gm:List.Forall(Ya9 YR s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycu Qddu.witness_rate YR s(QfM.Ybu Qddx.hot_layers)).
{ intros f ps body rt n D Q;exact(YiE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
pose proof(YHA _ _ _ Gm)as Env.
assert(GU:List.Forall(Ya9 YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(Yeq _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ya9 YR s)new_given).
{ constructor;[|exact G].
refine(Yeq _ _ "incorporate_child_on_success" YNw scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ya9 YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(Yeq _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ya9 YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq Ye2 Ybq) (YaX s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ye2 Ybq)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ye2 Ybq) (1+YlWy)eq_refl _).
refine(YX7 _ s 28 revert_exit_flat _(proj1 M)M H _ _ _ _).
- vm_compute;discriminate.
- vm_compute;discriminate.
- exact(done_select lean_rate s Dw H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End Qdnl.
Module Qdnm.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QaP QJ QY QG QaT Qke QbX QaEw QhS QaA Qab.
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
Import QN QT QG QY Qe7 QfA QcN QcO Qgr QJ QcL QfM.
Import QdOq QdPH Qki QkB QJ1 QdKj QcN Qgr QJ Qxb.
Import Q2J QcO FrameIterationWork QsT QtJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdnS Qdnd Qdne QdcJ Qdnj QaI QcW Qdnk.
Import QGY QkB Qxu Qki Qdn0.
Import QdcJ Qdnd.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation creation_body:=(Yh guestFn_process_create_message).
Local Abbreviation call_body:=(Yh guestFn_process_message_call).
Local Abbreviation frames_total:=Qdn0.open_frames_total.
Local Abbreviation flat_env:=(YiL YlVu).
Definition YlX1:=(strlit "state_restore",QIy.YIM)::YlVu.
Definition YlX2 d:list(mlstring*N):=[(strlit "run_frames",frames_total);(strlit "set_delegation",d)].
Definition YlX3 l v:option N:=option_map worst(way_spine v(YIt[]flat_env)flat_env(Ybu l)6%nat creation_body).
Definition YlX4 l:option N:=match YlWG(YiL YlX1) []Yi8 with Some v=>YlX3 l v|None=>None end.
Definition rows_of d:option(list(mlstring*N)):=match row_table[]flat_env(YlX2 d) [strlit "depth0_prepare"]with None=>None|Some l0=>match YlWp YlVu l0 Qdnl.done_exit with None=>None|Some m=>let l1:=(strlit "process_message",m)::l0 in match YlX4 l1 with None=>None|Some c=>let l2:=(strlit "process_create_message",c)::l1 in match YlWG flat_env l2 call_body with None=>None|Some q=>Some((strlit "process_message_call",q)::l2)end end end end.
Example Ygfo:Qdni.stop_at 6%nat creation_body=Yi8.
Proof. reflexivity. Qed.
Section Rows.
Context {F:Type} (root:prog 64) (start0 x:state 64 F).
Hypothesis Top:reached QG.entry_call start0 root x.
Hypothesis Once:YlWV start0.
Hypothesis Done:Qdnl.YlWz lean_rate start0 Qdnl.done_exit.
Hypothesis G:List.Forall(Ya9 root x)YlVu.
Hypothesis Frames:YbF lean_rate root x(Yh guestFn_run_frames)frames_total.
Hypothesis Tail:forall u,reached root x Yi8 u ->Yb0 Yi8 u(Yh guestFn_state_restore)QIy.YIM.
Local Opaque exit_price YIt Ybu YiL exit_quote YlWp way_spine YlWG row_table.
Lemma YlX5 l c:Ycu lean_rate root x(Ybu l) ->YlX4 l=Some c ->YbF lean_rate root x creation_body c.
Proof.
intros R Q;unfold YlX4 in Q;destruct(YlWG _[]Yi8)as[v|]eqn:Qv;[|discriminate Q].
unfold YlX3 in Q;destruct(way_spine _ _ _ _ _ _)as[o|]eqn:Qo;[|discriminate Q];injection Q as<-.
pose proof(Yz1 root x YlVu G)as E.
refine(YlJR lean_rate root x creation_body o(YlWo v _ _ _ lean_rate root x(YSQ root x[]flat_env E(List.Forall_nil _))E R 6%nat creation_body o Qo _)).
rewrite Ygfo;intros u Ru Mu Hu.
assert(Gt:List.Forall(Ya9 Yi8 u)YlX1).
{ apply List.Forall_cons;[refine(QdPU.put_given _ _ _ _ _ _(Tail u Ru));vm_compute;reflexivity|exact(YlWS _ _ _ _ _ Ru G)]. }
exact(YlWQ lean_rate Yi8 u _[]Yi8 v(Yz1 _ _ _ Gt) (QdPU.Ykts _ _ _)Qv u(reached_root _ _)Mu Hu).
Qed.
Lemma put_row l f body n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some body ->Ycu lean_rate root x(Ybu l) ->YbF lean_rate root x body n ->Ycu lean_rate root x(Ybu((f,n)::l)).
Proof. intros D R P;refine(Yz8 lean_rate root x l f n R _);intros ps0 b rt0 L;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Theorem YlX6 d l:YbF lean_rate root x(Yh guestFn_set_delegation)d ->rows_of d=Some l ->Ycu lean_rate root x(Ybu l).
Proof.
intros D Q;unfold rows_of in Q.
destruct(row_table _ _ _ _)as[l0|]eqn:Q0;[|discriminate Q].
destruct(YlWp _ _ _)as[m|]eqn:Q1;[|discriminate Q].
destruct(YlX4 _)as[c|]eqn:Q2;[|discriminate Q].
destruct(YlWG _ _ call_body)as[q|]eqn:Q3;[|discriminate Q];injection Q as<-.
pose proof(Yz1 root x YlVu G)as E.
assert(R0:Ycu lean_rate root x(Ybu l0)).
{ refine(YksG lean_rate root x[]flat_env[strlit "depth0_prepare"]E(List.Forall_nil _) (YlX2 d)l0 _ Q0).
refine(put_row _ _ _ _ run_decl(put_row _ _ _ _ Yfth(QdPU.Ykts _ _ _)D)Frames). }
assert(R1:Ycu lean_rate root x(Ybu((strlit "process_message",m)::l0))).
{ refine(put_row l0(strlit "process_message")Ycl m _ R0 _);[vm_compute;reflexivity|].
refine(YlWq lean_rate YlVu l0 Qdnl.done_exit m root start0 x Top Once _ G R0 Q1).
intros y Ry;exact(Done y(reached_trans _ _ _ _ _ _ Top Ry)). }
assert(R2:Ycu lean_rate root x(Ybu((strlit "process_create_message",c)::(strlit "process_message",m)::l0))).
{ refine(put_row _(strlit "process_create_message")creation_body c _ R1(YlX5 _ _ R1 Q2));vm_compute;reflexivity. }
refine(put_row _(strlit "process_message_call")call_body q _ R2(YlWQ lean_rate root x _ _ _ _ E R2 Q3));vm_compute;reflexivity.
Qed.
End Rows.
Definition low_rows:list(mlstring*N):=Eval vm_compute in match rows_of Qdan.capped_flat with Some l=>l|None=>[]end.
Lemma low_rows_are:rows_of Qdan.capped_flat=Some low_rows.
Proof. vm_cast_no_check(eq_refl(Some low_rows)). Qed.
Print low_rows.
Definition YlX7:list(mlstring*N):=Eval vm_compute in match rows_of 0 with Some l=>l|None=>[]end.
Lemma YlX8:rows_of 0=Some YlX7.
Proof. vm_cast_no_check(eq_refl(Some YlX7)). Qed.
Print YlX7.
  Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem system_rows:Yjq YCP YCf ->YHH ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in List.Forall(Ya9 QG.entry_call start)Yrj/\ forall sys,reached QG.entry_call start system_body sys ->forall d l,YbF lean_rate system_body sys(Yh guestFn_set_delegation)d ->rows_of d=Some l ->Ycu lean_rate system_body sys(Ybu l)).
Proof.
intros A C;pose proof(YlVW Qddb.first_heads_database A C)as R.
pose proof(Ykhz(Y2T FrameIterationWork.YR _ _ A)C)as Gr.
refine(Ybn _ _ _(Yae _ _(YksX A C)(Yae _ _ R(Yae _ _(Yae _ _ YlWW(Yae _ _(Qdnl.YlX0 Quh.Ywz Gr)YlWr)) (Yae _ _ QdXd.state_restore_covered QdnJ.YlVd))))).
intros input ctxt s0 k(G&Hr& (Once&Done&Tail) &Undo&Cheap);cbv zeta;pose proof(YksR _ _ G)as L;split;[exact L|].
intros sys Rx d l Hd Q.
refine(YlX6 system_body(set_clock k s0)sys Rx Once Done _(Qka.YiE _ _ _ _ _ _ _ Rx Hr) (fun u Ru=>Tail u(reached_trans _ _ _ _ _ _ Rx Ru))d l Hd Q).
apply List.Forall_cons;[refine(QdPU.put_given _ _ _ _ _ _(QdPU.Yktl _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply QdnR.YlVt;[exact(Cheap sys Rx)|].
refine(List.Forall_impl _ _ L);intros a;exact(QdPU.Yktm _ _ _ _ Rx a).
Qed.
Theorem low_lists:Yjq YCP YCf ->YHH ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in List.Forall(Ya9 QG.entry_call start)Yrj/\forall sys,reached QG.entry_call start system_body sys ->Ycu lean_rate system_body sys(Ybu low_rows)).
Proof.
intros A C;pose proof(delegation_paid_lower(Yki0(Y2T(Yh guestFn_set_delegation)_ _ A)C))as D.
refine(Ybn _ _ _(Yae _ _(system_rows A C)D)).
intros input ctxt s0 k((L&All) &Hd);cbv zeta;split;[exact L|].
intros sys Rx;exact(All sys Rx _ _(Qka.YiE _ _ _ _ _ _ _ Rx Hd)low_rows_are).
Qed.
End Qdnm.
Module Qdnn.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qav QbN QIH QaV QJd QG Qdj QhK QaI.
Import words.
Import finite_map.
Import panSem panProps.
Import QN QJ Qaf QU.
Import Parameters.
Import QG Qaj QaV QaX Qa4 Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJ QdR Qfp.
Import option.
Import asm.
Import list.
Import alist.
Import Qaq.
Import QaV QfQ.
Import QdR QaX QcB Qa4 Q8X.
Import Qfx Q5G QnK QN QU Qaj QaI QJ Qfp QbJ Qaf QG QbN.
Import Parameters SourceSemantics.
Import QbQS QjA Qdj QbN QaEq QaEu Qab.
Import Qfx QCX QnK QdR Q8X Q5G QY QN QT QJ Qav Qaq QcB QaI QG Qak Qc7 Qaf QU QhK QaV QfQ QbJ QaN Qaj.
Import SourceSemantics Parameters.
Import Qfx Qdj QaN Qfp Qaj QaI QZE QaEu QBT QacZ Q6C QcB Qav Qat Qau Qa7 QaT QG QJ Qaf QY QU QT QN Q7V Qdr QUW QfD Qab QaP Qaq Qxe QbJ Qa4 Qao Qlf.
Import ffi.
Import QyQ QU.
Import FrameIterationWork Qer QfQ.
Import Qvv Qa6 Qa3 Qa5.
Import ProtectedGlobal.
Import Qaj Qab QaI Qaf QG Qak Qaq Qc7 QbN QhK Qdu Qao Qav QY Qdj QJ QT QN Qxe QFK QBT.
Import QaX QbOe Q6C QbQS Qao QdaO QaV QcB Qby QG.
Import QXw QbQS QaX QbOe Qdak QdR.
Import panLang.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YlX9 mark allowed:Prop:=mark system_body=false/\excludes_site(Yij mark allowed)(fun _=>true)system_body=true.
Lemma sys_code {F}(start sys:state 64 F):panSem.code start=Yi ->reached QG.entry_call start system_body sys ->panSem.code sys=Yi.
Proof. intros C Top;exact(YJ _ _ C _ _ Top). Qed.
Lemma YlXA {F} mark parent(start sys s:state 64 F)q:YqB mark parent ->YlX9 mark(Yjr mark) ->panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys q s ->mark q=true ->exists x,reached system_body sys parent x/\child_run parent x q s.
Proof.
intros((D&P) &Only&_&_) (Off&Initial)C Top At M.
destruct(Ygd mark _ _ D P system_body sys s q(sys_code _ _ C Top)Initial Off At M)as(p&x&R&Edge& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Top R)Matched)as I;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Fixpoint route_off(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):Prop:=match ds with|[]=>True|d::rest=>match descend d p with Some q=>YlX9(YLK rest mark) (Yjr(YLK rest mark)) /\route_off rest mark q|None=>False end end.
Theorem YlXB {F} ds mark body goal(start sys last:state 64 F):unique_route ds mark body goal ->route_off ds mark body ->panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys goal last ->exists entry,reached system_body sys body entry/\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H O C Top R.
- destruct H as[->_];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route]in H;cbn[route_off]in O;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(Parents&Tail);destruct O as(O1&O2).
destruct(IH b Tail O2 C Top R)as(u&At&Steps).
destruct(YlXA _ _ start sys _ _ Parents O1 C Top At(YbQh _ _ _ _ Tail))as(s&Site&Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
Theorem YlXC {F} mark fn body arg sites(start sys en:state 64 F):YbRr mark fn body arg sites ->YlX9 mark Ymm ->panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys body en ->exists p s m,List.In p sites/\reached system_body sys p s/\Ya s arg m/\Ya en(strlit "msg")m/\Yx en=Yx s/\reached p s body en.
Proof.
intros((D&P) &Header&_&_&Fn&Only&Args) (Off&Initial)C Top R;pose proof(sys_code _ _ C Top)as Cs.
destruct(Ygd _ _ _ D P system_body sys en body Cs Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YbRn in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Top At)Marked)as Member;change(List.In p(YUw fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YJ _ _ Cs _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfC v(eq_sym Sh))as(m& ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|exact(conj eq_refl Path)]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem YlXD {F}(start sys en:state 64 F):panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys Ya0 en ->exists prep,reached system_body sys preparation prep/\reached preparation prep Ya0 en/\ Yx en=Yx prep.
Proof.
intros C Top Site;pose proof(sys_code _ _ C Top)as Cs;destruct depth_origins as((D&P) &Only).
destruct(Ygd _ _ _ D P system_body sys en Ya0 Cs eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:Ybq4 p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Top Seen)Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(YlXA _ _ start sys _ _ A(conj eq_refl eq_refl)C Top Seen eq_refl)as(u5&P5&X5).
destruct(YlXA _ _ start sys _ _ B(conj eq_refl eq_refl)C Top P5 eq_refl)as(u6&P6&X6).
destruct(YlXA _ _ start sys _ _ D1(conj eq_refl eq_refl)C Top P6 eq_refl)as(u7&P7&X7).
destruct(YlXA _ _ start sys _ _ E(conj eq_refl eq_refl)C Top P7 eq_refl)as(u8&P8&X8).
exists u8;split;[exact P8|split].
- refine(reached_child _ _ _ _ _ _ _ Edge).
refine(reached_child _ _ _ _ _ _ _ X5).
refine(reached_child _ _ _ _ _ _ _ X6).
refine(reached_child _ _ _ _ _ _ _ X7).
exact(reached_child _ _ _ _ _ _(reached_root _ _)X8).
- assert(G5:Yx s=Yx u5)by(unfold YbA0 in X5;inversion X5;subst;reflexivity).
assert(G6:Yx u5=Yx u6)by(unfold YbA1 in X6;inversion X6;subst;reflexivity).
assert(G7:Yx u6=Yx u7).
{ pose proof(YJ _ _ Cs _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yb9v,One)))by(vm_compute;reflexivity).
unfold Y8H in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Yg2u _ _ _ H)end. }
assert(G8:Yx u7=Yx u8)by(inversion X8;subst;reflexivity).
change(Yx s=Yx u8);now rewrite G5,G6,G7,G8.
Qed.
Theorem YlXE {F}(start sys depth:state 64 F):panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys Ya0 depth ->exists prep o ls rt child t msg,reached system_body sys preparation prep/\ reached preparation prep Ya0 depth/\Yx depth=Yx prep/\ reached system_body sys root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfJ ls rt/\ evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C Top At;pose proof(sys_code _ _ C Top)as Cs;destruct(YlXD start sys depth C Top At)as(prep&P&ToD&Same).
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(YlXA _ _ start sys _ _ First(conj eq_refl eq_refl)C Top P eq_refl)as(v&Pv&Ev).
unfold QbN.after_open_site in Ev;inversion Ev;subst.
destruct(YlXA _ _ start sys _ _ Mid(conj eq_refl eq_refl)C Top Pv eq_refl)as(w&Pw&Ew).
unfold YPI in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(YlXA _ _ start sys _ _ Upper(conj eq_refl eq_refl)C Top Pw eq_refl)as(o&Ro&Edge).
pose proof(YJ _ _ Cs _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(YecJ o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN9 YPI=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(YfC v Sh)as(child& ->)end.
match goal with E:evaluate(YfJ,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>exists(set_var(strlit "child")(ValWord child)(set_locals(locals o)z)),o,ls,rt,child,z,msg end.
split;[exact P|split;[exact ToD|split;[exact Same|split;[exact Ro|split;[assumption|split;[assumption|auto]]]]]].
Qed.
Theorem YlXF {F}(start sys x:state 64 F)msg:panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys root_open x ->Ya x(strlit "msg")msg ->exists en,reached system_body sys Ycl en/\Ya en(strlit "msg")msg/\Yx x=Yx en/\reached Ycl en root_open x.
Proof.
intros C Top Site Msg;pose proof(sys_code _ _ C Top)as Cs;destruct root_parent_chain as(A&B&D&G).
destruct(YlXA _ _ start sys _ _ A(conj eq_refl eq_refl)C Top Site eq_refl)as(s1&At1&E1).
destruct(YlXA _ _ start sys _ _ B(conj eq_refl eq_refl)C Top At1 eq_refl)as(s2&At2&E2).
destruct(YlXA _ _ start sys _ _ D(conj eq_refl eq_refl)C Top At2 eq_refl)as(s3&At3&E3).
destruct(YlXA _ _ start sys _ _ G(conj eq_refl eq_refl)C Top At3 eq_refl)as(en&At&E).
assert(Path:reached Ycl en root_open x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run(Seq YbQQ YbQO)en YbQO s3)in E.
inversion E;subst;match goal with R:evaluate(YbQQ,_)=(None,_) |- _=>apply YbQU in R;subst end.
unfold YbQO in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
unfold YbQN in E2;inversion E2;subst;unfold YbQM in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
  Definition YlXG(p:prog 64):=match p with DecCall _ _ f _(Dec _ _ _ _)=>bool_decide(f=strlit "process_message_call")|_=>false end.
Definition YlXH(f:funname):=negb(existsb(fun n=>bool_decide(f=n))YB6).
Example invoke_outside:forallb(YaG YlXG YlXH)(functions guestAst)=true/\ excludes_site YlXG YlXH system_body=true/\YlXG YcO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlXI {F}(sys s:state 64 F):panSem.code sys=Yi ->~reached system_body sys YcO s.
Proof. destruct invoke_outside as(A&B&M);intros C R;pose proof(YaS _ _ A _ _ _ _ C B R)as Bad;rewrite M in Bad;discriminate Bad. Qed.
Lemma YlXJ {F}(start sys en:state 64 F):panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys Ycy en ->exists depth,reached system_body sys Ya0 depth/\reached Ya0 depth Ycy en.
Proof.
intros C Top At;pose proof(sys_code _ _ C Top)as Cs;destruct delegation_body_origin as(Decl&Parents);destruct delegation_call_checked as(Way&Only).
destruct(Ygd Yf9X(fun _=>false)Yfz7 Decl Parents system_body sys en Ycy Cs eq_refl eq_refl At eq_refl)as(site&caller&Prior&Edge& [No|(f&args&ls&rt&Tag&Here&Call&Eq)]);[discriminate No|].
assert(Inv:Yd1h site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Tag).
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Top Prior)Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct(YlXB _ _ _ _ start sys caller Way ltac:(vm_compute;repeat split;reflexivity)C Top Prior)as(depth&Rd&Steps).
exists depth;split;[exact Rd|].
exact(reached_child _ _ _ _ _ _(YdG _ _ _ _ _ Steps)Edge).
Qed.
End Qdnn.
Module Qdno.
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
Import Qau Qa7 QZ QaP QaN QY QJ Qab QQ Qac Qw9 QiG Qaf.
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
Import Qtm Qmi QzZ Qaw Qah QOy QMq QSE Que QbV QaJ QY.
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
Import QG QN Qai QQ QZ QaN QcU QJ Qab Qaw Qah Qac Qtm Q7A QHI QBQ Que QUF Qfg.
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
Import Qbs QaP Qdr Qah QQ QG QN QJ Qaf QY QaT Qau Qat QZ Qab QU Qac ProtectedGlobal Qaw QT Qaj QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QbX QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QUc QaG QavO Qavb Qa7 Qhl Qc4 Qgj Qdh QgU Qgb Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 QcN QcO Qdq Qfe Qu7 QcH Qb6 QbV QUF Qai QaJ QdOm QdOn.
Open Scope N_scope.
Import Qdab Qdac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaI Qai QmW QZ QfQ QJ Qaf QG Qaj QQ QN QT Qac Qfp QbJ Qah QU Qaw QaX Qgm QdR QY QaJ Qlf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaI Qai QmW QZ QfQ QJ Qaf QG Qaj QQ QN QT Qac Qfp QbJ Qah QU Qaw QBb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaI Qai QmW QZ QfQ QJ Qaf QG Qaj QQ QN QT Qac Qfp QbJ Qah QU Qfx QaJ QaG QBb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaI Qai QmW QZ QfQ QJ Qaf QG Qaj QQ QN QT Qac Qfp QbJ Qah QU Qaw QaX Qgm QdR QbQW QaNe QaKm QaJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaI Qai QmW QZ QfQ QJ Qaf QG Qaj QQ QN QT Qac Qfp QbJ Qah QU Qaw QaX Qgm QdR QY QaJ Qlf.
Import alignment.
Import Qao QdR Qgm QaNe QaX QbQW QmW Qfx Q6C QaI Qxe Qcc QaG QBb QaJ QaKm QfQ Qdnn.
Import panLang.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YlXK input ctxt s0 k sys o msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YlFp start lower ->reached QG.entry_call start system_body sys ->reached system_body sys root_open o ->lower<=clock o ->Ya o(strlit "msg")msg ->exists te,Yht o msg te.
Proof.
intros D start U P Created Top Ro Time Omsg.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YlXF start sys o msg C Top Ro Omsg)as(en&Ren&Men&Gen&Path).
destruct(YlXC _ _ _ _ _ start sys en process_callers(conj eq_refl eq_refl)C Top Ren)as(site&w&m&I&Rw&Mw&Me&Gw&Pw).
unfold Ya in Me,Men;rewrite Men in Me;injection Me as<-.
assert(Data:Yx o=Yx w)by exact(eq_trans Gen Gw).
pose proof(Yay _ _ _ _ Pw);pose proof(Yay _ _ _ _ Path).
destruct I as[<-|[<-|[]]].
{ destruct(Created w msg(reached_trans _ _ _ _ _ _ Top Rw)ltac:(lia)Mw)as(te&Empty).
exists te;unfold Yht,Yj in*;rewrite(f_equal fst Data:memory o=memory w);exact Empty. }
destruct(YlXB _ _ _ _ start sys w ordinary_route_checked ltac:(vm_compute;repeat split;reflexivity)C Top Rw)as(e&Re&Route).
destruct(YlXC _ _ _ _ _ start sys e route_callers(conj eq_refl eq_refl)C Top Re)as(c&sc&m&I&Rc&Mc&Msg&Gc&Pc).
pose proof(reached_trans _ _ _ _ _ _ Top Re)as Re0;pose proof(reached_trans _ _ _ _ _ _ Top Rc)as Rc0.
pose proof(YcSQ _ _ _ _(strlit "msg")e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YJ _ _ C _ _ Re0)Route)as L.
unfold Ya in Mw,Msg;rewrite Mw,Msg in L;injection L as ->.
destruct I as[<-|[<-|[]]].
- apply(Yg31 input ctxt s0 k sc e w o _ lower D U P Rc0);[|exact Mc|exact Re0|exact Msg|exact Gc|exact Route|exact(f_equal fst Data)].
pose proof(YcHN _ _ _ _ _ _ _(reached_root _ _)Route)as Steps.
pose proof(Yay _ _ _ _ Pc);pose proof(Yay _ _ _ _ Steps);lia.
- exfalso;exact(YlXI sys sc(YJ _ _ C _ _ Top)Rc).
Qed.
Theorem YlXL input ctxt s0 k sys en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YlFp start(lower+1) ->reached QG.entry_call start system_body sys ->lower<=clock en ->~reached system_body sys Ycy en.
Proof.
intros D start U P Created Top Time At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by exact(conj C(YQ _ _ _ D)).
destruct(YlXJ start sys en C Top At)as(depth&Rdepth&Tail).
pose proof(QaJ.Yay _ _ _ _ Tail)as T2.
destruct(YlXE start sys depth C Top Rdepth)as(prep&o&ls&rt&child&t&m&Prep&Path&Same&Ro&Enter&Run& -> &Named).
assert(T:lower<=clock t)by(pose proof(Yay _ _ _ _ Path)as L;change(clock depth<=clock t)in L;lia).
change(Yx depth=Yx t)in Same.
pose proof(reached_trans _ _ _ _ _ _ Top Ro)as Ro0.
destruct(Y1K input ctxt s0 k o ls rt t child lower D U P Ro0 Enter Run T)as(_&Fr&Ev&_).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
assert(Mt:memory depth=memory t)by exact(f_equal fst Same).
assert(Active:YE depth child)by(unfold YE;rewrite G;exact Ev).
pose proof(YWU _ _ _ Run)as Step;change(clock t<clock o-1)in Step.
destruct(YlXK input ctxt s0 k sys o m(lower+1)D U P Created Top Ro ltac:(lia)Named)as(te&Empty).
destruct(Yd1e input ctxt s0 k o ls rt t child lower D U P Ro0 Enter Run T m te Named Empty)as(Link&_&_&Ct&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Top Rdepth))as Md.
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 Md);apply(Qbn.Ycm depth child _ Md Fr);[lia|reflexivity|lia|reflexivity]).
destruct(Yf9Z depth en child m Md Active Cells ltac:(unfold Yj in*;rewrite Mt;exact Link)Tail)as(te' &c&T' &C' &Ne).
unfold Yj in*;rewrite Mt in T',C';rewrite Ct in T';injection T' as<-;rewrite Zero in C';injection C' as<-;exact(Ne eq_refl).
Qed.
Theorem YlXM:covered_starts(fun _ _ s0 k=>forall sys en,reached QG.entry_call(set_clock k s0)system_body sys -> ~reached system_body sys Ycy en).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(Ygb start M B(Ygc _(proj1 M)Sites))as(U0&P0).
destruct(Ycn _ _ _ U0 P0)as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((_& (_&_&Rest&_) &_) &_).
destruct(proj2 Meter(0+1)U1 P1)as((_&Facts1) &_).
assert(Clk:0+1<=clock start)by(change(0+1<=k+2);lia).
destruct(Facts1 Clk)as((Seeds1& (_&_&Rest1&_) &_) &_).
destruct(Runs(0+1)Clk U1 P1)as(Txs1&_).
pose proof(YwP input ctxt s0(k+2) (0+1+1)D U1 P1 Seeds1)as Systems1.
intros sys en Top At.
refine(YlXL input ctxt s0(k+2) (YdX 2 sys) (YdX 2 en) (0+1)D U1 P1 _(Yju 2 _ _ _ _ Top)_(Yju 2 _ _ _ _ At)).
- intros x msg Rx Tx Nx;exact(YlFs input ctxt s0(k+2) (0+1+1)D U1 P1 Systems1 Txs1 Rest1 x msg Rx Tx Nx).
- change(0+1<=clock en+2);lia.
Qed.
End Qdno.
Module Qdnp.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QaP QJ QG QaT Qke QbX QaEw QhS QaA Qab.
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
Import QN QT QG Qe7 QfA QcN QcO Qgr QJ QcL QfM.
Import QdPH Qki QkB QdKj QcN Qgr QJ.
Import QcO FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdnS QdcJ Qdnj QaI.
Import QGY QkB Qxu Qki.
Import QdcJ.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition low_rows:list(mlstring*N):=Eval vm_compute in Qdnm.YlX7.
Lemma low_rows_are:Qdnm.YlX7=low_rows.
Proof. vm_cast_no_check(eq_refl low_rows). Qed.
Theorem low_lists:Yjq YCP YCf ->YHH ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in List.Forall(Ya9 QG.entry_call start)Yrj/\forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ycu lean_rate(Yh guestFn_process_unchecked_system_transaction)sys(Ybu low_rows)).
Proof.
intros A C;refine(Ybn _ _ _(Yae _ _(Qdnm.system_rows A C)Qdno.YlXM)).
intros input ctxt s0 k((L&All) &Free);cbv zeta;split;[exact L|].
intros sys Rx;rewrite<-low_rows_are;refine(All sys Rx 0 _ _ Qdnm.YlX8).
intros en At;exfalso;exact(Free sys en Rx At).
Qed.
Print low_rows.
Check QdnS.low_lists.
Check low_lists.
End Qdnp.
Module Qdnq.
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
Import QN QT QU Qbb Q6t QfC QUo Q5i Qab QaP QQ.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY QaA.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX QEu.
Import List.
Import Base.
Import QaA QbY QaR Qap QQ.
Import Q5i Q6t IRPreSettled QdVP QdVQ.
Import Qo8 Qc6 QcL QEu.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVR.
Lemma charged_once {F}(inv:state 64 F ->N ->Prop)(g:exp 64)(b:prog 64)(p q:N):floor_ok b=true -> (forall s m w,inv s m ->mapped s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->calm(dec_clock s)b p/\ (forall u r j,evaluate(b,dec_clock s)=(r,u) ->YkU r=true ->source_work YF b(dec_clock s)=Some j ->j<=q) /\ forall u r,evaluate(b,dec_clock s)=(r,u) ->YkU r=true ->exists m',m'<m/\inv u m') ->forall m s,inv s m ->calm s(While g b)(p+YF(While g b)+(YF(While g b)+q)*(m+1)).
Proof.
intros Fb Step;induction m as[m IH]using(well_founded_induction N.lt_wf_0).
intros s I M H t r k E S R W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W;destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
destruct(Step s m v I M G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence))as(Pay&Cheap&Next).
destruct(YaD YF b(dec_clock s))as[j J].
rewrite<-YaW,J in W.
pose proof(YI _ _ _ _ B M)as Mu.
set(c:=YF(While g b))in*.
assert(Close:settles res=true ->room s<=room u ->j<=p)by(intros A Rb;exact(Pay M H u res j B A Rb J)).
assert(Floor:settles res=true ->room u<=room s/\has_heap u)by(intro A;exact(YeC b(dec_clock s)u res Fb M H B(YTe res A))).
assert(Go:YkU res=true ->evaluate(While g b,u)=(r,t) ->match source_work YF(While g b)u with Some h=>Some(c+(j+h))|None=>None end=Some k ->k<=p+c+(c+q)*(m+1)).
{ intros Rep E2 W2;destruct(Next u res B Rep)as(m' &Lt&Iu).
assert(Sr:settles res=true)by(destruct res as[[]|];try discriminate Rep;reflexivity).
destruct(Floor Sr)as(Ru&Hu);destruct(YaD YF(While g b)u)as[h Hh];rewrite Hh in W2;injection W2 as<-.
assert(Fw:floor_ok(While g b)=true)by exact Fb.
destruct(YeC _ u t r Fw Mu Hu E2(YTe r S))as(Rt&_).
pose proof(Cheap u res j B Rep J);pose proof(IH m' Lt u Iu Mu Hu t r h E2 S ltac:(lia)Hh).
assert((c+q)*(m'+1)<=(c+q)*m)by(apply N.mul_le_mono_l;lia);lia. }
destruct res as[res|];[destruct res|];cbn[YkU]in W;try(injection E as<- <-;try discriminate S;injection W as<-;pose proof(Close eq_refl R);nia).
all:refine(Go eq_refl E _);destruct(source_work YF(While g b)u);exact W.
Qed.
Lemma skip_fee {F}(s t:state 64 F)r j:evaluate(YNF,s)=(r,t) ->YkU r=true ->source_work YF YNF s=Some j ->j<=20.
Proof.
intros E Rep W;unfold YNF in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s YdzP)as[[[w]| | ]|]eqn:G in E,W;try solve[injection E as<- <-;discriminate Rep].
destruct(negb _)eqn:D in E.
- destruct(evaluate(YdzM,s))as[[res|]u]eqn:R in E;[|contradiction(YdzQ _ _ _ R)].
injection E as<- <-;pose proof(YdzQ _ _ _ R)as X;destruct res;try discriminate Rep;contradiction.
- rewrite D in W;rewrite(evaluate_eqn Skip)in W;cbn[evaluate_body]in W.
injection W as<-;vm_compute;discriminate.
Qed.
Definition remove_fee(n:N):N:=step_fee+60+(20+20)*(n+1).
Lemma remove_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_bal_list_remove_idx)(remove_fee list_top).
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(Ykf(strlit "l")8)(Dec(strlit "p")One(Ykf(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq(While remove_guard YNF)(panLang.Return(Const(n2w 0)))))))(remove_fee list_top)).
by_dec(step_fee+50+(20+20)*(list_top+1));[unfold remove_fee;fee|].
intros v V _;pose proof(Yl7N s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&_) &_).
pose proof(YJ5 s l 8 _ v L Nn V)as ->.
by_dec(step_fee+40+(20+20)*(list_top+1));[fee|intros v2 _ _].
by_dec(step_fee+30+(20+20)*(list_top+1));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
by_seq(step_fee+20+(20+20)*(list_top+1))5;[lia| |intros;by_quote].
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:walk_inv n l y n).
{ exists 0;split;[apply N.add_0_r|unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[reflexivity|exact E]]]. }
clearbody y.
refine(YWs _ _ _ _ _(charged_once(walk_inv n l)remove_guard YNF step_fee 20 eq_refl _ n y I)).
{ transitivity(step_fee+20+(20+20)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r,N.add_le_mono_r;vm_compute;discriminate]. }
intros u m w(i&Eq&Ih&Nh&Eh)Mu G Nz;split;[exact(Yl7O(dec_clock u)Mu Eh)|].
split;[exact(skip_fee(dec_clock u))|].
intros z r Run Rep;pose proof(YdzR(dec_clock u)z i r Ih Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
- exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
- exists(m-1);split;[lia|exists(i+1);split;[lia|]].
unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nh|exact Eh]].
Qed.
End Qdnq.
Module Qdnr.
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
Import QQ QaA QT QU QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import extra.
Import alignment.
Import QG QQ QJ QN QT QU Qbs QaI QaX QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker.
Import list.
Import alist.
Import QcK QjI Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat QQm Qau Qbs QN QT QJ QU QG QQ QaX QaT Qab QbJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QU QaX.
Import QN1 Qb0z QQ QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QU QaA Qbs QhK QcYT QcYU QT QQ QaI QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QsD QpI Qsc Qpz QN3 QcfU QcfT QcfS QcfK QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT Q8L Qat Qpe Q0K QlO QhE Qjw QcU QcF Qfp Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 Qmi QiH Qjg QcZK QcY8.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT QU Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW QbsK.
Import QD2 QRs QbRT Qbr QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN Qbgf QbO Qt4 QcQA Q7d QcQY QcQB QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import QjI Qau QEc.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb QU.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QAZ QN QG QkH.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QT.
Import QU Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI Qab QgA QfJ QmF Qa3 QpW Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qmo QSD.
Import QcXN.
Import FrameIterationWork Qa5 QaR QiH Qpg Qsg.
Import Qrc Qo7 Qpz QcQ8 QcR0 QhE QaA QbF Qa3 Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw.
Import BBCopy.
Import QpI Qpe Qh0 Qbr QsI Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QjI.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qdr Qab QaP QT QU QQ QJ QN QEx Qau Qiq Qat QG QaT QDo QtL QPI QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd QaI.
Import Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QG QJ QN QT QU QQ QbX QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK QaP QU QEx Qc4 Qke Qdr QqC QJ Qab QQ QG QN QT QaT QcvF QcvH QctR QGd Q63 Q2M Qau QdDw Qc3X Qp8 QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Q9R QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QaN QdDv QdDz QdE0 QdE4 QdDy QdES QdEo QdFk.
Import QdBm Qau.
Import QaR Qe3 QU QT QN QQ QdW Qgr QaA QJ QbY QaT Qau QcIx QcJ1 QdEo QcJb QRM.
Import SiteTracker QJ QQ QdDc.
Import QcJL QcJV QdIT QdKF QsF QdKJ QdKL QdVP Qc6.
Import Parameters.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC Q5i.
Import Qau Qa7 QIT QG.
Import QN QT QU QQ Qab Qf1 QJ QaP QZh QY1 QjI.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8.
Import QqH SiteTracker QTz QaxA QwM QHP QiQ Q26.
Import QdVU Qc6 QcL QdVP QdVQ QdVR Qdnq.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Lemma table_get_decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Section Get.
Context {F:Type}.
Implicit Types s z x:state 64 F.
Lemma get_entry s args tab key body ls rt:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->body=Yh guestFn_htab_get/\Ya(set_locals ls(dec_clock s))(strlit "t")tab/\FLOOKUP ls(strlit "key")=Some key.
Proof.
intros M A En;destruct(Yl7C s _ _ body ls rt[ValWord tab;key]_ _ _ M En A table_get_decl)as(-> & ->).
split;[reflexivity|split;reflexivity].
Qed.
Lemma get_calm s args tab key size price:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;key] ->ripe s tab size -> (forall x,Ya x(strlit "t")tab ->ripe x tab size ->calm x(Yh guestFn_htab_get)price) ->Yl71 s(strlit "htab_get")args price.
Proof.
intros M A R Q body ls rt En;destruct(get_entry s args tab key body ls rt M A En)as(-> &T&_).
split;[apply YJp;vm_compute;reflexivity|exact(Q _ T(YNI s _ tab size eq_refl eq_refl R))].
Qed.
Lemma get_result s args tab key owns body ls rt v z:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;ValWord key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Yp6 s tab owns ->Yl z=Yl s/\(v=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists w,v=panSem.RStruct[ValWord(n2w 1);w] /\forall p,w=ValWord p ->owns p).
Proof.
intros M A En B O;destruct(get_entry s args tab _ body ls rt M A En)as(-> &T&K).
split;[exact(YwX(set_locals ls(dec_clock s))z v(proj1 M)B)|].
destruct(YMw _ _ _ B)as[Miss|(st&w&_&_&Hit)];[left;exact Miss|right;exists w;split;[exact Hit|intros p ->]].
rewrite Hit in B;exact(YOr(set_locals ls(dec_clock s))z tab key p owns(proj1 M)T K O B).
Qed.
End Get.
Lemma formed_listed {F}(s:state 64 F)out l data used slots:YRU s out l data used slots 40 ->listed s l used.
Proof. intros(V&Le&_&_&Lo&_& (_&Hi));exists data,slots;split;[exact V|split;[exact Le|split;[exact Lo|exact Hi]]]. Qed.
Section Remove.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition remove_body_fee:N:=300+(get20+(get32+(remove_fee list_top+del32))).
Theorem remove_quick(s:state 64 F)rows heap R out acc addr key idx:Yfi X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->Yp6 s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros Inv M Acc Ra Outer A K I;rewrite remove_body_exact;unfold remove_body_fee.
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some[ValWord acc;ValWord addr])by(cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity).
by_bind get20(270+(get32+(remove_fee list_top+del32)));[fee|exact(get_calm s _ acc _ 20 get20 M Args Ra(fun x=>quick20 x acc))|].
intros body ls rt v z En B Mz _.
destruct(get_result s _ acc addr _ body ls rt v z M Args En B Outer)as(Fr&Val);clear En B.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(F1:Yl s1=Yl s)by exact Fr.
assert(M1:mapped s1)by exact Mz.
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some v)by(unfold s1;apply YsC).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
clearbody s1.
by_seq 20(240+(get32+(remove_fee list_top+del32)));[lia|by_quote|].
intros u Eu _ _;destruct(Yl7D _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val as[->|(w& -> &Own)];[cbn[eval]in G;rewrite Ms in G;vm_compute in G;discriminate G|clear G].
by_dec(220+(get32+(remove_fee list_top+del32)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct w as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt;destruct(Own rec eq_refl)as(r&Hr).
assert(I1:Yfi X s0 s1 heap rows R out)by(apply(Ypp X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yq r)))with(ValWord(Yq r)).
set(s2:=set_var(strlit "t")(ValWord(Yq r))s1).
assert(M2:mapped s2)by exact M1.
assert(I2:Yfi X s0 s2 heap rows R out)by(apply(Ypp X s0 s1);[reflexivity|exact I1]).
assert(R2:ripe s2(Yq r)32)by exact(YNI s1 s2 _ _ eq_refl eq_refl(Yl78 s1 heap r 32 M1 Row B32)).
assert(O2:Yp6 s2(Yq r)(fun l=>R l 24))by(change(Yp6 s1(Yq r)(fun l=>R l 24));refine(Y7Q s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeH3 s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yq r))by(unfold Ya,s2;apply YsC).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite YmM,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite YmM,Os1 by discriminate;exact I).
clearbody s2;unfold YeHb.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yq r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(202+(remove_fee list_top+del32));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yl s3=Yl s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "sl")=Some v2)by(unfold s3;apply YsC).
assert(Os3:forall k,k<>strlit "sl" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite YmM by exact Nk;reflexivity).
assert(I3:Yfi X s0 s3 heap rows R out)by(apply(Ypp X s0 s2);[exact F3|exact I2]).
clearbody s3;unfold remove_guard.
by_seq 20(180+(remove_fee list_top+del32));[lia|by_quote|].
intros u Eu _ _;destruct(Yl7D _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val2 as[->|(w& -> &Own2)];[cbn[eval]in G;rewrite Ss in G;vm_compute in G;discriminate G|clear G].
by_seq(40+remove_fee list_top)(130+del32);[lia| |].
- unfold YeHa;by_drop(remove_fee list_top);[fee|].
intros body3 ls3 rt3 En3;pose proof(YxX s3 "bal_list_remove_idx" _ body3 ls3 rt3 _ M3 En3 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
destruct En3 as(vs&Args3&Look&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look;rewrite(proj1 M3),remove_decl in Look.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look; [injection Look as<- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
destruct(L2 lw(Own2 lw eq_refl))as(data&used&slots&Form).
refine(remove_calm _ lw used _ _ _ _);[exact M3|reflexivity|reflexivity|].
refine(YYq s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)F3).
- intros u Cl Mu _;unfold YeHa in Cl.
destruct(call_none _ _ _ _ Cl)as(b2&ls3&rt3&v3&z3&Entry&Body& ->);clear Cl.
pose proof Entry as(vs2&Args3&Look2&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look2;rewrite(proj1 M3),remove_decl in Look2.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
pose proof(Own2 lw eq_refl)as Rx.
lazymatch type of Body with evaluate(_,?y)=_=>set(en3:=y)in*end.
assert(Ie3:Yfi X s0 en3 heap rows R out)by(apply(Ypp X s0 s3);[reflexivity|exact I3]).
pose proof(YeKv X s0 en3 z3 heap rows R out lw v3 Ie3 Rx(proj1 M3)eq_refl eq_refl Body)as(((Rows4&_) &_) &_).
destruct(Rows4 rec r Hr)as(_&_& (_&Row4&_) &_).
set(w2:=set_locals(locals s3)z3)in*.
assert(R4:ripe w2(Yq r)32)by exact(YNI z3 w2 _ _ eq_refl eq_refl(Yl78 z3 heap r 32 Mu Row4 B32)).
assert(Tw:Ya w2(strlit "t")(Yq r))by(change(FLOOKUP(locals s3)(strlit "t")=Some(ValWord(Yq r)));rewrite Os3 by discriminate;exact T2).
assert(Kw:Ya w2(strlit "slot")key)by(change(FLOOKUP(locals s3)(strlit "slot")=Some(ValWord key));rewrite Os3 by discriminate;exact K2).
clearbody w2;unfold YeHZ.
by_seq(110+del32)10;[lia| |intros;by_quote].
by_if(80+del32)5;[fee|intros _ _ _|intros _;by_quote].
by_drop del32;[fee|].
intros b5 ls5 rt5 En5;pose proof(YxX w2 "htab_del" _ b5 ls5 rt5 _ Mu En5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
refine(drop32(set_locals ls5(dec_clock w2))(Yq r)_(YNI w2(set_locals ls5(dec_clock w2))_ _ eq_refl eq_refl R4)Mu).
destruct En5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Tw,Kw;rewrite Tw,Kw in A5;injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "htab_del"))=Some[(strlit "t",One);(strlit "key",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "htab_del"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;reflexivity.
Qed.
End Remove.
Eval vm_compute in remove_body_fee.
End Qdnr.
Module Qdns.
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
Import QN QT QU Qdc Qbb QfC QUo Q5i QaO Qab QrI Q9B QaP QQ Qad Qax Qar8.
Import panSem.
Import panProps.
Import QU QT QQ QN QbY QaA.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QaO QhC QaR Qbw Qad Qax Qo8 Qc6.
Import Classical.
Import QcL Qad Qbw QDX QEu.
Import List.
Import Base.
Import QaA QbY QaR QQ.
Import Q5i IRPreSettled QdVP QdVQ.
Import QaHY Q9B Qar8 QaO Qo8 Qc6 QcL QEu.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVR.
Lemma with_heap_calm {F}(s:state 64 F)p b:(has_heap s->calm s p b)->calm s p b.
Proof. intros A M H;exact(A H M H). Qed.
Definition grow_fee:N:=Yl7J 0.
Definition push_fee:N:=39300+grow_fee.
Lemma push_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_push)push_fee.
Proof.
intros M L E Li;unfold Yh,guestFn_lst_push;cbn[panLang.body];unfold push_fee.
by_dec(39290+grow_fee);[fee|].
intros v V _;pose proof(Yl7N s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&Cp) &NC&Lo&Hi).
pose proof(YJ5 s l 8 _ v L Nn V)as ->.
by_dec(39280+grow_fee);[fee|intros v2 V2 _].
pose proof(YJ5(set_var(strlit "n")(ValWord(n2w n))s)l 16 _ v2 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)Cp V2)as ->.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(Cy:Ya y(strlit "cap")(n2w cap))by reflexivity.
assert(I:Ya y(strlit "n")(n2w n) /\Ya y(strlit "esz")(n2w 40)).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact E]. }
assert(My:mapped y)by exact M;clearbody y;destruct I as(Ny&Ey).
by_seq(39240+grow_fee)30;[lia| |intros;by_quote].
by_if(39220+grow_fee)5;[fee|intros _ _ _|intros _;by_quote].
apply with_heap_calm;intro Hy.
by_bind Yl7P(220+grow_fee);[unfold Yl7P,Yc2W;fee|exact(Yl7Q y _ My)|].
intros body ls rt v3 z En Run Mz Same.
assert(Z:n=0).
{ destruct En as(vs&A&Lk&_);rewrite(proj1 My)in Lk.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex Lk)as(w& -> &Hw& ->).
destruct(Y87(set_locals ls(dec_clock y))z w v3 My Hy Hw Run)as(Drop&_).
change(room(set_locals ls(dec_clock y)))with(room y)in Drop.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Cy,Ey;rewrite Cy,Ey in A;cbn in A.
rewrite !word_mul_n2w in A;injection A as<-.
change(room z+w2n(n2w(40*cap*2):word 64)<=room y)in Drop.
rewrite w2n_n2w in Drop;change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616 in Drop.
rewrite N.mod_small in Drop by nia;nia. }
by_seq(160+grow_fee)30;[lia| |intros;by_quote].
by_drop grow_fee;[fee|].
lazymatch goal with|-Yl71 ?x _[?d;?q;?e]_=>assert(G:eval x e=Some(ValWord(n2w(40*n))))end.
{ cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ya in Ny,Ey.
repeat(destruct(decide _);try congruence);rewrite Ny,Ey;cbn;rewrite word_mul_n2w;reflexivity. }
intros body2 ls2 rt2 En2.
lazymatch type of En2 with QJ.entry_call ?w _ _ _ _ _=>destruct(Yl7K w _ _ _(40*n)Mz G ltac:(unfold list_top in Short;change(dimword 64)with 18446744073709551616;lia)body2 ls2 rt2 En2)as(Fl&Ca)end.
split;[exact Fl|refine(YWs _ _ _ _ _ Ca);rewrite Z;apply N.le_refl].
Qed.
Definition upsert_fee:N:=100+(60*(list_top+1)+push_fee).
Lemma upsert_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_upsert_idx)upsert_fee.
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(Ykf(strlit "l")8)(Dec(strlit "p")One(Ykf(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq YBK Ydzb))))upsert_fee);unfold upsert_fee.
by_dec(90+(60*(list_top+1)+push_fee));[fee|].
intros v V _;pose proof(Yl7N s l n 8 v M L Li ltac:(lia)V)as Short.
pose proof Li as(data&cap& (D0&Nn&_) &_).
pose proof(YJ5 s l 8 _ v L Nn V)as ->.
by_dec(80+(60*(list_top+1)+push_fee));[fee|intros v2 V2 _].
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YJ5 _ l 0 data v2 L1 D0 V2)as ->.
by_dec(70+(60*(list_top+1)+push_fee));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l/\Ya y(strlit "p")data/\walk_inv n l y n).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact L|split;[reflexivity|]].
exists 0;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[apply N.add_0_r|split;[reflexivity|split;[reflexivity|exact E]]]. }
assert(My:mapped y)by exact M;pose proof(YYq s y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw&Py&I).
by_seq(10+60*(list_top+1))(40+push_fee);[lia| |].
- unfold YBK;refine(YWs _ _ _ _ _(Yl7I(fun u m=>walk_inv n l u m/\Ya u(strlit "p")data)remove_guard YdzY 50 eq_refl _ n y(conj I Py))).
{ transitivity(10+60*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r;vm_compute;discriminate]. }
intros u m w((i&Eq&Ih&Nh&Eh) &Ph)Mu G Nz;split;[by_quote|].
intros z r Run Rep;pose proof(YdzZ(dec_clock u)z data i 40 r Ih Ph Eh Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
+exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
+exists(m-1);split;[lia|split;[exists(i+1);split;[lia|]|]];unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;[split;[reflexivity|split;[exact Nh|exact Eh]]|exact Ph].
- intros q R Mq _;destruct I as(i&_&_&_&Ey).
pose proof(YF5 YBK eq_refl y q _(proj1 My)R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybf(strlit "l")YBK eq_refl _ _ _ R Logic.I);exact Lw).
assert(Wq:Ya q(strlit "esz")(n2w 40))by(unfold Ya;rewrite(Ybf(strlit "esz")YBK eq_refl _ _ _ R Logic.I);exact Ey).
pose proof(YYq y q l n Mem Ly)as Lq2;clear - Mq Lq Wq Lq2.
unfold Ydzb;by_bind push_fee 25;[fee| |intros;by_quote].
intros body ls rt En;pose proof(YxX q "lst_push" _ body ls rt _ Mq En ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l/\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w 40)).
{ destruct En as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq,Wq;rewrite Lq,Wq in A;injection A as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;split;reflexivity. }
exact(push_calm(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(YYq q _ l n eq_refl Lq2)).
Qed.
End Qdns.
Module Qdnt.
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
Import QN QT QU Qa6 QlW QQ Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QQ QYM.
Import list.
Import QwM.
Import QN QT QU Qbb QfC Qab QaP QQ QJ QYM Qeg.
Import panSem.
Import QfA QbJ QJ QaX QQ QaA QT QU QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import QQ QJ QN QT QU Qbs QaI QaX QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker.
Import alist.
Import QcK QjI Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat QQm Qau Qbs QN QT QJ QU QQ QaX QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbJ QU QaX.
Import QN1 Qb0z QQ QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QU QaA Qbs QhK QcYT QcYU QT QQ QaI QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QsD QpI Qsc Qpz QN3 QcfU QcfT QcfS QcfK QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT Q8L Qat Qpe Q0K QlO QhE Qjw QcU QcF Qfp Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 Qmi QiH Qjg QcZK QcY8.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI QT QU Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW QbsK.
Import QD2 QRs QbRT Qbr QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN Qbgf QbO Qt4 QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import QjI Qau QEc.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb QU.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QAZ QN QkH.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QT.
Import QU Qat QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI Qab QgA QfJ QmF Qa3 QpW Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qmo QSD.
Import FrameIterationWork Qa5 QaR QiH Qpg Qsg.
Import Qrc Qpz QhE QaA QbF Qa3 Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw.
Import BBCopy.
Import QpI Qpe Qh0 Qbr QsI Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QjI.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qdr Qab QaP QT QU QQ QJ QN QEx Qau Qiq Qat QaT QDo QtL QPI QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd QaI.
Import Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QJ QN QT QU QQ QbX QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK QaP QU QEx Qc4 Qke Qdr QqC QJ Qab QQ QN QT QaT QcvF QcvH QctR QGd Q63 Q2M Qau QdDw Qc3X Qp8 QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Q9R QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QaN QdDv QdDz QdE0 QdE4 QdDy QdES QdEo QdFk.
Import QdBm Qau.
Import QaR Qe3 QU QT QN QQ QdW Qgr QaA QJ QbY QaT Qau QcIx QcJ1 QdEo QcJb QRM.
Import QdDc QcJL QcJV QdIT QdKF QsF QdKJ QdKL.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC.
Import QN Qf1 QZh QY1 QjI.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8.
Import QqH SiteTracker QiQ.
Import QJ Qeg QwM Qab QaN QT QU.
Import QaP ProtectedGlobal.
Import QaT.
Import QZA QTP Qa7 Qau QQ Q26 Qata QdVU Qc6 QcL QEu QdVP QdVQ QdVR Qdns Qdnr QdVX.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Definition add_hit:prog 64:=panLang.Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))).
Definition add_miss:prog 64:=Seq(panLang.Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")[Const(n2w 40);Const(n2w 2)]) (panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]).
Definition add_test:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))add_miss add_hit.
Definition add_store:prog 64:=Seq(panLang.Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))).
Definition add_list:prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]add_store.
Definition add_slot:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "slot")](Dec(strlit "l")One(Const(n2w 0))(Seq add_test add_list)).
Example add_body_exact:Yh guestFn_add_storage_write=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")] (Dec(strlit "t")One(panLang.Load One(Op asm.Add[Var Local(strlit "ad");Const(n2w 0)]))add_slot).
Proof. vm_compute;reflexivity. Qed.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Lemma ensure_takes:@takes F YIk(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YIk in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Yl7V k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply Yl51;[reflexivity|apply(Yl55 12);vm_compute;reflexivity|apply Yl4y;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YIk))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(Yl6x _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee:N:=ensure_fee+(get32+(500+upsert_fee)).
Theorem add_quick s rows heap R out acc addr key idx:Yfi X s0 s heap rows R out ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->Yp6 s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_add_storage_write)add_fee.
Proof.
intros Inv M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+upsert_fee));[fee| |].
{ intros body ls rt En.
destruct(Yl7C s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply YJp;vm_compute;reflexivity|].
lazymatch goal with|-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YNI s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(Yl7C s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YsC).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
assert(Fz:Yl s1=Yl z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+upsert_fee));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yl z=Yl en).
{ destruct(Ye85 en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yl entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yl fin)=room(Yl z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yl entry)=room(Yl en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r&Hr) &Fr);clear B Rm.
assert(F1:Yl s1=Yl s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yl s1));rewrite F1;exact Hh).
assert(I1:Yfi X s0 s1 heap rows R out)by(apply(Ypp X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yq r)))with(ValWord(Yq r)).
set(s2:=set_var(strlit "t")(ValWord(Yq r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yq r)32)by exact(YNI s1 s2 _ _ eq_refl eq_refl(Yl78 s1 heap r 32 M1 Row B32)).
assert(O2:Yp6 s2(Yq r)(fun l=>R l 24))by(change(Yp6 s1(Yq r)(fun l=>R l 24));refine(Y7Q s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeH3 s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yq r))by(unfold Ya,s2;apply YsC).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite YmM,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite YmM,Os1 by discriminate;exact I).
clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yq r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+upsert_fee);[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yl s3=Yl s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YsC).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite YmM by exact Nk;reflexivity).
clearbody s3;by_dec(230+upsert_fee);[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as<-.
lazymatch goal with|-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yl s4=Yl s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yl s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite YmM by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YsC).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+upsert_fee);[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(Yl6x _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
intros u Eu Mu Ru.
assert(Got:exists lw,R lw 24/\Yl u=Yl s4/\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w& -> &Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>vm_compute(bool_decide _)in Eu end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less&_);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_:bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as<-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YsC]]. }
destruct Got as(lw&Rl&Fu&Lu);clear Eu Ru.
unfold add_list;by_bind upsert_fee 100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(YxX u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data&used&slots&Form).
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-calm ?w _ _=>refine(upsert_calm w lw used Mu eq_refl eq_refl _)end.
refine(YYq s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
Eval vm_compute in add_fee.
End Qdnt.
Module Qdnu.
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
Import Parameters.
Import QN QT Qbb QfC Qae QaP Qar QZh.
Import alignment.
Import Qau Qa7 QG.
Import QN QT QQ Qae Qab Qf1 QiQ QJ QaP Qar QZh.
Import SourceSemantics.
Import extra.
Import QiQ.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8.
Import QdVU QtO SiteTracker.
Import QQ Qab QJ QN QT QayV QfA Qac.
Import list.
Import alist.
Import panSem.
Import QfA QbJ QG QJ QaX QQ QaA QT QN QdP QaR Qae Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import QG QQ QJ QN QT Qbs QaI QaX Qae Qac QaT QgU QbX Qab Qau Qfq Qa7 Qar QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP Qat QtL.
Import SiteTracker.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat Qar Qau Qbs QN QT QJ QG QQ QaX Qae Qac QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG QbJ QaX.
Import QN1 Qb0z QQ QaI Qfx Qac QJ Qab Qfp QN Qae Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QaA Qbs QhK QcYT QcYU QT QQ QaI Qac QJ Qab QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qar Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1 Qpc.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qae Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 QRs QbRT Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qar Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQb Q8M Qji QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK Qac.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau Qar.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 Qae QbRb Qac.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QN Qht QG.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QqA Qht QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI Qab Qac QgA QfJ QmF Qae Qa3 Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qsd Qht QoW Qmo QSD.
Import Qun.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QaA QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q8A.
Import QcHx QiG.
Import Qcpo Qsf.
Import Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QYx QY3.
Import QZk.
Import QZu QZJ Qac Qdr Qab QaP QT QQ QJ QN QEx Qau Qar Qiq Qat QG Qae QaT QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI.
Import Qrv Q9h QSE QbX QXm QPS QcqA Qtm.
Import QQ1 QcqF QG QJ QN QT QQ Qac QbX Qae QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK QaP QEx QbQ5 Qc4 Qke Qpc Qao1 Qdr QqC QJ Qab QQ QG QN QT Qac QaT QcvF QcvH QctR Qau Qae QdDw Qp8 QcqA QPS Qcq9 QcU QdE2 QcvA QdDg QdDh QdDi.
Import QiG QfA Qar ProtectedGlobal.
Import SiteTracker Qrv QXm.
Import QzZ Qtm QdDc QdE3 QaN QdDv QdDz QdE0 QdE4 QdE5 QdES QdEo QdFk.
Import QdFo QdBm Qpc Qau.
Import QaR Qe3 QT QN QQ QdW Qgr QAQ QaA QJ QbY QaT Qau QcIx QcJ1 QdEo QcJb Qae.
Import QdDc QdFo QcJL QcJV QdIT QdKF QsF QdKJ QdKL QfC.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QaA QbY QaR.
Import IRPreSettled.
Import Qo8.
Import SiteTracker QiQ.
Import QaN.
Import ProtectedGlobal.
Import QZA Qa7 Qau QN QT Qa6 QlW Qbb QqB Qab Qhi QaT.
Import Qar Qac QaP QQ Qae QJ Qeg QdVU QcL QayV QdZx QdVX Qdnr Qdnt QdVP QdVQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate source_work.
  Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Lemma index_at_entry y:mapped y ->YlEi y ->calm y(Yh guestFn_idx_start_storage)Yl7X.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct Ts as(RS&_).
pose proof RS as((h1&old&fresh&warm&H1&_&_&_&_&_&_&_&_&_&Old&Fresh&_& (Rdy&_) &_) &hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (_&ix&Name&Size& (Ready&_))) &_).
assert(h1=hp)as ->by(unfold Yn in H,H1;rewrite H in H1;injection H1 as ->;reflexivity).
refine(Yl7Y y hp ix buf M K Fit Name Ready Size _).
destruct(Pr hp old fresh ix H Old Fresh(fun r I=>proj1(Rdy r(List.in_or_app _ _ _(or_introl I))))Name Ready)as(_&_&Ap).
intros b k Seg;pose proof(Ap buf 64 b k(conj eq_refl eq_refl)Seg)as Q;unfold YU in*;tauto.
Qed.
Lemma remove_at_entry start z y:mapped start ->reached QG.entry_call start YbH z ->reached YbH z(Yh guestFn_remove_storage_write)y ->YlEi y ->calm y(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeMk start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&_&_&_&A&S&I&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
exact(remove_quick X origin y src hp R packet dir addr slot idx Before M Acc(Yl7G y hp dir _ _ M AS)(YeLH y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry start z y:mapped start ->reached QG.entry_call start YbH z ->reached YbH z(Yh guestFn_add_storage_write)y ->YlEi y ->calm y(Yh guestFn_add_storage_write)add_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeMe start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&nv&_&_&_&A&S&I&_).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
intros M' Hh;exact(add_quick X origin y src hp R packet dir addr slot idx Before M Hh Acc(Yl7G y hp dir _ _ M AS)(YeLH y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End Qdnu.
Module Qdnv.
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
Import QT QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL.
Open Scope N_scope.
Import QDX.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import IRPreSettled.
Import Qda3.
  Lemma YlXN {F} root(start:state 64 F)body n a b c:floor_ok body=true ->a+b<=c ->settled root start a b body n ->normal_paid c root start body n.
Proof.
intros Fl Big Run s r t k At M H E Nm W.
destruct(Run s t r k At M H E ltac:(destruct Nm as[->| ->];reflexivity)W)as[Bound _].
destruct(YeC body s t r Fl M H E ltac:(destruct Nm as[->| ->];reflexivity))as[Less _].
pose proof(N.mul_le_mono_l _ _(c-(a+b))Less);nia.
Qed.
End Qdnv.
Module Qdnw.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu Qap QT QU Qbe QbQ QdW Qfc Qii Qf5 QnI Qln Qny QdKk.
Open Scope N_scope.
Import QZ4 QaA QbY Qap QT Qbu Qbe QbQ Qv2 QpM QVH Qasb QaN QU QiW QJ QfA Qyf QCT.
Open Scope N_scope.
  Definition credited:=Yqd|+ (strlit "ws_account_leaf",QdZU.leaf_steps) |+ (strlit "decode_account_from_leaf",QdZu.leaf_cost).
Lemma credited_good F:@Ydp F(YaN credited).
Proof.
unfold credited.
eapply QFu.YkTB;[| |exact(@QdZu.account_price F)].
- eapply QFu.YkTB;[exact YHT| |exact(QdZU.YlEM F)].
vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Definition account_plan:list step:=[Sink 300 "ws_get_account_optional";Row 40 "u256_byte_length" [top];Sink 300 "htab_item";Sink 300 "lst_new";Sink 300 "lst_push";Sink 300 "bal_ensure_account";Row 40 "memcpy" [top;top;(40,40)];Row 40 "memcpy" [top;top;(24,24)];Row 40 "memcpy" [top;top;(16,16)];Row 60 "lst_upsert_idx" [top;(40,40);top];Row 60 "lst_upsert_idx" [top;(24,24);top];Row 60 "bal_list_remove_idx" [top;(40,40);top];Row 60 "bal_list_remove_idx" [top;(16,16);top];Row 60 "bal_list_remove_idx" [top;(24,24);top];Row 60 "bal_remove_change" [top;(16,16);(40,40);top];Row 60 "bal_remove_change" [top;(24,24);(16,16);top];Row 60 "bal_remove_change" [top;(32,32);(24,24);top];Sink 300 "add_balance_change";Sink 300 "add_nonce_change";Sink 300 "add_code_change";Sink 300 "bal_remove_change";Sink 300 "get_pre_tx_account";Sink 300 "idx_start_account"].
Definition accounted:state2:=List.fold_left(YkgZ trial_text)account_plan(credited,sharp_rows).
Definition row_price:option N:=option_map rc(cost(known(fst accounted) (snd accounted)) (YkgX trial_text(fst accounted) (snd accounted)60)60 YcB[]).
Definition account_row_price:N:=Eval vm_compute in match row_price with Some n=>n|None=>0 end.
Print account_row_price.
Lemma row_price_checked:match row_price with Some n=>n=?account_row_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque account_plan Yqd sharp_rows cost known YkgX YcB.
Lemma row_price_eq:row_price=Some account_row_price.
Proof. pose proof row_price_checked as H;destruct row_price as[n|];[|discriminate H];apply N.eqb_eq in H;rewrite H;reflexivity. Qed.
Lemma accounted_good F:good F accounted.
Proof. unfold accounted;apply(Ykgb F _(trial_text_ok F));split;[exact(credited_good F)|exact(YQS F)]. Qed.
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
End Qdnw.
Module Qdnx.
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
Import QT Qap QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8 Qcg.
Import Classical.
Import QcL.
Open Scope N_scope.
Import QDX QEu.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import IRPreSettled.
Section Settled.
Context {F:Type}(root:prog 64)(start:state 64 F)(C1 C2:N).
Variable pq:prog 64 ->option N.
Variable expand:list mlstring.
Hypothesis pq_ok:forall p n,pq p=Some n ->YbF C1 root start p n.
Variable rows:mlstring ->option N.
Hypothesis rows_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->rows f=Some n ->YbF C1 root start body n.
  Definition rebate p:=match taken 60 p with|Some(Npos d)=>option_map(fun n=>n-C2*Npos d) (pq p) |_=>None end.
Lemma YlXO p n:rebate p=Some n ->settled root start C1 C2 p n.
Proof.
unfold rebate;destruct(taken 60 p)as[[|d]|]eqn:T;try discriminate.
destruct(pq p)as[m|]eqn:M;intros[= <-].
exact(Yl6h root start C1 C2 p m _(pq_ok p m M) (Yl55 60 p _ T)).
Qed.
Fixpoint partial_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>smaller(rebate p) (match p with|Dec _ _ _ q=>plus(Some(YF p))(partial_quote fuel q) |Seq a b=>plus(Some 1)(plus(partial_quote fuel a)(partial_quote fuel b)) |If _ a b=>match partial_quote fuel a,partial_quote fuel b with Some x,Some y=>Some(YF p+N.max x y)|_,_=>None end|DecCall _ _ f args q=>smaller(plain_leaf pq p)(plus(Some(YF p))(plus(callee pq expand rows(partial_quote fuel)f args)(partial_quote fuel q))) |panLang.Call kind f args=>match kind with Some(_,Some _)=>plain_leaf pq p|_=>smaller(plain_leaf pq p)(if Yg2 p then plus(Some(YF p))(callee pq expand rows(partial_quote fuel)f args)else None)end|_=>plain_leaf pq p end)end.
Lemma YlXP fuel p:partial_quote(S fuel)p=smaller(rebate p) (match p with|Dec _ _ _ q=>plus(Some(YF p))(partial_quote fuel q) |Seq a b=>plus(Some 1)(plus(partial_quote fuel a)(partial_quote fuel b)) |If _ a b=>match partial_quote fuel a,partial_quote fuel b with Some x,Some y=>Some(YF p+N.max x y)|_,_=>None end|DecCall _ _ f args q=>smaller(plain_leaf pq p)(plus(Some(YF p))(plus(callee pq expand rows(partial_quote fuel)f args)(partial_quote fuel q))) |panLang.Call kind f args=>match kind with Some(_,Some _)=>plain_leaf pq p|_=>smaller(plain_leaf pq p)(if Yg2 p then plus(Some(YF p))(callee pq expand rows(partial_quote fuel)f args)else None)end|_=>plain_leaf pq p end).
Proof. reflexivity. Qed.
Theorem YlXQ fuel:forall p n,partial_quote fuel p=Some n ->settled root start C1 C2 p n.
Proof.
induction fuel as[|fuel IH];intros p n Q;[discriminate Q|rewrite YlXP in Q].
revert Q;apply(Yl6t root start C1 C2);[apply YlXO|intros n' Q;clear n;rename n' into n].
pose proof(fun f args a=>Yl6s root start C1 C2 pq expand pq_ok rows rows_ok(partial_quote fuel)f args a IH)as Callee.
destruct p;try exact(Yl6i root start C1 C2 pq pq_ok _ _ Q).
- apply YgF in Q as(x&y& [= <-] &Q& ->);exact(Yl6l root start C1 C2 _ _ _ _ _(IH _ _ Q)).
- apply YgF in Q as(x&y& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->);exact(Yl6m root start C1 C2 _ _ _ _(IH _ _ Qa)(IH _ _ Qb)).
- destruct(partial_quote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(partial_quote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(Yl6n root start C1 C2 _ _ _ _ _(IH _ _ Qa)(IH _ _ Qb)).
- destruct o as[[dst[h|]]|];[exact(Yl6i root start C1 C2 pq pq_ok _ _ Q)| |].
all:revert Q;apply(Yl6t root start C1 C2);[intros w0 X;exact(Yl6i root start C1 C2 pq pq_ok _ _ X)|];intros w0 Q;lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end;apply YgF in Q as(x&y& [= <-] &Q& ->);lazymatch goal with|-settled _ _ _ _(panLang.Call ?kd ?f ?args)_=>exact(Yl6r root start C1 C2 kd f args _(Callee f args _ Q)Pure I)end.
- revert Q;apply(Yl6t root start C1 C2);[intros w0 X;exact(Yl6i root start C1 C2 pq pq_ok _ _ X)|];intros w0 Q;apply YgF in Q as(x&y& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->);lazymatch goal with|-settled _ _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>exact(Yl6q root start C1 C2 key sh f args q _ _(Callee f args _ Qa)(IH q _ Qb))end.
Qed.
End Settled.
End Qdnx.
Module Qdny.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QaA.
Import string.
Import mlstring.
Import Ast.
Import QaA QT.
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
Import QaA FrameIterationWork QJ QbY.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcL Qwz.
Open Scope N_scope.
Import QbY QDX.
Open Scope N_scope.
Import IRPreSettled QdKk Qdnw Qfc Qf5 QdJL.
Local Opaque evaluate Yi guestAst source_work.
Import QfA.
  Definition scan_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YNO trial_text accounted 60 p[])else None.
Lemma code_port:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "get_code"))=Some(Yh guestFn_get_code).
Proof. vm_compute;reflexivity. Qed.
Definition special_row(f:mlstring):option N:=if bool_decide(f=strlit "get_code")then Some QdaE.code_price else None.
Definition scan_open:=List.map strlit["idx_start_account";"add_balance_change";"add_nonce_change";"add_code_change";"bal_ensure_account"].
Import Qdnx.
Definition account_rate:N:=3000000000000.
Definition scan_cost:=partial_quote account_rate scan_quote scan_open special_row 60 YcB.
Definition scan_fee:=Eval vm_compute in match scan_cost with Some n=>n|None=>0 end.
Lemma scan_cost_ok:partial_quote account_rate scan_quote scan_open special_row 60 YcB=Some scan_fee.
Proof. vm_compute;reflexivity. Qed.
Section Account.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma scan_quote_ok p n:scan_quote p=Some n ->YbF 0 root start p n.
Proof.
unfold scan_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YNO _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Ys1 _ _ _ _ _ Fl),YdP;intros s r t k M E Nt W;destruct(accounted_good F)as(Nm&All).
exact(proj1(cost_sound(known(fst accounted)(snd accounted))_ 60 p s[]o(known_ok F(fst accounted)(snd accounted)Nm All)(YkgY F trial_text 60(fst accounted)(snd accounted)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Local Opaque partial_quote scan_quote account_rate scan_fee YcB.
Theorem account_settled:settled root start 0 account_rate YcB scan_fee.
Proof.
refine(YlXQ root start 0 account_rate scan_quote scan_open scan_quote_ok special_row _ 60 YcB scan_fee scan_cost_ok).
intros f ps body rt n D Fl;unfold special_row;destruct(bool_decide _)eqn:Q;[|discriminate].
apply bool_decide_spec in Q;subst f;pose proof code_port as J;rewrite D in J;injection J as ->. intros[= <-].
apply Ys1;[vm_compute;reflexivity|exact(YdP _ _ _ _ QdaE.code_budget)].
Qed.
End Account.
End Qdny.
Module Qdnz.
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
Import QT QN QJ QbX Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QJ QN QT QbX QZ Qae Qad Qab QiG Qat QHG QaN.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qof QUp QZ QaP Qhi Qeg.
Import finite_map.
Import panLang.
Import Qhl Qj0 Qad Qae.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT QqC QJ QN Qau Qae.
Import HostMemory.
Import QaK Qau Qa7 QZ QaP QaN QJ Qab Qad Qw9 QiG QzE.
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
Import QZ QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QOy QMq QZz QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaQ Qa0 QaT Qau QaL QdCC Qwh QdIa QdIb QCH Qvp QdIl QdPn QdIm.
Open Scope N_scope.
Import QMW Qa7 Qae QaK Q0x.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Import QdPp Qc6 Qes.
Lemma outer_space {F}(s:state 64 F)hp r c:table_stride r=24 ->Ybj s hp r ->Yj s(Yq r)24=panSem.Word c ->w2n(Yq r)+88+128*w2n c<=w2n hp.
Proof.
intros Width R C;destruct(Ykvn s hp r R)as(_&_&d&D&_&H&W&K).
rewrite C in D;injection D as<-.
destruct R as(_&_&_&_&_&_&_&End&pos&next&live&slots&Layout&_).
destruct Layout as((_&A2&_) &K1&K2&_).
set(cap:=Yc9(table_arrays_at r))in*.
rewrite Width in*;lia.
Qed.
Definition outer_delta {F}(sys z:state 64 F):Prop:=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yao z tx 32 out/\Yao z out 24 c/\ room z+160+128*w2n c<=room sys.
Lemma delta_from_directory(sys z:S)bs tx msg fence first owns h0 outer sources: (forall h,Yn sys h ->w2n h<=w2n tx) ->w2n tx+72<=w2n(Yq outer) ->YZ z bs tx msg fence first owns ->YhW z tx h0 outer sources ->outer_delta sys z.
Proof.
intros Limit Floor Tabs Dir.
pose proof Dir as(Ts&Slot&_).
pose proof Tabs as(hp&old&fresh&warm&Hp&_&Cap&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&_) &_).
destruct(YAg _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_&Width).
change(Yao z tx 32(Yq r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&Away).
destruct(single_entries z hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yq r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|]]].
pose proof(proj2 Slot)as So;rewrite(proj2 Sr)in So;injection So as Eq.
rewrite<-Eq in Floor.
pose proof(outer_space z hp r c Width Rr Cc)as End.
unfold room,Yru,Yn in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Cap).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yy)eqn:Hi;lia.
Qed.
End Qdnz.
Module Qdo0.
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
Import Parameters.
Import QN QT Qbb QfC Qae QaP Qar QZh.
Import alignment.
Import Qau Qa7 QG.
Import QN QT QQ Qae Qab Qf1 QiQ QJ QaP Qar QZh.
Import SourceSemantics.
Import extra.
Import QiQ.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8.
Import QdVU QtO SiteTracker.
Import QQ Qab QJ QN QT QayV QfA Qac.
Import list.
Import alist.
Import panSem.
Import QfA QbJ QG QJ QaX QQ QaA QT QN QdP QaR Qae Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import QG QQ QJ QN QT Qbs QaI QaX Qae Qac QaT QgU QbX Qab Qau Qfq Qa7 Qar QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP Qat QtL.
Import SiteTracker.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat Qar Qau Qbs QN QT QJ QG QQ QaX Qae Qac QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG QbJ QaX.
Import QN1 Qb0z QQ QaI Qfx Qac QJ Qab Qfp QN Qae Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QaA Qbs QhK QcYT QcYU QT QQ QaI Qac QJ Qab QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qar Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1 Qpc.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qae Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 QRs QbRT Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qar Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQb Q8M Qji QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK Qac.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau Qar.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 Qae QbRb Qac.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QN Qht QG.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QqA Qht QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI Qab Qac QgA QfJ QmF Qae Qa3 Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qsd Qht QoW Qmo QSD.
Import Qun.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QaA QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q8A.
Import QcHx QiG.
Import Qcpo Qsf.
Import Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QYx QY3.
Import QZk.
Import QZu QZJ Qac Qdr Qab QaP QT QQ QJ QN QEx Qau Qar Qiq Qat QG Qae QaT QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI.
Import Qrv Q9h QSE QbX QXm QPS QcqA Qtm.
Import QQ1 QcqF QG QJ QN QT QQ Qac QbX Qae QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK QaP QEx QbQ5 Qc4 Qke Qpc Qao1 Qdr QqC QJ Qab QQ QG QN QT Qac QaT QcvF QcvH QctR Qau Qae QdDw Qp8 QcqA QPS Qcq9 QcU QdE2 QcvA QdDg QdDh QdDi.
Import QiG QfA Qar ProtectedGlobal.
Import SiteTracker Qrv QXm.
Import QzZ Qtm QdDc QdE3 QaN QdDv QdDz QdE0 QdE4 QdE5 QdES QdEo QdFk.
Import QdFo QdBm Qpc Qau.
Import QaR Qe3 QT QN QQ QdW Qgr QAQ QaA QJ QbY QaT Qau QcIx QcJ1 QdEo QcJb Qae.
Import QdDc QdFo QcJL QcJV QdIT QdKF QsF QdKJ QdKL QfC.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QaA QbY QaR.
Import IRPreSettled.
Import Qo8.
Import SiteTracker QiQ.
Import QaN.
Import ProtectedGlobal.
Import QZA Qa7 Qau QN QT Qa6 QlW Qbb QqB Qab Qhi QaT.
Import Qar Qac QaP QQ Qae QJ Qeg QdVU QcL QayV QdZx QdVX QdVV QdVY QdVP QdVQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate source_work.
  Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Lemma index_at_entry y:mapped y ->YlEi y ->calm y(Yh guestFn_idx_start_storage)Yl7X.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct Ts as(RS&_).
pose proof RS as((h1&old&fresh&warm&H1&_&_&_&_&_&_&_&_&_&Old&Fresh&_& (Rdy&_) &_) &hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (_&ix&Name&Size& (Ready&_))) &_).
assert(h1=hp)as ->by(unfold Yn in H,H1;rewrite H in H1;injection H1 as ->;reflexivity).
refine(Yl7Y y hp ix buf M K Fit Name Ready Size _).
destruct(Pr hp old fresh ix H Old Fresh(fun r I=>proj1(Rdy r(List.in_or_app _ _ _(or_introl I))))Name Ready)as(_&_&Ap).
intros b k Seg;pose proof(Ap buf 64 b k(conj eq_refl eq_refl)Seg)as Q;unfold YU in*;tauto.
Qed.
Lemma remove_at_entry start z y:mapped start ->reached QG.entry_call start YbH z ->reached YbH z(Yh guestFn_remove_storage_write)y ->YlEi y ->calm y(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeMk start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&_&_&_&A&S&I&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
exact(remove_quick X origin y src hp R packet dir addr slot idx Before M Acc(Yl7G y hp dir _ _ M AS)(YeLH y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry start z y:mapped start ->reached QG.entry_call start YbH z ->reached YbH z(Yh guestFn_add_storage_write)y ->YlEi y ->calm y(Yh guestFn_add_storage_write)add_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeMe start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&nv&_&_&_&A&S&I&_).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
intros M' Hh;exact(add_quick X origin y src hp R packet dir addr slot idx Before M Hh Acc(Yl7G y hp dir _ _ M AS)(YeLH y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End Qdo0.
Module Qdo1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QaA.
Import string.
Import mlstring.
Import Ast.
Import QaA QT.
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
Import QaA FrameIterationWork QJ QbY.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcL Qwz.
Open Scope N_scope.
Import QbY QDX.
Open Scope N_scope.
Import IRPreSettled QdKk QdKl Qfc Qf5 QdJL.
Local Opaque evaluate Yi guestAst source_work.
Import QfA.
  Definition scan_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YNO trial_text accounted 60 p[])else None.
Definition scan_open:=[strlit "idx_start_account"].
Definition account_rate:N:=67000000000000.
Definition scan_cost:=squote account_rate scan_quote scan_open(fun _=>None)60 YcB.
Definition scan_fee:=Eval vm_compute in match scan_cost with Some n=>n|None=>0 end.
Print scan_fee.
Lemma scan_cost_ok:squote account_rate scan_quote scan_open(fun _=>None)60 YcB=Some scan_fee.
Proof. vm_cast_no_check(eq_refl(Some scan_fee)). Qed.
Section Account.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma scan_quote_ok p n:scan_quote p=Some n ->YbF 0 root start p n.
Proof.
unfold scan_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YNO _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Ys1 _ _ _ _ _ Fl),YdP;intros s r t k M E Nt W;destruct(accounted_good F)as(Nm&All).
exact(proj1(cost_sound(known(fst accounted)(snd accounted))_ 60 p s[]o(known_ok F(fst accounted)(snd accounted)Nm All)(YkgY F trial_text 60(fst accounted)(snd accounted)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Local Opaque squote scan_quote account_rate scan_fee YcB.
Theorem account_settled:settled root start 0 account_rate YcB scan_fee.
Proof.
refine(Yl6v root start 0 account_rate scan_quote scan_open scan_quote_ok(fun _=>None)_ 60 YcB scan_fee scan_cost_ok).
intros;discriminate.
Qed.
End Account.
Print scan_fee.
End Qdo1.
Module Qdo2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QaA.
Import string.
Import mlstring.
Import Ast.
Import QaA QT.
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
Import QaA FrameIterationWork QJ QbY.
Import QaN QdW Qfc Qii Qf5 QnI QdJL QcN QcO Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcL Qwz.
Open Scope N_scope.
Import QbY QiW QDX.
Import Qrb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qka QdhW QdhV Qdbb.
Definition economical_price:N:=Eval vm_compute in match entry_rate witness_rate with Some n=>n|None=>0 end.
Print economical_price.
Lemma storage_row_checked:match entry_rate witness_rate with Some n=>n=?economical_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Theorem economical_rate:covered_starts(fun _ _ s0 k=>YbF witness_rate QG.entry_call(set_clock k s0)Yh0 economical_price).
Proof.
refine(Ybn _ _ _(Yae _ _ decoder_capped ws_environment));intros input ctxt s0 k(D&Env).
pose proof storage_row_checked as X;destruct(entry_rate _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(entry_rate_ok QG.entry_call(set_clock k s0)witness_rate(N.le_refl _)Env _ _ Q).
intros ps p sh E;change(fst YSn)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjT.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End Qdo2.
Module Qdo3.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qav QIH QJd QaI.
Import Qa5 QfC FrameIterationWork QbX.
Import panProps.
Import words.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QUH QdZw QiW QfA QcE.
Definition catches_driver(p:prog 64):=match p with|Call(Some(_,Some _))f _=>negb(YSd f) |_=>false end.
Lemma round_only:item_mark Yh0=true/\ forallb(YaG item_mark YSd)(functions guestAst)=true/\ forallb(YaG catches_driver YSd)(functions guestAst)=true/\ excludes_site catches_driver YSd YC8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition clean(r:option(result 64)):=match r with|None|Some(panSem.Return _)|Some panSem.Break|Some panSem.Continue=>True|_=>False end.
Local Ltac resume_entry H:=destruct H as(vs&Args&Lookup&Nonzero);rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma clean_edge {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->catches_driver p=false ->clean(fst(evaluate(p,s))) ->clean(fst(evaluate(q,u))) \/excludes_site item_mark YSd q=true.
Proof.
intros C Edge Safe;destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H,(proj2(bool_decide_spec _)H0).
change(set_var x val s)with(set_locals(locals s|+ (x,val))s).
destruct(evaluate(p,set_locals(locals s|+ (x,val))s));auto.
- destruct(evaluate(p,s))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;auto.
- rewrite H;cbn[ValWord];destruct(negb _);auto.
- destruct kind as[[dst[[tag[k h]]|]]|].
+intros;right;refine(YeL _ _(proj1(proj2 round_only))_ _ _ _ _ _ C H _).
exact(proj1(Bool.negb_false_iff _)Safe).
+resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
+resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false)by(destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false)by(destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb];rewrite H2;destruct H3 as[->| ->];auto.
- resume_entry H;rewrite H0,(proj2(bool_decide_spec _)eq_refl),H1,(proj2(bool_decide_spec _)H2),H3;auto.
- resume_entry H;rewrite H0,(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);destruct(evaluate(q,_));auto.
Qed.
Theorem YlXR {F} (s t x:state 64 F)r0:code s=Yi ->evaluate(YC8,s)=(r0,t) ->(r0=None \/r0=Some panSem.Continue) ->reached YC8 s Yh0 x ->exists y,evaluate(Yh0,x)=(None,y).
Proof.
intros C Run Mode Path.
destruct round_only as(Mark&Closed&Tables&Top).
assert(W:forall q u,reached YC8 s q u ->clean(fst(evaluate(q,u))) \/excludes_site item_mark YSd q=true).
{ intros q u R;induction R.
- left;rewrite Run;destruct Mode as[->| ->];exact I.
- pose proof(YJ _ _ C _ _ R)as Cp.
destruct IHR as[Ok|No].
+exact(clean_edge _ _ _ _ Cp H(YaS _ _ Tables _ _ _ _ C Top R)Ok).
+right;exact(YBS _ _ Closed _ _ _ _ Cp H No). }
destruct(W _ _ Path)as[Yes|No].
- destruct(evaluate(Yh0,x))as[[r|]y]eqn:E;[|eauto].
pose proof(YiI Yh0 eq_refl _ _ _ E)as Flow;destruct r;contradiction.
- change(excludes_site item_mark YSd Yh0=true)in No;vm_compute in No;discriminate.
Qed.
End Qdo3.
Module Qdo4.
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
Import QU QT Qap QQ QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QiW QJ QY Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QCT QZ4 QcL.
Open Scope N_scope.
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
Import QU QT Qap QQ QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QiW QJ QY Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QCT QZ4 QcL Qac QdPm.
Open Scope N_scope.
Import QdPm QdPq.
Local Opaque evaluate Yi guestAst.
Import Qda3 Qdo3.
  Definition tail_once Z R m:N:=YF YbH+(1+(YF Ye5Z+(1+(YF Ye5a+(1+((Z+YF outer_loop+(YF outer_loop+R)*m)+YF Ye5X)))))).
Section Shared.
Context {F:Type}(C terminal:N).
Lemma YlXS root(z:state 64 F)e c:YbF C root z Yh0 terminal ->normal_paid C root z Yh0 e -> (forall st,reached root z Ygz st ->exists ptr d,Ya st(strlit "inner")ptr/\Yao st ptr 24 d/\w2n d<=c) ->normal_paid C root z YC8(e+row_cost e c).
Proof.
intros Pay Back Counts s r t k At M H Run Mode W.
assert(Local:YbF C YC8 s Yh0 e).
{ intros x Rx Mx Hx o y j E Nt Work.
pose proof(reached_trans _ _ _ _ _ _ At Rx)as A.
destruct(YlXR s t x r(proj1 M)Run Mode Rx)as(u&U).
rewrite E in U;injection U as U1 U2;subst o u.
split;[exact(Back x None y j A Mx Hx E(or_introl eq_refl)Work)|exact(proj2(Pay x A Mx Hx None y j E Nt Work))]. }
assert(B:normal_paid C YC8 s Yh0 e).
{ intros x o y j Rx;exact(Back x o y j(reached_trans _ _ _ _ _ _ At Rx)). }
pose proof(YlEq C e YC8 s e c Local B(fun st R=>Counts st(reached_trans _ _ _ _ _ _ At R))s(reached_root _ _)M H)as Bound.
destruct Mode as[->| ->];exact(proj1(Bound _ _ _ Run ltac:(discriminate)W)).
Qed.
Theorem YlXT(z:state 64 F)Z R tx out m:mapped z ->has_heap z ->YbF C YbH z YC8 Z ->normal_paid C YbH z YC8 R ->FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yao z tx 32 out ->Yao z out 24 m ->Yeh C z YbH(tail_once Z R(w2n m)).
Proof.
intros M H Row Reg Ts Slot Cell.
assert(R0:reached YbH z(Dec(strlit "outer")One Ye5e Yte)z)by(rewrite<-storage_tail_shape;apply reached_root).
unfold tail_once;rewrite storage_tail_shape.
apply at_dec;[exact M|];intros v V Sv.
pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1.
assert(Ev:v=ValWord out).
{ unfold Ye5e in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
destruct Slot as(Ds&Gs);cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Gs.
change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Gs in V;injection V as<-;reflexivity. }
subst v;set(y:=set_var(strlit "outer")(ValWord out)z)in*.
assert(Oy:Ya y(strlit "outer")out)by(unfold Ya;cbn[y set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(My:mapped y)by exact M.
assert(Hy:has_heap y)by exact H.
assert(Cy:Yao y out 24(m))by exact Cell.
rewrite prep_shape in R1|-*.
apply at_seq;[apply Ykvc;[reflexivity|exact My|exact Hy]|];intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Eu))as R2.
destruct(assigned y u _ _ _ Eu eq_refl)as(w&Ew& ->).
pose proof(YJY y _ out m w Oy Cy Ew)as ->.
apply at_seq;[apply Ykvc;[reflexivity|exact My|exact Hu]|];intros q Eq Hq.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Eq))as R3.
destruct(assigned _ q _ _ _ Eq eq_refl)as(x&Ex& ->).
cbn[eval]in Ex;injection Ex as<-.
unfold Ye5b in R3|-*;change(While outer_guard YC8)with outer_loop in*.
apply at_seq;[|intros p Ep Hp;apply Ykvc;[reflexivity| |exact Hp]].
- refine(YlEo C Z YbH z _(strlit "i")(strlit "cap")YC8 _ m(f_equal(fun a=>fst(fst(snd a)))builder_outer_controls)(f_equal(fun a=>snd(fst(snd a)))builder_outer_controls)Row Reg(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _))My Hq _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- refine(path_mapped _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq outer_loop Ye5X)_)(seq_right_run _ _ _ _ Ep)));exact My.
Qed.
End Shared.
Section Combined.
Context {F:Type}(C terminal:N).
Definition single_tail e:N:=terminal+row_cost e 1747626+e*2097152+tail_joint e.
End Combined.
End Qdo4.
Module Qdo5.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qap Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QaN QQ QbO QJ QN Q1Q Qtm Qmi QzZ QOy QMq QfA QaT Qau QdIa QCH QdIm QiW QdPr QdPp.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QQ QN QbQ QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPm QdPp Qdnz Qc6 Qka QdPq.
Import QdWo IRPreSettled Qda3.
Import words alignment.
Import QQ.
Import Qap QT.
Import option.
Import QN QT.
Import QQ Qap QbQ FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr Qc6 QcL Qwz QbY QdKm QiW QDX.
Import Qka QdWn.
Import IRPreSettled QdWo QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import QbQ.
Import QdVX QdVV QdVY Qdo0 QdVP IRPreSettled.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qda9.
Local Opaque Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote Yh0.
Import Qdo2.
Definition scan_limit:N:=119798105.
Import Qdo4.
Definition YlXU:=economical_price+row_cost scan_limit 1747626.
Definition YlXV:=tail_once YlXU 0 0.
Definition low_scan_byte:N:=Eval vm_compute in(YF outer_loop+(scan_limit+row_cost scan_limit 1747626))/128+1.
Print low_scan_byte.
Lemma low_unit:YF outer_loop+(scan_limit+row_cost scan_limit 1747626)<=low_scan_byte*128.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:tail_once YlXU(scan_limit+row_cost scan_limit 1747626)n<=YlXV+low_scan_byte*(128*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
unfold YlXV.
rewrite N.mul_assoc;unfold tail_once;rewrite N.mul_0_r.
revert H;generalize((YF outer_loop+(scan_limit+row_cost scan_limit 1747626))*n).
generalize(low_scan_byte*128*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->YbF C YbH z Yh0 economical_price ->normal_paid C YbH z Yh0 scan_limit ->Yeh C z YbH(YlXV+low_scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All) (tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(Y0K C z _ _ _(YlXT C z YlXU(scan_limit+row_cost scan_limit 1747626)tx out m M H(YlEq C economical_price YbH z scan_limit 1747626 Pay Back _)(YlXS C economical_price YbH z scan_limit 1747626 Pay Back _)Ts Slot Cell)_).
1,2:intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum);exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qdo5.
Module Qdo6.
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
Import QU QT Qap QQ QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QiW.
Import QlF QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QCT QZ4 QcL Qac QdPm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKl QdPr.
Import HostMemory.
Import Qgr IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QGR Qda3 Qdny.
Definition counted_price m tail:N:=YF YjU+(YF YTy+(YF YNU+(YF Y86+ (1+((account_row_price+YF account_loop+(YF account_loop+scan_fee)*m)+tail))))).
Theorem builder_counted {F}(s:state 64 F)tail tx acc m:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yao s tx 16 acc ->Yao s acc 24 m -> (forall z,reached YjU s YbH z ->mapped z ->has_heap z ->Yeh account_rate z YbH tail) ->Yeh account_rate s YjU(counted_price(w2n m)tail).
Proof.
intros M H Ts Slot Cell Tail;unfold counted_price.
pose proof(reached_root YjU s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YF YjU)with(YF(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YTy))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YTy in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(Ykvy y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in*.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yao z acc 24 m)by exact Cell.
replace(YF YNU)with(YF(Dec(strlit "cap")One(Ye5Y(strlit "aw"))Y86))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YJY z _ acc m c Az Cz Vc)as ->.
rewrite Ykvx in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(Y0K account_rate u _ _ _(YlEo account_rate account_row_price YjU s u(strlit "i")(strlit "cap")YcB scan_fee m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (Ys1 account_rate _ _ _ _ Ykvw(YdP _ _ _ _(account_row_work F)))(fun x r y w Rx Mx Hx E Nm W=>proj1(account_settled YjU s x y r w Rx Mx Hx E ltac:(destruct Nm as[->| ->];reflexivity)W))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbH)u)(seq_right_run _ _ _ _ Eq))).
Qed.
End Qdo6.
Module Qdo7.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ.
Import QcL ProtectedGlobal QdVP IRPreSettled QdaC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition removal:=Yh guestFn_remove_storage_write.
Local Abbreviation heap_key:=(strlit "heap_ptr").
Lemma removal_keeps:globals_check heap_key(routine_keeps_global heap_key 8)removal=true.
Proof. vm_compute;reflexivity. Qed.
Lemma remove_at_rate {F} root(start:state 64 F) (a b n:N):3000000000000<=a+b -> (forall s,reached root start removal s ->calm s removal n) ->settled root start a b removal n.
Proof.
intros _ Calm s t r k At M H E S W.
destruct(@QdaC.same F s t(globals_check_sound heap_key _(YvL heap_key 8)removal removal_keeps s t r(proj1 M)E))as[Eq Ht].
split;[|exact(Ht H)].
pose proof(Calm s At M H t r k E S ltac:(rewrite Eq;apply N.le_refl)W)as L.
rewrite Eq;apply N.add_le_mono_r;exact L.
Qed.
End Qdo7.
Module Qdo8.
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
Import QN QT QU Qbb Q6t QfC QUo Q5i Qab QaP QQ.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY QaA.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX QEu.
Import List.
Import Base.
Import QaA QbY QaR Qap QQ.
Import Q5i Q6t IRPreSettled QdVP QdVQ.
Import Qo8 Qc6 QcL QEu.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVR.
Lemma charged_once {F}(inv:state 64 F ->N ->Prop)(g:exp 64)(b:prog 64)(p q:N):floor_ok b=true -> (forall s m w,inv s m ->mapped s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->calm(dec_clock s)b p/\ (forall u r j,evaluate(b,dec_clock s)=(r,u) ->YkU r=true ->source_work YF b(dec_clock s)=Some j ->j<=q) /\ forall u r,evaluate(b,dec_clock s)=(r,u) ->YkU r=true ->exists m',m'<m/\inv u m') ->forall m s,inv s m ->calm s(While g b)(p+YF(While g b)+(YF(While g b)+q)*(m+1)).
Proof.
intros Fb Step;induction m as[m IH]using(well_founded_induction N.lt_wf_0).
intros s I M H t r k E S R W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W;destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
destruct(Step s m v I M G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence))as(Pay&Cheap&Next).
destruct(YaD YF b(dec_clock s))as[j J].
rewrite<-YaW,J in W.
pose proof(YI _ _ _ _ B M)as Mu.
set(c:=YF(While g b))in*.
assert(Close:settles res=true ->room s<=room u ->j<=p)by(intros A Rb;exact(Pay M H u res j B A Rb J)).
assert(Floor:settles res=true ->room u<=room s/\has_heap u)by(intro A;exact(YeC b(dec_clock s)u res Fb M H B(YTe res A))).
assert(Go:YkU res=true ->evaluate(While g b,u)=(r,t) ->match source_work YF(While g b)u with Some h=>Some(c+(j+h))|None=>None end=Some k ->k<=p+c+(c+q)*(m+1)).
{ intros Rep E2 W2;destruct(Next u res B Rep)as(m' &Lt&Iu).
assert(Sr:settles res=true)by(destruct res as[[]|];try discriminate Rep;reflexivity).
destruct(Floor Sr)as(Ru&Hu);destruct(YaD YF(While g b)u)as[h Hh];rewrite Hh in W2;injection W2 as<-.
assert(Fw:floor_ok(While g b)=true)by exact Fb.
destruct(YeC _ u t r Fw Mu Hu E2(YTe r S))as(Rt&_).
pose proof(Cheap u res j B Rep J);pose proof(IH m' Lt u Iu Mu Hu t r h E2 S ltac:(lia)Hh).
assert((c+q)*(m'+1)<=(c+q)*m)by(apply N.mul_le_mono_l;lia);lia. }
destruct res as[res|];[destruct res|];cbn[YkU]in W;try(injection E as<- <-;try discriminate S;injection W as<-;pose proof(Close eq_refl R);nia).
all:refine(Go eq_refl E _);destruct(source_work YF(While g b)u);exact W.
Qed.
Lemma skip_fee {F}(s t:state 64 F)r j:evaluate(YNF,s)=(r,t) ->YkU r=true ->source_work YF YNF s=Some j ->j<=20.
Proof.
intros E Rep W;unfold YNF in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s YdzP)as[[[w]| | ]|]eqn:G in E,W;try solve[injection E as<- <-;discriminate Rep].
destruct(negb _)eqn:D in E.
- destruct(evaluate(YdzM,s))as[[res|]u]eqn:R in E;[|contradiction(YdzQ _ _ _ R)].
injection E as<- <-;pose proof(YdzQ _ _ _ R)as X;destruct res;try discriminate Rep;contradiction.
- rewrite D in W;rewrite(evaluate_eqn Skip)in W;cbn[evaluate_body]in W.
injection W as<-;vm_compute;discriminate.
Qed.
Definition remove_fee(n:N):N:=step_fee+60+(5+20)*(n+1).
Lemma remove_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_bal_list_remove_idx)(remove_fee list_top).
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(Ykf(strlit "l")8)(Dec(strlit "p")One(Ykf(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq(While remove_guard YNF)(panLang.Return(Const(n2w 0)))))))(remove_fee list_top)).
by_dec(step_fee+50+(5+20)*(list_top+1));[unfold remove_fee;fee|].
intros v V _;pose proof(Yl7N s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&_) &_).
pose proof(YJ5 s l 8 _ v L Nn V)as ->.
by_dec(step_fee+40+(5+20)*(list_top+1));[fee|intros v2 _ _].
by_dec(step_fee+30+(5+20)*(list_top+1));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
by_seq(step_fee+20+(5+20)*(list_top+1))5;[lia| |intros;by_quote].
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:walk_inv n l y n).
{ exists 0;split;[apply N.add_0_r|unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[reflexivity|exact E]]]. }
clearbody y.
refine(YWs _ _ _ _ _(charged_once(walk_inv n l)remove_guard YNF step_fee 20 eq_refl _ n y I)).
{ transitivity(step_fee+20+(5+20)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r,N.add_le_mono_r;vm_compute;discriminate]. }
intros u m w(i&Eq&Ih&Nh&Eh)Mu G Nz;split;[exact(Yl7O(dec_clock u)Mu Eh)|].
split;[exact(skip_fee(dec_clock u))|].
intros z r Run Rep;pose proof(YdzR(dec_clock u)z i r Ih Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
- exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
- exists(m-1);split;[lia|exists(i+1);split;[lia|]].
unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nh|exact Eh]].
Qed.
End Qdo8.
Module Qdo9.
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
Import QQ QaA QT QU QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import extra.
Import alignment.
Import QG QQ QJ QN QT QU Qbs QaI QaX QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker.
Import list.
Import alist.
Import QcK QjI Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat QQm Qau Qbs QN QT QJ QU QG QQ QaX QaT Qab QbJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QU QaX.
Import QN1 Qb0z QQ QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QU QaA Qbs QhK QcYT QcYU QT QQ QaI QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QsD QpI Qsc Qpz QN3 QcfU QcfT QcfS QcfK QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT Q8L Qat Qpe Q0K QlO QhE Qjw QcU QcF Qfp Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 Qmi QiH Qjg QcZK QcY8.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT QU Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW QbsK.
Import QD2 QRs QbRT Qbr QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN Qbgf QbO Qt4 QcQA Q7d QcQY QcQB QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import QjI Qau QEc.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb QU.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QAZ QN QG QkH.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QT.
Import QU Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI Qab QgA QfJ QmF Qa3 QpW Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qmo QSD.
Import QcXN.
Import FrameIterationWork Qa5 QaR QiH Qpg Qsg.
Import Qrc Qo7 Qpz QcQ8 QcR0 QhE QaA QbF Qa3 Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw.
Import BBCopy.
Import QpI Qpe Qh0 Qbr QsI Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QjI.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qdr Qab QaP QT QU QQ QJ QN QEx Qau Qiq Qat QG QaT QDo QtL QPI QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd QaI.
Import Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QG QJ QN QT QU QQ QbX QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK QaP QU QEx Qc4 Qke Qdr QqC QJ Qab QQ QG QN QT QaT QcvF QcvH QctR QGd Q63 Q2M Qau QdDw Qc3X Qp8 QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Q9R QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QaN QdDv QdDz QdE0 QdE4 QdDy QdES QdEo QdFk.
Import QdBm Qau.
Import QaR Qe3 QU QT QN QQ QdW Qgr QaA QJ QbY QaT Qau QcIx QcJ1 QdEo QcJb QRM.
Import SiteTracker QJ QQ QdDc.
Import QcJL QcJV QdIT QdKF QsF QdKJ QdKL QdVP Qc6.
Import Parameters.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC Q5i.
Import Qau Qa7 QIT QG.
Import QN QT QU QQ Qab Qf1 QJ QaP QZh QY1 QjI.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8.
Import QqH SiteTracker QTz QaxA QwM QHP QiQ Q26.
Import QdVU Qc6 QcL QdVP QdVQ QdVR Qdo8.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Lemma table_get_decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Section Get.
Context {F:Type}.
Implicit Types s z x:state 64 F.
Lemma get_entry s args tab key body ls rt:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->body=Yh guestFn_htab_get/\Ya(set_locals ls(dec_clock s))(strlit "t")tab/\FLOOKUP ls(strlit "key")=Some key.
Proof.
intros M A En;destruct(Yl7C s _ _ body ls rt[ValWord tab;key]_ _ _ M En A table_get_decl)as(-> & ->).
split;[reflexivity|split;reflexivity].
Qed.
Lemma get_calm s args tab key size price:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;key] ->ripe s tab size -> (forall x,Ya x(strlit "t")tab ->ripe x tab size ->calm x(Yh guestFn_htab_get)price) ->Yl71 s(strlit "htab_get")args price.
Proof.
intros M A R Q body ls rt En;destruct(get_entry s args tab key body ls rt M A En)as(-> &T&_).
split;[apply YJp;vm_compute;reflexivity|exact(Q _ T(YNI s _ tab size eq_refl eq_refl R))].
Qed.
Lemma get_result s args tab key owns body ls rt v z:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;ValWord key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Yp6 s tab owns ->Yl z=Yl s/\(v=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists w,v=panSem.RStruct[ValWord(n2w 1);w] /\forall p,w=ValWord p ->owns p).
Proof.
intros M A En B O;destruct(get_entry s args tab _ body ls rt M A En)as(-> &T&K).
split;[exact(YwX(set_locals ls(dec_clock s))z v(proj1 M)B)|].
destruct(YMw _ _ _ B)as[Miss|(st&w&_&_&Hit)];[left;exact Miss|right;exists w;split;[exact Hit|intros p ->]].
rewrite Hit in B;exact(YOr(set_locals ls(dec_clock s))z tab key p owns(proj1 M)T K O B).
Qed.
End Get.
Lemma formed_listed {F}(s:state 64 F)out l data used slots:YRU s out l data used slots 40 ->listed s l used.
Proof. intros(V&Le&_&_&Lo&_& (_&Hi));exists data,slots;split;[exact V|split;[exact Le|split;[exact Lo|exact Hi]]]. Qed.
Section Remove.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition remove_body_fee:N:=300+(get20+(get32+(remove_fee list_top+del32))).
Theorem remove_quick(s:state 64 F)rows heap R out acc addr key idx:Yfi X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->Yp6 s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros Inv M Acc Ra Outer A K I;rewrite remove_body_exact;unfold remove_body_fee.
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some[ValWord acc;ValWord addr])by(cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity).
by_bind get20(270+(get32+(remove_fee list_top+del32)));[fee|exact(get_calm s _ acc _ 20 get20 M Args Ra(fun x=>quick20 x acc))|].
intros body ls rt v z En B Mz _.
destruct(get_result s _ acc addr _ body ls rt v z M Args En B Outer)as(Fr&Val);clear En B.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(F1:Yl s1=Yl s)by exact Fr.
assert(M1:mapped s1)by exact Mz.
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some v)by(unfold s1;apply YsC).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
clearbody s1.
by_seq 20(240+(get32+(remove_fee list_top+del32)));[lia|by_quote|].
intros u Eu _ _;destruct(Yl7D _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val as[->|(w& -> &Own)];[cbn[eval]in G;rewrite Ms in G;vm_compute in G;discriminate G|clear G].
by_dec(220+(get32+(remove_fee list_top+del32)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct w as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt;destruct(Own rec eq_refl)as(r&Hr).
assert(I1:Yfi X s0 s1 heap rows R out)by(apply(Ypp X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yq r)))with(ValWord(Yq r)).
set(s2:=set_var(strlit "t")(ValWord(Yq r))s1).
assert(M2:mapped s2)by exact M1.
assert(I2:Yfi X s0 s2 heap rows R out)by(apply(Ypp X s0 s1);[reflexivity|exact I1]).
assert(R2:ripe s2(Yq r)32)by exact(YNI s1 s2 _ _ eq_refl eq_refl(Yl78 s1 heap r 32 M1 Row B32)).
assert(O2:Yp6 s2(Yq r)(fun l=>R l 24))by(change(Yp6 s1(Yq r)(fun l=>R l 24));refine(Y7Q s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeH3 s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yq r))by(unfold Ya,s2;apply YsC).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite YmM,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite YmM,Os1 by discriminate;exact I).
clearbody s2;unfold YeHb.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yq r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(202+(remove_fee list_top+del32));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yl s3=Yl s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "sl")=Some v2)by(unfold s3;apply YsC).
assert(Os3:forall k,k<>strlit "sl" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite YmM by exact Nk;reflexivity).
assert(I3:Yfi X s0 s3 heap rows R out)by(apply(Ypp X s0 s2);[exact F3|exact I2]).
clearbody s3;unfold remove_guard.
by_seq 20(180+(remove_fee list_top+del32));[lia|by_quote|].
intros u Eu _ _;destruct(Yl7D _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val2 as[->|(w& -> &Own2)];[cbn[eval]in G;rewrite Ss in G;vm_compute in G;discriminate G|clear G].
by_seq(40+remove_fee list_top)(130+del32);[lia| |].
- unfold YeHa;by_drop(remove_fee list_top);[fee|].
intros body3 ls3 rt3 En3;pose proof(YxX s3 "bal_list_remove_idx" _ body3 ls3 rt3 _ M3 En3 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
destruct En3 as(vs&Args3&Look&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look;rewrite(proj1 M3),remove_decl in Look.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look; [injection Look as<- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
destruct(L2 lw(Own2 lw eq_refl))as(data&used&slots&Form).
refine(remove_calm _ lw used _ _ _ _);[exact M3|reflexivity|reflexivity|].
refine(YYq s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)F3).
- intros u Cl Mu _;unfold YeHa in Cl.
destruct(call_none _ _ _ _ Cl)as(b2&ls3&rt3&v3&z3&Entry&Body& ->);clear Cl.
pose proof Entry as(vs2&Args3&Look2&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look2;rewrite(proj1 M3),remove_decl in Look2.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
pose proof(Own2 lw eq_refl)as Rx.
lazymatch type of Body with evaluate(_,?y)=_=>set(en3:=y)in*end.
assert(Ie3:Yfi X s0 en3 heap rows R out)by(apply(Ypp X s0 s3);[reflexivity|exact I3]).
pose proof(YeKv X s0 en3 z3 heap rows R out lw v3 Ie3 Rx(proj1 M3)eq_refl eq_refl Body)as(((Rows4&_) &_) &_).
destruct(Rows4 rec r Hr)as(_&_& (_&Row4&_) &_).
set(w2:=set_locals(locals s3)z3)in*.
assert(R4:ripe w2(Yq r)32)by exact(YNI z3 w2 _ _ eq_refl eq_refl(Yl78 z3 heap r 32 Mu Row4 B32)).
assert(Tw:Ya w2(strlit "t")(Yq r))by(change(FLOOKUP(locals s3)(strlit "t")=Some(ValWord(Yq r)));rewrite Os3 by discriminate;exact T2).
assert(Kw:Ya w2(strlit "slot")key)by(change(FLOOKUP(locals s3)(strlit "slot")=Some(ValWord key));rewrite Os3 by discriminate;exact K2).
clearbody w2;unfold YeHZ.
by_seq(110+del32)10;[lia| |intros;by_quote].
by_if(80+del32)5;[fee|intros _ _ _|intros _;by_quote].
by_drop del32;[fee|].
intros b5 ls5 rt5 En5;pose proof(YxX w2 "htab_del" _ b5 ls5 rt5 _ Mu En5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
refine(drop32(set_locals ls5(dec_clock w2))(Yq r)_(YNI w2(set_locals ls5(dec_clock w2))_ _ eq_refl eq_refl R4)Mu).
destruct En5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Tw,Kw;rewrite Tw,Kw in A5;injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "htab_del"))=Some[(strlit "t",One);(strlit "key",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "htab_del"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;reflexivity.
Qed.
End Remove.
Eval vm_compute in remove_body_fee.
End Qdo9.
Module QdoA.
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
Import QN QT QU Qdc Qbb Q6t QfC QUo Q5i QaO Qab QrI Q9B QaP QQ Qad Qax Qar8.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY QaA.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QaO QhC QaR Qbw Qad Qax Qo8 Qc6.
Import Classical.
Import QcL Qad Qbw QDX QEu.
Import List.
Import Base.
Import QaA QbY QaR Qap QQ.
Import Q5i Q6t IRPreSettled QdVP QdVQ.
Import QaHY Q9B Qar8 QaO Qo8 Qc6 QcL QEu.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVR.
Lemma with_heap_calm {F}(s:state 64 F)p b:(has_heap s->calm s p b)->calm s p b.
Proof. intros A M H;exact(A H M H). Qed.
Definition grow_fee:N:=Yl7J 0.
Definition push_fee:N:=39300+grow_fee.
Lemma push_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_push)push_fee.
Proof.
intros M L E Li;unfold Yh,guestFn_lst_push;cbn[panLang.body];unfold push_fee.
by_dec(39290+grow_fee);[fee|].
intros v V _;pose proof(Yl7N s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&Cp) &NC&Lo&Hi).
pose proof(YJ5 s l 8 _ v L Nn V)as ->.
by_dec(39280+grow_fee);[fee|intros v2 V2 _].
pose proof(YJ5(set_var(strlit "n")(ValWord(n2w n))s)l 16 _ v2 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)Cp V2)as ->.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(Cy:Ya y(strlit "cap")(n2w cap))by reflexivity.
assert(I:Ya y(strlit "n")(n2w n) /\Ya y(strlit "esz")(n2w 40)).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact E]. }
assert(My:mapped y)by exact M;clearbody y;destruct I as(Ny&Ey).
by_seq(39240+grow_fee)30;[lia| |intros;by_quote].
by_if(39220+grow_fee)5;[fee|intros _ _ _|intros _;by_quote].
apply with_heap_calm;intro Hy.
by_bind Yl7P(220+grow_fee);[unfold Yl7P,Yc2W;fee|exact(Yl7Q y _ My)|].
intros body ls rt v3 z En Run Mz Same.
assert(Z:n=0).
{ destruct En as(vs&A&Lk&_);rewrite(proj1 My)in Lk.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex Lk)as(w& -> &Hw& ->).
destruct(Y87(set_locals ls(dec_clock y))z w v3 My Hy Hw Run)as(Drop&_).
change(room(set_locals ls(dec_clock y)))with(room y)in Drop.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Cy,Ey;rewrite Cy,Ey in A;cbn in A.
rewrite !word_mul_n2w in A;injection A as<-.
change(room z+w2n(n2w(40*cap*2):word 64)<=room y)in Drop.
rewrite w2n_n2w in Drop;change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616 in Drop.
rewrite N.mod_small in Drop by nia;nia. }
by_seq(160+grow_fee)30;[lia| |intros;by_quote].
by_drop grow_fee;[fee|].
lazymatch goal with|-Yl71 ?x _[?d;?q;?e]_=>assert(G:eval x e=Some(ValWord(n2w(40*n))))end.
{ cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ya in Ny,Ey.
repeat(destruct(decide _);try congruence);rewrite Ny,Ey;cbn;rewrite word_mul_n2w;reflexivity. }
intros body2 ls2 rt2 En2.
lazymatch type of En2 with QJ.entry_call ?w _ _ _ _ _=>destruct(Yl7K w _ _ _(40*n)Mz G ltac:(unfold list_top in Short;change(dimword 64)with 18446744073709551616;lia)body2 ls2 rt2 En2)as(Fl&Ca)end.
split;[exact Fl|refine(YWs _ _ _ _ _ Ca);rewrite Z;apply N.le_refl].
Qed.
Import Qdo8.
Lemma upsert_skip_fee {F}(s:state 64 F)data i width:Ya s(strlit "i")(n2w i) ->Ya s(strlit "p")data ->Ya s(strlit "esz")(n2w width) ->forall t r j,evaluate(YdzY,s)=(r,t) ->YkU r=true ->source_work YF YdzY s=Some j ->j<=20.
Proof.
intros Id P Width t r j E Rep W;unfold YdzY in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s YdzP)as[[[w]| | ]|]eqn:G in E,W;try solve[injection E as<- <-;discriminate Rep].
destruct(negb _)eqn:D in E.
- unfold YdzX in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body YdzJ loc eval extra.OPT_MMAP]in E;rewrite P,Id,Width in E.
injection E as<- <-;discriminate Rep.
- rewrite D in W;rewrite(evaluate_eqn Skip)in W;cbn[evaluate_body]in W.
injection W as<-;vm_compute;discriminate.
Qed.
Definition upsert_fee:N:=150+(25*(list_top+1)+push_fee).
Lemma upsert_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_upsert_idx)upsert_fee.
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(Ykf(strlit "l")8)(Dec(strlit "p")One(Ykf(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq YBK Ydzb))))upsert_fee);unfold upsert_fee.
by_dec(140+(25*(list_top+1)+push_fee));[fee|].
intros v V _;pose proof(Yl7N s l n 8 v M L Li ltac:(lia)V)as Short.
pose proof Li as(data&cap& (D0&Nn&_) &_).
pose proof(YJ5 s l 8 _ v L Nn V)as ->.
by_dec(130+(25*(list_top+1)+push_fee));[fee|intros v2 V2 _].
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YJ5 _ l 0 data v2 L1 D0 V2)as ->.
by_dec(120+(25*(list_top+1)+push_fee));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l/\Ya y(strlit "p")data/\walk_inv n l y n).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact L|split;[reflexivity|]].
exists 0;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[apply N.add_0_r|split;[reflexivity|split;[reflexivity|exact E]]]. }
assert(My:mapped y)by exact M;pose proof(YYq s y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw&Py&I).
by_seq(60+25*(list_top+1))(40+push_fee);[lia| |].
- unfold YBK;refine(YWs _ _ _ _ _(charged_once(fun u m=>walk_inv n l u m/\Ya u(strlit "p")data)remove_guard YdzY 50 20 eq_refl _ n y(conj I Py))).
{ transitivity(60+25*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r;vm_compute;discriminate]. }
intros u m w((i&Eq&Ih&Nh&Eh) &Ph)Mu G Nz;split;[by_quote|].
split;[exact(upsert_skip_fee(dec_clock u)data i 40 Ih Ph Eh)|].
intros z r Run Rep;pose proof(YdzZ(dec_clock u)z data i 40 r Ih Ph Eh Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
+exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
+exists(m-1);split;[lia|split;[exists(i+1);split;[lia|]|]];unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;[split;[reflexivity|split;[exact Nh|exact Eh]]|exact Ph].
- intros q R Mq _;destruct I as(i&_&_&_&Ey).
pose proof(YF5 YBK eq_refl y q _(proj1 My)R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybf(strlit "l")YBK eq_refl _ _ _ R Logic.I);exact Lw).
assert(Wq:Ya q(strlit "esz")(n2w 40))by(unfold Ya;rewrite(Ybf(strlit "esz")YBK eq_refl _ _ _ R Logic.I);exact Ey).
pose proof(YYq y q l n Mem Ly)as Lq2;clear - Mq Lq Wq Lq2.
unfold Ydzb;by_bind push_fee 25;[fee| |intros;by_quote].
intros body ls rt En;pose proof(YxX q "lst_push" _ body ls rt _ Mq En ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l/\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w 40)).
{ destruct En as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq,Wq;rewrite Lq,Wq in A;injection A as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;split;reflexivity. }
exact(push_calm(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(YYq q _ l n eq_refl Lq2)).
Qed.
End QdoA.
Module QdoB.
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
Import QN QT QU Qa6 QlW QQ Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QQ QYM.
Import list.
Import QwM.
Import QN QT QU Qbb QfC Qab QaP QQ QJ QYM Qeg.
Import panSem.
Import QfA QbJ QJ QaX QQ QaA QT QU QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import QQ QJ QN QT QU Qbs QaI QaX QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker.
Import alist.
Import QcK QjI Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat QQm Qau Qbs QN QT QJ QU QQ QaX QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbJ QU QaX.
Import QN1 Qb0z QQ QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QU QaA Qbs QhK QcYT QcYU QT QQ QaI QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QsD QpI Qsc Qpz QN3 QcfU QcfT QcfS QcfK QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT Q8L Qat Qpe Q0K QlO QhE Qjw QcU QcF Qfp Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 Qmi QiH Qjg QcZK QcY8.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI QT QU Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW QbsK.
Import QD2 QRs QbRT Qbr QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN Qbgf QbO Qt4 QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import QjI Qau QEc.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb QU.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QAZ QN QkH.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QT.
Import QU Qat QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI Qab QgA QfJ QmF Qa3 QpW Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qmo QSD.
Import FrameIterationWork Qa5 QaR QiH Qpg Qsg.
Import Qrc Qpz QhE QaA QbF Qa3 Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw.
Import BBCopy.
Import QpI Qpe Qh0 Qbr QsI Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QjI.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qdr Qab QaP QT QU QQ QJ QN QEx Qau Qiq Qat QaT QDo QtL QPI QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd QaI.
Import Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QJ QN QT QU QQ QbX QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK QaP QU QEx Qc4 Qke Qdr QqC QJ Qab QQ QN QT QaT QcvF QcvH QctR QGd Q63 Q2M Qau QdDw Qc3X Qp8 QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Q9R QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QaN QdDv QdDz QdE0 QdE4 QdDy QdES QdEo QdFk.
Import QdBm Qau.
Import QaR Qe3 QU QT QN QQ QdW Qgr QaA QJ QbY QaT Qau QcIx QcJ1 QdEo QcJb QRM.
Import QdDc QcJL QcJV QdIT QdKF QsF QdKJ QdKL.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC.
Import QN Qf1 QZh QY1 QjI.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8.
Import QqH SiteTracker QiQ.
Import QJ Qeg QwM Qab QaN QT QU.
Import QaP ProtectedGlobal.
Import QaT.
Import QZA QTP Qa7 Qau QQ Q26 Qata QdVU Qc6 QcL QEu QdVP QdVQ QdVR QdoA Qdo9 QdVX.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Definition add_hit:prog 64:=panLang.Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))).
Definition add_miss:prog 64:=Seq(panLang.Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")[Const(n2w 40);Const(n2w 2)]) (panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]).
Definition add_test:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))add_miss add_hit.
Definition add_store:prog 64:=Seq(panLang.Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))).
Definition add_list:prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]add_store.
Definition add_slot:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "slot")](Dec(strlit "l")One(Const(n2w 0))(Seq add_test add_list)).
Example add_body_exact:Yh guestFn_add_storage_write=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")] (Dec(strlit "t")One(panLang.Load One(Op asm.Add[Var Local(strlit "ad");Const(n2w 0)]))add_slot).
Proof. vm_compute;reflexivity. Qed.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Lemma ensure_takes:@takes F YIk(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YIk in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Yl7V k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply Yl51;[reflexivity|apply(Yl55 12);vm_compute;reflexivity|apply Yl4y;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YIk))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(Yl6x _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee:N:=ensure_fee+(get32+(500+upsert_fee)).
Theorem add_quick s rows heap R out acc addr key idx:Yfi X s0 s heap rows R out ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->Yp6 s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_add_storage_write)add_fee.
Proof.
intros Inv M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+upsert_fee));[fee| |].
{ intros body ls rt En.
destruct(Yl7C s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply YJp;vm_compute;reflexivity|].
lazymatch goal with|-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YNI s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(Yl7C s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YsC).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
assert(Fz:Yl s1=Yl z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+upsert_fee));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yl z=Yl en).
{ destruct(Ye85 en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yl entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yl fin)=room(Yl z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yl entry)=room(Yl en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r&Hr) &Fr);clear B Rm.
assert(F1:Yl s1=Yl s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yl s1));rewrite F1;exact Hh).
assert(I1:Yfi X s0 s1 heap rows R out)by(apply(Ypp X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yq r)))with(ValWord(Yq r)).
set(s2:=set_var(strlit "t")(ValWord(Yq r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yq r)32)by exact(YNI s1 s2 _ _ eq_refl eq_refl(Yl78 s1 heap r 32 M1 Row B32)).
assert(O2:Yp6 s2(Yq r)(fun l=>R l 24))by(change(Yp6 s1(Yq r)(fun l=>R l 24));refine(Y7Q s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeH3 s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yq r))by(unfold Ya,s2;apply YsC).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite YmM,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite YmM,Os1 by discriminate;exact I).
clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yq r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+upsert_fee);[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yl s3=Yl s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YsC).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite YmM by exact Nk;reflexivity).
clearbody s3;by_dec(230+upsert_fee);[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as<-.
lazymatch goal with|-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yl s4=Yl s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yl s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite YmM by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YsC).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+upsert_fee);[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(Yl6x _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
intros u Eu Mu Ru.
assert(Got:exists lw,R lw 24/\Yl u=Yl s4/\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w& -> &Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>vm_compute(bool_decide _)in Eu end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less&_);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_:bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as<-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YsC]]. }
destruct Got as(lw&Rl&Fu&Lu);clear Eu Ru.
unfold add_list;by_bind upsert_fee 100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(YxX u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data&used&slots&Form).
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-calm ?w _ _=>refine(upsert_calm w lw used Mu eq_refl eq_refl _)end.
refine(YYq s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
Eval vm_compute in add_fee.
End QdoB.
Module QdoC.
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
Import Parameters.
Import QN QT Qbb QfC Qae QaP Qar QZh.
Import alignment.
Import Qau Qa7 QG.
Import QN QT QQ Qae Qab Qf1 QiQ QJ QaP Qar QZh.
Import SourceSemantics.
Import extra.
Import QiQ.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8.
Import QdVU QtO SiteTracker.
Import QQ Qab QJ QN QT QayV QfA Qac.
Import list.
Import alist.
Import panSem.
Import QfA QbJ QG QJ QaX QQ QaA QT QN QdP QaR Qae Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import QG QQ QJ QN QT Qbs QaI QaX Qae Qac QaT QgU QbX Qab Qau Qfq Qa7 Qar QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP Qat QtL.
Import SiteTracker.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat Qar Qau Qbs QN QT QJ QG QQ QaX Qae Qac QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG QbJ QaX.
Import QN1 Qb0z QQ QaI Qfx Qac QJ Qab Qfp QN Qae Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QaA Qbs QhK QcYT QcYU QT QQ QaI Qac QJ Qab QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qar Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1 Qpc.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qae Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 QRs QbRT Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qar Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQb Q8M Qji QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK Qac.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau Qar.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 Qae QbRb Qac.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QN Qht QG.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QqA Qht QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI Qab Qac QgA QfJ QmF Qae Qa3 Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qsd Qht QoW Qmo QSD.
Import Qun.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QaA QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q8A.
Import QcHx QiG.
Import Qcpo Qsf.
Import Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QYx QY3.
Import QZk.
Import QZu QZJ Qac Qdr Qab QaP QT QQ QJ QN QEx Qau Qar Qiq Qat QG Qae QaT QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI.
Import Qrv Q9h QSE QbX QXm QPS QcqA Qtm.
Import QQ1 QcqF QG QJ QN QT QQ Qac QbX Qae QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK QaP QEx QbQ5 Qc4 Qke Qpc Qao1 Qdr QqC QJ Qab QQ QG QN QT Qac QaT QcvF QcvH QctR Qau Qae QdDw Qp8 QcqA QPS Qcq9 QcU QdE2 QcvA QdDg QdDh QdDi.
Import QiG QfA Qar ProtectedGlobal.
Import SiteTracker Qrv QXm.
Import QzZ Qtm QdDc QdE3 QaN QdDv QdDz QdE0 QdE4 QdE5 QdES QdEo QdFk.
Import QdFo QdBm Qpc Qau.
Import QaR Qe3 QT QN QQ QdW Qgr QAQ QaA QJ QbY QaT Qau QcIx QcJ1 QdEo QcJb Qae.
Import QdDc QdFo QcJL QcJV QdIT QdKF QsF QdKJ QdKL QfC.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QaA QbY QaR.
Import IRPreSettled.
Import Qo8.
Import SiteTracker QiQ.
Import QaN.
Import ProtectedGlobal.
Import QZA Qa7 Qau QN QT Qa6 QlW Qbb QqB Qab Qhi QaT.
Import Qar Qac QaP QQ Qae QJ Qeg QdVU QcL QayV QdZx QdVX Qdo9 QdoB QdVP QdVQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate source_work.
  Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Lemma index_at_entry y:mapped y ->YlEi y ->calm y(Yh guestFn_idx_start_storage)Yl7X.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct Ts as(RS&_).
pose proof RS as((h1&old&fresh&warm&H1&_&_&_&_&_&_&_&_&_&Old&Fresh&_& (Rdy&_) &_) &hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (_&ix&Name&Size& (Ready&_))) &_).
assert(h1=hp)as ->by(unfold Yn in H,H1;rewrite H in H1;injection H1 as ->;reflexivity).
refine(Yl7Y y hp ix buf M K Fit Name Ready Size _).
destruct(Pr hp old fresh ix H Old Fresh(fun r I=>proj1(Rdy r(List.in_or_app _ _ _(or_introl I))))Name Ready)as(_&_&Ap).
intros b k Seg;pose proof(Ap buf 64 b k(conj eq_refl eq_refl)Seg)as Q;unfold YU in*;tauto.
Qed.
Lemma remove_at_entry start z y:mapped start ->reached QG.entry_call start YbH z ->reached YbH z(Yh guestFn_remove_storage_write)y ->YlEi y ->calm y(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeMk start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&_&_&_&A&S&I&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
exact(remove_quick X origin y src hp R packet dir addr slot idx Before M Acc(Yl7G y hp dir _ _ M AS)(YeLH y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry start z y:mapped start ->reached QG.entry_call start YbH z ->reached YbH z(Yh guestFn_add_storage_write)y ->YlEi y ->calm y(Yh guestFn_add_storage_write)add_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeMe start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&nv&_&_&_&A&S&I&_).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
intros M' Hh;exact(add_quick X origin y src hp R packet dir addr slot idx Before M Hh Acc(Yl7G y hp dir _ _ M AS)(YeLH y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End QdoC.
Module QdoD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QaA.
Import string.
Import mlstring.
Import Ast.
Import QaA QT.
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
Import QaA QbQ FrameIterationWork QJ QbY.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcL Qwz.
Open Scope N_scope.
Import QbY QdKm QiW QHh QDX.
Open Scope N_scope.
Import Qka QdhW QdhV Qdbb.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Local Opaque evaluate Yi guestAst source_work.
  Definition stride_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YNO trial_text changed 300 p[])else None.
Definition rate_part(p:prog 64):option N:=paid_quote witness_rate(Yx3 YrE)(YaN YrE)(full_rate witness_rate)no_mark 60 p.
Definition row_quote(p:prog 64):option N:=smaller(rate_part p)(stride_quote p).
Definition row_open:list mlstring:=[strlit "idx_start_storage";strlit "add_storage_write";strlit "remove_storage_write";strlit "bal_ensure_account"].
Definition row_rows(f:mlstring):option N:=match full_rate witness_rate f with Some n=>Some n|None=>YaN YrE f end.
Local Opaque Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed Yh0.
Section Row.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Dec:Ya9 root start YSn.
Hypothesis Env:QfM.Ycu witness_rate root start(QfM.Ybu ws_layers).
Lemma stride_quote_ok p n:stride_quote p=Some n ->YbF witness_rate root start p n.
Proof.
unfold stride_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YNO _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Ys1 _ _ _ _ _ Fl),YdP;intros s r t k M E Nt W;destruct(Ykgg F)as(Nm&All).
exact(proj1(cost_sound(known(fst changed)(snd changed))_ 300 p s[]o(known_ok F(fst changed)(snd changed)Nm All)(YkgY F trial_text 300(fst changed)(snd changed)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma row_quote_ok p n:row_quote p=Some n ->YbF witness_rate root start p n.
Proof.
assert(A:forall m,rate_part p=Some m ->YbF witness_rate root start p m)by(intros m Q;exact(quoted root start witness_rate Dec _ p m(full_valid root start witness_rate(N.le_refl _)Env Dec)Q)).
pose proof(stride_quote_ok p)as B;unfold row_quote;destruct(rate_part p)as[x|],(stride_quote p)as[y|];cbn[smaller];intros[= <-];[|exact(A _ eq_refl)|exact(B _ eq_refl)].
destruct(N.min_spec x y)as[[_ ->]|[_ ->]];[exact(A _ eq_refl)|exact(B _ eq_refl)].
Qed.
Lemma row_rows_ok f ps body rt n:FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->YbF witness_rate root start body n.
Proof.
intros D Fl Q;unfold row_rows in Q;destruct(full_rate witness_rate f)as[m|]eqn:R;[injection Q as<-;exact(full_valid root start witness_rate(N.le_refl _)Env Dec f ps body rt m D R)|].
exact(Ys1 _ _ _ _ _ Fl(entry_env root start Dec f ps body rt n D Q)).
Qed.
End Row.
Eval vm_compute in List.map row_quote QdZw.YAX.
End QdoD.
Module QdoE.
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
Import QT QQ QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 Qes Qdd QJ Qe3 Qbq QhC QaR Qfz Qad Qo8 Qc6.
Import Classical.
Import QcL.
Open Scope N_scope.
Import Qad QDX.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QEu ProtectedGlobal QdVX QdVP.
Import Qjc Qdd Qbq Qfz Qes QdZx Qad.
Import alignment.
  Lemma YlXW(p:word 64):aligned 3 p ->w2n p mod 8=0.
Proof. intro Al;apply aligned_iff in Al;exact Al. Qed.
Definition YlXX:=List.app Ybk9(List.map strlit["htab_set";"htab_get";"htab_new";"lst_new";"lst_push";"lst_upsert_idx";"bal_ensure_account"]).
Definition YlXY:=List.fold_left YqS YlXX YM4.
Example add_checked:arena_check YlXY(Yh guestFn_add_storage_write)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlXZ {F}:@Y7g Yzy F(Yh guestFn_add_storage_write).
Proof.
refine(Yql _ Y6C _ _ _ add_checked).
exact(Ypf YqS(@Yta Yzy F) (@YDk Yzy Y6C F)YlXX YM4 YbkB).
Qed.
Lemma YlXa {F}(s:state 64 F):has_heap s ->Yzy(globals s) ->exists m,room s=1+8*m.
Proof.
intros(low&hp&E&_&Le)(p&Ep&Al);rewrite E in Ep;injection Ep as<-.
assert(C:Yru(globals s)=w2n Yy-w2n hp).
{ unfold Yru;rewrite E;change((if w2n hp<=?w2n Yy then w2n Yy-w2n hp else 1+w2n Yy)=w2n Yy-w2n hp).
destruct(N.leb_spec(w2n hp)(w2n Yy));[reflexivity|lia]. }
unfold room;rewrite C.
pose proof(YlXW hp Al)as D.
exists((w2n Yy-w2n hp)/8);f_equal.
assert(X:w2n Yy=8*369098752)by(vm_compute;reflexivity);rewrite X in*.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate))as Y;rewrite D in Y.
replace(8*369098752-w2n hp)with(8*(369098752-w2n hp/8))by lia.
rewrite N.mul_comm,N.div_mul;lia.
Qed.
Theorem YlXb {F}(s t:state 64 F)r:mapped s ->has_heap s ->Yzy(globals s) ->evaluate(Yh guestFn_add_storage_write,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s.
Proof.
intros M H Al E S.
destruct(YeC(Yh guestFn_add_storage_write)s t r ltac:(vm_compute;reflexivity)M H E(YTe r S))as(Le&Ht).
assert(Ok:successful r)by(destruct r as[[]|];try discriminate S;exact I).
pose proof(YlXZ s t r M Al E Ok)as At.
destruct(YlXa s H Al)as(a&Ea),(YlXa t Ht At)as(b&Eb);rewrite Ea,Eb in*;lia.
Qed.
  Lemma YlXc {F}(y:state 64 F):YlEi y ->Yzy(globals y).
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&_).
destruct Ts as(RS&_);pose proof RS as((hp&old&fresh&warm&H&Al&_) &_);exact(ex_intro _ hp(conj H Al)).
Qed.
End QdoE.
Module QdoF.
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
Import Qgr QAQ QaR QbY.
Import Qc6 QJ QBV.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QcL Qka.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP QbY Qab.
Import Qka.
Import Qc6 QdW Qf5 QcL QJl Qn9 Qx8 Qdga Qq0 Qdgf.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbQ QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QaO QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QEU QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QaO QdW Qfc Qo8 QbQ QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA Qwh Qzn Qxd QbQ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP QAD Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA QyY Qht Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QAv QCf Qg1 Qfg QcU QoW Qsd QzS QN QFG QF7 QH0 QaI Qap QaA.
Import QJ FrameIterationWork.
Import QIQ QaR Qy7 Qgr Qa3 QG8 QIE QKb QkB Qki Qdu Qc6 QcL QJ1 QLh Qsk Qtw.
Import Qsk Qtw Qn9 Qka QI3 QNJ Qfg QOK QHh Qdga Qdgk.
Import Qdgf QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QbQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr.
Import Qdgo.
Import Q0L Q0S Q2B Q2K.
Import Qkr.
Import Qdga QnM Qnr QTw.
Import Qap QaA QbY QN QT QaR QfC QJ QdW Qii QnI QkB Qgr QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdgu.
Import Qn9 QdhA Qdgw.
Import Qdgv Qdgw QdgJ QWF.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr Qww QJ Qfc Qf5.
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
Import Qgr QAQ QaR QbY.
Import Qc6 QJ QBV.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QcL Qka.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP QbY Qab.
Import Qka.
Import Qc6 QdW Qf5 QcL QJl Qn9 Qx8 Qdga Qq0 Qdgf.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbQ QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QaO QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QEU QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QaO QdW Qfc Qo8 QbQ QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA Qwh Qzn Qxd QbQ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP QAD Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA QyY Qht Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QAv QCf Qg1 Qfg QcU QoW Qsd QzS QN QFG QF7 QH0 QaI Qap QaA.
Import QJ FrameIterationWork.
Import QIQ QaR Qy7 Qgr Qa3 QG8 QIE QKb QkB Qki Qdu Qc6 QcL QJ1 QLh Qsk Qtw.
Import Qsk Qtw Qn9 Qka QI3 QNJ Qfg QOK QHh Qdga Qdgk.
Import Qdgf QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QbQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr.
Import Qdgo.
Import Q0L Q0S Q2B Q2K.
Import Qkr.
Import Qdga QnM Qnr QTw.
Import Qap QaA QbY QN QT QaR QfC QJ QdW Qii QnI QkB Qgr QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdgu.
Import Qn9 QdhA Qdgw.
Import Qdgv Qdgw QdgJ QWF.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdgN Qdgx QdhQ QWF Qdc2 Qdgq QdhU.
Import Qka.
Import QdhW IRPreSettled.
  Local Abbreviation acctb:=(Yh guestFn_ws_get_account_optional).
Local Abbreviation rootb:=(Yh guestFn_ws_storage_root_of).
Local Abbreviation worldb:=(Yh guestFn_ws_get_storage).
Definition got_shape:shape:=match acctb with DecCall _ s _ _ _=>s|_=>One end.
Definition got_args:=match acctb with DecCall _ _ _ a _=>a|_=>[]end.
Definition got_test:=match acctb with DecCall _ _ _ _(Seq(panLang.If g _ _)_)=>g|_=>panLang.Const(n2w 0)end.
Definition got_rest:prog 64:=match acctb with DecCall _ _ _ _(Seq _(DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Definition got_none:prog 64:=panLang.If got_test(panLang.Return(panLang.Const(n2w 1)))panLang.Skip.
Definition got_made:prog 64:=DecCall(strlit "a")One(strlit "alloc") [panLang.Const(n2w 56)]got_rest.
Lemma acct_shape:acctb=DecCall(strlit "leaf")got_shape(strlit "ws_account_leaf")got_args(Seq got_none got_made).
Proof. vm_compute;reflexivity. Qed.
Definition root_args:=match rootb with DecCall _ _ _ a _=>a|_=>[]end.
Definition root_last:prog 64:=match rootb with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition root_none:prog 64:=panLang.If(Cmp asm.Equal(Var Local(strlit "a")) (panLang.Const(n2w 1))) (panLang.Return(Var Global(strlit "empty_trie_root")))panLang.Skip.
Lemma root_shape:rootb=DecCall(strlit "a")One(strlit "ws_get_account_optional")root_args(Seq root_none root_last).
Proof. vm_compute;reflexivity. Qed.
Definition read_args:=match worldb with DecCall _ _ _ a _=>a|_=>[]end.
Definition read_zero:exp 64:=match worldb with DecCall _ _ _ _(DecCall _ _ _ _(Seq(panLang.If _(panLang.Return e)_)_))=>e|_=>panLang.Const(n2w 0)end.
Definition read_last:prog 64:=match worldb with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition read_none:prog 64:=panLang.If(Cmp asm.NotEqual(Var Local(strlit "eq")) (panLang.Const(n2w 0))) (panLang.Return read_zero)panLang.Skip.
Definition read_same:list(exp 64):=[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)].
Definition read_mid:prog 64:=DecCall(strlit "eq")One(strlit "memeq")read_same(Seq read_none read_last).
Lemma read_shape:worldb=DecCall(strlit "root")One(strlit "ws_storage_root_of")read_args read_mid.
Proof. vm_compute;reflexivity. Qed.
Lemma heads:YF acctb<=20/\YF got_made<=20/\YF rootb<=20/\YF worldb<=20/\YF read_mid<=20.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Definition seeds:=(strlit "decode_account_from_leaf",QdZe.leaf_cost)::leaf_given.
Definition cheap_rows:=YFW seeds.
Lemma seeds_hold {F} root(start:state 64 F):List.Forall(Ya9 root start)seeds.
Proof.
constructor;[|exact(leaf_holds root start)].
refine(Yeq _ _ "decode_account_from_leaf" _ _ _(YdP _ _ _ _(QdZe.account_price(F:=F))));vm_compute;reflexivity.
Qed.
Lemma cheap_env {F} root(start:state 64 F):Yik root start(YaN cheap_rows).
Proof. exact(YPo root start seeds(seeds_hold root start)). Qed.
Definition fine(p:prog 64)(b:N):bool:=match Yx3 cheap_rows p with Some n=>andb(n<=?b)(QcL.floor_ok p)|None=>false end.
Definition cost_of(p:prog 64):N:=match Yx3 cheap_rows p with Some n=>n|None=>0 end.
Definition leaf_fee:N:=QdZU.leaf_steps.
Definition made_fee:N:=Eval vm_compute in cost_of got_rest.
Definition self_fee:N:=Eval vm_compute in match YaN cheap_rows(strlit "memeq")with Some n=>n|None=>0 end.
Print leaf_fee. Print made_fee. Print self_fee.
Lemma smalls:fine got_none 100=true/\fine root_none 100=true/\fine root_last 100=true/\fine read_none 100=true/\QcL.floor_ok leafb=true/\fine got_rest made_fee=true.
Proof. vm_cast_no_check(conj(eq_refl true)(conj(eq_refl true)(conj(eq_refl true)(conj(eq_refl true)(conj(eq_refl true)(eq_refl true)))))). Qed.
Lemma self_ok:YaN cheap_rows(strlit "memeq")=Some self_fee. Proof. vm_cast_no_check(eq_refl(Some self_fee)). Qed.
Lemma self_floor:QcL.floor_ok(Yh guestFn_memeq)=true. Proof. vm_compute;reflexivity. Qed.
Lemma acct_known:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(acctb,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma root_known:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(rootb,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma same_known:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma leaf_known:exists p sh,FLOOKUP Yi(strlit "ws_account_leaf")=Some(p,(leafb,sh)). Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst source_work Yx3 cheap_rows got_shape got_args got_test got_rest cheap_rows root_args root_last read_args read_zero read_last.
Section Read.
Context {F:Type}(C:N).
Implicit Types e s u:state 64 F.
Definition no_account(v:panSem.v 64) (_:fmap varname(panSem.v 64)):Prop:=v=ValWord(n2w 1).
Definition empty_root(v:panSem.v 64) (g:fmap varname(panSem.v 64)):Prop:=FLOOKUP g(strlit "empty_trie_root")=Some v.
Lemma fine_alive s p b:fine p b=true ->mapped s ->has_heap s ->YcR C s p b.
Proof.
intros Q M H.
unfold fine in Q;destruct(Yx3 cheap_rows p)as[n|]eqn:E;[|discriminate Q];apply andb_true_iff in Q as(Le&Fl);apply N.leb_le in Le.
refine(YjG C s p n b _ Le);refine(Yst C s p n Fl M H _).
pose proof(Y8g p s cheap_rows(cheap_env p s)p n E)as B.
intros r t k Ev Nt W;exact(B s r t k(reached_root _ _)M Ev Nt W).
Qed.
Local Opaque fine.
Lemma self_alive s:mapped s ->has_heap s ->YcR C s(Yh guestFn_memeq)self_fee.
Proof.
intros M H;refine(Yst C s _ _ self_floor M H _).
pose proof(cheap_env(Yh guestFn_memeq)s _ _ _ _ _ same_known self_ok)as B.
intros r t k Ev Nt W;exact(B s r t k(reached_root _ _)M Ev Nt W).
Qed.
Lemma acct_pays e G:made_fee+G<=C*56 ->mapped e ->has_heap e ->pays C no_account e acctb(300+leaf_fee)G.
Proof.
intros Gn M H;pose proof heads as(P1&P2&_);pose proof smalls as(Q1&_&_&_&Q5&Q6).
rewrite acct_shape in P1;rewrite acct_shape.
refine(pays_more C no_account e _ _ _ _ _(pays_bind C no_account e _ _ _ _ _ leaf_fee(1+(100+120))G M _ _)_(N.le_refl _));[| |lia].
- intros b ls rt En;pose proof leaf_known as(p1&s1&D);pose proof(Qhq.lookup_body e _ _ _ _ _ _ _ _(proj1 M)En D)as ->.
refine(Yst C(set_locals ls(dec_clock e))leafb leaf_fee Q5 M H _).
intros r t k Ev Nt W;exact(QdZU.YlEM F(set_locals ls(dec_clock e))r t k M Ev Nt W).
- intros en _ Me He;refine(pays_seq C no_account en _ _ _ _ _(fine_alive en got_none 100 Q1 Me He)_ _).
+intros v t Ev;destruct(guard_returns en _ _ v t Ev)as(V&_);injection V as<-;reflexivity.
+intros u Eu Hu;pose proof(YI _ _ _ _ Eu Me)as Mu;unfold got_made in P2|-*.
assert(W56:w2n(n2w 56:word 64)=56)by(vm_compute;reflexivity).
assert(Gw:made_fee+G<=C*w2n(n2w 56:word 64))by(rewrite W56;exact Gn).
refine(pays_more C no_account u _ _ _ _ _(alloc_pays C no_account u _ _ _ made_fee G Mu Hu(fun x _ Mx Hx=>fine_alive x _ _ Q6 Mx Hx)Gw)_(N.le_refl _));lia.
Qed.
Lemma root_pays e G:made_fee+G<=C*56 ->101<=G ->mapped e ->has_heap e ->pays C empty_root e rootb(500+leaf_fee) (G-101).
Proof.
intros Gn G1 M H;pose proof heads as(_&_&P1&_);pose proof smalls as(_&Q1&Q2&_).
rewrite root_shape in P1;rewrite root_shape.
refine(pays_more C empty_root e _ _ _ _ _(pays_call C no_account empty_root e _ _ _ _ _(300+leaf_fee)G(1+(100+100)) (1+(100+0)) (G-101)M _ _ _ _ _)_ _);[| | |lia|lia|lia|lia].
- intros b ls rt En;pose proof(Qhq.lookup_body e _ _ _ _ _ _ _ _(proj1 M)En acct_known)as ->.
exact(pays_called C _ _ _ _ _(acct_pays(set_locals ls(dec_clock e))G Gn M H)).
- intros en _ Me He;refine(Ykc C en _ _ _ _(fine_alive en root_none 100 Q1 Me He)_).
intros u Eu Hu;exact(fine_alive u root_last 100 Q2(YI _ _ _ _ Eu Me)Hu).
- intros en v _ Me He Lk Wv;unfold no_account in Wv;subst v.
refine(pays_seq C empty_root en _ _ _ _ _(fine_alive en root_none 100 Q1 Me He)_ _).
+intros v t Ev;destruct(guard_returns en _ _ v t Ev)as(V&Gl);unfold empty_root;rewrite Gl;exact V.
+intros u Eu _;exfalso;refine(guard_taken en _ _(n2w 1)u _ _ Eu).
*cbn[eval lookup_kvar];rewrite Lk;vm_compute;reflexivity.
*intro Bad;apply(f_equal w2n)in Bad;vm_compute in Bad;discriminate Bad.
Qed.
Definition says_one(v:panSem.v 64) (_:fmap varname(panSem.v 64)):Prop:=v=ValWord(n2w 1).
  Lemma empty_read s v:mapped s ->has_heap s ->FLOOKUP(locals s)(strlit "root")=Some v ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some v ->YcR C s read_mid(200+self_fee).
Proof.
intros M H Lr Lg;pose proof heads as(_&_&_&_&P1);pose proof smalls as(_&_&_&Q1&_).
assert(Args:extra.OPT_MMAP(eval s)read_same=Some[v;v;ValWord(n2w 32)]).
{ unfold read_same;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Lr,Lg;reflexivity. }
unfold read_mid in*.
refine(YjG C s _ _ _(sure_call C says_one s _ _ _ _ _ self_fee(1+(100+0))M _ _ _)_);[| | |lia].
- intros b ls rt En;pose proof(Qhq.lookup_body s _ _ _ _ _ _ _ _(proj1 M)En same_known)as ->.
exact(self_alive(set_locals ls(dec_clock s))M H).
- intros b ls rt w z En Ew;destruct(entered s _ _ b ls rt _ _ _ _(proj1 M)same_known Args En)as(-> & ->).
assert(Vw:exists x,v=ValWord x).
{ destruct En as(vs0&A0&L&_);rewrite Args in A0;injection A0 as<-;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite same_known in L.
destruct(andb _ _)eqn:Cc in L;[|discriminate L];apply andb_true_iff in Cc as(_&Shs);apply bool_decide_spec in Shs.
destruct v as[[x]|?|? ?];[exists x;reflexivity| |];exfalso;clear -Shs;inversion Shs;subst;match goal with X:_|-_=>cbn in X;discriminate X end. }
destruct Vw as(x& ->);refine(QEU.YkcH _ _ x w _ Ew);split;reflexivity.
- intros en w Step Me He Lk Wv;unfold says_one in Wv;subst w.
refine(Ykc C en _ _ _ _(fine_alive en read_none 100 Q1 Me He)_).
intros u Eu _;exfalso;refine(guard_taken en _ _(n2w 1)u _ _ Eu).
+cbn[eval lookup_kvar];rewrite Lk;vm_compute;reflexivity.
+intro Bad;apply(f_equal w2n)in Bad;vm_compute in Bad;discriminate Bad.
Qed.
Lemma paid_alive s p n:Yeh C s p n ->YcR C s p n.
Proof.
intros P r t k E Nt W A;destruct(P r t k E Nt W)as(X&Y).
assert(R:resumes r=true)by(destruct r as[[| | | |v|tg x|ev]|];first[reflexivity|discriminate A]).
unfold owed in X;rewrite R in X;exact(conj X(Y R)).
Qed.
Theorem read_alive root start m G T0:made_fee+G<=C*56 ->101<=G ->m+101<=T0+G ->200+self_fee<=T0 ->YbF C root start read_rest m ->forall s,reached root start YYG s ->mapped s ->has_heap s ->YcR C s YYG(800+leaf_fee+T0).
Proof.
intros Gn G1 G2 G3 Rest s Re M H;pose proof heads as(_&_&_&P1&_).
assert(Eb:YYG=DecCall(strlit "root")One(strlit "ws_storage_root_of")read_args read_mid)by exact read_shape.
assert(Er:read_rest=read_mid)by(vm_compute;reflexivity).
rewrite Eb in Re|-*;rewrite Er in Rest;rewrite read_shape in P1.
refine(YjG C s _ _ _(pays_done C(fun _ _=>True)s _ _ 0(pays_call C empty_root(fun _ _=>True)s _ _ _ _ _(500+leaf_fee) (G-101)m T0 0 M _ _ _ _ _))_);[| | |lia|lia|lia].
- intros b ls rt En;pose proof(Qhq.lookup_body s _ _ _ _ _ _ _ _(proj1 M)En root_known)as ->.
exact(pays_called C _ _ _ _ _(root_pays(set_locals ls(dec_clock s))G Gn G1 M H)).
- intros en Step Me He;exact(paid_alive en _ _(Rest en(reached_child _ _ _ _ _ _ Re Step)Me He)).
- intros en v _ Me He Lk Wv;refine(pays_alive C _ _ _ _ _(YjG C en _ _ _(empty_read en v Me He Lk Wv)G3) (fun _ _ _=>I)).
Qed.
End Read.
Lemma alive_settled {F} root(start:state 64 F)C1 C2 p n:(forall s,reached root start p s ->mapped s ->has_heap s ->YcR(C1+C2)s p n) ->settled root start C1 C2 p n.
Proof.
intros A s t r k Re M H E S W.
assert(Al:alive r=true)by(destruct r as[[| | | |v|tg x|ev]|];first[reflexivity|discriminate S]).
exact(A s Re M H r t k E ltac:(intros ->;discriminate S)W Al).
Qed.
  Definition rest_seeds:=[(strlit "trie_lookup",Q87.trie_lookup_price); (strlit "rlp_decode_fully",QdZa.decode_cost)].
Definition rest_map:=YFW rest_seeds.
Lemma rest_env {F} root(start:state 64 F):Yik root start(YaN rest_map).
Proof.
apply YPo. constructor.
- refine(Yeq root start "trie_lookup" _ _ _(YdP _ _ _ _(Q87.trie_lookup_work F)));vm_compute;reflexivity.
- constructor;[|constructor].
refine(Yeq root start "rlp_decode_fully" _ _ _(YdP _ _ _ _(QdZa.decode_price F)));vm_compute;reflexivity.
Qed.
End QdoF.
Module QdoG.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbQ QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdTe Qc6 Qka.
Import IRPreSettled Qda2.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ QbQ FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr Qc6 QcL Qwz QbY QdKm QDX.
Import Qka QdWn QzC QyV.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX QEu.
Import List.
Import QbQ.
Import Qda4 QdVX Qdo9 QdoB QdoC QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX QQ Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ QQ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QQ QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QQ QJ Qe7 QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QQ QN QbQ QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift Qka.
Import Qab QdPt QdQ4 QGR QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp QzC QyV.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdhV Qdbb QdhW QdoD Qka Qkr.
  Definition rest_quote:=QfM.paid_quote(YaN QdoF.rest_map)ws_layers read_rest.
Definition rest_fee:N:=Eval vm_compute in match rest_quote with Some m=>m|None=>0 end.
Definition read_extra:N:=Eval vm_compute in(QdoF.made_fee+rest_fee+101+55)/56-witness_rate.
Print read_extra.
Definition kept_part:N:=Eval vm_compute in(witness_rate+read_extra)*56-QdoF.made_fee.
Definition behind:N:=Eval vm_compute in N.max(200+QdoF.self_fee)(rest_fee+101-kept_part).
Definition world_fee:N:=Eval vm_compute in 800+QdoF.leaf_fee+behind.
Print rest_fee. Print kept_part. Print behind. Print world_fee.
Lemma rest_checked:rest_quote=Some rest_fee. Proof. vm_cast_no_check(eq_refl(Some rest_fee)). Qed.
Definition world_only(f:mlstring):option N:=if bool_decide(f=strlit "ws_get_storage")then Some world_fee else None.
Definition YlXd:=cquote read_extra row_quote[strlit "get_pre_tx_storage"]row_rows world_only 60(Yh guestFn_idx_start_storage).
Definition YlXe:N:=Eval vm_compute in match YlXd with Some n=>n|None=>0 end.
Definition YlXf:N:=Eval vm_compute in read_extra+(YlXe+31)/32.
Print YlXe. Print YlXf.
Eval vm_compute in stride_quote(Yh guestFn_add_storage_write).
Eval vm_compute in row_quote(Yh guestFn_remove_storage_write).
Lemma premises_fit:QdoF.made_fee+kept_part<=(witness_rate+read_extra)*56/\101<=kept_part/\rest_fee+101<=behind+kept_part/\200+QdoF.self_fee<=behind/\800+QdoF.leaf_fee+behind=world_fee.
Proof. vm_compute;repeat split;discriminate. Qed.
  Lemma settled_gap {F} root(start:state 64 F)C1 C2 E q n b d:settled root start C1 C2 q n ->n<=E*d -> (forall s t r,reached root start q s ->mapped s ->has_heap s ->evaluate(q,s)=(r,t) ->settles r=true ->room t=room s \/room t+d<=room s) -> (forall s,reached root start q s ->calm s q b) ->settled root start C1(C2+E)q b.
Proof.
intros P Le Gap Q s t r k Re M H Ev S W;destruct(P s t r k Re M H Ev S W)as(X&Ht);split;[|exact Ht].
destruct(Gap s t r Re M H Ev S)as[Eq|Lt].
- pose proof(Q s Re M H t r k Ev S ltac:(lia)W);rewrite Eq;lia.
- assert(Y:E*(room t+d)<=E*room s)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in Y;rewrite !N.mul_add_distr_r in*;lia.
Qed.
Local Opaque row_quote leaf_rows Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote rest_quote read_rest.
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->YbF witness_rate root start p n.
Hypothesis Rows:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->YbF witness_rate root start body n.
Hypothesis Rest:YbF witness_rate root start read_rest rest_fee.
Lemma world_settled:settled root start witness_rate read_extra YYG world_fee.
Proof.
apply QdoF.alive_settled;intros s Re M H;destruct premises_fit as(A1&A2&A3&A4&A5);rewrite<-A5.
refine(QdoF.read_alive(witness_rate+read_extra)root start rest_fee kept_part behind A1 A2 A3 A4 _ s Re M H).
intros u Ru Mu Hu;refine(YNC witness_rate(witness_rate+read_extra)u read_rest rest_fee _ _ Mu Hu(Rest u Ru Mu Hu));[vm_compute;discriminate|vm_compute;reflexivity].
Qed.
End Index.
End QdoG.
Module QdoH.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdTe.
Import IRPreSettled Qda2.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr QcL Qwz QbY QdKm QDX.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import Qda4 QdVX QdVV QdVY Qdo0 QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift.
Import Qab QdPt QdQ4 QdPs QdPu QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdoD.
Lemma YlXg {F} root(start:state 64 F)p n:stride_quote p=Some n ->YbF 0 root start p n.
Proof.
unfold stride_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YNO _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Ys1 _ _ _ _ _ Fl),YdP;intros s r t k M E Nt W;destruct(Ykgg F)as(Nm&All).
exact(proj1(cost_sound(known(fst changed)(snd changed))_ 300 p s[]o(known_ok F(fst changed)(snd changed)Nm All)(YkgY F trial_text 300(fst changed)(snd changed)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
End QdoH.
Module QdoI.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qap Qc4 QVQ QaR QaX Q5u QbX Qat Qax QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qbt QJ QN Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QN QbQ Qbu QbY.
Import extra.
Import list.
Import Qmg QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qbw Qax Qo8.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdTe Qka.
Import IRPreSettled Qda2.
Import words alignment.
Import Qbu Qap QT.
Import option.
Import QN QT.
Import Qap QbQ Qbu FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr QcL Qwz QbY QdKm QDX.
Import Qka QdWn QyV.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL Qbw QDX QEu.
Import List.
Import QbQ.
Import Qda4 QdVX Qdo9 QdoB QdoC QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qap Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat Qax QHG QaN QT QN QJ Qbt Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qbt QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT Qap QN QbQ Qbu QbY.
Import list.
Import Qmg QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qbw Qax Qo8.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift Qka.
Import Qab QdPt QdQ4 QGR QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp QyV.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdbb QdhW QdoD Qka Qkr.
Import QdoH QdoG QdVX Qzv.
  Definition read_extra:N:=350000000000.
Definition kept_part:N:=Eval vm_compute in(witness_rate+read_extra)*56-QdoF.made_fee.
Definition behind:N:=Eval vm_compute in N.max(200+QdoF.self_fee)(rest_fee+101-kept_part).
Definition world_fee:N:=Eval vm_compute in 800+QdoF.leaf_fee+behind.
Print rest_fee. Print kept_part. Print behind. Print world_fee.
Definition world_only(f:mlstring):option N:=if bool_decide(f=strlit "ws_get_storage")then Some world_fee else None.
Definition pre:=Yh guestFn_get_pre_tx_storage.
Definition pre_rows(f:mlstring):option N:=if bool_decide(f=strlit "htab_set")then Some QdVM.YL2 else row_rows f.
Definition pre_quote:=cquote read_extra row_quote[strlit "record_pre_state_read"]pre_rows world_only 60 pre.
Definition pre_price:=Eval vm_compute in match pre_quote with Some v=>v|None=>0 end.
Print pre_price.
Import QEu QarA Qax.
Definition rec_row(f:mlstring):option N:=if bool_decide(f=strlit "htab_set")then Some QdVM.YL2 else None.
Definition rec_quote:=squote 0 stride_quote[]rec_row 60(Ydzx true).
Definition fields_price:=Eval vm_compute in match rec_quote with Some v=>v|None=>0 end.
Print fields_price.
Lemma pre_ok:pre_quote=Some pre_price. Proof. vm_cast_no_check(eq_refl(Some pre_price)). Qed.
Lemma rec_ok:rec_quote=Some fields_price. Proof. vm_cast_no_check(eq_refl(Some fields_price)). Qed.
Definition rec_price:=Eval vm_compute in YF(YhT true)+(84+fields_price).
Print rec_price.
Local Opaque stride_quote squote.
Lemma rec_flat {F} root(start:state 64 F):settled root start 0 0(YhT true)rec_price.
Proof.
change rec_price with(YF(YhT true)+(84+fields_price)).
unfold YhT.
refine(Yl6q root start 0 0 _ _ _ _ _ 84 fields_price _ _).
{ intros s body ls rt z v j Re M H En B W;pose proof En as(vs&Args&L&_);rewrite(proj1 M)in L.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex L)as(w0& -> &Lw).
pose proof(YxX s "alloc" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
split.
- rewrite !N.add_0_r.
assert(A:@Yb9 F YF(Yh guestFn_alloc)84).
{ refine(YamU _ _ _ _ _ Yex _);vm_compute;reflexivity. }
exact(A(set_locals ls(dec_clock s))_ _ _ M B ltac:(discriminate)W).
- exact(proj2(Y87(set_locals ls(dec_clock s))z w0 v M H(proj1 Lw)B)). }
refine(Yl6v root start 0 0 stride_quote[] (YlXg root start)rec_row _ 60(Ydzx true)fields_price rec_ok).
intros f ps body rt n Lookup Fl R.
unfold rec_row in R;destruct(bool_decide _)eqn:B;[|discriminate].
apply bool_decide_spec in B;subst f;injection R as<-.
assert(J:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_set"))=Some(Yh guestFn_htab_set))by(vm_compute;reflexivity).
rewrite Lookup in J;injection J as ->.
exact(Ys1 0 _ _ _ _ Fl(YdP _ _ _ _(QdVM.YVW F))).
Qed.
Lemma premises_fit:QdoF.made_fee+kept_part<=(witness_rate+read_extra)*56/\101<=kept_part/\rest_fee+101<=behind+kept_part/\200+QdoF.self_fee<=behind/\800+QdoF.leaf_fee+behind=world_fee.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque row_quote leaf_rows Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote rest_quote read_rest.
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->YbF witness_rate root start p n.
Hypothesis Rows:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->YbF witness_rate root start body n.
Hypothesis Rest:YbF witness_rate root start read_rest rest_fee.
Lemma world_settled:settled root start witness_rate read_extra YYG world_fee.
Proof.
apply QdoF.alive_settled;intros s Re M H;destruct premises_fit as(A1&A2&A3&A4&A5);rewrite<-A5.
refine(QdoF.read_alive(witness_rate+read_extra)root start rest_fee kept_part behind A1 A2 A3 A4 _ s Re M H).
intros u Ru Mu Hu;refine(YNC witness_rate(witness_rate+read_extra)u read_rest rest_fee _ _ Mu Hu(Rest u Ru Mu Hu));[vm_compute;discriminate|vm_compute;reflexivity].
Qed.
Lemma pre_low:settled root start witness_rate read_extra pre pre_price.
Proof.
refine(Yl77 root start witness_rate read_extra row_quote[strlit "record_pre_state_read"]Quote pre_rows _ world_only _ 60 _ _ pre_ok).
{ intros f ps body rt n D Fl;unfold pre_rows.
destruct(bool_decide(f=strlit "htab_set"))eqn:B;[apply bool_decide_spec in B;subst f|exact(Rows _ _ _ _ _ D Fl)].
intros[= <-];apply Ys1;[exact Fl|].
assert(J:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_set"))=Some(Yh guestFn_htab_set))by(vm_compute;reflexivity).
rewrite D in J;injection J as ->;exact(YdP _ _ _ _(QdVM.YVW F)). }
intros f ps body rt n L Sp;unfold world_only in Sp;destruct(bool_decide _)eqn:E;[|discriminate Sp];apply bool_decide_spec in E;subst f;injection Sp as<-.
assert(D:coded(strlit "ws_get_storage")=Some YYG)by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D;injection D as ->;exact world_settled.
Qed.
End Index.
End QdoI.
Module QdoJ.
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
Import QT Qap QQ QN QbY QaA.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL.
Open Scope N_scope.
Import QDX QEu.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import IRPreSettled.
  Lemma YlXh {F:Type}(root:prog 64)(start:state 64 F)(C1 C2:N)key sh f args q a b d:returned root start C1 C2 f args a ->settled root start 0 0 q b -> @takes F q d ->a+b<=(C1+C2)*d ->settled root start C1 C2(DecCall key sh f args q) (YF(DecCall key sh f args q)).
Proof.
intros P Q T Fit s t r k Re M H E S W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Edge.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct o as[[]|];try(injection E as<- <-;discriminate S);cbn beta iota in W.
destruct(P s body ls rt z _ j Edge M H En B J)as(X&Y).
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate S].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;destruct(Q entry y o2 h(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))(YI _ _ _ _ B M)Y Qe S Hw)as(X2&Y2);destruct(T entry y o2(YI _ _ _ _ B M)Y Qe S)as(Gap&_);change(room entry)with(room z)in Gap end.
assert(Fund:(C1+C2)*room y+(C1+C2)*d<=(C1+C2)*room z)by(rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact Gap).
injection W as<-;split;[lazymatch goal with|-_+_*room ?w<=_=>change(room w)with(room y)end;lia|exact Y2].
Qed.
End QdoJ.
Module QdoK.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qap Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdTe Qka.
Import IRPreSettled Qda2.
Import words alignment.
Import Qap QT.
Import option.
Import QN QT.
Import Qap FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr QcL Qwz QbY QDX.
Import Qka QdWn QyV.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX QEu.
Import List.
Import Qda4 QdVX Qdo9 QdoB QdoC QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qap Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT Qap QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift Qka.
Import Qab QdPt QdQ4 QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp QyV.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdaC Qdbb QdhW QdoD Qka Qkr.
Import QdoH QdoG QdVX QKI QdoI QdoJ.
Local Opaque row_quote stride_quote cquote squote Yi.
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->YbF witness_rate root start p n.
Hypothesis Rows:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->YbF witness_rate root start body n.
Hypothesis Rest:YbF witness_rate root start read_rest rest_fee.
Lemma bind_cost:settled root start witness_rate read_extra(Yrd true) (YF(Yrd true)).
Proof.
unfold Yrd.
refine(YlXh _ _ _ _ _ _ _ _ _ pre_price rec_price 32 _ _ _ _).
- apply Yl6o;intros ps body rt D.
assert(C:coded(Ye4o true)=Some pre)by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ D)in C;injection C as ->.
exact(pre_low root start Quote Rows Rest).
- exact(rec_flat root start).
- change 32 with(w2n(n2w 32:word 64)+0);apply Yl7V;vm_compute;reflexivity.
- vm_compute;discriminate.
Qed.
Definition small_piece p:=squote read_extra row_quote[]row_rows 10 p.
Definition amount p:=match small_piece p with Some m=>m|None=>0 end.
Lemma piece p:small_piece p=Some(amount p) ->settled root start witness_rate read_extra p(amount p).
Proof. intro H;unfold small_piece in H;exact(Yl6v root start witness_rate read_extra row_quote[]Quote row_rows Rows 10 _ _ H). Qed.
Lemma raise_price C D p a b:settled root start C D p a ->a<=b ->settled root start C D p b.
Proof. intros P L u v r k R M H E S W;destruct(P u v r k R M H E S W);split;[lia|assumption]. Qed.
Lemma low_index:settled root start witness_rate read_extra(Yh guestFn_idx_start_storage)1600000000000.
Proof.
eapply raise_price.
- apply Yl6l.
do 3(eapply Yl6m;[apply piece;vm_compute;reflexivity|]).
eapply Yl6q.
+apply Yl6o;intros ps body rt D.
assert(C:coded(strlit "htab_get")=Some(Yh guestFn_htab_get))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ D)in C;injection C as ->.
apply piece;vm_compute;reflexivity.
+eapply Yl6m;[apply piece;vm_compute;reflexivity|exact bind_cost].
- vm_compute;discriminate.
Qed.
Theorem index_at_rate b:(forall s,reached root start(Yh guestFn_idx_start_storage)s ->calm s(Yh guestFn_idx_start_storage)b) ->settled root start witness_rate 400000000000(Yh guestFn_idx_start_storage)b.
Proof.
intro Calm;refine(settled_gap root start witness_rate read_extra 50000000000 _ _ b 32 low_index _ _ Calm).
- vm_compute;discriminate.
- intros s t r _ M H E S;exact(YlF2 s t r M H E S).
Qed.
End Index.
End QdoK.
Module QdoL.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdTe.
Import IRPreSettled Qda2.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr QcL Qwz QbY QDX.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import Qda4 QdVX Qdo9 QdoB QdoC QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift.
Import Qab QdPt QdQ4 QdPs QdPu QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdoD QdoE Qjc Qkr.
Import QdVY QdoH QdoG QdVP.
Import ProtectedGlobal.
Definition setter_row(f:mlstring):option N:=if bool_decide(f=strlit "htab_set")then Some QdVM.YL2 else None.
Definition staged p:=squote 1000000000000 stride_quote[strlit "bal_ensure_account"]setter_row 60 p.
Definition insertion:=Yh guestFn_add_storage_write.
Definition total:=Eval vm_compute in match staged insertion with Some m=>m|None=>0 end.
Lemma staged_ok:staged insertion=Some total.
Proof. vm_cast_no_check(eq_refl(Some total)). Qed.
Local Opaque stride_quote squote insertion.
Lemma insertion_settled {F} root(start:state 64 F):settled root start 0 1000000000000 insertion total.
Proof.
pose proof staged_ok as Price;unfold staged in Price.
refine(Yl6v root start 0 1000000000000 stride_quote[strlit "bal_ensure_account"] (YlXg root start)setter_row _ 60 insertion total Price).
intros f ps body rt n Lookup Fl R.
unfold setter_row in R;destruct(bool_decide _)eqn:B;[|discriminate].
apply bool_decide_spec in B;subst f;injection R as<-.
assert(J:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_set"))=Some(Yh guestFn_htab_set))by(vm_compute;reflexivity).
rewrite Lookup in J;injection J as ->.
exact(Ys1 0 _ _ _ _ Fl(YdP _ _ _ _(QdVM.YVW F))).
Qed.
Lemma total_limit:total<=2000000000000*8.
Proof. vm_compute;discriminate. Qed.
  Lemma add_at_rate {F} root(start:state 64 F) (a b n:N):3000000000000<=a+b -> (forall s,reached root start insertion s ->Yzy(globals s)) -> (forall s,reached root start insertion s ->calm s insertion n) ->settled root start a b insertion n.
Proof.
intros Le Al Calm.
assert(K:total<=(a+b-1000000000000)*8)by(pose proof total_limit;lia).
pose proof(settled_gap root start 0 1000000000000 _ insertion total n 8(insertion_settled root start)K(fun s t r Re M H E S=>YlXb s t r M H(Al s Re)E S)Calm)as P.
unfold settled in*;replace(a+b)with(0+(1000000000000+(a+b-1000000000000)))by lia;exact P.
Qed.
End QdoL.
Module QdoM.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 QcN QcO Qgr QjT Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qac QJ QN QG Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QY QXZ QOy QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QiW QdPn QdPr QdPp QdZw Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL Qac QdPp QdTe Qc6 Qka.
Import IRPreSettled Qda2.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QY QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB QcN QcO Qgr Qc6 QcL Qwz QbY QdKm QiW QDX.
Import Qrb Qka QdWn QzC QyV.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX QEu.
Import List.
Import QbQ.
Import QdZw Qda4 QdVX QdVV QdVY Qdo0 QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qac Qc4 QY QG.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import Qac QbX QiG Qat QHG QaN QG QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QY QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau QG.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qac QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QY QXZ QOy QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qe7 QiW QfA QcN QcO Qgr QjT Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbQ QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL Qac QdPp QdPr.
Import QcN QcO Qgr QjT IRBackCapBuilderShift Qdq Qka.
Import Qab QdPt QdQ4 QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QcO QcN Qdq QdQ5 QdTg QdPp QzC QyV.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP Qda9 QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdhV Qdbb QdhW QdoD QdoE.
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl7X else if bool_decide(f=strlit "add_storage_write")then Some add_fee else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Yl7X) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=400000000000.
Lemma rest_paid {F} root(start:state 64 F):QfM.Ycu witness_rate root start(QfM.Ybu ws_layers) ->YbF witness_rate root start Qka.read_rest QdoG.rest_fee.
Proof. intro Env;exact(QfM.paid_quote_ok _ _ _ _ _ _ _(QdoF.rest_env root start)Env QdoG.rest_checked). Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yh0 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yh0 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque row_quote leaf_rows Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote Yh0.
Theorem system_build_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbH z ->settled YbH z witness_rate lean_extra Yh0 lean_price).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _ YlF1(Yae _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ya9 QG.entry_call(set_clock k s0)YSn).
{ intros ps p sh E;change(fst YSn)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjT.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(Yl77 YbH z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yh0 _ Q).
- intros p n Qp;exact(YiE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YiE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- pose proof(fun p n Qp=>YiE _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(fun f ps body rt n L Fl Qf=>YiE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf))as InnerRows.
pose proof(YiE _ _ _ _ _ _ _ Rz(rest_paid QG.entry_call(set_clock k s0)Env))as InnerRest.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YAX)by(left;reflexivity).
refine(QdoK.index_at_rate YbH z Inner InnerRows InnerRest _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YAX)by(right;left;reflexivity).
refine(QdoL.add_at_rate YbH z witness_rate lean_extra _(N.le_refl _) (fun y Ry=>YlXc y(Entries sys Root z At _ y I Ry))_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YAX)by(right;right;left;reflexivity).
refine(Qdo7.remove_at_rate YbH z witness_rate lean_extra _(N.le_refl _)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
Qed.
Print lean_price.
Print lean_price.
End QdoM.
Module QdoN.
Import Base.
Open Scope N_scope.
  Definition inner_limit a m:=(251658240-128*a-128*m)/144.
End QdoN.
Module QdoO.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qap Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QU QqC QaK Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH Q56 QdIl QdIm Q6e QdPN QiW QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qap QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QlF QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QaK QfA Q56 QcL QdPm QdPp QdTe QdPq.
Import QdWo IRPreSettled.
Import words alignment.
Import QU.
Import Qap QT.
Import option.
Import QN QT.
Import Qap FrameIterationWork QJ.
Import Qa5k QaN QU QdW Qfc Qii Qf5 QnI QdJL Qgr QcL Qwz QbY QiW QDX.
Import IRPreSettled QdWo QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import Qda4 QdVX Qdnr Qdnt Qdnu QdVP IRPreSettled.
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
Import QT QN QJ QbX Qap Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ QU Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QU QqC QJ QN Qau.
Import HostMemory.
Import QaK Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH Q56 QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QiW QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QU QT Qap QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QlF QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QaK QfA Q56 QcL QdPm QdPp QdPq QdPr.
Import Qgr IRBackCapBuilderShift.
Import Qab QdPt QdQ4 QdPs QdPu QdPq QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp QdWo.
Import QdXG IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdo4 Qdo2.
Import QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH Q56 QdIl QdPn QdIm.
Open Scope N_scope.
Import Qa7 QaK Q0x.
Open Scope N_scope.
Definition joint_at {F}(a:N)(low:N)(z:state 64 F):=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yao z tx 32 out/\Yao z out 24 c/\ w2n c<=1966078/\ forall st,reached YbH z Ygz st ->low<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yao st ptr 24 d/\128*a+128*w2n c+144*w2n d<=251658240.
Definition joint_counts {F}(a:N)(z:state 64 F):=joint_at a 0 z.
Definition YlXi a:=858993459200-436906*a.
Definition row_fixed:N:=YF YC8+(item_price+(1+(YF YeMH+(YF YeMI+Ykvd 0 0+YF(@panLang.Skip 64))+YF YeMJ))).
Definition tail_joint a e:N:=tail_cost 0 0 0+(YF outer_loop+row_fixed)*1966078+(YF YMV+e)*(YlXi a).
Lemma tail_joint_cost a e m c:m<=1966078 ->m*c<=YlXi a ->tail_cost e m c<=tail_joint a e.
Proof.
intros L Pr.
assert(Row:row_cost e c<=row_fixed+(YF YMV+e)*c).
{ unfold row_cost,row_fixed,Ykvd;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:tail_cost e m c=tail_cost 0 0 0+(YF outer_loop+row_cost e c)*m).
{ unfold tail_cost;generalize(YF outer_loop+row_cost e c)(YF outer_loop+row_cost 0 0);intros;lia. }
rewrite A;unfold tail_joint.
clear A;revert Row;generalize(tail_cost 0 0 0)(row_cost e c)row_fixed(YF YMV+e);intros base row fixed w Row.
generalize(YF outer_loop);intro o.
transitivity(base+(o+(fixed+w*c))*m).
- apply N.add_le_mono_l,N.mul_le_mono_r;lia.
- assert(X:(o+fixed)*m<=(o+fixed)*1966078)by(apply N.mul_le_mono_l;exact L).
assert(Y:w*(m*c)<=w*(YlXi a))by(apply N.mul_le_mono_l;exact Pr).
clear -X Y;replace((o+(fixed+w*c))*m)with((o+fixed)*m+w*(m*c))by ring;lia.
Qed.
Section Combined.
Context {F:Type}(C terminal:N).
Definition single_tail a e:N:=terminal+row_cost e 1747626+e*1966078+tail_joint a e.
End Combined.
Definition YlXj a:=single_tail economical_price a QdoM.lean_price.
End QdoO.
Module QdoP.
Import Base Classical.
Import words.
Import panSem.
Import QaL QdPp QdPo Qa7 Qad QZ Qau.
Open Scope N_scope.
Import ListNotations.
Lemma YlXk r q:Yau(YV q)r ->forall x y,List.In x(blocks r) ->List.In y(blocks q) ->beside x y.
Proof.
intros Apart x y I J;destruct(Ykvm r x I)as(b&n&Sb& ->);destruct(Ykvm q y J)as(e&m&Se& ->).
destruct(Apart e m b n Se Sb)as[L|L];[right|left];exact L.
Qed.
Lemma YlXl {F}(s:state 64 F)hp a:Ybj s hp a ->Yj s(Yq a)80=panSem.Word(n2w(Yc9(table_arrays_at a))) /\ Yc9(table_arrays_at a)<dimword 64.
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots& ((A&B&C) &_) &Header&_).
split;[exact(proj2(Header 80 _(or_intror(or_intror(or_introl eq_refl)))))|].
change(dimword 64)with 18446744073709551616.
change(w2n Qad.Yy)with 2952790016 in C;lia.
Qed.
Definition YlXm a:=64*Yc9(table_arrays_at a).
Theorem YlXn {F}(s u:state 64 F)hp h0 a r q:table_stride a=24 ->table_stride r=24 ->Ybj s hp a ->Ybj s hp r ->Ybj u h0 q ->Yav q=32 ->Yau(YV r)a ->Yau(YV q)a ->Yau(YV q)r ->exists c d,Yj s(Yq r)24=panSem.Word c/\memaddrs s(Yq r+n2w 24)%w/\Yj u(Yq q)24=panSem.Word d/\memaddrs u(Yq q+n2w 24)%w/\ YlXm a+128*w2n c+144*w2n d<=251658240.
Proof.
intros Wa Width A R Q W Ar Aq Rq.
destruct(Ykvn s hp a A)as(Pa&Ia&_).
destruct(Ykvn s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(Ykvn u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks a++blocks r++blocks q)).
{ apply Ykvo;[exact Pa|exact(Ykvo _ _ _ Pr Pq(YlXk r q Rq))|].
intros x y I J;destruct(List.in_app_or _ _ _ J)as[Jr|Jq].
- exact(YlXk a r Ar x y I Jr).
- exact(YlXk a q Aq x y I Jq). }
pose proof(Ykvl _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pairs(fun x I=>match List.in_app_or _ _ _ I with or_introl A=>Ia x A|or_intror B=>match List.in_app_or _ _ _ B with or_introl J=>Ir x J|or_intror J=>Iq x J end end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
rewrite Width,Wa in Sum;rewrite W in Wd.
pose proof(N.mul_le_mono_l _ _(Yc9(table_arrays_at q)+1)Wd)as Mq.
unfold YlXm;clear -Sum Mq Hc Hd;lia.
Qed.
End QdoP.
Module QdoQ.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import QaL Qa7 QaK QZ Qau.
Open Scope N_scope.
Import ListNotations.
Import QdoP Qa0 Qbh QaT QJU.
Lemma YlXo {F}(s:state 64 F)tx old rows warm:List.Forall2(YaU s tx)tx_rows rows ->List.NoDup(List.map Yq((old++rows)++warm)) ->exists a r,List.In a rows/\List.In r rows/\Yq a<>Yq r/\ Yao s tx 16(Yq a) /\table_stride a=24/\ Yao s tx 32(Yq r) /\table_stride r=24.
Proof.
intros R N;rewrite !List.map_app in N.
pose proof(proj2(YOm _ _(proj1(YOm _ _ N))))as ND.
clear N;unfold tx_rows in R.
inversion R as[|? s1 u t H1 T1];subst;clear R.
inversion T1 as[|? s2 a t2 H2 T2];subst;clear T1.
inversion T2 as[|? s3 v t3 H3 T3];subst;clear T2.
inversion T3 as[|? s4 r t4 H4 T4];subst;clear T3.
cbn[List.map]in ND;inversion ND as[|? ? _ D];subst;inversion D as[|? ? X _];subst.
destruct H2 as(Sa&_&Wa);destruct H4 as(Sr&_&Wr).
eexists;eexists;split;[shelve|split;[shelve|]].
split;[shelve|exact(conj Sa(conj Wa(conj Sr Wr)))].
Unshelve.
all:try solve[cbn[List.In];tauto].
intro E;apply X;right;left;symmetry;exact E.
Qed.
Definition charged {F}(s:state 64 F)n:=exists tx acc cap,FLOOKUP(globals s)(strlit "ts")=Some(panSem.Val(panSem.Word tx)) /\ Yj s tx 16=panSem.Word acc/\Yj s acc 80=panSem.Word cap/\2*n<=w2n cap.
Lemma YlXp {F}(s:state 64 F)hp a tx n:charged s n ->FLOOKUP(globals s)(strlit "ts")=Some(panSem.Val(panSem.Word tx)) ->Yao s tx 16(Yq a) ->Ybj s hp a ->128*n<=YlXm a.
Proof.
intros(tx' &acc&cap&T&Slot&Read&B)T' (_&Cell)Ready.
rewrite T' in T;injection T as<-;rewrite Cell in Slot;injection Slot as<-.
destruct(YlXl s hp a Ready)as(C&H);rewrite C in Read;injection Read as<-.
rewrite w2n_n2w,N.mod_small in B by exact H.
unfold YlXm;lia.
Qed.
End QdoQ.
Module QdoR.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qb6 Qe7 QbV QcN QcO Qgr Qu7 Qzn Qxd Q0x Qap Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp QcH Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QU QqC Qai QaK Qa7 QaP QcA Qab QbT Qw9 QiG QzE Qaf QZ QaN QQ QbO QJ QN QG Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QZz QrH QOk QPq QI2 QIC Qd0e QET QfA QaQ Qa0 QaT Qau QaL QdCC Qwh QdIa QdIb QCH Q56 QwX Qtr Qvp QdIl QdIm QX9 Q6e QdPN QiW QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qap QQ QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QiW QlF QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA Q56 QcL QdPm QdPp QdTe Qc6 QdPq.
Import QdWo IRPreSettled.
Import words alignment.
Import QU QQ.
Import QRM Qap QT.
Import option.
Import QN QT.
Import QQ Qap FrameIterationWork QY QJ.
Import Qa5k QaN QU QdW Qfc Qii Qf5 QnI QdJL QcN QcO Qgr Qx7 Qc6 QcL Qwz QbY QiW QDX.
Import IRPreSettled QdWo QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import Qda4 QdVX Qdnr Qdnt Qdnu QdVP IRPreSettled.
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
Import QT QN QJ QbX Qap QQ Qai Qc4 QY QG.
Import alignment.
Import QVQ QaR QaJ QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QaJ QbX QiG Qat QHG QaN QG QT QN QJ QQ QbT Qaf QU Qai Qof QUp QZ QaP QcH Qhi Qeg QcA Qhl Qj0 QY QBb QaI Qab Qah Qaw Qao Qfp.
Import finite_map alist.
Import QZ QT QU QqC QQ Qai Qaf QJ QN Qau QG.
Import HostMemory.
Import QaK Qa7 QaP Qab Qw9 QiG QzE Qaf QZ QaN QQ QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QZz QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaQ Qa0 QaT Qau QaL QdCC QMW Qwh QdIa QdIb QCH Q56 QwX Qtr Qvp QdIl QdIm QX9 QcU Qh6 Qai QbV QcA QbT Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw QcH Qb6 Qai Qe7 QaJ QbV QiW QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd QX9 Q0x QdJ6.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QiW QlF QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA Q56 QcL QdPm QdPp QdPq QcA QbT QdPr.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe.
Import Qab Qaf QdPt QdQ4 QGR QdPs QdPu QdPv QdPq QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qu7 Qxd QcO QcN Qfe Qdq QdQ5 QdTg QdPp QdWo.
Import QdXG IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdo4 Qdo6 Qdo2.
Import QiW QfA QaQ Qa0 QaT Qau QaL QdCC Qwh QdIa QdIb QCH Q56 QwX Qtr Qvp QdIl QdPn QdIm QX9.
Open Scope N_scope.
Import QMW Qa7 QaK QdPo Qu7 Q0x.
Open Scope N_scope.
  Theorem joint_entries {F}(s u:state 64 F)hp h0 r q:table_stride r=24 ->Ybj s hp r ->Ybj u h0 q ->Yav q=32 ->Yau(YV q)r ->exists c d,Yj s(Yq r)24=panSem.Word c/\memaddrs s(Yq r+n2w 24)%w/\Yj u(Yq q)24=panSem.Word d/\memaddrs u(Yq q+n2w 24)%w/\ 128*w2n c+144*w2n d<=251658240.
Proof.
intros Width R Q W Apart.
destruct(Ykvn s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(Ykvn u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q)).
{ apply Ykvo;[exact Pr|exact Pq|].
intros x y I J;destruct(Ykvm r x I)as(b&n&Sb& ->);destruct(Ykvm q y J)as(e&m&Se& ->).
destruct(Apart e m b n Se Sb)as[L|L];[right|left];exact L. }
pose proof(Ykvl _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pairs(fun x I=>match List.in_app_or _ _ _ I with or_introl A=>Ir x A|or_intror B=>Iq x B end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
set(cr:=Yc9(table_arrays_at r))in*;set(cq:=Yc9(table_arrays_at q))in*;rewrite W in Wd.
assert(Mr:(cr+1)*24<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;rewrite Width;lia).
assert(Mq:(cq+1)*32<=(cq+1)*table_stride q)by(apply N.mul_le_mono_l;exact Wd).
clear -Sum Mr Mq Hc Hd;lia.
Qed.
Lemma single_entries {F}(s:state 64 F)hp r:table_stride r=24 ->Ybj s hp r ->exists c,Yj s(Yq r)24=panSem.Word c/\memaddrs s(Yq r+n2w 24)%w/\w2n c<=1966078.
Proof.
intros Width R;destruct(Ykvn s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
exists c;split;[exact Cc|split;[exact Dc|]].
pose proof(Ykvl _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pr Ir)as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[total fold_right snd]in Sum.
set(cr:=Yc9(table_arrays_at r))in*.
assert(Mr:(cr+1)*24<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;rewrite Width;lia).
clear -Sum Mr Hc;lia.
Qed.
  Definition joint_at {F}(low:N)(z:state 64 F):=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yao z tx 32 out/\Yao z out 24 c/\ w2n c<=1966078/\ forall st,reached YbH z Ygz st ->low<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yao st ptr 24 d/\128*w2n c+144*w2n d<=251658240.
Definition joint_counts {F}(z:state 64 F):=joint_at 0 z.
Lemma joint_more {F}(c:N)(z:state 64 F):joint_at c(YdX c z) ->joint_counts z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Le|]]]].
intros st At _;exact(All(YdX c st)(Yju c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
Lemma joint_from_directory(initial z:S)bs tx msg fence first owns h0 outer sources low:mapped initial ->reached QG.entry_call initial YbH z ->YZ z bs tx msg fence first owns ->(forall p k,Ydd sources p k ->owns p k) ->YhW z tx h0 outer sources -> (forall st,reached YbH z Ygz st ->low<=clock st ->(exists X,YhC st h0 sources X) /\Yj4 z st tx) ->joint_at low z.
Proof.
intros M Root Tabs Cover Dir All.
pose proof Dir as(Ts&Slot&_).
pose proof Tabs as(hp&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&_) &_).
destruct(YAg _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_&Width).
change(Yao z tx 32(Yq r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&Away).
destruct(single_entries z hp r Width Rr)as(c&Cc&Dc&Le).
exists tx,(Yq r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
intros st At Late;destruct(All st At Late)as((X&Rows) &Snap).
destruct(YeMS YbH initial z st storage_outer_scan_scope(proj1 M)Root At)as(y&en&done_&a&ptr0&_&_&Item&_&Ptr&_).
destruct(YkNP en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkMl initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q&I&Ad&Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Apart:Yau(YV q)r)by(intros b n e k J Seg;exact(Away b n e k(Cover b n(ex_intro _ q(conj I(conj Wd J))))Seg)).
destruct(joint_entries z st hp h0 r q Width Rr Rq Wd Apart)as(c1&d&C1&_&Cn&Dd&Sum).
rewrite Cc in C1;injection C1 as<-;exists ptr,d;rewrite<-Ad in*.
split;[exact Ptr|split;[split;[exact Dd|exact Cn]|exact Sum]].
Qed.
Definition accounts_at {F}(b:state 64 F):=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yao b tx 16 acc/\Yao b acc 24 c/\w2n c<=1966078.
Lemma owned_accounts(b:S)bs tx msg fence first owns:YZ b bs tx msg fence first owns ->accounts_at b.
Proof.
intros(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(YAg _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_&Width).
change(Yao b tx 16(Yq r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(single_entries b hp r Width Rr)as(c&Cc&Dc&Le).
exists tx,(Yq r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|exact Le]]].
Qed.
Lemma accounts_clock {F}(c:N)(b:state 64 F):accounts_at(YdX c b) ->accounts_at b.
Proof. exact(fun H=>H). Qed.
Lemma accounts_frame {F}(b s:state 64 F):Yl s=Yl b ->accounts_at b ->accounts_at s.
Proof. intros E H;change(accounts_at(Yl s));rewrite E;exact H. Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbO start(lower+1).
Hypothesis Txs:Yfx start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem system_accounts sys0 inc(b:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YeH inc ->reached Yba inc Ybp b ->Yl b=Yl inc ->lower+1+1<=clock inc ->accounts_at b.
Proof.
intros Root Route Build Frame Time.
destruct(YkPR input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root Route)Time)as(sys&out&packet&bs&pl&rows&n&bo&arr&_&_&_& (tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)).
cbv zeta in Facts.
do 41(let H:=fresh in destruct Facts as[H Facts];clear H).
destruct(Facts b Build Frame)as(_&_&initialX&_&_&_&_&_&_&Input).
exact(owned_accounts b _ _ _ _ _ _(proj1 Input)).
Qed.
Theorem joint_outer sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YbH z ->lower+1+1<=clock z ->joint_at(lower+1+1)z.
Proof.
intros Root0 At Time.
pose proof(Yab _ _ _ D)as Base.
destruct(YkwH sys0 z(YJ _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(YkPR input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys Yba inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(joint_system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs&Cover) &All).
refine(joint_from_directory start z1 bs tx msg fence first owns h0 outer sources _ M(reached_trans _ _ _ _ _ _ Root0 At)Tabs Cover Dir _).
intros st R L;exact(All st R ltac:(lia)).
Qed.
End At.
Theorem joint_system_tables:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys -> (forall inc(b:S),reached sys_body sys YeH inc ->reached Yba inc Ybp b ->Yl b=Yl inc ->accounts_at b) /\ (forall z,reached sys_body sys YbH z ->joint_counts z)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+2)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds:YbO(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
split.
- intros inc b Route Build Frame.
exact(accounts_clock 2 b(system_accounts input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdX 2 sys)(YdX 2 inc)(YdX 2 b) (Yju 2 _ _ _ _ Root)(Yju 2 _ _ _ _ Route)(Yju 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros z At.
exact(joint_more 2 z(joint_outer input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdX 2 sys)(YdX 2 z) (Yju 2 _ _ _ _ Root)(Yju 2 _ _ _ _ At)(N.le_add_l _ _))).
Qed.
Definition joint_product:N:=858993459200.
Lemma joint_bound m c:128*m+144*c<=251658240 ->m*c<=joint_product.
Proof.
intro J;unfold joint_product.
assert(Sq:forall a b,4*(a*b)<=(a+b)*(a+b)).
{ intros a b;destruct(N.le_ge_cases a b)as[L|L];[replace b with(a+(b-a))by lia;generalize(b-a)|replace a with(b+(a-b))by lia;generalize(a-b)];intro d;ring_simplify;nia. }
pose proof(Sq(128*m)(144*c))as A;pose proof(N.mul_le_mono _ _ _ _ J J)as B.
replace(4*(128*m*(144*c)))with(73728*(m*c))in A by ring.
pose proof(N.le_trans _ _ _ A B)as D;clear -D;change(251658240*251658240)with 63331869759897600 in D;lia.
Qed.
  Definition row_fixed:N:=YF YC8+(item_price+(1+(YF YeMH+(YF YeMI+Ykvd 0 0+YF(@panLang.Skip 64))+YF YeMJ))).
Definition tail_joint e:N:=tail_cost 0 0 0+(YF outer_loop+row_fixed)*1966078+(YF YMV+e)*joint_product.
Lemma tail_joint_cost e m c:m<=1966078 ->128*m+144*c<=251658240 ->tail_cost e m c<=tail_joint e.
Proof.
intros L J;pose proof(joint_bound m c J)as Pr.
assert(Row:row_cost e c<=row_fixed+(YF YMV+e)*c).
{ unfold row_cost,row_fixed,Ykvd;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:tail_cost e m c=tail_cost 0 0 0+(YF outer_loop+row_cost e c)*m).
{ unfold tail_cost;generalize(YF outer_loop+row_cost e c)(YF outer_loop+row_cost 0 0);intros;lia. }
rewrite A;unfold tail_joint.
clear A;revert Row;generalize(tail_cost 0 0 0)(row_cost e c)row_fixed(YF YMV+e);intros base row fixed w Row.
generalize(YF outer_loop);intro o.
transitivity(base+(o+(fixed+w*c))*m).
- apply N.add_le_mono_l,N.mul_le_mono_r;lia.
- assert(X:(o+fixed)*m<=(o+fixed)*1966078)by(apply N.mul_le_mono_l;exact L).
assert(Y:w*(m*c)<=w*joint_product)by(apply N.mul_le_mono_l;exact Pr).
clear -X Y;replace((o+(fixed+w*c))*m)with((o+fixed)*m+w*(m*c))by ring;lia.
Qed.
Section Combined.
Context {F:Type}(C terminal:N).
Definition single_tail e:N:=terminal+row_cost e 1747626+e*1966078+tail_joint e.
End Combined.
Definition low_system_tail:N:=single_tail economical_price QdoM.lean_price.
Definition low_system_literal:N:=Eval vm_compute in Qdo6.counted_price 1966078 low_system_tail.
Section Systems.
  End Systems.
Print low_system_literal.
End QdoR.
Module QdoS.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qu7 Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC QaK Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QZz QrH QOk QPq QI2 QIC Qd0e QET QfA QaQ Qa0 QaT Qau QdCC Qwh QdIa QdIb QCH Q56 QwX Qtr Qvp QdIl QdIm QX9 Q6e QdPN QiW QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA Q56 QcL QdPp QdTe Qc6.
Import IRPreSettled.
Import words alignment.
Import QQ.
Import QRM QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr Qc6 QcL Qwz QbY QiW QDX.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import Qda4 QdVX Qdnr Qdnt Qdnu QdVP IRPreSettled.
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
Import QT QN QJ QbX QQ Qc4 QG.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QG QT QN QJ QQ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QQ QJ QN Qau QG.
Import HostMemory.
Import QaK Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QZz QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaQ Qa0 QaT Qau QdCC QMW Qwh QdIa QdIb QCH Q56 QwX Qtr Qvp QdIl QdIm QX9 QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ Qe7 QiW QfA Qgr Qu7 Qwh Qzn Qxd QX9 Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QQ QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA Q56 QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift.
Import Qab QdPt QdQ4 QGR QdPs QdPu QdPv QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qu7 Qxd QdQ5 QdTg QdPp.
Import QdXG IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QiW QfA QaQ Qa0 QaT Qau QdCC Qwh QdIa QdIb QCH Q56 QwX Qtr Qvp QdIl QdPn QdIm QX9.
Open Scope N_scope.
Import QMW Qa7 QaK Qu7 Q0x.
Open Scope N_scope.
Import lemmas.
Import QdoO QdoP QdoQ.
Lemma joint_from_directory(initial z:S)bs tx msg fence first owns h0 outer sources low n:charged z n ->mapped initial ->reached QG.entry_call initial YbH z ->YZ z bs tx msg fence first owns ->(forall p k,Ydd sources p k ->owns p k) ->YhW z tx h0 outer sources -> (forall st,reached YbH z Ygz st ->low<=clock st ->(exists X,YhC st h0 sources X) /\Yj4 z st tx) ->joint_at n low z.
Proof.
intros Charged M Root Tabs Cover Dir All.
pose proof Dir as(Ts&Slot&_).
pose proof Tabs as(hp&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&Sep) &ND&_).
destruct(YlXo z tx old fresh warm Fresh ND)as(a&r&Ia&Ir&Ne&Sa&Wa&Sr&Width).
assert(Each:forall x,List.In x fresh ->List.In x((old++fresh)++warm)).
{ intros x Ix;apply List.in_or_app;left;apply List.in_or_app;right;exact Ix. }
destruct(Rdy r(Each r Ir))as(Rr&Away).
destruct(Rdy a(Each a Ia))as(Ra&Clear).
pose proof(YlXp z hp a tx n Charged Ts Sa Ra)as Bound.
destruct(QdoR.single_entries z hp r Width Rr)as(c&Cc&Dc&Le).
exists tx,(Yq r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
intros st At Late;destruct(All st At Late)as((X&Rows) &Snap).
destruct(YeMS YbH initial z st storage_outer_scan_scope(proj1 M)Root At)as(y&en&done_&key0&ptr0&_&_&Item&_&Ptr&_).
destruct(YkNP en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkMl initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q&I&Ad&Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Apart:Yau(YV q)r)by(intros b len e k J Seg;exact(Away b len e k(Cover b len(ex_intro _ q(conj I(conj Wd J))))Seg)).
assert(Aq:Yau(YV q)a)by(intros b k e l J Seg;exact(Clear b k e l(Cover b k(ex_intro _ q(conj I(conj Wd J))))Seg)).
destruct(YlXn z st hp h0 a r q Wa Width Ra Rr Rq Wd(Sep a r(Each a Ia)(Each r Ir)Ne)Aq Apart)as(c1&d&C1&_&Cn&Dd&Sum).
rewrite Cc in C1;injection C1 as<-;exists ptr,d;rewrite<-Ad in*.
split;[exact Ptr|split;[split;[exact Dd|exact Cn]|clear -Bound Sum;lia]].
Qed.
Definition accounts_at {F}(b:state 64 F):=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yao b tx 16 acc/\Yao b acc 24 c/\w2n c<=1966078/\charged b(w2n c).
Lemma owned_accounts(b:S)bs tx msg fence first owns:YZ b bs tx msg fence first owns ->accounts_at b.
Proof.
intros(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(YAg _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_&Width).
change(Yao b tx 16(Yq r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(QdoR.single_entries b hp r Width Rr)as(c&Cc&Dc&Le).
exists tx,(Yq r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
destruct(Ykvn b hp r Rr)as(_&_&c1&Same&_&Count&_).
rewrite Cc in Same;injection Same as<-.
destruct(YlXl b hp r Rr)as(Read&Small).
exists tx,(Yq r), (n2w(Yc9(table_arrays_at r))).
split;[exact Ts|split;[exact(proj2 Sr)|split;[exact Read|]]].
rewrite w2n_n2w,N.mod_small by exact Small;exact Count.
Qed.
Lemma accounts_clock {F}(c:N)(b:state 64 F):accounts_at(YdX c b) ->accounts_at b.
Proof. exact(fun H=>H). Qed.
Lemma accounts_frame {F}(b s:state 64 F):Yl s=Yl b ->accounts_at b ->accounts_at s.
Proof. intros E H;change(accounts_at(Yl s));rewrite E;exact H. Qed.
Lemma joint_more {F}(a c:N)(z:state 64 F):joint_at a c(YdX c z) ->joint_counts a z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Le|]]]].
intros st At _;exact(All(YdX c st)(Yju c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
End QdoS.
Module QdoT.
Import QLt Qtf QCe QyE Qar.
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
Import QhU Qag Qaf QY QIg.
Import QVS QXX.
Import Qns Qdr QE3 Qtf.
Import Qb7 QcR Qb0 Qqx QeG QRy QCv Quu QcA QbT QXE QQy QNn Qm9 QA8 QcC QkZ QWD QVE QBi QrH Qk3 QAj QyE QXq QzN Qa7 Qcy QLt Qlz QL9 QUD QCe QaC Qew Qat QfA QT QbS Qan QgI QAg Qa9 Qno Qai QJ Qab QGZ QaQ QN Qar QG Qay QwL Qvp Qtr QwX QfD Qd2 QJo Qcv Qau QaT QU QYk Qbi QeY Q6V QUN QdV.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXg Qd2j Qd2w QcnT QcnS.
  Import QiW Qd37 QdIf QdIj Q6l.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdI(YdB arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya5 start ws ->YbD b msg ->Yl b=Yl en ->Ykj en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q) ->Ylv en dir ->Yaz en ws item ->YlD tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yoc en dir tx ->96<=w2n stop-w2n packet ->Yoe tailfin en tx packet ->YCS item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YcB,first_head)=(None,mid) ->reached Ybp b YbH mid ->let High:=YdI(YdB arr)item in Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Ygt pl bo a ->Yfd owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YOS arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,YnW b mid tx/\YhW mid tx h0 outer sources/\ YZ mid bs tx msg fence first(fun b n=>owns b n \/Ydd sources b n) /\ forall inner,reached YbH mid Ygz inner ->lower<=clock inner -> (exists X,YhC inner h0 sources X) /\Yj4 mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNE input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&_&SepMid&AccountFields&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Ydd sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(YnM tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)Ybp b _ _(YJ _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(Yd6 mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->YjT b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(Yjif bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Ydd sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(YnM tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcF tailfin h0(Yq r) (Yav r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:YZ mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YH8 mid bs tx msg fence first owns Q Src _ _).
- exact(YixG mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yet mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdF mid dir(YnN Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Yxo mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(YixF b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(Yixe b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources;split;[exact AccountFields|].
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcG start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(Yks input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YBU pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YBU pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yfd owns lo bs arr buf a).
{ intros a J;refine(Yixg bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybt=Some(ValWord buf)).
{ rewrite(proj2(Yaj _ _(proj1 builder_key_checks)Ybp b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya5 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya8 mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(YjjP mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply Yjic;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1&_&_&RowsI&_) &_) &_&Snap).
split;[exists X1;exact RowsI|exact Snap].
Qed.
End QdoT.
Module QdoU.
Import QTP Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu QuS QIg QfD Q9G QOy QOk Qpl QuX QcnT QcnU QMq Qsf QXg QLt Qtf.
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
Import Qag QCx.
Import QVS QXX.
Import Qdr QE3.
Import Qb7 Qb0 Qqx QRy QXE QQy QNn Qm9 QA8 QkZ QWD QVE QBi QrH Qk3 QAj QXq Qa7.
Import QL9 QUD.
Import Qat QXf QfA Qan QJv QgI Qai QGZ QaQ QG Qvp Qtr QwX Qau QaT Qae QYk QN QT Qaf QJ QaP QcA QbT Qao QY Qab Qeg QTP Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu QuS QIg QfD Q9G QOy QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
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
Import Qb7 Qat QfA QT Qan QJv QgI Qai QJ Qb0 Qab Qqx QrH QQy QA8 QGZ QRy QNn QBi Qk3 QN Qau QG QAj Qvp Qtr QwX QcA QbT Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr.
Import QE3 QVS QUD QXX QXf QaT QUE Qtm Qh6 QrH Qag Qaf QY Qab Qae Qau Qk3 QPq QI2 Qcon Qd0e QYk QNn QET QaQ Q6e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qvp Qtr QwX QiW QfA QdIk QnX Qcnl QdJ0 QcA.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdPp Q6l QdoT.
Theorem joint_system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys Yba en ->reached Yba en Ybp b ->Yl b=Yl en ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YcB,first_head)=(None,z) ->lower<=clock z ->reached Ybp b YbH z ->YkPO start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\YnW b z tx/\YhW z tx h0 outer sources/\ (exists owns,YZ z bs tx msg fence first owns/\ (forall p k,Ydd sources p k ->owns p k)) /\ forall inner,reached YbH z Ygz inner ->lower<=clock inner -> (exists X,YhC inner h0 sources X) /\Yj4 z inner tx.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya5 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbG b msg).
{ pose proof(YwI en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YB4 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnM b _ r p k R Piece);lia. }
pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdF b dir(YnN Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Yxo b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YT0 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(Y0q sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Fields0&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split.
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tsb&_);exact Tsb. }
split;[exact Fields0|];split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End QdoU.
Module QdoV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf Qbg QfA QZ4 QaV Qab QdIa QdIm QbT QcA QdJ5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdPs QdQ4 QdPr QdIm QfA QZ4.
Lemma top_from_call {F}(inc st:state 64 F):code inc=Yi ->reached Yba inc YjU st ->exists b,reached Yba inc Ybp b/\Yl b=Yl inc/\Yl st=Yl b/\reached Ybp b YjU st.
Proof.
intros Ci Path;destruct top_site_marks as(N1&N2&_).
destruct(YNi _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YjU=Yba)in E;rewrite<-E in N1;rewrite top_marked in N1;discriminate N1. }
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
2:{ exfalso;exact(no_top t st q(Ykw0 _ _ _ Cb Et)Xq Later). }
destruct(YNi _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YjU=Ybp)in E;rewrite<-E in N2;rewrite top_marked in N2;discriminate N2. }
assert(E2:body2=YjU).
{ unfold lookup_code in L2;rewrite Cb,Yfk8 in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
subst body2;exists b;split;[exact Build|split;[reflexivity|]].
rewrite(Ykw1(set_locals ls2(dec_clock b))st Cb In4);split;[reflexivity|].
eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]].
Qed.
Theorem system_builder_origin {F}(sys st:state 64 F):code sys=Yi ->reached sys_body sys YjU st ->exists inc b,reached sys_body sys YeH inc/\reached Yba inc Ybp b/\Yl b=Yl inc/\Yl st=Yl b/\reached Ybp b YjU st.
Proof.
intros C R;destruct top_sys_cut as(Closed&Root&Bad&Only).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YeH)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YJ _ _ C _ _ Seen)as Ci.
destruct top_sys_tail as(q&Eq&Xq);pose proof(proj2(proj2 top_site_marks))as N3.
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[In1b|(t&Et&Later)]].
{ exfalso;pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q(Ykw0 _ _ _ Ci Et)Xq Later). }
destruct(top_from_call inc st Ci In1b)as(b&A);exists inc,b;exact(conj Seen A).
Qed.
Local Ltac Yit H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in destruct(YkMb _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YlXq {F}(b s st:state 64 F):code s=Yi ->Yl s=Yl b ->reached Ybp b YjU s ->reached YjU s YbH st ->exists first,reached Ybp b(While outer_guard YcB)first/\Yl first=Yl b/\ evaluate(While outer_guard YcB,first)=(None,st) /\reached Ybp b YbH st.
Proof.
intros Cb Frame Enter2 In4.
change(reached Ybp b(Yh guestFn_update_builder_from_tx)s)in Enter2.
change(reached(Yh guestFn_update_builder_from_tx)s YbH st)in In4.
destruct tail_loop_split as(g1&g2&g3&Sb);rewrite Sb in In4,Enter2.
Yit In4 Enter2. Yit In4 Enter2. Yit In4 Enter2. Yit In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yl first=Yl b)by exact Frame.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(Ykvt _ _ _ Cf tail_loop_scope In5). }
rewrite(Ykvu z st(Ykvs _ _ _ Cf Ez)In5).
exists first;split;[exact AtLoop|split;[exact Fc|split;[exact Ez|]]].
exact(reached_child _ _ _ _ _ _ Enter2(seq_right_run _ _ _ _ Ez)).
Qed.
End QdoV.
Module QdoW.
Import Base Classical.
Import words.
Import panSem.
Import QaL QdPp QdPo Qa7 QZ Qau.
Open Scope N_scope.
Import ListNotations.
Import QdoP Qar QqH.
  Definition YlXr(X:word 64->N->Prop) (x:N*N):=forall a:word 64,fst x<=w2n a ->w2n a+8<=fst x+snd x ->exists b n,X b n/\YA b n a.
Lemma YlXs X hp rows R(x:N*N)b n:YeKg X hp rows R ->R b n ->0<n ->8<=snd x ->fst x+snd x<=2952790016 ->YlXr X x ->beside(w2n b,n)x.
Proof.
intros Sep Own Len Wide End Cover.
set(p:=N.min(N.max(fst x)(w2n b)) (fst x+snd x-8)).
assert(Addr:w2n(n2w p:word 64)=p).
{ rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;unfold p;lia. }
destruct(Cover(n2w p)ltac:(rewrite Addr;unfold p;lia)ltac:(rewrite Addr;unfold p;lia))as(c&m&Xc&L&H).
destruct(Sep c m Xc)as(_&_&_&Off&_).
specialize(Off b n Own);unfold beside;cbn[fst snd];unfold YU in Off;rewrite Addr in L,H;unfold p in*;lia.
Qed.
Theorem YlXt {F}(s u:state 64 F)hp h0 a r q(b:word 64)n:2701131776<=w2n b ->0<n ->w2n b+n<=2952790016 -> (forall x,List.In x(blocks a++blocks r++blocks q) ->beside(w2n b,n)x) ->table_stride a=24 ->table_stride r=24 ->Ybj s hp a ->Ybj s hp r ->Ybj u h0 q ->Yav q=32 ->Yau(YV r)a ->Yau(YV q)a ->Yau(YV q)r ->exists c d,Yj s(Yq r)24=panSem.Word c/\memaddrs s(Yq r+n2w 24)%w/\Yj u(Yq q)24=panSem.Word d/\memaddrs u(Yq q+n2w 24)%w/\ YlXm a+128*w2n c+144*w2n d+n<=251658240.
Proof.
intros Start Pos End Apart Wa Width A R Q W Ar Aq Rq.
destruct(Ykvn s hp a A)as(Pa&Ia&_).
destruct(Ykvn s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(Ykvn u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks a++blocks r++blocks q)).
{ apply Ykvo;[exact Pa|exact(Ykvo _ _ _ Pr Pq(YlXk r q Rq))|].
intros x y I J;destruct(List.in_app_or _ _ _ J)as[Jr|Jq].
- exact(YlXk a r Ar x y I Jr).
- exact(YlXk a q Aq x y I Jq). }
assert(All:List.ForallOrdPairs beside([(w2n b,n)]++blocks a++blocks r++blocks q)).
{ apply Ykvo;[repeat constructor;intros ? H;inversion H|exact Pairs|].
intros x y[<-|[]]In;exact(Apart y In). }
assert(Bounds:forall x,List.In x([(w2n b,n)]++blocks a++blocks r++blocks q) ->0<snd x/\2701131776<=fst x/\fst x+snd x<=2952790016).
{ intros x[<-|J];[exact(conj Pos(conj Start End))|].
cbn[app]in J;destruct(List.in_app_or _ _ _ J)as[H|H];[exact(Ia x H)|].
destruct(List.in_app_or _ _ _ H)as[K|K];[exact(Ir x K)|exact(Iq x K)]. }
pose proof(Ykvl _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)All Bounds)as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
rewrite Width,Wa in Sum;rewrite W in Wd.
pose proof(N.mul_le_mono_l _ _(Yc9(table_arrays_at q)+1)Wd)as Mq.
unfold YlXm;clear -Sum Mq Hc Hd;lia.
Qed.
End QdoW.
Module QdoX.
Import Base Classical.
Import words.
Import panSem.
Import QaL QdPp QdPo Qa7 Qad QZ Qau.
Open Scope N_scope.
Import ListNotations.
Import QdoP QqH.
Import SourceSemantics.
Import QdoW Qo8 QIT.
Definition vector_cap X(a r q:table_instance):=forall x,List.In x(blocks a++blocks r++blocks q) ->YlXr X x.
Lemma YlXu {F}(s:state 64 F)hp r:Ybj s hp r ->forall x,List.In x(blocks r) ->8<=snd x/\fst x+snd x<=2952790016.
Proof.
intros Ready x In;destruct(Ykvn s hp r Ready)as(_&Bounds&_).
split;[|exact(proj2(proj2(Bounds x In)))].
destruct Ready as(_&_&Width&_);unfold blocks in In;cbv zeta in In.
destruct In as[<-|[<-|[<-|[<-|[]]]]];cbn[snd];nia.
Qed.
Lemma vector_start {F}(s:state 64 F)out l data used slots off:YRU s out l data used slots 40 ->off<=16 ->ordinaryDomain(l+n2w off)%w ->2701131776<=w2n data.
Proof.
intros(_&_&_&_&Lo&_& (_&Hi))Off D.
pose proof(proj1(YkKm _ D))as B.
change(w2n Yy)with 2952790016 in Hi.
assert(w2n(l+n2w off)%w=w2n l+off)as Eq.
{ unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite(N.mod_small off)by lia;apply N.mod_small;lia. }
rewrite Eq in B;lia.
Qed.
Theorem YlXv {F}(s u y:state 64 F)hp h0 a r q X origin h registry R out l data used slots off:table_stride a=24 ->table_stride r=24 ->Ybj s hp a ->Ybj s hp r ->Ybj u h0 q ->Yav q=32 ->Yau(YV r)a ->Yau(YV q)a ->Yau(YV q)r ->vector_cap X a r q ->Yfi X origin y h registry R out ->R l 24 ->YRU y out l data used slots 40 ->off<=16 ->ordinaryDomain(l+n2w off)%w ->exists c d,Yj s(Yq r)24=panSem.Word c/\Yj u(Yq q)24=panSem.Word d/\ YlXm a+128*w2n c+144*w2n d+40*used<=251658240.
Proof.
intros Wa Wr A Rr Q W Ar Aq Rq Cover((_&Sep&_) &_&Owned&_)L Form Off D.
pose proof(vector_start _ _ _ _ _ _ _ Form Off D)as Start.
pose proof(Owned _ _ _ _ L Form)as Buf.
destruct Form as(_&Le&Pos&_&_&_& (_&Hi)).
change(w2n Yy)with 2952790016 in Hi.
assert(Apart:forall x,List.In x(blocks a++blocks r++blocks q) ->beside(w2n data,slots*40)x).
{ intros x In.
assert(Sz:8<=snd x/\fst x+snd x<=2952790016).
{ destruct(List.in_app_or _ _ _ In)as[I|I];[exact(YlXu _ _ _ A _ I)|].
destruct(List.in_app_or _ _ _ I)as[J|J];[exact(YlXu _ _ _ Rr _ J)|exact(YlXu _ _ _ Q _ J)]. }
exact(YlXs _ _ _ _ _ _ _ Sep Buf ltac:(lia)(proj1 Sz)(proj2 Sz)(Cover x In)). }
destruct(YlXt s u hp h0 a r q data(slots*40)Start ltac:(lia)Hi Apart Wa Wr A Rr Q W Ar Aq Rq)as(c&d&C&_&T&_&Bound).
exists c,d;split;[exact C|split;[exact T|lia]].
Qed.
End QdoX.
Module QdoY.
Import Base Classical.
Import words.
Import panSem.
Import QaL QdPp Qa7 Qad QZ Qau.
Open Scope N_scope.
Import ListNotations.
Import QdoP Qar QqH.
Import SourceSemantics.
Import Qo8 QIT QdoX QdoQ Qtr Qey QMw QaQ QB6.
Import finite_map.
Import string.
Import mlstring.
Lemma YlXw(b:word 64)n i:w2n b+n<=dimword 64 ->i+8<=n ->YA b n(b+n2w i)%w.
Proof.
intros Hi Le;unfold YA,word_add;rewrite !w2n_n2w;rewrite(N.mod_small i)by lia;rewrite !N.mod_small by lia;lia.
Qed.
Lemma YaXh {F}(s:state 64 F)hp r i:Ybj s hp r ->i<=80 ->YA(Yq r)88(Yq r+n2w i)%w.
Proof.
intros R I;apply YlXw;[|lia].
destruct(Ykvn _ _ _ R)as(_&B&_).
specialize(B(w2n(Yq r),88) (or_introl eq_refl)).
cbn[fst snd]in B;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma YlXx {F}(y:state 64 F)bs tx msg old fresh warm sources h(X:word 64->N->Prop)a r q: (forall w,YiD bs tx msg((old++fresh)++warm)w ->exists b n,X b n/\YA b n w) ->YhC y h sources X ->List.In a fresh ->List.In r fresh ->List.In q sources ->Yav q=32 ->vector_cap X a r q.
Proof.
intros Cover Rows Ia Ir Iq Size x In addr Lo Hi.
assert(T:forall t,List.In t fresh ->List.In x(blocks t) ->YiD bs tx msg((old++fresh)++warm)addr).
{ intros t I J;destruct(Ykvm _ _ J)as(b&n&Seg& ->).
right;right;right;exists t,b,n;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact I|exact(conj Seg(conj Lo Hi))]. }
destruct(List.in_app_or _ _ _ In)as[I|I];[apply Cover;exact(T _ Ia I)|].
destruct(List.in_app_or _ _ _ I)as[J|J];[apply Cover;exact(T _ Ir J)|].
destruct(Ykvm _ _ J)as(b&n&Seg& ->).
exists b,n;exact(conj(proj2(Rows q Iq Size)b n Seg)(conj Lo Hi)).
Qed.
Theorem YlXy {F}(z y u:state 64 F)bs tx msg fence first owns sources h X n outtab m q hw d origin heap registry R out l data used slots off:YZ y bs tx msg fence first owns ->YjX y bs tx msg owns X ->YhC y h sources X ->YqN z y bs tx sources ->FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->charged z n ->Yj z tx 32=Word outtab ->Yj z outtab 24=Word m ->List.In q sources ->Yav q=32 ->Ybj u hw q ->Yj u(Yq q)24=Word d ->Yfi X origin y heap registry R out ->R l 24 ->YRU y out l data used slots 40 ->off<=16 ->ordinaryDomain(l+n2w off)%w ->128*n+128*w2n m+144*w2n d+40*used<=251658240.
Proof.
intros(hp&old&fresh&warm&Ptr&_&Lim&_&TF&FM&MF&FH&_&Ts&Bl&Tr&Wm&Group&ND&_)Look Rows Stable Tz Charge Outer Count Iq Wd Q Cell Inv Own Form Off Dom.
destruct(YlXo y tx old fresh warm Tr ND)as(a&r&Ia&Ir&Ne&Sa&Wa&Sr&Wr).
pose proof(YlXx y bs tx msg old fresh warm sources h X a r q(Look hp old fresh warm Ptr Bl Tr Wm Group)Rows Ia Ir Iq Wd)as Cover.
destruct(List.Forall2_app_inv_l _ _ Bl)as(os&tail&Bo&_& ->).
assert(Incl:forall t,List.In t(os++fresh) ->List.In t(((os++tail)++fresh)++warm)).
{ intros t I;apply List.in_or_app;left;apply List.in_app_or in I as[A|A];apply List.in_or_app;[left;apply List.in_or_app;now left|now right]. }
destruct(Yhaz z y bs tx sources hp os fresh Stable Bo Tr(fun t I=>proj1(proj1 Group t(Incl t I))))as(Apart&Keep).
assert(Each:forall t,List.In t fresh ->List.In t(os++fresh))by(intros;apply List.in_or_app;auto).
pose proof(proj1(proj1 Group a(Incl _(Each _ Ia))))as A.
pose proof(proj1(proj1 Group r(Incl _(Each _ Ir))))as B.
assert(Htx:w2n tx+72<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in Lim;lia).
assert(T:forall i,i<=64 ->Yj y tx i=Yj z tx i).
{ intros i L;exact(Keep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))(YlXw tx 72 i Htx ltac:(lia))). }
assert(Header:forall t,List.In t fresh ->Ybj y hp t ->forall i,i<=80 ->Yj y(Yq t)i=Yj z(Yq t)i).
{ intros t J Ready i L;refine(Keep(Yq t)88 _ _(YaXh y hp t i Ready L)).
right;right;exists t;split;[exact(Each _ J)|left;auto]. }
assert(Cost:128*n<=YlXm a).
{ refine(YlXp y hp a tx n _ Ts Sa A).
destruct Charge as(tx' &acc&cap&T' &Acc&Read&Lt).
rewrite Tz in T';injection T' as<-.
exists tx,(Yq a),cap;split;[exact Ts|split;[exact(proj2 Sa)|split;[|exact Lt]]].
rewrite(Header a Ia A 80 ltac:(lia)).
pose proof(proj2 Sa)as Slot;change(Yj y tx 16=Word(Yq a))in Slot.
rewrite(T 16 ltac:(lia)),Acc in Slot;injection Slot as<-;exact Read. }
assert(Away:forall t,List.In t fresh ->Yau(YV q)t).
{ intros t J b len c k S;apply(Apart t(Each _ J));exists q;auto. }
destruct(YlXv y u y hp hw a r q X origin heap registry R out l data used slots off Wa Wr A B Q Wd(proj2 Group a r(Incl _(Each _ Ia))(Incl _(Each _ Ir))Ne)(Away _ Ia)(Away _ Ir)Cover Inv Own Form Off Dom)as(c&d' &C&D&Sum).
rewrite Cell in D;injection D as<-.
pose proof(proj2 Sr)as Slot;change(Yj y tx 32=Word(Yq r))in Slot.
rewrite(T 32 ltac:(lia)),Outer in Slot;injection Slot as Eq;subst outtab.
rewrite(Header r Ir B 24 ltac:(lia))in C;rewrite C in Count;injection Count as<-;lia.
Qed.
End QdoY.
Module QdoZ.
Import Base Classical.
Open Scope N_scope.
  Definition YlXz:N:=15400000000000000000.
Definition YlY0:N:=7700000000000.
End QdoZ.
Module Qdoa.
Import Base Classical.
Import words.
Import panSem.
Import QaL Qa7 QZ Qau.
Open Scope N_scope.
Import ListNotations.
Import SourceSemantics.
Import Qo8.
Import finite_map.
Import string.
Import mlstring.
Lemma YlY1(P:N->Prop)b:exists d,d<=b/\ (d=0 \/P d) /\ forall i,i<=b ->P i ->i<=d.
Proof.
induction b as[b IH]using(well_founded_induction N.lt_wf_0).
destruct(classic(P b))as[Y|No].
- exists b;repeat split;auto;lia.
- destruct(N.eq_dec b 0)as[->|NZ].
+exists 0;repeat split;auto;lia.
+destruct(IH(b-1)ltac:(lia))as(d&Le&Case&All).
exists d;split;[lia|split;[exact Case|]].
intros i B Pi;apply All;[|exact Pi].
assert(i<>b)by(intros ->;contradiction);lia.
Qed.
Definition observed(F:Type)sources a m k:=128*a+128*m+144*k<=251658240/\ exists(u:state 64 F)hp q d,List.In q sources/\Yav q=32/\ Ybj u hp q/\Yj u(Yq q)24=Word d/\k=w2n d.
Definition YlY2 a m d:=if N.eqb d 0 then 6291456 else(251658240-128*a-128*m-144*d)/40.
Definition YlY3 F sources a m d:= (d=0 \/observed F sources a m d) /\forall i,observed F sources a m i ->i<=d.
Theorem YlY4 F sources a m:exists d,d<=1747626/\YlY3 F sources a m d.
Proof.
destruct(YlY1(observed F sources a m)1747626)as(d&D&E&All).
exists d;split;[exact D|split;[exact E|]].
intros i I;apply All;[pose proof(proj1 I);lia|exact I].
Qed.
End Qdoa.
Module Qdob.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QU QqC QaK Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QZz QrH QOk QPq QI2 QIC Qd0e QET QfA QaQ QaT Qau QdCC Qwh QdIa QdIb QCH Q56 QwX Qtr Qvp QdIl QdIm QX9 Q6e QdPN QiW QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT QQ QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA Q56 QcL QdPp QdTe Qc6.
Import IRPreSettled.
Import words alignment.
Import QU QQ.
Import QRM QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QJ.
Import QaN QU QdW Qfc Qii Qf5 QnI QdJL Qgr Qx7 Qc6 QcL Qwz QbY QiW QDX.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import Qda4 QdVX Qdnr Qdnt Qdnu QdVP IRPreSettled.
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
Import QT QN QJ QbX QQ Qc4 QG.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QG QT QN QJ QQ QU Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QU QqC QQ QJ QN Qau QG.
Import HostMemory.
Import QaK Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QZz QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaQ QaT Qau QdCC Qwh QdIa QdIb QCH Q56 QwX Qtr Qvp QdIl QdIm QX9 QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ Qe7 QiW QfA Qgr Qwh Qzn Qxd QX9 Q0x QdJ6.
Import panSem.
Import panProps.
Import QU QT QQ QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA Q56 QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift.
Import Qab QdPt QdQ4 QdPs QdPu QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp.
Import QdXG IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdny Qdo6.
Import QiW QfA QaQ QaT Qau QdCC Qwh QdIa QdIb QCH Q56 QwX Qtr Qvp QdIl QdPn QdIm QX9.
Open Scope N_scope.
Import Qa7 QaK Q0x.
Open Scope N_scope.
Import lemmas.
Import QdoO QdoP QdoQ Qdoa.
Definition YlY5 {F}(n low:N)(z:state 64 F)tx sources:=exists out c D,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\ Yao z tx 32 out/\Yao z out 24 c/\ w2n c<=1966078/\D<=1747626/\YlY3 F sources n(w2n c)D/\ forall st,reached YbH z Ygz st ->low<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yao st ptr 24 d/\w2n d<=D.
Lemma YlY6(initial z:S)bs tx msg fence first owns h0 outer sources low n:charged z n ->mapped initial ->reached QG.entry_call initial YbH z ->YZ z bs tx msg fence first owns ->(forall p k,Ydd sources p k ->owns p k) ->YhW z tx h0 outer sources -> (forall st,reached YbH z Ygz st ->low<=clock st ->(exists X,YhC st h0 sources X) /\Yj4 z st tx) ->YlY5 n low z tx sources.
Proof.
intros Charged M Root Tabs Cover Dir All.
pose proof Dir as(Ts&Slot&_).
pose proof Tabs as(hp&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&Sep) &ND&_).
destruct(YlXo z tx old fresh warm Fresh ND)as(a&r&Ia&Ir&Ne&Sa&Wa&Sr&Width).
assert(Each:forall x,List.In x fresh ->List.In x((old++fresh)++warm)).
{ intros x Ix;apply List.in_or_app;left;apply List.in_or_app;right;exact Ix. }
destruct(Rdy r(Each r Ir))as(Rr&Away).
destruct(Rdy a(Each a Ia))as(Ra&Clear).
pose proof(YlXp z hp a tx n Charged Ts Sa Ra)as Bound.
destruct(QdoR.single_entries z hp r Width Rr)as(c&Cc&Dc&Le).
destruct(YlY4 HostMemory.HostMemory sources n(w2n c))as(D&Cap&Peak).
exists(Yq r),c,D;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|split;[exact Cap|split;[exact Peak|]]]]]].
intros st At Late;destruct(All st At Late)as((X&Rows) &Snap).
destruct(YeMS YbH initial z st storage_outer_scan_scope(proj1 M)Root At)as(y&en&done_&key0&ptr0&_&_&Item&_&Ptr&_).
destruct(YkNP en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkMl initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q&I&Ad&Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Apart:Yau(YV q)r)by(intros b len e k J Seg;exact(Away b len e k(Cover b len(ex_intro _ q(conj I(conj Wd J))))Seg)).
assert(Aq:Yau(YV q)a)by(intros b k e l J Seg;exact(Clear b k e l(Cover b k(ex_intro _ q(conj I(conj Wd J))))Seg)).
destruct(YlXn z st hp h0 a r q Wa Width Ra Rr Rq Wd(Sep a r(Each a Ia)(Each r Ir)Ne)Aq Apart)as(c1&d&C1&_&Cn&Dd&Sum).
rewrite Cc in C1;injection C1 as<-;exists ptr,d;rewrite<-Ad in*.
split;[exact Ptr|split;[split;[exact Dd|exact Cn]|]].
apply(proj2 Peak);split;[clear -Bound Sum;lia|].
exists st,h0,q,d;split;[exact I|split;[exact Wd|split;[exact Rq|split;[exact Cn|reflexivity]]]].
Qed.
Print Qdny.scan_fee.
Eval vm_compute in Qdo6.counted_price 1966078 0.
End Qdob.
Module Qdoc.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdTe.
Import QdWo IRPreSettled.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr Qx7 QcL Qwz QbY QDX.
Import IRPreSettled QdWo QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import Qda4 QdVX Qdnr Qdnt Qdnu QdVP IRPreSettled.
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
Import QT QN QJ QbX Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift.
Import Qab QdPt QdQ4 QdPs QdPu QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp QdWo.
Import QdXG IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdo4 Qdo6 Qdo2.
Import QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdPn QdIm.
Open Scope N_scope.
Import Qa7 Q0x.
Open Scope N_scope.
Import QdoO Qdob.
  Section Combined.
Context {F:Type}(C terminal:N).
End Combined.
Definition YlY7 a:=N.max(single_tail economical_price a 80000000) (YlXj(N.min 1966078(a+1249998))).
Definition YlY8:=Eval vm_compute in Qdo6.counted_price 1966078(YlY7 1966078).
Print YlY8.
End Qdoc.
Module Qdod.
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
Import QN QT QU Qdc Qbb QfC QUo Q5i QaO Qab QrI Q9B QaP QQ Qar8.
Import panSem.
Import panProps.
Import QU QT QQ QN QbY QaA.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QaO QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import Base.
Import QaA QbY QaR QQ.
Import Q5i IRPreSettled QdVP QdVQ.
Import Q9B Qar8 QaO Qo8 QcL.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVR QdVS QdVT.
Definition short_vector(L:N)(l:word 64)(n:N):=ordinaryDomain(l+n2w 8)%w ->n<=L.
Definition upsert_fee(L:N):N:=150+(19*(L+1)+push_fee).
Lemma upsert_calm {F}(L:N)(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->short_vector L l n ->calm s(Yh guestFn_lst_upsert_idx)(upsert_fee L).
Proof.
intros M Lh E Li Short.
change(calm s(Dec(strlit "n")One(Ykf(strlit "l")8)(Dec(strlit "p")One(Ykf(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq YBK Ydzb))))(upsert_fee L));unfold upsert_fee.
by_dec(140+(19*(L+1)+push_fee));[fee|].
intros v V _;specialize(Short(proj1(Yl7M s l 8 v M Lh V))).
pose proof Li as(data&cap& (D0&Nn&_) &_).
pose proof(YJ5 s l 8 _ v Lh Nn V)as ->.
by_dec(130+(19*(L+1)+push_fee));[fee|intros v2 V2 _].
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lh).
pose proof(YJ5 _ l 0 data v2 L1 D0 V2)as ->.
by_dec(120+(19*(L+1)+push_fee));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l/\Ya y(strlit "p")data/\walk_inv n l y n).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Lh|split;[reflexivity|]].
exists 0;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[apply N.add_0_r|split;[reflexivity|split;[reflexivity|exact E]]]. }
assert(My:mapped y)by exact M;pose proof(YYq s y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw&Py&I).
by_seq(60+19*(L+1))(40+push_fee);[lia| |].
- unfold YBK;refine(YWs _ _ _ _ _(charged_once(fun u m=>walk_inv n l u m/\Ya u(strlit "p")data)remove_guard YdzY 50 15 eq_refl _ n y(conj I Py))).
{ transitivity(60+19*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r;vm_compute;discriminate]. }
intros u m w((i&Eq&Ih&Nh&Eh) &Ph)Mu G Nz;split;[by_quote|].
split;[exact(upsert_skip_fee(dec_clock u)data i 40 Ih Ph Eh)|].
intros z r Run Rep;pose proof(YdzZ(dec_clock u)z data i 40 r Ih Ph Eh Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
+exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
+exists(m-1);split;[lia|split;[exists(i+1);split;[lia|]|]];unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;[split;[reflexivity|split;[exact Nh|exact Eh]]|exact Ph].
- intros q R Mq _;destruct I as(i&_&_&_&Ey).
pose proof(YF5 YBK eq_refl y q _(proj1 My)R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybf(strlit "l")YBK eq_refl _ _ _ R Logic.I);exact Lw).
assert(Wq:Ya q(strlit "esz")(n2w 40))by(unfold Ya;rewrite(Ybf(strlit "esz")YBK eq_refl _ _ _ R Logic.I);exact Ey).
pose proof(YYq y q l n Mem Ly)as Lq2;clear - Mq Lq Wq Lq2.
unfold Ydzb;by_bind push_fee 25;[fee| |intros;by_quote].
intros body ls rt En;pose proof(YxX q "lst_push" _ body ls rt _ Mq En ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l/\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w 40)).
{ destruct En as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq,Wq;rewrite Lq,Wq in A;injection A as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;split;reflexivity. }
exact(push_calm(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(YYq q _ l n eq_refl Lq2)).
Qed.
Lemma remove_calm {F}(L:N)(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->short_vector L l n ->calm s(Yh guestFn_bal_list_remove_idx)(remove_fee L).
Proof.
intros M Lh E Li Short.
change(calm s(Dec(strlit "n")One(Ykf(strlit "l")8)(Dec(strlit "p")One(Ykf(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq(While remove_guard YNF)(panLang.Return(Const(n2w 0)))))))(remove_fee L)).
by_dec(step_fee+50+(4+15)*(L+1));[unfold remove_fee;fee|].
intros v V _;specialize(Short(proj1(Yl7M s l 8 v M Lh V))).
destruct Li as(data&cap& (_&Nn&_) &_).
pose proof(YJ5 s l 8 _ v Lh Nn V)as ->.
by_dec(step_fee+40+(4+15)*(L+1));[fee|intros v2 _ _].
by_dec(step_fee+30+(4+15)*(L+1));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
by_seq(step_fee+20+(4+15)*(L+1))5;[lia| |intros;by_quote].
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:walk_inv n l y n).
{ exists 0;split;[apply N.add_0_r|unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[reflexivity|exact E]]]. }
clearbody y.
refine(YWs _ _ _ _ _(charged_once(walk_inv n l)remove_guard YNF step_fee 15 eq_refl _ n y I)).
{ transitivity(step_fee+20+(4+15)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r,N.add_le_mono_r;vm_compute;discriminate]. }
intros u m w(i&Eq&Ih&Nh&Eh)Mu G Nz;split;[exact(Yl7O(dec_clock u)Mu Eh)|].
split;[exact(skip_fee(dec_clock u))|].
intros z r Run Rep;pose proof(YdzR(dec_clock u)z i r Ih Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
- exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
- exists(m-1);split;[lia|exists(i+1);split;[lia|]].
unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nh|exact Eh]].
Qed.
End Qdod.
Module Qdoe.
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
Import QN QT QU Qbb QfC Q5i Qab QaP QQ.
Import panSem.
Import panProps.
Import QU QT QQ QN QbY QaA.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX QEu.
Import List.
Import Base.
Import QaA QbY QaR QQ.
Import Q5i IRPreSettled QdVP QdVQ.
Import Qo8 Qc6 QcL QEu.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVR QdVS QdVT QY1 QwM QqH Qab QIT Q26.
Import lemmas.
Import QZA QTP Qa7 Qau QQ Q26 Qata QdVU Qc6 QcL QEu QdVP QdVQ QdVR QdVT QdVV QdVX.
Import extra.
Import QYM QjI QfA Qau.
Import QqH SiteTracker QTz QaxA QwM QiQ Q26.
Import QdVU Qc6 QcL QEu QdVP QdVQ QdVR QdVS.
Import extra.
Import QdVS QdVY Qdod.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Definition short_lists {F}(L:N)(s:state 64 F)out(R:word 64->N->Prop):=forall l data used slots,R l 24 ->YRU s out l data used slots 40 ->short_vector L l used.
Section Remove.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition remove_body_fee(L:N):N:=300+(get20+(get32+(remove_fee L+del32))).
Theorem remove_quick(L:N)(s:state 64 F)rows heap R out acc addr key idx:Yfi X s0 s heap rows R out ->short_lists L s out R ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->Yp6 s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_remove_storage_write)(remove_body_fee L).
Proof.
intros Inv Small M Acc Ra Outer A K I;rewrite remove_body_exact;unfold remove_body_fee.
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some[ValWord acc;ValWord addr])by(cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity).
by_bind get20(270+(get32+(remove_fee L+del32)));[fee|exact(get_calm s _ acc _ 20 get20 M Args Ra(fun x=>quick20 x acc))|].
intros body ls rt v z En B Mz _.
destruct(get_result s _ acc addr _ body ls rt v z M Args En B Outer)as(Fr&Val);clear En B.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(F1:Yl s1=Yl s)by exact Fr.
assert(M1:mapped s1)by exact Mz.
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some v)by(unfold s1;apply YsC).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
clearbody s1.
by_seq 20(240+(get32+(remove_fee L+del32)));[lia|by_quote|].
intros u Eu _ _;destruct(Yl7D _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val as[->|(w& -> &Own)];[cbn[eval]in G;rewrite Ms in G;vm_compute in G;discriminate G|clear G].
by_dec(220+(get32+(remove_fee L+del32)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct w as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt;destruct(Own rec eq_refl)as(r&Hr).
assert(I1:Yfi X s0 s1 heap rows R out)by(apply(Ypp X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yq r)))with(ValWord(Yq r)).
set(s2:=set_var(strlit "t")(ValWord(Yq r))s1).
assert(M2:mapped s2)by exact M1.
assert(I2:Yfi X s0 s2 heap rows R out)by(apply(Ypp X s0 s1);[reflexivity|exact I1]).
assert(R2:ripe s2(Yq r)32)by exact(YNI s1 s2 _ _ eq_refl eq_refl(Yl78 s1 heap r 32 M1 Row B32)).
assert(O2:Yp6 s2(Yq r)(fun l=>R l 24))by(change(Yp6 s1(Yq r)(fun l=>R l 24));refine(Y7Q s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeH3 s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yq r))by(unfold Ya,s2;apply YsC).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite YmM,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite YmM,Os1 by discriminate;exact I).
assert(Fprior:Yl s2=Yl s)by exact F1;clearbody s2;unfold YeHb.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yq r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(202+(remove_fee L+del32));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yl s3=Yl s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "sl")=Some v2)by(unfold s3;apply YsC).
assert(Os3:forall k,k<>strlit "sl" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite YmM by exact Nk;reflexivity).
assert(I3:Yfi X s0 s3 heap rows R out)by(apply(Ypp X s0 s2);[exact F3|exact I2]).
clearbody s3;unfold remove_guard.
by_seq 20(180+(remove_fee L+del32));[lia|by_quote|].
intros u Eu _ _;destruct(Yl7D _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val2 as[->|(w& -> &Own2)];[cbn[eval]in G;rewrite Ss in G;vm_compute in G;discriminate G|clear G].
by_seq(40+remove_fee L)(130+del32);[lia| |].
- unfold YeHa;by_drop(remove_fee L);[fee|].
intros body3 ls3 rt3 En3;pose proof(YxX s3 "bal_list_remove_idx" _ body3 ls3 rt3 _ M3 En3 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
destruct En3 as(vs&Args3&Look&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look;rewrite(proj1 M3),remove_decl in Look.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look; [injection Look as<- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
destruct(L2 lw(Own2 lw eq_refl))as(data&used&slots&Form).
refine(Qdod.remove_calm L _ lw used _ _ _ _(Small lw data used slots(Own2 lw eq_refl)_));[exact M3|reflexivity|reflexivity| |].
2:{ change(YRU(Yl s)out lw data used slots 40);rewrite<-Fprior;exact Form. }
refine(YYq s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)F3).
- intros u Cl Mu _;unfold YeHa in Cl.
destruct(call_none _ _ _ _ Cl)as(b2&ls3&rt3&v3&z3&Entry&Body& ->);clear Cl.
pose proof Entry as(vs2&Args3&Look2&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look2;rewrite(proj1 M3),remove_decl in Look2.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
pose proof(Own2 lw eq_refl)as Rx.
lazymatch type of Body with evaluate(_,?y)=_=>set(en3:=y)in*end.
assert(Ie3:Yfi X s0 en3 heap rows R out)by(apply(Ypp X s0 s3);[reflexivity|exact I3]).
pose proof(YeKv X s0 en3 z3 heap rows R out lw v3 Ie3 Rx(proj1 M3)eq_refl eq_refl Body)as(((Rows4&_) &_) &_).
destruct(Rows4 rec r Hr)as(_&_& (_&Row4&_) &_).
set(w2:=set_locals(locals s3)z3)in*.
assert(R4:ripe w2(Yq r)32)by exact(YNI z3 w2 _ _ eq_refl eq_refl(Yl78 z3 heap r 32 Mu Row4 B32)).
assert(Tw:Ya w2(strlit "t")(Yq r))by(change(FLOOKUP(locals s3)(strlit "t")=Some(ValWord(Yq r)));rewrite Os3 by discriminate;exact T2).
assert(Kw:Ya w2(strlit "slot")key)by(change(FLOOKUP(locals s3)(strlit "slot")=Some(ValWord key));rewrite Os3 by discriminate;exact K2).
clearbody w2;unfold YeHZ.
by_seq(110+del32)10;[lia| |intros;by_quote].
by_if(80+del32)5;[fee|intros _ _ _|intros _;by_quote].
by_drop del32;[fee|].
intros b5 ls5 rt5 En5;pose proof(YxX w2 "htab_del" _ b5 ls5 rt5 _ Mu En5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
refine(drop32(set_locals ls5(dec_clock w2))(Yq r)_(YNI w2(set_locals ls5(dec_clock w2))_ _ eq_refl eq_refl R4)Mu).
destruct En5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Tw,Kw;rewrite Tw,Kw in A5;injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "htab_del"))=Some[(strlit "t",One);(strlit "key",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "htab_del"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;reflexivity.
Qed.
End Remove.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Lemma ensure_takes:@takes F YIk(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YIk in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Yl7V k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply Yl51;[reflexivity|apply(Yl55 12);vm_compute;reflexivity|apply Yl4y;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YIk))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(Yl6x _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee(L:N):N:=ensure_fee+(get32+(500+(upsert_fee L))).
Theorem add_quick(L:N)(s:state 64 F)rows heap R out acc addr key idx:Yfi X s0 s heap rows R out ->short_lists L s out R ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->Yp6 s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_add_storage_write)(add_fee L).
Proof.
intros Inv Small M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+(upsert_fee L)));[fee| |].
{ intros body ls rt En.
destruct(Yl7C s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply YJp;vm_compute;reflexivity|].
lazymatch goal with|-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YNI s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(Yl7C s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YsC).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
assert(Fz:Yl s1=Yl z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+(upsert_fee L)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yl z=Yl en).
{ destruct(Ye85 en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yl entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yl fin)=room(Yl z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yl entry)=room(Yl en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r&Hr) &Fr);clear B Rm.
assert(F1:Yl s1=Yl s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yl s1));rewrite F1;exact Hh).
assert(I1:Yfi X s0 s1 heap rows R out)by(apply(Ypp X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yq r)))with(ValWord(Yq r)).
set(s2:=set_var(strlit "t")(ValWord(Yq r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yq r)32)by exact(YNI s1 s2 _ _ eq_refl eq_refl(Yl78 s1 heap r 32 M1 Row B32)).
assert(O2:Yp6 s2(Yq r)(fun l=>R l 24))by(change(Yp6 s1(Yq r)(fun l=>R l 24));refine(Y7Q s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeH3 s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yq r))by(unfold Ya,s2;apply YsC).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite YmM,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite YmM,Os1 by discriminate;exact I).
assert(Fprior:Yl s2=Yl s)by exact F1;clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yq r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+(upsert_fee L));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yl s3=Yl s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YsC).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite YmM by exact Nk;reflexivity).
clearbody s3;by_dec(230+(upsert_fee L));[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as<-.
lazymatch goal with|-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yl s4=Yl s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yl s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite YmM by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YsC).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+(upsert_fee L));[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(Yl6x _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
intros u Eu Mu Ru.
assert(Got:exists lw,R lw 24/\Yl u=Yl s4/\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w& -> &Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>vm_compute(bool_decide _)in Eu end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less&_);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_:bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as<-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YsC]]. }
destruct Got as(lw&Rl&Fu&Lu);clear Eu Ru.
unfold add_list;by_bind(upsert_fee L)100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(YxX u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data&used&slots&Form).
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-calm ?w _ _=>refine(Qdod.upsert_calm L w lw used Mu eq_refl eq_refl _(Small lw data used slots Rl _))end.
2:{ change(YRU(Yl s)out lw data used slots 40);rewrite<-Fprior;exact Form. }
refine(YYq s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
End Qdoe.
Module Qdof.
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
Import QN QT Qbb QfC Qab QaP QQ.
Import panSem.
Import panProps.
Import QT QQ QN QbY QaA.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import Base.
Import QaA QbY QaR QQ.
Import IRPreSettled QdVP QdVQ.
Import Qo8 QcL.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QqH QtO Qab.
Import lemmas.
Import QzB QZA Qa7 Qau QQ QayV QdVU QcL QdVP QdVQ QdVV QdVX.
Import extra.
Import Qac QfA Qau.
Import QqH SiteTracker QiQ.
Import QdVU QcL QdVP QdVQ.
Import extra.
Import QdVY.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QayV QdVX Qdo0 Qdoe.
Open Scope N_scope.
Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Definition YlY9(L:N)y:Prop:=exists bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X,YkK y bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\ (forall origin heap src R,Yfi X origin y heap src R packet ->short_lists L y packet R).
Lemma remove_at_entry(L:N)start z y:mapped start ->reached QG.entry_call start YbH z ->reached YbH z(Yh guestFn_remove_storage_write)y ->YlY9 L y ->calm y(Yh guestFn_remove_storage_write)(remove_body_fee L).
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Small).
destruct(YeMk start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&_&_&_&A&S&I&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
exact(remove_quick X origin L y src hp R packet dir addr slot idx Before(Small origin hp src R Before)M Acc(Yl7G y hp dir _ _ M AS)(YeLH y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry(L:N)start z y:mapped start ->reached QG.entry_call start YbH z ->reached YbH z(Yh guestFn_add_storage_write)y ->YlY9 L y ->calm y(Yh guestFn_add_storage_write)(add_fee L).
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Small).
destruct(YeMe start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&nv&_&_&_&A&S&I&_).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
intros M' Hh;exact(add_quick X origin L y src hp R packet dir addr slot idx Before(Small origin hp src R Before)M Hh Acc(Yl7G y hp dir _ _ M AS)(YeLH y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End Qdof.
Module Qdog.
Import Base Classical.
Import words.
Import panSem.
Import Qa7 QZ Qau.
Open Scope N_scope.
Import ListNotations.
Import SourceSemantics.
Import Qo8 QdoQ Qtr QB6.
Import finite_map.
Import string.
Import mlstring.
Import QdoY.
Import Qdoa Qdof QzB QwL.
Theorem YlYA {F}(z y:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns sources h X n outtab m D:YkK y bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Ydf y bs tx buf arr msg owns X ->YhC y h sources X ->YqN z y bs tx sources ->FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->charged z n ->Yj z tx 32=Word outtab ->Yj z outtab 24=Word m ->YlY3 F sources n(w2n m)D ->D<>0 ->YlY9(YlY2 n(w2n m)D)y.
Proof.
intros Tables(_&_&_&_&C)Rows Hist Ts A O M[Cases _]Ne.
exists bs,pl,rows,count,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X;split;[exact Tables|].
intros origin heap registry R Inv l data used slots Own L Dom.
destruct Cases as[Eq|(_&u&hw&q&d&I&W&Rq&Dd& ->)];[contradiction|].
pose proof(YlXy z y u bs tx msg fence first owns sources h X n outtab m q hw d origin heap registry R packet l data used slots 8(proj1(proj1 Tables))C Rows Hist Ts A O M I W Rq Dd Inv Own L ltac:(lia)Dom)as Fit.
unfold YlY2;rewrite(proj2(N.eqb_neq _ _)Ne);apply N.div_le_lower_bound;lia.
Qed.
End Qdog.
Module Qdoh.
Import QLt Qtf QCe QyE QZ Qar.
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
Import QhU Qag Qaf QY QIg.
Import QVS QXX.
Import Qns Qdr QE3 Qtf.
Import Qb7 QcR Qb0 Qqx QeG QRy QCv Quu QcA QbT QXE QQy QNn Qm9 QA8 QcC QkZ QWD QVE QBi QrH Qk3 QAj QyE QXq QzN Qa7 Qcy QLt Qlz QL9 QUD QCe QaC Qew Qat QfA QT QbS Qan QgI QAg Qa9 Qno Qai QJ Qab QGZ QaQ QN Qar QG Qay QwL Qvp Qtr QwX QfD Qd2 QJo Qcv Qau QZ QaT QU QYk Qbi QeY Q6V QUN QdV.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXg Qd2j Qd2w QcnT QcnS.
  Import QiW Qd37 QdIf QdIj Q6l.
Import Qdog Qdof Qdoa QdoQ QdZw.
Definition compact_at {F}(mid:state 64 F)tx sources lower:=forall a outtab m D,charged mid a ->Yj mid tx 32=Word outtab ->Yj mid outtab 24=Word m ->YlY3 F sources a(w2n m)D ->D<>0 ->forall q inner,List.In q YAX ->reached YbH mid q inner ->lower<=clock inner ->YlY9(YlY2 a(w2n m)D)inner.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdI(YdB arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya5 start ws ->YbD b msg ->Yl b=Yl en ->Ykj en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q) ->Ylv en dir ->Yaz en ws item ->YlD tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yoc en dir tx ->96<=w2n stop-w2n packet ->Yoe tailfin en tx packet ->YCS item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YcB,first_head)=(None,mid) ->reached Ybp b YbH mid ->let High:=YdI(YdB arr)item in Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Ygt pl bo a ->Yfd owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YOS arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,YnW b mid tx/\YhW mid tx h0 outer sources/\ YZ mid bs tx msg fence first(fun b n=>owns b n \/Ydd sources b n) /\ compact_at mid tx sources lower/\ forall inner,reached YbH mid Ygz inner ->lower<=clock inner -> (exists X,YhC inner h0 sources X) /\Yj4 mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNE input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&_&SepMid&AccountFields&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Ydd sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(YnM tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)Ybp b _ _(YJ _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(Yd6 mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->YjT b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(Yjif bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Ydd sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(YnM tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcF tailfin h0(Yq r) (Yav r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:YZ mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YH8 mid bs tx msg fence first owns Q Src _ _).
- exact(YixG mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yet mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdF mid dir(YnN Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Yxo mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(YixF b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(Yixe b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources;split;[exact AccountFields|].
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcG start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(Yks input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YBU pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YBU pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yfd owns lo bs arr buf a).
{ intros a J;refine(Yixg bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybt=Some(ValWord buf)).
{ rewrite(proj2(Yaj _ _(proj1 builder_key_checks)Ybp b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya5 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
split.
2:{
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya8 mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(YjjP mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply Yjic;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1&_&_&RowsI&_) &_) &_&Snap).
split;[exists X1;exact RowsI|exact Snap]. }
unshelve epose proof(QdZz.site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya8 mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(YjjP mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply Yjic;lia. }
intros a tab m D1 Charge Slot Count Peak Short q y Iq Ay Cy.
destruct(Loop q y Iq Ay Cy)as(((X1&T1&W1&RowsI&_& (Hist&_) &_) &_) &_).
exact(YlYA mid y bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns sources h0 X1 a tab m D1 T1 W1 RowsI Hist(proj1 Directory)Charge Slot Count Peak Short).
Qed.
End Qdoh.
Module Qdoi.
Import QTP Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu QuS QIg QfD Q9G QOy QOk Qpl QuX QcnT QcnU QMq Qsf QXg QLt Qtf.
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
Import Qag QCx.
Import QVS QXX.
Import Qdr QE3.
Import Qb7 Qb0 Qqx QRy QXE QQy QNn Qm9 QA8 QkZ QWD QVE QBi QrH Qk3 QAj QXq Qa7.
Import QL9 QUD.
Import Qat QXf QfA Qan QJv QgI Qai QGZ QaQ QG Qvp Qtr QwX Qau QaT Qae QYk QN QT Qaf QJ QaP QcA QbT Qao QY Qab Qeg QTP Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu QuS QIg QfD Q9G QOy QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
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
Import Qb7 Qat QfA QT Qan QJv QgI Qai QJ Qb0 Qab Qqx QrH QQy QA8 QGZ QRy QNn QBi Qk3 QN Qau QG QAj Qvp Qtr QwX QcA QbT Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr.
Import QE3 QVS QUD QXX QXf QaT QUE Qtm Qh6 QrH Qag Qaf QY Qab Qae Qau Qk3 QPq QI2 Qcon Qd0e QYk QNn QET QaQ Q6e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qvp Qtr QwX QiW QfA QdIk QnX Qcnl QdJ0 QcA.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdPp Q6l QdoT Qdoh.
Theorem joint_system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys Yba en ->reached Yba en Ybp b ->Yl b=Yl en ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YcB,first_head)=(None,z) ->lower<=clock z ->reached Ybp b YbH z ->YkPO start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\YnW b z tx/\YhW z tx h0 outer sources/\ (exists owns,YZ z bs tx msg fence first owns/\ (forall p k,Ydd sources p k ->owns p k)) /\ compact_at z tx sources lower/\ forall inner,reached YbH z Ygz inner ->lower<=clock inner -> (exists X,YhC inner h0 sources X) /\Yj4 z inner tx.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya5 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbG b msg).
{ pose proof(YwI en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YB4 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnM b _ r p k R Piece);lia. }
pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdF b dir(YnN Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Yxo b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YT0 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(Y0q sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(Qdoh.site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Fields0&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split.
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tsb&_);exact Tsb. }
split;[exact Fields0|];split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End Qdoi.
Module Qdoj.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qb6 Qe7 QbV QcN QcO Qgr Qu7 Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp QcH Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qai Qa7 QaP QcA Qab QbT Qw9 QiG QzE QaN QQ QbO QJ QN QG Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QZz QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp Qda1 QzB.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdTe.
Import IRPreSettled.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QY QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL QcN QcO Qgr QcL Qwz QbY QDX.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import Qda4 QdVX Qdnr Qdnt Qdnu QdVP IRPreSettled.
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
Import QT QN QJ QbX QQ Qai Qc4 QY QG.
Import alignment.
Import QVQ QaR QaJ QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QaJ QbX QiG Qat QHG QaN QG QT QN QJ QQ QbT Qai Qof QUp QaP QcH Qhi Qeg QcA Qhl Qj0 QY QBb QaI Qab Qah Qaw Qao Qfp.
Import finite_map alist.
Import QT QqC QQ Qai QJ QN Qau QG.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QZz QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qai QbV QcA QbT Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw QcH Qb6 Qai Qe7 QaJ QbV QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QQ QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QcA QbT QdPr.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe.
Import Qab QdPt QdQ4 QGR QdPs QdPu QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qu7 Qxd QcO QcN Qfe Qdq QdQ5 QdTg QdPp.
Import QdXG IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdPn QdIm.
Open Scope N_scope.
Import Qa7 Qu7 Q0x.
Open Scope N_scope.
Import QdoO QdoQ QdoS QdoU QdoV Qdoi Qdoh Qdob Qdof QzB QqH.
Definition YlYB(z:S)a low:=exists tx sources,charged z a/\YlY5 a low z tx sources/\compact_at z tx sources low.
Lemma YlYC a c z:YlYB(YdX c z)a c ->YlYB z a 0.
Proof.
intros(tx&sources&Ch& (out&m&D&Ts&Slot&Cell&Le&Top&Peak&All) &C).
exists tx,sources;split;[exact Ch|split].
- exists out,m,D;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Le|split;[exact Top|split;[exact Peak|]]]]]].
intros st R _;exact(All(YdX c st)(Yju c _ _ _ _ R)(N.le_add_l c(clock st))).
- intros a1 tab m1 D1 Ch1 O M1 P L q y I R _.
destruct(C a1 tab m1 D1 Ch1 O M1 P L q(YdX c y)I(Yju c _ _ _ _ R)(N.le_add_l c(clock y)))as(bs&pl&rows&n&bo&arr&tx1&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&T&Small).
exists bs,pl,rows,n,bo,arr,tx1,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X;split.
+eapply Y5o;[|exact T];reflexivity.
+intros origin heap src R1 Inv;exact(Small origin heap src R1(Ypp X origin y(YdX c y)_ _ _ _ eq_refl Inv)).
Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbO start(lower+1).
Hypothesis Txs:Yfx start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem system_accounts sys0 inc(b:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YeH inc ->reached Yba inc Ybp b ->Yl b=Yl inc ->lower+1+1<=clock inc ->accounts_at b.
Proof.
intros Root Route Build Frame Time.
destruct(YkPR input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root Route)Time)as(sys&out&packet&bs&pl&rows&n&bo&arr&_&_&_& (tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)).
cbv zeta in Facts.
do 41(let H:=fresh in destruct Facts as[H Facts];clear H).
destruct(Facts b Build Frame)as(_&_&initialX&_&_&_&_&_&_&Input).
exact(owned_accounts b _ _ _ _ _ _(proj1 Input)).
Qed.
Theorem joint_outer(sys:S):reached QG.entry_call start sys_body sys ->forall inc b fh z a,reached sys_body sys YeH inc ->reached Yba inc Ybp b ->Yl b=Yl inc ->reached Ybp b(While outer_guard YcB)fh ->Yl fh=Yl b ->evaluate(While outer_guard YcB,fh)=(None,z) ->reached Ybp b YbH z ->reached sys_body sys YbH z ->charged b a ->lower+1+1<=clock z ->YlYB z a(lower+1+1).
Proof.
intros Root0 inc b fh z1 a Route Build Frame Visit Entry Loop Tail At Charged Time;rename sys into sys0.
pose proof(Yab _ _ _ D)as Base.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(YkPR input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys Yba inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(Qdoi.joint_system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Initial&Desc&Dir& (owns&Tabs&Cover) &Compact&All).
assert(Cz:charged z1 a).
{ destruct Charged as(tx1&acc&cap&Ht&Ha&Cap&Le).
rewrite Initial in Ht;injection Ht as<-.
exists tx,acc,cap;split;[exact(proj1 Dir)|split;[rewrite(proj1 Desc);exact Ha|split;[|exact Le]]].
rewrite(proj2 Desc acc Ha 80 ltac:(cbn[List.In];tauto));exact Cap. }
exists tx,sources;split;[exact Cz|split].
- refine(YlY6 start z1 bs tx msg fence first owns h0 outer sources _ a Cz M(reached_trans _ _ _ _ _ _ Root0 At)Tabs Cover Dir _).
intros st R L;exact(All st R ltac:(lia)).
- intros a2 tab m2 D2 H S1 S2 Pk L q y I R T;exact(Compact a2 tab m2 D2 H S1 S2 Pk L q y I R ltac:(lia)).
Qed.
End At.
Theorem joint_system_tables:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys -> (forall inc(b:S),reached sys_body sys YeH inc ->reached Yba inc Ybp b ->Yl b=Yl inc ->accounts_at b) /\ (forall inc b fh z a,reached sys_body sys YeH inc ->reached Yba inc Ybp b ->Yl b=Yl inc ->reached Ybp b(While outer_guard YcB)fh ->Yl fh=Yl b ->evaluate(While outer_guard YcB,fh)=(None,z) ->reached Ybp b YbH z ->reached sys_body sys YbH z ->charged b a ->YlYB z a 0)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+2)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds:YbO(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
split.
- intros inc b Route Build Frame.
exact(accounts_clock 2 b(system_accounts input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdX 2 sys)(YdX 2 inc)(YdX 2 b) (Yju 2 _ _ _ _ Root)(Yju 2 _ _ _ _ Route)(Yju 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros inc b fh z a Route Build Frame Visit Entry Loop Tail At Charged.
refine(YlYC a 2 z(joint_outer input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdX 2 sys) (Yju 2 _ _ _ _ Root)(YdX 2 inc)(YdX 2 b)(YdX 2 fh)(YdX 2 z)a(Yju 2 _ _ _ _ Route)(Yju 2 _ _ _ _ Build)Frame(Yju 2 _ _ _ _ Visit)Entry _(Yju 2 _ _ _ _ Tail)(Yju 2 _ _ _ _ At)Charged(N.le_add_l _ _))).
exact(Y1F 2 _ _ _ _ Loop ltac:(discriminate)).
Qed.
End Qdoj.
Module Qdok.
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
Import QT QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX QEu.
Import List.
Import IRPreSettled.
Import extra.
Import IRPreSettled QdVP.
Open Scope N_scope.
  Section Shift.
Variable C2:N.
Variable pq:prog 64 ->option N.
Variable expand:list mlstring.
Variable rows:mlstring ->option N.
Variables s1 s2:mlstring ->option N.
Variable mark:mlstring ->bool.
Variable d:N.
Hypothesis none_same:forall f,s1 f=None ->s2 f=None/\mark f=false.
Hypothesis some_near:forall f n,s1 f=Some n ->exists m,s2 f=Some m/\m<=n+(if mark f then d else 0).
Definition YlYD(cnt:prog 64 ->N)(f:mlstring)(args:list(exp 64)):N:=if mark f then 1 else match Yl6g f args with Some _=>0|None=>match coded f with Some b=>if existsb(fun g=>bool_decide(g=f))expand then cnt b else 0|None=>0 end end.
Fixpoint marked_calls fuel(p:prog 64):N:=match fuel with O=>0|S fuel=>match p with|Dec _ _ _ q=>marked_calls fuel q|Seq a b=>marked_calls fuel a+marked_calls fuel b|If _ a b=>N.max(marked_calls fuel a)(marked_calls fuel b) |DecCall _ _ f args q=>YlYD(marked_calls fuel)f args+marked_calls fuel q|panLang.Call _ f args=>YlYD(marked_calls fuel)f args|_=>0 end end.
Definition near(o1 o2:option N)(c:N):=forall n,o1=Some n ->exists m,o2=Some m/\m<=n+d*c.
Lemma YlYE o c:near o o c.
Proof. intros n E;exists n;split;[exact E|lia]. Qed.
Lemma YlYF a1 a2 b1 b2 x y:near a1 a2 x ->near b1 b2 y ->near(plus a1 b1)(plus a2 b2)(x+y).
Proof.
intros A B n E;destruct a1 as[a1|];[|discriminate E];destruct b1 as[b1|];[|discriminate E].
destruct(A a1 eq_refl)as(a& -> &La),(B b1 eq_refl)as(b& -> &Lb);cbn in E|-*;injection E as<-.
eexists;split;[reflexivity|rewrite N.mul_add_distr_l;lia].
Qed.
Lemma YlYG o a1 a2 x:near a1 a2 x ->near(smaller o a1)(smaller o a2)x.
Proof.
intros A n E;destruct o as[o|],a1 as[a1|];cbn in E;try discriminate E.
- destruct(A a1 eq_refl)as(a& -> &La);injection E as<-;cbn;eexists;split;[reflexivity|lia].
- injection E as<-;destruct a2 as[a|];cbn;eexists;(split;[reflexivity|lia]).
- destruct(A a1 eq_refl)as(a& -> &La);injection E as<-;cbn;eexists;split;[reflexivity|exact La].
Qed.
Lemma YlYH k a1 a2 b1 b2 x y:near a1 a2 x ->near b1 b2 y ->near(match a1,b1 with Some u,Some v=>Some(k+N.max u v)|_,_=>None end)(match a2,b2 with Some u,Some v=>Some(k+N.max u v)|_,_=>None end)(N.max x y).
Proof.
intros A B n E;destruct a1 as[a1|];[|discriminate E];destruct b1 as[b1|];[|discriminate E].
destruct(A a1 eq_refl)as(a& -> &La),(B b1 eq_refl)as(b& -> &Lb);injection E as<-;eexists;split;[reflexivity|].
pose proof(N.mul_le_mono_l x(N.max x y)d(N.le_max_l _ _));pose proof(N.mul_le_mono_l y(N.max x y)d(N.le_max_r _ _));lia.
Qed.
Lemma YlYI q1 q2 cnt f args:(forall p,near(q1 p)(q2 p)(cnt p)) ->near(ccallee pq expand rows s1 q1 f args)(ccallee pq expand rows s2 q2 f args)(YlYD cnt f args).
Proof.
intros Q;unfold ccallee,YlYD;destruct(s1 f)as[a|]eqn:E1.
- destruct(some_near f a E1)as(b& -> &Lb);intros n E;injection E as<-;exists b;split;[reflexivity|].
destruct(mark f);[rewrite N.mul_1_r;exact Lb|lia].
- destruct(none_same f E1)as(-> & ->);unfold callee.
destruct(Yl6g f args);[apply YlYE|];destruct(coded f)as[b|];[|apply YlYE].
destruct(existsb _ _);[apply Q|apply YlYE].
Qed.
Lemma YlYJ fuel:forall p,near(cquote C2 pq expand rows s1 fuel p)(cquote C2 pq expand rows s2 fuel p)(marked_calls fuel p).
Proof.
induction fuel as[|fuel IH];intro p;[intros n E;discriminate E|].
rewrite !Yl76;destruct(Yl6f C2 pq p);[apply YlYE|].
destruct p;cbn[marked_calls];try apply YlYE.
- exact(YlYF _ _ _ _ 0 _(YlYE _ 0)(IH _)).
- exact(YlYF _ _ _ _ 0 _(YlYE _ 0)(YlYF _ _ _ _ _ _(IH _)(IH _))).
- exact(YlYH _ _ _ _ _ _ _(IH _)(IH _)).
- lazymatch goal with|-near(match ?k with _=>_ end)_ _=>destruct k as[[dst[h|]]|]end;[apply YlYE| |].
all:apply YlYG;lazymatch goal with|-near(if ?w then _ else _)_ _=>destruct w end;[|apply YlYE].
all:exact(YlYF _ _ _ _ 0 _(YlYE _ 0)(YlYI _ _ _ _ _ IH)).
- apply YlYG;exact(YlYF _ _ _ _ 0 _(YlYE _ 0)(YlYF _ _ _ _ _ _(YlYI _ _ _ _ _ IH)(IH _))).
Qed.
End Shift.
  Lemma YlYK C2 pq expand rows s1 s2 mark d fuel p base limit: (forall f,s1 f=None ->s2 f=None/\mark f=false) -> (forall f n,s1 f=Some n ->exists m,s2 f=Some m/\m<=n+(if mark f then d else 0)) ->match cquote C2 pq expand rows s1 fuel p with Some n=>n=?base|None=>false end=true ->marked_calls expand mark fuel p=1 ->d+base<=limit ->exists n,cquote C2 pq expand rows s2 fuel p=Some n/\n<=limit.
Proof.
intros No So X One Li;destruct(cquote C2 pq expand rows s1 fuel p)as[b|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst b.
destruct(YlYJ C2 pq expand rows s1 s2 mark d No So fuel p base Q)as(n&E&Le).
rewrite One in Le;exists n;split;[exact E|lia].
Qed.
End Qdok.
Module Qdol.
Import Qc4B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import Qc4I QW2 Qb6W Qb7m Qb7o QaC Qih Qb7 Qew Qat Qkb QfA Qp8 QZ QT Qc4F Qb7Z Qc4H QU QbS Qan Qah QgI QAg Qb6Y QDm Qb8I Qc4D Qc4Q Qc4E Qc4C QdL QQ Qa9 QcR Qac Qai Qb8H Qb7d Qaf QJ Qc4J Qab QcTW QcTZ Qbv Qawi Q4N QCB Qfi Qk3 QY QaL QaQ QN QQf Qb6X Q6l Qb6V Qau SiteTracker QG Qay QwL QBz QaT QfD QcA QbT QPY.
Import Qeg QlW.
Open Scope N_scope.
Import QJo SiteTracker.
Import QbZv.
  Theorem YlYL(reserve:word 64->N->Prop) {F}(start en b x:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let Inv2:=fun u=>Inv u/\Carry u in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->reached Yba en Ybp b ->reached Ybp b YcB x -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->sourceBase<=w2n msg ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->YbG x msg -> (forall u v,Yl v=Yl u ->Carry u ->Carry v) -> (forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->YlG YcB x Inv2(YuC YewG) ->forall q y,lreach YcB x q y ->Inv2 y.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&T) &Su) & (Slot&Fields) &Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(YPU reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(YxT u v bs tx buf arr msg owns X E Mk)]|exact(YnJ u v msg E Su)]|].
split;[split|];[change(Yj(Yl v)tx 16=Yj x tx 16);now rewrite E|intros aw H off I;change(Yj(Yl v)aw off=Yj x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(Yl v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:YlG YcB x Inv2 Qb6W.account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold Qb6W.account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(YeS YcB x site caller f args body ls rt(Yaa _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yda _ _ _ _ C Here)in Look.
unfold YuC in Vec;apply existsb_exists in Vec as(name&Ns&Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)Ysk).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];cbn[Ysk List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in*.
destruct(Frame(Yl caller)u eq_refl Pre)as((Avail&Su) &Ret&Early).
destruct Avail as(X&Inc&Facts).
destruct(proj1 Facts)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(Y0b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group&Cat).
pose proof(Yez1 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(YiQd reserve start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin&SpanT&Word).
pose proof(Yey3 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:YsU last bs).
{ apply(Yeyy u last bs Origin);[|exact(Yeyz last bs tx msg fence first owns(proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n tx<=w2n(Y8(memory last)tx 40))by(now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT(conj FloorT(Yez3 u last X X Origin(fun _ _ O=>O)CovIx)))))).
destruct(YewF start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep&Slot&Fields).
enough(Old:Inv last).
{ split;[exact(Frame last(Yl last)eq_refl Old)|exact(CF last(Yl last)eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame(Yl caller)u eq_refl Pre)Old(CF(Yl caller)u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk&Buf&Prefix&Index&LC);split;[exact(Yexq start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(Yey3 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(Yey8 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(YewH start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret))off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L&U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:YlG YcB x Inv2(fun f=>YuC Qawi.scan_readers f||Qb6W.account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(YeFr YcB x Inv2[]C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
assert(Pin:Inv2(Yl x)).
{ apply(Frame2 x(Yl x)eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx]. }
intros q y L.
destruct(YgTA YcB x Inv2 C(fun _=>false)_ Calls(fun p Bad=>ltac:(discriminate Bad))checked_account_scan_writers Pin q y L)as[(Py&_)|(p' &y' &B&_)];[|discriminate B].
apply(Frame2(Yl y)y);[destruct y;reflexivity|exact Py].
Qed.
Theorem YlYM(reserve:word 64->N->Prop)input ctxt s0 k out en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let Inv2:=fun u=>Inv u/\Carry u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->reached Ybp b YcB x ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->sourceBase<=w2n msg ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG x msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->(forall p u,reached YcB x p u ->lower<=clock(snd(evaluate(p,u)))) -> (forall u v,Yl v=Yl u ->Carry u ->Carry v) -> (forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) -> (forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yl caller) ->Inv(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) -> (forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yl caller) ->Inv(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->Carry x ->forall q y,lreach YcB x q y ->Inv2 y.
Proof.
intros owns Reg Tables Inv Inv2 D start Base Root Sys Build Scan KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Init Key Nib lo L F I Before Hi Align Stable Words U P Cut CF CV CIdx CCode Cx.
destruct Init as(X0&Inc0&Initial&Mark0);pose proof(Yd6 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Initial))as Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YJ _ _(proj1 M)_ _ Sx)as C.
refine(YlYL reserve start en b x bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Scan Range Msg(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Capture(ex_intro _ X0(conj Inc0(conj Initial Mark0)))Stable CF CV Cx _).
intros site caller f args cmd ls rt Here Call Allowed Entry fin rv Ev[Pre CPre].
change(bool_decide(f=strlit "idx_start_account") ||YuC[strlit "get_code"]f=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[Idx|Code].
- apply bool_decide_spec in Idx;subst f.
pose proof(YeS YcB x site caller _ args cmd ls rt(Yaa _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yda _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_idx_start_account).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(YhS3 start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybt=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))Ybt=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaF=Some(ValWord nib));now rewrite Fr).
pose proof(Cut _ _ At)as Time;rewrite Ev in Time;cbn[snd]in Time.
destruct(YhS2 input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrX x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnJ x u msg Fr Stable)Ev ltac:(lia))as((Tf&Sf) &Obs).
destruct(YPU reserve x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input&Span&Apart&ReadFloor&CovIx).
destruct(YxT x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX&Xb&Xp&IndexCov&LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(YiQc reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Xb Xp Wide IndexCov(conj Input(conj Span(conj Apart(conj eq_refl(YDA u u eq_refl)))))Align(YnJ x u msg Fr Stable)Ev ltac:(lia))as(_&Y&Ext&LookupAfter&NewIndexes&Got&NewSpan&NewSep&Eq40&EndOrigin).
assert(FloorT:w2n tx<=w2n(Y8(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:Yexo u bs tx Y)by(destruct MkX as(Key0&Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _(Cover h r H R S b0 len Piece))]).
destruct(YhSG input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(Build_record_table 40 52 56 8)ltac:(cbn;tauto)D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrX x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnJ x u msg Fr Stable)Ev ltac:(lia))as(_&Peer).
pose proof(YhS9 u fin bs tx msg fence first owns Y(proj1(YrX x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init))Peer PrevMk)as Mk.
enough(Old:Inv(Yl fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia)Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(YxT fin(Yl fin)bs tx buf arr msg owns Y eq_refl(conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(YPU reserve fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl(conj Got(conj NewSpan(conj NewSep(conj FloorT(Yez3 u fin X0 Y EndOrigin Ext CovIx))))))|exact(YnJ fin(Yl fin)msg eq_refl Sf)]|].
pose proof(Yu2 x u fin tx(Yfd owns lo bs arr buf) (YE0 x u tx _ Fr)Obs)as(Dsc&W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold YuC in Code;apply existsb_exists in Code as(nm& [<-|[]] &E);apply bool_decide_spec in E;subst f.
pose proof(YeS YcB x site caller _ args cmd ls rt(Yaa _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yda _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X&Inc&T&Mk) &Sc) & (Slot&Fields) &Early).
destruct(YPU reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(YxT(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover&Xb&Xp&Cov&LC).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct(Yexr u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_&Mf).
destruct(YiQS reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Yg0 u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yexc u fin hp top X H T))as(Done&Origin&NewSpan&Eq40).
assert(FloorT:w2n tx<=w2n(Y8(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:YsU fin bs).
{ apply(Yeyy u fin bs Origin);[|exact(Yeyz fin bs tx msg fence first owns(proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(YhS8 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(YhS8 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:YB7 fin bs(Yg0 u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(YhS5 u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X(Yg0 u fin X)Mu Sk Ord(proj1 Tu)LC(fun p len O=>or_introl O)Mf Ev)as FinalCov.
pose proof(YhS4 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(YnJ(Yl caller)u msg eq_refl Sc)Ev)as Sf.
destruct(YhS0 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev)as((Slot' &Fields') &W).
enough(Old:Inv(Yl fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(Yg0 u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(YPU reserve fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Done(conj NewSpan(conj NewSep(conj FloorT(Yez3 u fin X(Yg0 u fin X)Origin(fun _ _ A=>or_introl A)CovIx))))))|exact(YxT fin(Yl fin)bs tx buf arr msg owns _ eq_refl(conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(YnJ fin(Yl fin)msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;destruct(Words a A)as(_&_&_&_&base&len&Own&Word).
exact(eq_trans(W base len a Own Word(Selected a A))(Early a A)).
Qed.
End Qdol.
Module Qdom.
Import QwL QW2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6l QQ QG QY Qab QN QT Qaf QJ Qp8 Qb7 Qay Qeg Qa9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R QaC QZ Qat QbS QU QbT QfA QcA QfD Qaf SiteTracker QJ.
Import alignment.
Import Qc4D QAg QgI Qb6Y QboP QUh QauL Qew QcR Qan Qai QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4E Qc4F.
Import panLang.
Import Qc4G QUH QcE QfC Qag QUN QAg Qau QaT QbA Qa0.
Local Abbreviation YHu:=(While outer_guard YcB).
Import Qk3 QPY Qau Qc4X.
  Import Qc4y QbZv QaW QJo Qdol.
  Inductive rows_from {F}(g:exp 64)(p:prog 64)(s:state 64 F):state 64 F ->Prop:= |rows_none:rows_from g p s s|rows_next x y r w:rows_from g p s x ->eval x g=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(p,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->rows_from g p s y.
Lemma YlYN {F} g p(s x:state 64 F):rows_from g p s x ->clock x<=clock s.
Proof.
induction 1 as[|x y r w Rx IH G Nz Ck E O];[lia|].
pose proof(evaluate_clock _ _ _ _ E)as T;change(clock(dec_clock x))with(clock x-1)in T;lia.
Qed.
Theorem YlYO(reserve:word 64->N->Prop)input ctxt s0 k out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW b u tx/\forall a,wanted a ->memory u a=memory b a in let Inv2:=fun u=>Inv u/\Carry u in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->reached Ybp b YHu first_head ->Yl first_head=Yl b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock hd -> (forall u v,Yl v=Yl u ->Carry u ->Carry v) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->Carry b ->rows_from outer_guard YcB first_head hd ->Inv2 hd/\reached YHu first_head YHu hd/\ forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(YcB,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach YcB(dec_clock hd)q y ->Inv2 y.
Proof.
intros owns Reg Tables Inv Inv2 InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Build)as OutB.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root OutB))as Cb.
destruct Init as(X0&Inc0&Strong&Mark0);pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Strong))as Init.
destruct(proj1 Init)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Row&_).
destruct(Ybo b tx tx_rows fs(Build_record_table 16 20 24 32)Row(or_intror(or_introl eq_refl)))as(pre&item&post&_& (Cell&_)).
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&Tu&Mk) &Su) &Dsc&W).
split;[split;[exists X;split;[exact Inc|];split;[|exact(YxT u v bs tx buf arr msg owns X E Mk)];exact(YPU reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Tu)|exact(YnJ u v msg E Su)]|].
exact(Yu2 b u v tx wanted(conj Dsc W)(YE0 u v tx wanted E)). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Start:Inv(Yl first_head)).
{ apply(Frame b _(eq_trans(Id first_head)Entry));exact(conj(conj(ex_intro _ X0(conj Inc0(conj Strong Mark0)))Stable)(YE0 b b tx wanted eq_refl)). }
assert(Start2:Inv2(Yl first_head))by(exact(conj Start(CF b _(eq_trans(Id first_head)Entry)Cb0))).
assert(Step:forall x u r,reached YHu first_head YcB x ->evaluate(YcB,x)=(r,u) ->(r=None \/r=Some panSem.Continue) ->lower<=clock u ->Inv2(Yl x) ->Inv2(Yl u)).
{ intros x u r It Ev Normal Time[Prior CPrior].
pose proof(CF _ x(eq_sym(Id x))CPrior)as CPx.
pose proof(YiI YcB account_scan_normal_fallthrough x u r Ev)as Ordinary.
assert(Er:r=None)by(destruct Normal as[-> | ->];[reflexivity|cbn in Ordinary;tauto]);subst r.
destruct(Frame _ x(eq_sym(Id x))Prior)as((Tx&Sx) &Dsc&W).
pose proof(reached_trans _ _ _ _ _ _ Visit It)as At.
pose proof(YeAn b x tx(Yq item)Cb Ts Cell At)as Saved.
assert(Capture:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ intros aw Arg;unfold Ya in Saved,Arg;rewrite Saved in Arg;injection Arg as<-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)Ybt=Some(ValWord buf)).
{ rewrite(proj2(Yaj _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out x _ D Root(reached_trans _ _ _ _ _ _ OutB At)),<-(Yks input ctxt s0 k out b _ D Root OutB);exact Nib. }
destruct(YiQf reserve input ctxt s0 k out en b x u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P ltac:(lia)CF(LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx)CPx Ev)as((End&Du&Wu) &Cu).
apply(Frame2 u _(Id u));exact(conj(conj End(Yu2 b x u tx wanted(conj Dsc W)(conj Du Wu)))Cu). }
assert(I0:Inv2 first_head)by(apply(Frame2(Yl first_head)first_head);[destruct first_head;reflexivity|exact Start2]).
assert(Prefix:forall a c,rows_from a c first_head hd ->a=outer_guard ->c=YcB ->Inv2 hd/\reached YHu first_head YHu hd).
{ clear Rows;intros a c Rs;revert Cut;induction Rs as[|x y' r w Rs IH G Nz Ck B Cont];intros Cut -> ->;[exact(conj I0(reached_root _ _))|].
pose proof(evaluate_clock _ _ _ _ B)as Tick;change(clock(dec_clock x))with(clock x-1)in Tick.
assert(Cx:lower<=clock x)by(lia).
destruct(IH Cx eq_refl eq_refl)as(Ix&Rx).
assert(It:reached YHu first_head YcB(dec_clock x))by(eapply reached_child;[exact Rx|exact(while_body_run _ _ _ _ G Nz Ck)]).
assert(Pd:Inv2(Yl(dec_clock x)))by(apply(Frame2 x);[rewrite Id,YgT8;reflexivity|exact Ix]).
pose proof(Step(dec_clock x)y' r It B Cont Cut Pd)as Py.
split;[apply(Frame2(Yl y')y');[destruct y';reflexivity|exact Py]|].
eapply reached_child;[exact Rx|exact(while_next_run _ _ _ _ _ _ G Nz Ck B Cont)]. }
destruct(Prefix _ _ Rows eq_refl eq_refl)as(Ih&Rh);split;[exact Ih|split;[exact Rh|]].
intros w r0 v G Nz Ck Ev0 Cont0 Late q y Lb;pose proof Ih as Ix;pose proof Rh as Rx;rename hd into x0.
set(x:=dec_clock x0)in*.
assert(It:reached YHu first_head YcB x)by(eapply reached_child;[exact Rx|exact(while_body_run _ _ _ _ G Nz Ck)]).
assert(Prior:Inv(Yl x)/\Carry(Yl x))by(apply(Frame2 x0);[unfold x;rewrite Id,YgT8;reflexivity|exact Ix]).
destruct Prior as[Prior CPrior].
pose proof(CF _ x(eq_sym(Id x))CPrior)as CPx.
destruct(Frame _ x(eq_sym(Id x))Prior)as((Tx&Sx) &Dsc&W).
pose proof(reached_trans _ _ _ _ _ _ Visit It)as At.
pose proof(YeAn b x tx(Yq item)Cb Ts Cell At)as Saved.
assert(Capture:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ intros aw Arg;unfold Ya in Saved,Arg;rewrite Saved in Arg;injection Arg as<-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)Ybt=Some(ValWord buf)).
{ rewrite(proj2(Yaj _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out x _ D Root(reached_trans _ _ _ _ _ _ OutB At)),<-(Yks input ctxt s0 k out b _ D Root OutB);exact Nib. }
assert(TimeAll:forall p u,reached YcB x p u ->lower<=clock(snd(evaluate(p,u)))).
{ intros p u R;pose proof(YaP _ _ _ _ R)as T;rewrite Ev0 in T;cbn[snd]in T;lia. }
pose proof(YlYM reserve input ctxt s0 k out en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P TimeAll CF(LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx)CPx q y Lb)as((End&Du&Wu) &Cu).
exact(conj(conj End(Yu2 b x y tx wanted(conj Dsc W)(conj Du Wu)))Cu).
Qed.
End Qdom.
Module Qdon.
Import Qcmb Qcb QaJ Qcmt Qciu Qcmc Qcms QZW Qlz Qcmu Qns Qmi Qbj Qak Qac QDb QTu QuS QIg QfD QUN Q9G Qfk Qaj QQ QOy QOk QMh QuX QcnT QcnU QMq Qsf QXg QLt Qtf Qaa Qar.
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
Import QVS QXX Qcx.
Import Qdr QE3.
Import Qb7 QcR Qqx QRy QCv QXE QQy QNn Qm9 QA8 QcC QkZ QWD QVE QBi QrH Qk3 QAj QbW QQf QXq Qa7.
Import QL9 QUD.
Import QaC Qew Qat QfA QbS Qan QgI QAg Qa9 Qai QaQ QG Qay QwL Qd2 QJo Qau QaT Qae QYk QN QT QJ QaP QcA QbT Qao QY Qab Qeg QeF Qcmb Qcb QaJ Qcmt Qciu Qcmc Qcms QZW Qlz Qcmu Qns Qmi Qbj Qak Qac QDb QTu QuS QIg Qaa QfD QUN Q9G Qfk Qaj QQ QOy QOk QMh QuX QcnT QcnU QMq Qsf Qtf QXg QLt Qar.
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
Import QaC QcC Qb7 QbW Qew Qat QfA QT QbS Qan QgI QAg Qa9 QcR Qai QJ Qab Qqx QrH QQy QA8 QRy QNn QBi QCv QJo Qk3 QN Qau QG Qay QwL QAj QcA QbT Qae Qd2 QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QQf QXq Qa7 QL9 Qdr Qcx.
Import QE3 QVS QUD QXX QaT QUE Qtm Qfk QrH Qun QY Qab Qae Qau QbW Qk3 QeF QPq QI2 Qcon Qd0e QJo QYk QNn QET QaQ Q6e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QfA Qda0 QdZx.
Import Qdom QwL QgI SiteTracker QJo.
    Lemma YlYP input ctxt s0 k(out en b first_head hd y:state 64 HostMemory.HostMemory)bs tx msg fence first owns q w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->reached Ybp b(While outer_guard YcB)first_head ->reached(While outer_guard YcB)first_head(While outer_guard YcB)hd ->eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->lreach YcB(dec_clock hd)q y ->YZ y bs tx msg fence first owns ->FLOOKUP(globals y)(strlit "sk_buf")=Some(ValWord(YD bs)).
Proof.
intros D start Root Sys Build Visit Rh G Nz Ck Ly Rt.
pose proof(reached_child _ _ _ _ _ _ Rh(while_body_run _ _ _ _ G Nz Ck))as It.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Build)(reached_trans _ _ _ _ _ _ Visit It))(SiteTracker.Yaa _ _ _ _ Ly))as Path.
destruct(Qp8.YoU input ctxt s0 k out q y D Root Path)as(bs' &B&Sk).
destruct Rt as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&B2&_).
rewrite B in B2;injection B2 as ->;exact Sk.
Qed.
Definition YlYQ {F}(y:state 64 F):Prop:=exists bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X(reserve:word 64->N->Prop),YqM reserve y bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\Ydf y bs tx buf arr msg owns X/\YbG y msg/\ exists lo hi,owns=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)lo hi/\ Yal bs tx/\FLOOKUP(globals y)(strlit "sk_buf")=Some(ValWord(YD bs)).
Definition YlYR {F}(lower:N)(first_head:state 64 F):Prop:=forall hd,rows_from outer_guard YcB first_head hd ->forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(YcB,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach YcB(dec_clock hd)q y ->YlYQ y.
Theorem YlYS packet input ctxt s0 fuel(sys en b first_head:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag sys ->reached Yag sys Yba en ->reached Yba en Ybp b ->Yl b=Yl en ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yas out ->reached Yas out Yba en ->YjWt packet sys out en b bs pl rows n bo arr) ->YdQ start en bs arr ->YlYR lower first_head.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 NibOrder Sponge PL Key BO Bound BA Prior Sites Cached hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YJL start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(YivK start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yay _ _ _ _ ToEn);pose proof(Yay _ _ _ _ Build);pose proof(Yay _ _ _ _ Visit);pose proof(YlYN _ _ _ _ Rows);pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia. }
destruct(Yiva start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Yivb ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YMT _ _ _ Code Route key J).
exact(YMT _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Yix2 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Yivc start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybt=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybt=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Yiwx sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys h ix ->w2n dir<=w2n(Yq ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Yix3 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yal bs tx)by(unfold Yal;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Yoe tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(Y53 tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Yivj sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yl en)top);rewrite<-Frame;exact Htop. }
destruct(Yiwz sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(Y4V sys b(YBp sys en b AcOrigin(YEg en b Frame))Origin Pair0)as Pair.
destruct(Yix4 sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->YdF b dir(YiK c l))by(intros c l[]).
assert(Limit0:YdF b dir(YnN Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Yxo b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbG b msg).
{ pose proof(YwI en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YB4 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnM b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yaz en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(YpV en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yaz b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YT0 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(Y0q sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Ygt pl bo a ->Yfd region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YyO bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YA p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfd;rewrite Yo by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
destruct Init as(X0&_&Reg0&Mk0).
destruct(YlYO _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia) (fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
do 18 eexists;exists X;eexists;exact(conj Rx(conj Wx(conj Sx(ex_intro _ packet(ex_intro _ stop(conj eq_refl(conj Ord(YlYP input ctxt s0 fuel out en b first_head hd y bs tx msg fence first _ q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly(proj1(proj1 Rx)))))))))).
Qed.
End Qdon.
Module Qdoo.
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
Import QN QT QU Qdc QhT Qbb Q6t QfC QaZ QUo Q5i QaO Qab QrI Q9B QZ QaP Qf4 QQ Qad Qax Qar8.
Import panSem.
Import panProps.
Import QU QT QQ QN QbY QaA.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QJ Qe3 QaO QhC QaR Qbw Qad Qax Qo8 Qc6.
Import Classical.
Import QcL Qad Qbw QDX QEu.
Import List.
Import Base.
Import QaA QbY QaR QQ.
Import Q5i Q6t IRPreSettled QdVP QdVQ.
Import QaHY Q9B Qar8 QaO Qo8 Qc6 QcL QEu.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVR.
Lemma YlYT {F}(s:state 64 F)p b:(has_heap s->calm s p b)->calm s p b.
Proof. intros A M H;exact(A H M H). Qed.
Import QdVT.
  Section Wide.
Variable width:N.
Hypothesis Wd:width=16 \/width=24 \/width=40.
Let Wb:16<=width<=40. Proof. destruct Wd as[->|[->| ->]];lia. Qed.
Definition wide {F}(s:state 64 F)(l:word 64)(n:N):Prop:=exists data cap,Ye4 s l data n cap/\n<=cap/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n Yy.
Definition Y6G:N:=15728640.
Lemma YlYU {F}(s:state 64 F)l n off v:mapped s ->Ya s(strlit "l")l ->wide s l n ->off<=16 ->eval s(panLang.Load One(Op asm.Add[Var Local(strlit "l");Const(n2w off)]))=Some v ->n<=Y6G.
Proof.
intros M L(data&cap&_&Le&Lo&Hi)Off E;destruct(Yl7M s l off v M L E)as(D&_).
pose proof(proj1(YkKm _ D))as B.
change(w2n Yy)with 2952790016 in Hi.
assert(w2n(l+n2w off)%w=w2n l+off)as Eq.
{ unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite(N.mod_small off)by lia;apply N.mod_small;lia. }
rewrite Eq in B;unfold Y6G;nia.
Qed.
Definition YlYV {F}(n:N)(l:word 64)(s:state 64 F)(m:N):Prop:=exists i,m+i=n/\Ya s(strlit "i")(n2w i) /\Ya s(strlit "n")(n2w n) /\Ya s(strlit "esz")(n2w width).
Lemma YlYW {F}(s:state 64 F):mapped s ->Ya s(strlit "esz")(n2w width) ->calm s YNF step_fee.
Proof.
intros M E;unfold YNF.
by_seq 680 15;[unfold step_fee;lia| |intros;by_quote].
by_if 660 5;[fee|intros _ _ _|intros _;by_quote].
unfold YdzM;by_seq 630 25;[lia| |intros;by_quote].
unfold YdzK,copy_call;by_if 560 5;[fee|intros _ _ _|intros _;by_quote].
assert(Cf:Yl7J width<=518)by(destruct Wd as[->|[->| ->]];vm_compute;discriminate).
by_drop(Yl7J width);[revert Cf;generalize(Yl7J width);intros cw Cf;fee|].
exact(Yl7K s _ _(loc "esz")width M E ltac:(change(dimword 64)with 18446744073709551616;lia)).
Qed.
Lemma YlYX {F}(s t:state 64 F)l n:memory t=memory s ->wide s l n ->wide t l n.
Proof. intros M(data&cap&V&R);exists data,cap;split;[unfold Ye4,Yj in*;rewrite M;exact V|exact R]. Qed.
Lemma YlYY {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->wide s l n ->calm s(Yh guestFn_bal_list_remove_idx)(remove_fee Y6G).
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(Ykf(strlit "l")8)(Dec(strlit "p")One(Ykf(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq(While remove_guard YNF)(panLang.Return(Const(n2w 0)))))))(remove_fee Y6G)).
by_dec(50+(20+step_fee)*(Y6G+1));[unfold remove_fee;fee|].
intros v V _;pose proof(YlYU s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&_) &_).
pose proof(YJ5 s l 8 _ v L Nn V)as ->.
by_dec(40+(20+step_fee)*(Y6G+1));[fee|intros v2 _ _].
by_dec(30+(20+step_fee)*(Y6G+1));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
by_seq(20+(20+step_fee)*(Y6G+1))5;[lia| |intros;by_quote].
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:YlYV n l y n).
{ exists 0;split;[apply N.add_0_r|unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[reflexivity|exact E]]]. }
clearbody y.
refine(YWs _ _ _ _ _(Yl7I(YlYV n l)remove_guard YNF step_fee eq_refl _ n y I)).
{ transitivity(20+(20+step_fee)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r,N.add_le_mono_r;vm_compute;discriminate]. }
intros u m w(i&Eq&Ih&Nh&Eh)Mu G Nz;split;[exact(YlYW(dec_clock u)Mu Eh)|].
intros z r Run Rep;pose proof(YdzR(dec_clock u)z i r Ih Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
- exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
- exists(m-1);split;[lia|exists(i+1);split;[lia|]].
unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nh|exact Eh]].
Qed.
Definition YlYZ:N:=39300+grow_fee.
Lemma YlYa {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->wide s l n ->calm s(Yh guestFn_lst_push)YlYZ.
Proof.
intros M L E Li;unfold Yh,guestFn_lst_push;cbn[panLang.body];unfold YlYZ.
by_dec(39290+grow_fee);[fee|].
intros v V _;pose proof(YlYU s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data&cap& (_&Nn&Cp) &NC&Lo&Hi).
pose proof(YJ5 s l 8 _ v L Nn V)as ->.
by_dec(39280+grow_fee);[fee|intros v2 V2 _].
pose proof(YJ5(set_var(strlit "n")(ValWord(n2w n))s)l 16 _ v2 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)Cp V2)as ->.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(Cy:Ya y(strlit "cap")(n2w cap))by reflexivity.
assert(I:Ya y(strlit "n")(n2w n) /\Ya y(strlit "esz")(n2w width)).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact E]. }
assert(My:mapped y)by exact M;clearbody y;destruct I as(Ny&Ey).
by_seq(39240+grow_fee)30;[lia| |intros;by_quote].
by_if(39220+grow_fee)5;[fee|intros _ _ _|intros _;by_quote].
apply YlYT;intro Hy.
by_bind Yl7P(220+grow_fee);[unfold Yl7P,Yc2W;fee|exact(Yl7Q y _ My)|].
intros body ls rt v3 z En Run Mz Same.
assert(Z:n=0).
{ destruct En as(vs&A&Lk&_);rewrite(proj1 My)in Lk.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex Lk)as(w& -> &Hw& ->).
destruct(Y87(set_locals ls(dec_clock y))z w v3 My Hy Hw Run)as(Drop&_).
change(room(set_locals ls(dec_clock y)))with(room y)in Drop.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Cy,Ey;rewrite Cy,Ey in A;cbn in A.
rewrite !word_mul_n2w in A;injection A as<-.
change(room z+w2n(n2w(width*cap*2):word 64)<=room y)in Drop.
rewrite w2n_n2w in Drop;change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616 in Drop.
rewrite N.mod_small in Drop by nia;nia. }
by_seq(160+grow_fee)30;[lia| |intros;by_quote].
by_drop grow_fee;[fee|].
lazymatch goal with|-Yl71 ?x _[?d;?q;?e]_=>assert(G:eval x e=Some(ValWord(n2w(width*n))))end.
{ cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ya in Ny,Ey.
repeat(destruct(decide _);try congruence);rewrite Ny,Ey;cbn;rewrite word_mul_n2w;reflexivity. }
intros body2 ls2 rt2 En2.
lazymatch type of En2 with QJ.entry_call ?w _ _ _ _ _=>destruct(Yl7K w _ _ _(width*n)Mz G ltac:(unfold Y6G in Short;change(dimword 64)with 18446744073709551616;lia)body2 ls2 rt2 En2)as(Fl&Ca)end.
split;[exact Fl|refine(YWs _ _ _ _ _ Ca);rewrite Z,N.mul_0_r;apply N.le_refl].
Qed.
Definition YlYb:N:=150+(19*(Y6G+1)+YlYZ).
Lemma YlYc {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->wide s l n ->calm s(Yh guestFn_lst_upsert_idx)YlYb.
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(Ykf(strlit "l")8)(Dec(strlit "p")One(Ykf(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq YBK Ydzb))))YlYb);unfold YlYb.
by_dec(140+(19*(Y6G+1)+YlYZ));[fee|].
intros v V _;pose proof(YlYU s l n 8 v M L Li ltac:(lia)V)as Short.
pose proof Li as(data&cap& (D0&Nn&_) &_).
pose proof(YJ5 s l 8 _ v L Nn V)as ->.
by_dec(130+(19*(Y6G+1)+YlYZ));[fee|intros v2 V2 _].
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YJ5 _ l 0 data v2 L1 D0 V2)as ->.
by_dec(120+(19*(Y6G+1)+YlYZ));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l/\Ya y(strlit "p")data/\YlYV n l y n).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact L|split;[reflexivity|]].
exists 0;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[apply N.add_0_r|split;[reflexivity|split;[reflexivity|exact E]]]. }
assert(My:mapped y)by exact M;pose proof(YlYX s y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw&Py&I).
by_seq(60+19*(Y6G+1))(40+YlYZ);[lia| |].
- unfold YBK;refine(YWs _ _ _ _ _(QdVS.charged_once(fun u m=>YlYV n l u m/\Ya u(strlit "p")data)remove_guard YdzY 50 15 eq_refl _ n y(conj I Py))).
{ transitivity(60+19*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r;vm_compute;discriminate]. }
intros u m w((i&Eq&Ih&Nh&Eh) &Ph)Mu G Nz;split;[by_quote|].
split;[exact(upsert_skip_fee(dec_clock u)data i width Ih Ph Eh)|].
intros z r Run Rep;pose proof(YdzZ(dec_clock u)z data i width r Ih Ph Eh Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
+exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
+exists(m-1);split;[lia|split;[exists(i+1);split;[lia|]|]];unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;[split;[reflexivity|split;[exact Nh|exact Eh]]|exact Ph].
- intros q R Mq _;destruct I as(i&_&_&_&Ey).
pose proof(YF5 YBK eq_refl y q _(proj1 My)R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybf(strlit "l")YBK eq_refl _ _ _ R Logic.I);exact Lw).
assert(Wq:Ya q(strlit "esz")(n2w width))by(unfold Ya;rewrite(Ybf(strlit "esz")YBK eq_refl _ _ _ R Logic.I);exact Ey).
pose proof(YlYX y q l n Mem Ly)as Lq2;clear - Wd Wb Mq Lq Wq Lq2.
unfold Ydzb;by_bind YlYZ 25;[fee| |intros;by_quote].
intros body ls rt En;pose proof(YxX q "lst_push" _ body ls rt _ Mq En ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l/\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w width)).
{ destruct En as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq,Wq;rewrite Lq,Wq in A;injection A as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;split;reflexivity. }
exact(YlYa(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(YlYX q _ l n eq_refl Lq2)).
Qed.
End Wide.
End Qdoo.
Module Qdop.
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
Import QN QT QU Qa6 QlW QQ Qbb QqB QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QQ.
Import list.
Import QwM.
Import QN QT QU Qdc Qbb QfC Q5i QaO Qab QZ QaP QQ QJ Qeg.
Import panSem.
Import QfA QbJ QJ QaX QQ Qap QaA QT QU QN QdP QaR QaO Qab QZ Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import QQ QJ QN QT QU Qbs QaI QaX QaT QZ QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import Qap QaA QbY Qdc QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker Qanb.
Import alist.
Import QcK Q5G.
Import QhK QaO Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat QZ QQm Qau Qbs QN QT QJ QU QQ QaX QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbJ QU QaX.
Import QN1 Qb0z QZ QQ QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QZ QaN Qfx Qfp Qau QU QaA Qap Qbs QhK QcYT QcYU QT QQ QaI QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QsD QpI Qsc Qpz QN3 QcfU QcfT QcfS QcfK QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT Q8L Qat Qpe Q0K QlO QhE Qjw QcU QcF Qfp Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 Qmi QiH Qjg QcZK QcY8.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QaO QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI QT QU Qao QN QQ Qap QaA QZ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW QbsK.
Import QD2 QRs QbRT QgG Qbr QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN Qbgf QbO Qt4 QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QaO QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ QZ Qfx QaI QJ Qa5 Qap QaA QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qdc QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb QU.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer Qap QaA QaX QT Qom QaMh Qzs QQ QaO QCy Qcw QAm QbLX QbF Qt4 Qao QtQ.
Import QZ Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QAZ QN QkH.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QT.
Import QU Qat QN QaI QJ.
Import FrameIterationWork.
Import Qa5 Qjv QkI QZ Qab QgA QfJ QmF QgG Qa3 QpW Qbr Qap QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qmo QSD.
Import Qun.
Import FrameIterationWork Qa5 QaR QiH Qpg Qsg.
Import Qrc Qpz QhE QaA QbF Qa3 Qap Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw.
Import BBCopy.
Import QpI Qpe Qh0 Qbr QsI Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QaO QhS Qms Qhi Qgq Qj0 Qh8.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qdr Qab QaP QT QU QQ QJ QN QEx Qau Qiq QZ Qat QaT QDo QtL QPI QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd QaI.
Import Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QJ QN QT QU QQ QbX QZ QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import QZ Qa7.
Import QcK QaP QU QEx Qc4 Qke Qdr QqC QJ Qab QQ QN QT QaT QcvF QcvH QctR QGd Q63 Q2M Qau QdDw Qc3X Qp8 QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Q9R QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QaN QdDv QdDz QdE0 QdE4 QdDy QdES QdEo QdFk.
Import QdBm Qau.
Import QaR Qe3 QU QT QN QQ QdW Qgr Qap QaA QJ QbY QaT Qau QZ QcIx QcJ1 QdEo QcJb.
Import QdDc QcJL QcJV QdIT QdKF QsF QdKJ QdKL.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qdc Qbb QfC Q5i.
Import QN Qf1 QZh.
Import Qap QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8.
Import SiteTracker QaxA QiQ.
Import QJ QaO Qeg QwM Qab QaN QT QU.
Import QaP ProtectedGlobal.
Import QaT.
Import QZA QTP QZ Qa7 Qau QQ Q26 Qata QdVU Qc6 QcL QdVP QdVQ QdVR QdVV QdVX.
Import extra.
Import QdVY QBq Qdoo Qarq Qarr Qars Q5i.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Definition list_field(k:account_list_kind):exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "ad");Const(n2w(Yu6 k))]).
Definition YlYd(k:account_list_kind)(rest:prog 64):prog 64:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")] (DecCall(strlit "e")One(strlit "lst_upsert_idx")[list_field k;Const(n2w(Yul k));Var Local(strlit "idx")]rest).
Definition rest_of(p:prog 64):prog 64:=match p with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example balance_exact:Yh guestFn_add_balance_change=YlYd BalanceList(rest_of(Yh guestFn_add_balance_change)).
Proof. vm_compute;reflexivity. Qed.
Example code_exact:Yh guestFn_add_code_change=YlYd CodeList(rest_of(Yh guestFn_add_code_change)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlYe k:Yul k=16 \/Yul k=24 \/Yul k=40.
Proof. destruct k;cbn;auto. Qed.
  Definition account_lists {F}(s:state 64 F)(records:word 64->Prop):Prop:=forall ad,records ad ->forall k,exists l n,Yj s ad(Yu6 k)=Word l/\wide(Yul k)s l n.
Lemma YlYf {F}(s t:state 64 F)records:Yl t=Yl s ->account_lists s records ->account_lists t records.
Proof.
intros E A ad R k;destruct(A ad R k)as(l&n&G&L);pose proof(f_equal(@memory 64 F)E)as Mm;change(memory t=memory s)in Mm.
exists l,n;split;[unfold Yj in*;rewrite Mm;exact G|exact(YlYX _ s t l n Mm L)].
Qed.
Section Change.
Context {F:Type}.
Implicit Type s:state 64 F.
Lemma YlYg s q b records acc addr:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->Yp6 s acc records ->Ya s(strlit "addr")addr ->floor_ok q=true -> (forall(u:state 64 F)v,mapped u ->FLOOKUP(locals u)(strlit "ad")=Some v ->(forall rec,v=ValWord rec ->records rec/\Yl u=Yl s) -> (forall x,x<>strlit "ad" ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) ->calm u q b) ->calm s(DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]q)(ensure_fee+(50+b)).
Proof.
intros M Hh Acc Ra Outer A Fl Rest.
refine(YWs _ _ _ _ _(Yl72 s _ _ _ _ q ensure_fee b Fl _ _)).
{ change(YF(DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]q))with(YF(DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]Skip)).
assert(YF(DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]Skip)<=50)by(vm_compute;discriminate).
lia. }
{ intros body ls rt En.
destruct(Yl7C s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply YJp;vm_compute;reflexivity|].
lazymatch goal with|-calm ?w _ _=>exact(ensure_calm(fun _ _=>False)w acc addr M Acc eq_refl(YNI s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(Yl7C s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En.
apply(Rest _ v);[exact Mz|apply YsC| |intros x Nx;rewrite YmM by exact Nx;reflexivity].
intros rec ->.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
destruct(Ye85 en z acc addr rec records M Acc eq_refl Outer B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yl entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yl fin)=room(Yl z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yl entry)=room(Yl en));rewrite Fe;reflexivity).
lia.
Qed.
  Lemma field_read s(u:state 64 F)k rec records v e:records rec ->Yl u=Yl s ->account_lists s records ->FLOOKUP(locals u)(strlit "ad")=Some(ValWord rec) ->e=list_field k ->eval u e=Some v ->exists l n,v=ValWord l/\wide(Yul k)u l n.
Proof.
intros Hr Fr Lists Ms ->E;destruct(YlYf s u records Fr Lists rec Hr k)as(l&n&Gl&Wl).
unfold list_field in E;cbn[extra.OPT_MMAP eval]in E;rewrite Ms in E;cbn in E;rewrite !(proj1 WORD_ADD_0)in E.
destruct(classical_dec _)in E;[|discriminate E].
unfold Yj in Gl;rewrite Gl in E;injection E as<-;exists l,n;split;[reflexivity|exact Wl].
Qed.
Lemma field_word(u:state 64 F)k v:eval u(list_field k)=Some v ->forall v0,FLOOKUP(locals u)(strlit "ad")=Some v0 ->exists rec,v0=ValWord rec.
Proof.
intros E v0 Ms;unfold list_field in E;cbn[extra.OPT_MMAP eval]in E;rewrite Ms in E.
destruct v0 as[[rec]|vs'|nm fs];cbn in E;try discriminate E;exists rec;reflexivity.
Qed.
Definition YlYh:N:=ensure_fee+(300+YlYb).
Definition YlYi(k:account_list_kind)(rest:prog 64):prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[list_field k;Const(n2w(Yul k));Var Local(strlit "idx")]rest.
Theorem YlYj s k rest records acc addr idx:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->Yp6 s acc records ->account_lists s records ->Ya s(strlit "addr")addr ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->floor_ok(YlYi k rest)=true ->floor_ok rest=true -> (forall u:state 64 F,mapped u ->calm u rest 100) ->calm s(YlYd k rest)YlYh.
Proof.
intros M Hh Acc Ra Outer Lists A I Fl Fr Rest;unfold YlYd,YlYh.
refine(YWs _ _ _ _ _(YlYg s _(250+YlYb)records acc addr M Hh Acc Ra Outer A Fl _)).
{ lia. }
intros u v Mu Ms Hit Os.
refine(YWs _ _ _ _ _(Yl72 u _ _ _ _ rest YlYb 100 Fr _ _)).
{ change(YF(YlYi k rest)+(YlYb+100)<=250+YlYb).
assert(YF(YlYi k rest)<=150)by(destruct k;vm_compute;discriminate).
lia. }
2:{ intros;apply Rest;assumption. }
intros b5 l5 r5 E5;pose proof(YxX u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP]in A5.
destruct(eval u(list_field k))as[lv|]eqn:Ev;[|discriminate A5].
destruct(field_word u k lv Ev v Ms)as(rec& ->).
destruct(Hit rec eq_refl)as(Hr&Fu).
destruct(field_read s u k rec records lv _ Hr Fu Lists Ms eq_refl Ev)as(lw&used& -> &Wl).
cbn[eval]in A5;rewrite Os in A5 by discriminate;rewrite I in A5;injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-calm ?w _ _=>exact(YlYc _(YlYe k)w lw used Mu eq_refl eq_refl(YlYX _ u w lw used eq_refl Wl))end.
Qed.
  Lemma YlYk(s:state 64 F)t r j:evaluate(nonce_step,s)=(r,t) ->YkU r=true ->source_work YF nonce_step s=Some j ->j<=15.
Proof.
intros E Rep W;unfold nonce_step in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s Ye3N)as[[[w]| | ]|]eqn:G in E,W;try solve[injection E as<- <-;discriminate Rep].
destruct(negb _)eqn:D in E.
- destruct(evaluate(Ye3M,s))as[[res|]u]eqn:R in E;[|contradiction(Ye3O _ _ _ R)].
injection E as<- <-;pose proof(Ye3O _ _ _ R)as X;destruct res;try discriminate Rep;contradiction X.
- rewrite D in W;rewrite(evaluate_eqn Skip)in W;cbn[evaluate_body]in W.
injection W as<-;vm_compute;discriminate.
Qed.
Definition YlYl(n:N)(s:state 64 F)(m:N):Prop:=exists i,m+i=n/\Ya s(strlit "i")(n2w i) /\Ya s(strlit "n")(n2w n).
Definition nonce_fee:N:=ensure_fee+(400+(19*(Y6G+1)+YlYZ)).
Definition nonce_tail:prog 64:=Dec(strlit "l")One(list_field NonceList)Ye3V.
Example nonce_exact:Yh guestFn_add_nonce_change=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]nonce_tail.
Proof. vm_compute;reflexivity. Qed.
Theorem YlYm s records acc addr:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->Yp6 s acc records ->account_lists s records ->Ya s(strlit "addr")addr ->calm s(Yh guestFn_add_nonce_change)nonce_fee.
Proof.
intros M0 Hh Acc Ra Outer Lists A;rewrite nonce_exact;unfold nonce_fee.
refine(YWs _ _ _ _ _(YlYg s nonce_tail(350+(19*(Y6G+1)+YlYZ))records acc addr M0 Hh Acc Ra Outer A ltac:(vm_compute;reflexivity)_)).
{ lia. }
intros u v0 M Ms Hit Os;unfold nonce_tail.
by_dec(300+(19*(Y6G+1)+YlYZ));[fee|].
intros lv Ev _.
destruct(field_word u NonceList lv Ev v0 Ms)as(rec& ->).
destruct(Hit rec eq_refl)as(Hr&Fu).
destruct(field_read s u NonceList rec records lv _ Hr Fu Lists Ms eq_refl Ev)as(l&n& -> &Li0).
cbn[Yul]in Li0.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(M1:mapped s1)by exact M.
assert(L:Ya s1(strlit "l")l)by(unfold Ya,s1;apply YsC).
assert(Li:wide 16 s1 l n)by exact(YlYX _ u s1 l n eq_refl Li0).
clearbody s1;clear - M1 L Li;unfold Ye3V.
assert(Wd:16=16 \/16=24 \/16=40)by(left;reflexivity).
by_dec(280+(19*(Y6G+1)+YlYZ));[fee|].
intros v V _;pose proof(YlYU 16 Wd s1 l n 8 v M1 L Li ltac:(lia)V)as Short.
pose proof Li as(data&cap& (D0&Nn&_) &_).
pose proof(YJ5 s1 l 8 _ v L Nn V)as ->.
by_dec(260+(19*(Y6G+1)+YlYZ));[fee|intros v2 V2 _].
by_dec(240+(19*(Y6G+1)+YlYZ));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l/\YlYl n y n).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact L|].
exists 0;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[apply N.add_0_r|split;reflexivity]. }
assert(My:mapped y)by exact M1;pose proof(YlYX 16 s1 y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw&I).
by_seq(150+19*(Y6G+1))(60+YlYZ);[lia| |].
- refine(YWs _ _ _ _ _(QdVS.charged_once(YlYl n)remove_guard nonce_step 100 15 eq_refl _ n y I)).
{ transitivity(110+19*(n+1));[|apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_l;lia]].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r;vm_compute;discriminate]. }
intros w m g(i&Eq&Ih&Nh)Mw G Nz;split;[by_quote|].
split;[exact(YlYk(dec_clock w))|].
intros z r Run Rep;pose proof(Ye3Q(dec_clock w)z i r Ih Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock w))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
+exfalso;assert(i=n)as ->by lia;exact(Nz(less_self w _ _ _ g Ih Nh G)).
+exists(m-1);split;[lia|exists(i+1);split;[lia|]];unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact Nh].
- intros q R Mq _;destruct I as(i&_&Ih&_).
pose proof(Ye3S i y q Ih R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybf(strlit "l")(While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);exact Lw).
pose proof(YlYX 16 y q l n Mem Ly)as Lq2;clear - Wd Mq Lq Lq2.
unfold Ye3T;by_bind YlYZ 45;[fee| |intros;by_quote].
intros body ls rt En;pose proof(YxX q "lst_push" _ body ls rt _ Mq En ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l/\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w 16)).
{ destruct En as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq;rewrite Lq in A;injection A as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;split;reflexivity. }
exact(YlYa 16 Wd(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(YlYX 16 q _ l n eq_refl Lq2)).
Qed.
End Change.
End Qdop.
Module Qdoq.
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
Import QN QT QU Qa6 QlW QQ Qbb QqB QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QQ.
Import list.
Import QwM.
Import QN QT QU Qbb QfC Qab QZ QaP QQ QJ Qeg.
Import panSem.
Import QfA QbJ QJ QaX QQ QaA QT QU QN QdP QaR Qab QZ Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import QQ QJ QN QT QU Qbs QaI QaX QaT QZ QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker.
Import alist.
Import QcK Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat QZ QQm Qau Qbs QN QT QJ QU QQ QaX QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbJ QU QaX.
Import QN1 Qb0z QZ QQ QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QZ QaN Qfx Qfp Qau QU QaA Qbs QhK QcYT QcYU QT QQ QaI QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QsD QpI Qsc Qpz QN3 QcfU QcfT QcfS QcfK QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT Q8L Qat Qpe Q0K QlO QhE Qjw QcU QcF Qfp Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 Qmi QiH Qjg QcZK QcY8.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI QT QU Qao QN QQ QaA QZ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW QbsK.
Import QD2 QRs QbRT Qbr QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN Qbgf QbO Qt4 QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ QZ Qfx QaI QJ Qa5 QaA QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb QU.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QbF Qt4 Qao QtQ.
Import QZ Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QAZ QN QkH.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QT.
Import QU Qat QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI QZ Qab QgA QfJ QmF Qa3 QpW Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qmo QSD.
Import FrameIterationWork Qa5 QaR QiH Qpg Qsg.
Import Qrc Qpz QhE QaA QbF Qa3 Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw.
Import BBCopy.
Import QpI Qpe Qh0 Qbr QsI Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qdr Qab QaP QT QU QQ QJ QN QEx Qau Qiq QZ Qat QaT QDo QtL QPI QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd QaI.
Import Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QJ QN QT QU QQ QbX QZ QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import QZ Qa7.
Import QcK QaP QU QEx Qc4 Qke Qdr QqC QJ Qab QQ QN QT QaT QcvF QcvH QctR QGd Q63 Q2M Qau QdDw Qc3X Qp8 QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Q9R QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QaN QdDv QdDz QdE0 QdE4 QdDy QdES QdEo QdFk.
Import QdBm Qau.
Import QaR Qe3 QU QT QN QQ QdW Qgr QaA QJ QbY QaT Qau QZ QcIx QcJ1 QdEo QcJb.
Import QdDc QcJL QcJV QdIT QdKF QsF QdKJ QdKL.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC.
Import QN Qf1 QZh.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8.
Import SiteTracker QiQ.
Import QJ Qeg QwM Qab QaN QT QU.
Import QaP ProtectedGlobal.
Import QaT.
Import QZA QTP QZ Qa7 Qau QQ Q26 QdVU QcL QdVP QdVQ QdVR QdVV QdVX.
Import extra.
Import QdVV QdVY QBq Qdoo Qdop.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Definition YlYn:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))panLang.Skip.
Definition YlYo:exp 64:=panLang.Load One(Op asm.Add[RField 1(Var Local(strlit "m"));Var Local(strlit "which")]).
Definition YlYp:prog 64:=panLang.Call(Some(None,None))(strlit "bal_list_remove_idx")[YlYo;Var Local(strlit "esz");Var Local(strlit "idx")].
Definition YlYq:prog 64:=Seq YlYn(Seq YlYp(panLang.Return(Const(n2w 0)))).
Example drop_exact:Yh guestFn_bal_remove_change=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]YlYq.
Proof. vm_compute;reflexivity. Qed.
Section Drop.
Context {F:Type}.
Implicit Type s:state 64 F.
Definition drop_fee:N:=get20+(300+remove_fee Y6G).
Theorem YlYr s k records acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->Yp6 s acc records ->account_lists s records ->Ya s(strlit "addr")addr ->Ya s(strlit "which")(n2w(Yu6 k)) ->Ya s(strlit "esz")(n2w(Yul k)) ->calm s(Yh guestFn_bal_remove_change)drop_fee.
Proof.
intros M Acc Ra Outer Lists A O E;rewrite drop_exact;unfold drop_fee.
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some[ValWord acc;ValWord addr])by(cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity).
by_bind get20(250+remove_fee Y6G);[fee|exact(get_calm s _ acc _ 20 get20 M Args Ra(fun x=>quick20 x acc))|].
intros body ls rt v z En B Mz _.
destruct(get_result s _ acc addr _ body ls rt v z M Args En B Outer)as(Fr&Val);clear En B.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(F1:Yl s1=Yl s)by exact Fr.
assert(M1:mapped s1)by exact Mz.
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some v)by(unfold s1;apply YsC).
assert(Os1:forall x,x<>strlit "m" ->FLOOKUP(locals s1)x=FLOOKUP(locals s)x)by(intros x Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
clearbody s1;unfold YlYq,YlYn.
by_seq 20(200+remove_fee Y6G);[lia|by_quote|].
intros u Eu _ _;destruct(Yl7D _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val as[->|(w& -> &Own)];[cbn[eval]in G;rewrite Ms in G;vm_compute in G;discriminate G|clear G].
by_seq(100+remove_fee Y6G)20;[lia| |intros;by_quote].
unfold YlYp;by_drop(remove_fee Y6G);[fee|].
intros b5 l5 r5 E5;pose proof(YxX s1 "bal_list_remove_idx" _ b5 l5 r5 _ M1 E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP]in A5.
destruct(eval s1 YlYo)as[lv|]eqn:Ev;[|discriminate A5].
unfold YlYo in Ev;cbn[eval extra.OPT_MMAP]in Ev;rewrite Ms,Os1,O in Ev by discriminate.
destruct w as[[rec]|vs'|nm fs];cbn in Ev;try discriminate Ev.
rewrite !(proj1 WORD_ADD_0)in Ev.
destruct(YlYf s s1 records F1 Lists rec(Own rec eq_refl)k)as(l&n&Gl&Wl).
destruct(classical_dec _)in Ev;[|discriminate Ev].
unfold Yj in Gl;rewrite Gl in Ev;injection Ev as<-.
cbn[eval]in A5;rewrite !Os1,E in A5 by discriminate.
destruct(FLOOKUP(locals s)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "bal_list_remove_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 M1)in Lk;destruct(FLOOKUP Yi(strlit "bal_list_remove_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-calm ?w _ _=>exact(YlYY _(YlYe k)w l n M1 eq_refl eq_refl(YlYX _ s1 w l n eq_refl Wl))end.
Qed.
End Drop.
End Qdoq.
Module Qdor.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR Qpc QbY.
Import Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA QZ Qa6 QuP QbY Qab.
Import QU QMm QtJ.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QU QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV QZ Qgi Qcw QAm Qao QaX Qbr QbF Qab Qun QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG QT Qj5 QU Qer Qa5 QaP QQ QdP QG5 QAZ QBo QgA Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI Qap QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QU QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QTw QnM.
Import Qdes.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ.
Import Parameters.
Import HostMemory.
Import Qat QT QU QQ QJ Qab QnN QN QaT QaL Qau Qkr QmN QZ QTw QW2 QAb Qnr QiX Qfc QdP.
Import QcK QCL QaC Qar QnM Q4q QQz.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR Qpc QbY.
Import Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA QZ Qa6 QuP QbY Qab.
Import QU QMm QtJ.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QU QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV QZ Qgi Qcw QAm Qao QaX Qbr QbF Qab Qun QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG QT Qj5 QU Qer Qa5 QaP QQ QdP QG5 QAZ QBo QgA Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI Qap QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QU QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QTw QnM.
Import Qdes Q4q Qdeu.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdev Qdf5 Qkr QmN QAb QJ Qfc Qf5.
Import QaL QaC Qha QWO Qnr.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition pair_ret:=Comb[panLang.One;panLang.One].
Definition row_args(k:mlstring):list(exp 64):=[panLang.Load panLang.One(Op asm.Add[Var Global k;panLang.Const(n2w 48)]);Var Local(strlit "code_hash")].
Definition memeq_args:list(exp 64):=[Var Local(strlit "code_hash");Var Global(strlit "empty_code_hash");panLang.Const(n2w 32)].
Definition block_get:prog 64:=panLang.Call(Some(Some(Local,strlit "w"),None))(strlit "htab_get")(row_args(strlit "bs")).
Definition code_rest:prog 64:=match getc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition code_if1:prog 64:=match code_rest with Seq a _=>a|_=>panLang.Skip end.
Definition code_q2:prog 64:=match code_rest with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition code_if2:prog 64:=match code_q2 with Seq a _=>a|_=>panLang.Skip end.
Definition code_if3:prog 64:=match code_q2 with Seq _(Seq _(Seq a _))=>a|_=>panLang.Skip end.
Definition code_tail:prog 64:=match code_q2 with Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma code_layout:getc=DecCall(strlit "eq")panLang.One(strlit "memeq")memeq_args(Seq code_if1(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))).
Proof. vm_compute;reflexivity. Qed.
Lemma code_ifs:(exists e v,code_if1=If e(panLang.Return v)panLang.Skip) /\(exists e v,code_if2=If e(panLang.Return v)panLang.Skip).
Proof. split;do 2 eexists;vm_compute;reflexivity. Qed.
Definition same_as(o:option N)n:bool:=match o with Some m=>m=?n|None=>false end.
Lemma same_as_eq o n:same_as o n=true ->o=Some n.
Proof. destruct o as[m|];cbn;[intro H;apply N.eqb_eq in H;now subst|discriminate]. Qed.
Definition call_plan:list(mlstring*list rng):=[(strlit "sk_make",[top;top]);(strlit "ws_get_code",[top])].
Definition call_table:list YbU:=fold_live lean_rate(op_rows decoder_rows)op_loops[]200 call_plan[set_only_row].
Definition part_walk p:option N:=lwalk lean_rate(op_rows decoder_rows)op_loops[]call_table 200[]p.
Definition eq_walk:option N:=option_map fst(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)]).
Definition part_fees:=Eval vm_compute in(or_zero eq_walk,(or_zero(part_walk code_if1),(or_zero(part_walk code_if2),(or_zero(part_walk code_if3),or_zero(part_walk code_tail))))).
Definition eq_fee:N:=Eval vm_compute in fst part_fees.
Definition if1_fee:N:=Eval vm_compute in fst(snd part_fees).
Definition if2_fee:N:=Eval vm_compute in fst(snd(snd part_fees)).
Definition if3_fee:N:=Eval vm_compute in fst(snd(snd(snd part_fees))).
Definition tail_fee:N:=Eval vm_compute in snd(snd(snd(snd part_fees))).
Lemma parts_checked:same_as eq_walk eq_fee&&(same_as(part_walk code_if1)if1_fee&&(same_as(part_walk code_if2)if2_fee&&(same_as(part_walk code_if3)if3_fee&&same_as(part_walk code_tail)tail_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition code_sum:N:=YF getc+(eq_fee+((1+(if1_fee+ (YF(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))+(QdUn.get_60+ (1+(if2_fee+(1+((YF block_get+(QdUn.get_60+0))+(1+(if3_fee+tail_fee)))))))))) -lean_rate*0)).
Definition code_fee:N:=Eval vm_compute in code_sum.
Lemma code_sum_is:code_sum<=code_fee.
Proof. vm_compute;discriminate. Qed.
Definition code_row:YbU:=(strlit "get_code",([top;top],code_fee)).
  Definition code_here {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first,Yam e bs pl rows n bo arr tx log builder msg fence first.
Lemma code_here_same {F}(s t:state 64 F):code_here s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->code_here t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R)M G D B.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact(FirstDirectRows.Yhd s t _ _ _ _ _ _ _ _ _ _ _ _ R M G D B).
Qed.
Lemma get_entry {F}(u:state 64 F)key base c rest b ls rt:panSem.code u=Yi ->FLOOKUP(globals u)key=Some(ValWord base) ->QJ.entry_call u(strlit "htab_get")(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])::rest)b ls rt ->b=getb/\exists tab,Ya(set_locals ls(dec_clock u))(strlit "t")tab/\Yj u base c=panSem.Word tab.
Proof.
intros C Kb En.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One)],(getb,pair_ret)))by(vm_compute;reflexivity).
split;[exact(Qhq.lookup_body u _ _ _ _ _ _ _ _ C En D)|].
destruct En as(vs&Args&Lk&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(QCA.ld1 u _ v0 E0)as(ad&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Kb in A;cbn in A;injection A as<-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as<-.
assert(Ad:(base+(n2w c+n2w 0))%w=(base+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(base+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold Yj;exact Mt].
unfold lookup_code in Lk;rewrite C,D in Lk.
destruct(_&&_)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _<- _.
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end;try match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma row_get_alive {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->code_here u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->YcR lean_rate(set_locals ls(dec_clock u))b QdUn.get_60.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ru)Kk En.
pose proof Ru as(hp&old&fresh&warm&_&_&_&_&_&Fm&Mf&_&Bs&Ts&_).
assert(Sel:exists o,In(Build_record_table 48 32 32(match o with transaction_fields=>8|_=>32 end))(owner_rows o) /\FLOOKUP(globals u)k=Some(ValWord(owner_record o bs tx msg))).
{ destruct Kk as[->| ->];[exists transaction_fields|exists block_fields];(split;[cbn;tauto|assumption]). }
destruct Sel as(o&Row&Gk).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
set(en:=set_locals ls(dec_clock u)).
assert(Rn:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(FirstDirectRows.Yhd u en _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl).
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(unfold YS,QbS.Yai;right;split;reflexivity).
assert(In0:YA fence(w2n first-w2n fence)fence)by(split;[apply N.le_refl|lia]).
destruct(Qays.YeUg en bs pl rows n bo arr tx log builder msg fence first o _ tab fence(w2n first-w2n fence)fence Rn Row Cell Own In0 M T)as(hp' &r&Rd&_).
exact(QdUn.YW0 lean_rate en hp' r Rd H).
Qed.
Lemma get_step {F} k sh q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "htab_get")(row_args(strlit "ts"))q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "htab_get")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma eq_step {F} k sh a q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "memeq")a q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "memeq")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma top_ranged(u:panSem.v 64):ranged top u.
Proof. destruct u as[[w]| |];cbn;try exact I;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;unfold inside,top;cbn[fst snd];lia. Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
Lemma call_table_hold {F}(root:prog 64)(start:state 64 F):(forall u,reached root start setb u ->set_ok u) ->List.Forall(Ybx lean_rate root start)call_table.
Proof.
intro Sets;unfold call_table;apply fold_live_ok;[exact(op_rows_hold root start decoder_rows(decoder_given root start))|apply op_loops_hold|constructor|].
constructor;[exact(set_row_holds root start Sets)|constructor].
Qed.
Local Opaque call_table.
Theorem code_call_alive {F}(root:prog 64)(start:state 64 F): (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->code_here e) ->Ybx lean_rate root start code_row.
Proof.
intros Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start decoder_rows(decoder_given root start))as Ts.
pose proof(call_table_hold root start Sets)as Rs.
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->YcR lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(YjG _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-YcR _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(YeA _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(YEE lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows decoder_rows(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YGJ root start(op_rows decoder_rows)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(code_here_same s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply Ykc;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUn.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Yxy;[exact Me|intros b ls rt En;exact(row_get_alive en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(code_here_same en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply Ykc;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUn.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Ykc.
- apply alive_call;[exact M2|intros b ls rt En;exact(row_get_alive en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply Ykc;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
End Qdor.
Module Qdos.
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
Import QN QT Qa6 QlW QQ Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QQ.
Import list.
Import QwM.
Import QN QT Qbb QfC Qab QaP QQ QJ Qeg.
Import panSem.
Import QfA QbJ QJ QaX QQ QaA QT QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import QQ QJ QN QT Qbs QaI Qay QaX QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qa9 Qao.
Import Qet.
Import option.
Import QaA QbY QaP Qat QtL.
Import SiteTracker.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat Qau Qay Qbs QN QT QJ QQ QaX QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbJ QaX.
Import Qay QN1 Qb0z QQ QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qa9 Qfx Qfp Qau Qay QaA Qbs QhK QcYT QcYU QT QQ QaI QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QoD QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QsD QpI Qsc Qpz QcfU QcfT QcfS QcfK QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT Qat Qpe Q0K QlO QhE Qjw QcU QcF Qfp Q0v Qo2 QaL Qccv Qccs Qcct Qccu Qccx Qcfc.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 Qmi QiH Qjg QcZK.
Import QwG Qxp QhK.
Import Qng.
Import Qa9 Qay.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1 Qpc.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI QT Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import QaQ Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW QbsK.
Import QD2 QRs QbRT QgG Qbr QhE Qet QbF.
Import BBCopy.
Import QaL Qau QfJ.
Import BBPc QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QbsM Qbge Q9c QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN Qbgf QbO Qt4 Qay QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import Qa9.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF QaQ Qbs Q2i QQ3 QcK.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq Qay QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8 Qp2 Qr1.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG Qa9 QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QaQ.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV QaL.
Import Qeg.
Import Q73 QbRb.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QAZ QN.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj Qay QT.
Import Qat QN QaI QJ.
Import FrameIterationWork.
Import Qa5 Qjv QnS QkI Qab QgA QfJ QmF QgG Qa3 Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qmo QSD.
Import Qun.
Import FrameIterationWork Qa5 QaR QiH Qpg Qsg QaQ.
Import Qrc Qpz QhE QaA QbF Qa3 Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw.
Import BBCopy.
Import QpI Qpe Qh0 Qbr QaL QsI Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF.
Import QcHx Qay Q2M QiG.
Import Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 Qp2 Qr1.
Import QYx QY3.
Import QZk.
Import QZu QZJ Qdr Qab QaP QT QQ QJ QN QEx Qau Qiq Qat QaT QtL QPI QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 QaI.
Import QSE QbX QXm QPS QcqA Qtm.
Import QQ1 QcqF QJ QN QT QQ QbX QiG.
Import Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK Qay QaP QEx QbQ5 Qc4 Qke Qpc Qao1 Qdr QqC QJ Qab QQ QN QT QaT QaL Q2M Qau QdDw Qp8 QcqA QPS Qcq9 QcU QdE2 QdDh QdDi.
Import QiG QfA ProtectedGlobal.
Import SiteTracker QXm.
Import QzZ Qtm QdDc QaN QdDv QdE0 QdE4 QdES QdEo QdFk.
Import Qpc Qau QaL.
Import QaR Qe3 QT QN QQ QdW Qgr QaA QJ QbY QaT Qau QaL QcIx QcJ1 QdEo QcJb.
Import QdDc QcJL QcJV QdIT QdKF QsF QdKJ QdKL QCF.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC.
Import QN Qf1 Qr1 QZh.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8 Qp2.
Import SiteTracker QiQ.
Import QJ Qeg QwM Qab QaN QT.
Import QaP ProtectedGlobal.
Import QaT.
Import QZA QaQ QaL Qa7 Qau QQ QdVU Qc6 QcL QdVP QdVQ QdVV QdVX.
Import extra.
Import Qdr QaQ QBq Qdon Qdoo Qdop Qdoq Qkr Qxu Qa9 Qay.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Definition YlYs {F}(s:state 64 F)(acc:word 64)(records:word 64->Prop):Prop:=FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) /\ripe s acc 20/\Yp6 s acc records/\account_lists s records.
Lemma YlYt {F}(s t:state 64 F)acc records:Yl t=Yl s ->YlYs s acc records ->YlYs t acc records.
Proof.
intros E(A&R&O&L).
pose proof(f_equal(@memory 64 F)E)as Mm;change(memory t=memory s)in Mm.
pose proof(f_equal(@globals 64 F)E)as Mg;change(globals t=globals s)in Mg.
pose proof(f_equal(@memaddrs 64 F)E)as Md;change(memaddrs t=memaddrs s)in Md.
split;[rewrite Mg;exact A|split;[exact(YNI s t acc 20 Mm Md R)|split;[|exact(YlYf s t records E L)]]].
change(Yp6(Yl t)acc records);rewrite E;exact O.
Qed.
Theorem YlYu {F}(y:state 64 F):mapped y ->YlYQ y ->exists acc records,YlYs y acc records.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&reserve& ((_&hp&segments&records&zones&old&fresh&index&_&Dir&_) &_) &_).
destruct Dir as(_&Acc&_&_&Index&Lists).
assert(Ix:YY0 y hp dir segments records).
{ destruct Index as[Empty|(Owned&Rows)];[left;exact Empty|right;split;[exact Owned|]].
refine(Ybmf y dir _ _ _ _ Rows).
intros v Fv;exact(Fv y(fun _ _ _ _ _=>eq_refl)). }
exists dir,records;split;[exact Acc|split;[exact(Yl7G y hp dir _ _ M Ix)|split]].
- destruct Ix as[(ks&ns&ord&half&_&_&Empty&_)|(Owned&Rows)];[left;exact Empty|exact(Ybmd y dir hp 20 24 _ _ Owned Rows)].
- intros ad Rad k.
destruct(catalog_lists _ _ _ _ _ Lists ad Rad k)as(l&data&used&cap&Fld&Vec&Used&_&_&_&Before&Span&_).
exists l,used;split;[exact Fld|exists data,cap;exact(conj Vec(conj Used(conj Before Span)))].
Qed.
  Definition code_ready {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first,Yam e bs pl rows n bo arr tx log builder msg fence first/\Yal bs tx/\FLOOKUP(globals e)(strlit "sk_buf")=Some(ValWord(YD bs)).
Theorem YlYv {F}(y:state 64 F):YlYQ y ->code_ready y.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&reserve& ((Ts&_) &_) &_&_&lo&hi& -> &Ord&Sk).
exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first;split;[|exact(conj Ord Sk)].
exact(Yqa y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lo hi Ts).
Qed.
Lemma YlYw {F}(s t:state 64 F):code_ready s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->code_ready t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R&O&Sk)M G D B.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;split;[exact(FirstDirectRows.Yhd s t _ _ _ _ _ _ _ _ _ _ _ _ R M G D B)|split;[exact O|rewrite G;exact Sk]].
Qed.
  End Qdos.
Module Qdot.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qdu QcL.
Import QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr.
Import Qxu QTw QnM.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz.
Import Parameters.
Import HostMemory.
Import Qat QT QJ Qab QN QaT Qau Qkr QTw Qnr QiX Qfc QdP.
Import QcK QCL QnM QQz.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qdu QcL.
Import QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr.
Import Qxu QTw QnM.
Import Qdeu.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdf5 Qkr QJ Qfc Qf5.
Import Qha Qnr.
Import IRPreSettled.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work op_rows.
  End Qdot.
Module Qdou.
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
Import QT Qap QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8 Qcg.
Import Classical.
Import QcL.
Open Scope N_scope.
Import QDX QEu.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import IRPreSettled.
Section Settled.
Context {F:Type}(root:prog 64)(start:state 64 F)(C1 C2:N).
Variable pq:prog 64 ->option N.
Variable expand:list mlstring.
Hypothesis pq_ok:forall p n,pq p=Some n ->YbF C1 root start p n.
Variable rows:mlstring ->option N.
Hypothesis rows_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->rows f=Some n ->YbF C1 root start body n.
  Variable site:mlstring ->list(exp 64) ->option N.
Hypothesis YlYx:forall f args n,site f args=Some n ->returned root start C1 C2 f args n.
Definition YlYy(sq:prog 64 ->option N)(f:mlstring)(args:list(exp 64)):option N:=match site f args with Some n=>Some n|None=>callee pq expand rows sq f args end.
Lemma YlYz sq f args a:(forall p n,sq p=Some n ->settled root start C1 C2 p n) ->YlYy sq f args=Some a ->returned root start C1 C2 f args a.
Proof.
intros IH X;unfold YlYy in X;destruct(site f args)as[m|]eqn:Q;[injection X as<-;exact(YlYx f args m Q)|].
exact(Yl6s root start C1 C2 pq expand pq_ok rows rows_ok sq f args a IH X).
Qed.
  Definition YlZ0 p:=match taken 60 p with|Some(Npos d)=>option_map(fun n=>n-C2*Npos d) (pq p) |_=>None end.
Lemma YlZ1 p n:YlZ0 p=Some n ->settled root start C1 C2 p n.
Proof.
unfold YlZ0;destruct(taken 60 p)as[[|d]|]eqn:T;try discriminate.
destruct(pq p)as[m|]eqn:M;intros[= <-].
exact(Yl6h root start C1 C2 p m _(pq_ok p m M) (Yl55 60 p _ T)).
Qed.
Fixpoint site_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>smaller(YlZ0 p) (match p with|Dec _ _ _ q=>plus(Some(YF p))(site_quote fuel q) |Seq a b=>plus(Some 1)(plus(site_quote fuel a)(site_quote fuel b)) |If _ a b=>match site_quote fuel a,site_quote fuel b with Some x,Some y=>Some(YF p+N.max x y)|_,_=>None end|DecCall _ _ f args q=>smaller(plain_leaf pq p)(plus(Some(YF p))(plus(YlYy(site_quote fuel)f args)(site_quote fuel q))) |panLang.Call kind f args=>match kind with Some(_,Some _)=>plain_leaf pq p|_=>smaller(plain_leaf pq p)(if Yg2 p then plus(Some(YF p))(YlYy(site_quote fuel)f args)else None)end|_=>plain_leaf pq p end)end.
Lemma YlZ2 fuel p:site_quote(S fuel)p=smaller(YlZ0 p) (match p with|Dec _ _ _ q=>plus(Some(YF p))(site_quote fuel q) |Seq a b=>plus(Some 1)(plus(site_quote fuel a)(site_quote fuel b)) |If _ a b=>match site_quote fuel a,site_quote fuel b with Some x,Some y=>Some(YF p+N.max x y)|_,_=>None end|DecCall _ _ f args q=>smaller(plain_leaf pq p)(plus(Some(YF p))(plus(YlYy(site_quote fuel)f args)(site_quote fuel q))) |panLang.Call kind f args=>match kind with Some(_,Some _)=>plain_leaf pq p|_=>smaller(plain_leaf pq p)(if Yg2 p then plus(Some(YF p))(YlYy(site_quote fuel)f args)else None)end|_=>plain_leaf pq p end).
Proof. reflexivity. Qed.
Theorem YlZ3 fuel:forall p n,site_quote fuel p=Some n ->settled root start C1 C2 p n.
Proof.
induction fuel as[|fuel IH];intros p n Q;[discriminate Q|rewrite YlZ2 in Q].
revert Q;apply(Yl6t root start C1 C2);[apply YlZ1|intros n' Q;clear n;rename n' into n].
pose proof(fun f args a=>YlYz(site_quote fuel)f args a IH)as Callee.
destruct p;try exact(Yl6i root start C1 C2 pq pq_ok _ _ Q).
- apply YgF in Q as(x&y& [= <-] &Q& ->);exact(Yl6l root start C1 C2 _ _ _ _ _(IH _ _ Q)).
- apply YgF in Q as(x&y& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->);exact(Yl6m root start C1 C2 _ _ _ _(IH _ _ Qa)(IH _ _ Qb)).
- destruct(site_quote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(site_quote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(Yl6n root start C1 C2 _ _ _ _ _(IH _ _ Qa)(IH _ _ Qb)).
- destruct o as[[dst[h|]]|];[exact(Yl6i root start C1 C2 pq pq_ok _ _ Q)| |].
all:revert Q;apply(Yl6t root start C1 C2);[intros w0 X;exact(Yl6i root start C1 C2 pq pq_ok _ _ X)|];intros w0 Q;lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end;apply YgF in Q as(x&y& [= <-] &Q& ->);lazymatch goal with|-settled _ _ _ _(panLang.Call ?kd ?f ?args)_=>exact(Yl6r root start C1 C2 kd f args _(Callee f args _ Q)Pure I)end.
- revert Q;apply(Yl6t root start C1 C2);[intros w0 X;exact(Yl6i root start C1 C2 pq pq_ok _ _ X)|];intros w0 Q;apply YgF in Q as(x&y& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->);lazymatch goal with|-settled _ _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>exact(Yl6q root start C1 C2 key sh f args q _ _(Callee f args _ Qa)(IH q _ Qb))end.
Qed.
End Settled.
End Qdou.
Module Qdov.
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
Import QN QT Qa6 QlW QQ Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QQ.
Import list.
Import QN QT Qbb QfC Qab QaP QQ QJ Qeg.
Import panSem.
Import QfA QbJ QJ QaX QQ QaA QT QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import QQ QJ QN QT Qbs QaI QaX QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP Qat QtL.
Import SiteTracker.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat Qau Qbs QN QT QJ QQ QaX QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbJ QaX.
Import QN1 QZY Qb0z QQ QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QaA Qbs QhK QcYT QcYU QT QQ QaI QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI QT Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 Q8Z QRs Q4Y QbRT QgG Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQA Q7d QcQY QcQb Q8M QcQB Qji QaT Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QcZP QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QN Qht.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QqA Qht QT.
Import Qat QN QaI QJ.
Import FrameIterationWork.
Import Qa5 Qjv QkI Qab QgA QfJ QmF QgG Qa3 Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qsd Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import QcXN.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QaA QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q8A.
Import QcHx QiG.
Import Qcpo Qsf.
Import Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QYx QY3.
Import QZk.
Import QZu QZJ Qdr Qab QaP QT QQ QJ QN QEx Qau Qiq Qat QaT QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI.
Import Qrv Q9h QSE QbX QXm QPS QcqA Qtm.
Import QQ1 QcqF QJ QN QT QQ QbX QiG.
Import Q0r Qcq8 QaX.
Import QaYo.
Import Qc3S.
Import QaZU QaY7.
Import Qc3I QQ1.
Import Qa7.
Import QcK QaP QEx Qc4 Qke Qdr QqC QJ Qab QQ QN QT QaT QcvF QcvH QctR Qau QdDw Qp8 QcqA QPS Qcq9 QcU QdE2 QcvA QdDg QdDh QdDi.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Qrv QXm.
Import QzZ Qtm QdDc QdE3 QaN QdDv QdDz QdE0 QdE4 QdE5 QdES QdEo QdFk.
Import QdFo QdBm Qau.
Import QaR Qe3 QT QN QQ QdW Qgr QAQ QaA QJ QbY QaT Qau QcIx QcJ1 QdEo QcJb.
Import QdDc QdFo QcJL QcJV QdIT QdKF QsF QdKJ QdKL.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC.
Import QN Qf1 QZh.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8.
Import SiteTracker QiQ.
Import QJ Qeg Qab QaN QT.
Import QaP ProtectedGlobal.
Import QaT.
Import QZA Qa7 Qau QQ QdVU Qc6 QcL QEu QdVP QdVQ QdVV QdVX.
Import extra.
Import Qdr QBq Qdon Qdoo Qdop Qdoq Qkr Qxu.
Import SiteTracker.
Import QEu IRPreSettled QdoH.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
    Lemma YlZ4 {F} root(start:state 64 F)low C q n b d:settled root start 0 low q n ->low<=C ->n<=(C-low)*d -> (forall s t r,reached root start q s ->mapped s ->has_heap s ->evaluate(q,s)=(r,t) ->settles r=true ->room t=room s \/room t+d<=room s) -> (forall s,reached root start q s ->calm s q b) ->settled root start 0 C q b.
Proof.
intros P Le Small Gap Q s t r k Re M H E S W.
destruct(P s t r k Re M H E S W)as(X&Ht);split;[|exact Ht].
destruct(Gap s t r Re M H E S)as[Eq|Lt].
- pose proof(Q s Re M H t r k E S ltac:(lia)W);rewrite Eq;lia.
- revert X Small;replace C with(low+(C-low))by lia;generalize(C-low);intros e;replace(low+e-low)with e by lia;intros X Small.
assert(e*(room t+d)<=e*room s)by(apply N.mul_le_mono_l;exact Lt).
rewrite !N.add_0_l in*;rewrite !N.mul_add_distr_r in*;rewrite N.mul_add_distr_l in*;lia.
Qed.
  Lemma YlZ5 {F} root(start:state 64 F)low C p n d:settled root start 0 low p n ->QEu.takes(F:=F)p d ->low<=C ->settled root start 0 C p(n-(C-low)*d).
Proof.
intros P T Le s t r k Re M H E S W;destruct(P s t r k Re M H E S W)as(X&Ht);split;[|exact Ht].
destruct(T s t r M H E S)as(Took&_).
assert(Y:(C-low)*(room t+d)<=(C-low)*room s)by(apply N.mul_le_mono_l;exact Took).
rewrite N.mul_add_distr_l in Y;rewrite !N.add_0_l in*.
assert(Z:forall a,C*a=low*a+(C-low)*a)by(intro a;rewrite<-N.mul_add_distr_r;f_equal;lia).
rewrite !Z;lia.
Qed.
Lemma YlZ6 {F} root(start:state 64 F)C1 C2 p n m:settled root start C1 C2 p n ->n<=m ->settled root start C1 C2 p m.
Proof. intros P Le s t r k Re M H E S W;destruct(P s t r k Re M H E S W)as(X&Ht);split;[lia|exact Ht]. Qed.
End Qdov.
Module Qdow.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QiW QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdTe Qka.
Import IRPreSettled Qda2.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr QcL Qwz QbY QdKm QiW QDX.
Import Qka QdWn QzC QyV.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import QbQ.
Import Qda4 QdVX QdVV QdVY Qdo0 QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QiW QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbQ QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift Qka.
Import Qab QdPt QdQ4 QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp QzC QyV.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP Qda9 QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdhV Qdbb QdhW QdoD.
Import Qdoe Qdof Qdok.
Definition quick_call(L:N)(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl7X else if bool_decide(f=strlit "add_storage_write")then Some(add_fee L)else if bool_decide(f=strlit "remove_storage_write")then Some(remove_body_fee L)else None.
Lemma quick_cases L f n:quick_call L f=Some n ->(f=strlit "idx_start_storage" /\n=Yl7X) \/(f=strlit "add_storage_write" /\n=add_fee L) \/(f=strlit "remove_storage_write" /\n=remove_body_fee L).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=400000000000.
Lemma rest_paid {F} root(start:state 64 F):QfM.Ycu witness_rate root start(QfM.Ybu ws_layers) ->YbF witness_rate root start Qka.read_rest QdoG.rest_fee.
Proof. intro Env;exact(QfM.paid_quote_ok _ _ _ _ _ _ _(QdoF.rest_env root start)Env QdoG.rest_checked). Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition base_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows(quick_call 0)60 Yh0 with Some n=>n|None=>0 end.
Lemma base_checked:match cquote lean_extra row_quote row_open row_rows(quick_call 0)60 Yh0 with Some n=>n=?base_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition list_call(f:mlstring):bool:=bool_decide(f=strlit "add_storage_write")||bool_decide(f=strlit "remove_storage_write").
Lemma one_list_call:marked_calls row_open list_call 60 Yh0=1.
Proof. vm_compute;reflexivity. Qed.
Definition lean_price(L:N):N:=19*L+base_price.
Lemma lean_price_small L:lean_price L<=19*L+300000.
Proof. unfold lean_price;apply N.add_le_mono_l;vm_compute;discriminate. Qed.
Print base_price.
Local Opaque row_quote leaf_rows Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote Yh0.
Lemma quick_none L f:quick_call 0 f=None ->quick_call L f=None/\list_call f=false.
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[discriminate|].
destruct(bool_decide(f=strlit "add_storage_write"));[discriminate|destruct(bool_decide(f=strlit "remove_storage_write"));[discriminate|split;reflexivity]].
Qed.
Lemma quick_near L f n:quick_call 0 f=Some n ->exists m,quick_call L f=Some m/\m<=n+(if list_call f then 19*L else 0).
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[intros[= <-];eexists;split;[reflexivity|lia]|].
destruct(bool_decide(f=strlit "add_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold add_fee,Qdod.upsert_fee;lia]|].
destruct(bool_decide(f=strlit "remove_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold remove_body_fee,QdVS.remove_fee;lia]|discriminate].
Qed.
Local Opaque cquote marked_calls quick_call lean_extra row_quote row_open row_rows Yh0 base_price.
Lemma lean_checked L:exists n,cquote lean_extra row_quote row_open row_rows(quick_call L)60 Yh0=Some n/\n<=lean_price L.
Proof.
exact(YlYK lean_extra row_quote row_open row_rows(quick_call 0)(quick_call L)list_call(19*L)60 Yh0 base_price(lean_price L) (quick_none L)(quick_near L)base_checked one_list_call(N.le_refl _)).
Qed.
End Qdow.
Module Qdox.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 QcN QcO Qgr QjT Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qac QJ QN QG Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QY QXZ QOy QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QiW QdPn QdPr QdPp QdZw Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL Qac QdPp QdTe Qc6 Qka.
Import IRPreSettled Qda2.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QY QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB QcN QcO Qgr Qc6 QcL Qwz QbY QdKm QiW QDX.
Import Qrb Qka QdWn QzC QyV.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX QEu.
Import List.
Import QbQ.
Import QdZw Qda4 QdVX QdVV QdVY Qdo0 QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qac Qc4 QY QG.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import Qac QbX QiG Qat QHG QaN QG QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QY QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau QG.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qac QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QY QXZ QOy QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qe7 QiW QfA QcN QcO Qgr QjT Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbQ QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL Qac QdPp QdPr.
Import QcN QcO Qgr QjT IRBackCapBuilderShift Qdq Qka.
Import Qab QdPt QdQ4 QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QcO QcN Qdq QdQ5 QdTg QdPp QzC QyV.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP Qda9 QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdhV Qdbb QdhW QdoD QdoE.
Import Qdoe Qdof.
Import Qdow.
Local Opaque row_quote leaf_rows Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote Yh0.
Local Opaque quick_call lean_price add_fee remove_body_fee.
Theorem system_build_row L:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbH z -> (forall q y,List.In q YAX ->reached YbH z q y ->YlY9 L y) ->settled YbH z witness_rate lean_extra Yh0(lean_price L)).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _ YlF1(Yae _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At Compact.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ya9 QG.entry_call(set_clock k s0)YSn).
{ intros ps p sh E;change(fst YSn)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjT.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
destruct(lean_checked L)as(price&Q&Small).
refine(Qdov.YlZ6 YbH z witness_rate lean_extra Yh0 price(lean_price L)_ Small).
refine(Yl77 YbH z witness_rate lean_extra row_quote row_open _ row_rows _(quick_call L)_ 60 Yh0 _ Q).
- intros p n Qp;exact(YiE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n Lk Fl Qf;exact(YiE _ _ _ _ _ _ _ Rz(Rows f ps body rt n Lk Fl Qf)).
- pose proof(fun p n Qp=>YiE _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(fun f ps body rt n Lk Fl Qf=>YiE _ _ _ _ _ _ _ Rz(Rows f ps body rt n Lk Fl Qf))as InnerRows.
pose proof(YiE _ _ _ _ _ _ _ Rz(rest_paid QG.entry_call(set_clock k s0)Env))as InnerRest.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n Lk Sp;destruct(quick_cases L f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YAX)by(left;reflexivity).
refine(QdoK.index_at_rate YbH z Inner InnerRows InnerRest _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YAX)by(right;left;reflexivity).
refine(QdoL.add_at_rate YbH z witness_rate lean_extra _(N.le_refl _) (fun y Ry=>YlXc y(Entries sys Root z At _ y I Ry))_);intros y Ry;exact(Qdof.add_at_entry L _ z y M Rz Ry(Compact _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YAX)by(right;right;left;reflexivity).
refine(Qdo7.remove_at_rate YbH z witness_rate lean_extra _(N.le_refl _)_);intros y Ry;exact(Qdof.remove_at_entry L _ z y M Rz Ry(Compact _ y I Ry)).
Qed.
End Qdox.
Module Qdoy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf Qav Qbg Qak QbT QcA Qgl Qkb QfA QZ4 QaV Qab QdIa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ5 QdPr QdQ4.
  Definition start_mark(p:prog 64):bool:=match p with Dec key _ _(Dec key2 _ _ _)=>bool_decide(key=strlit "idx") &&bool_decide(key2=strlit "aw")|_=>false end.
Example start_scope:forallb(YaG start_mark Ys6)(functions guestAst)=true/\ excludes_site start_mark Ys6 YcB=true/\ True.
Proof. split;[|split;[|exact Logic.I]];vm_compute;reflexivity. Qed.
Example start_merge_cut:forallb(cut_entry merge_mark start_mark Ys6)(functions guestAst)=true/\ Yft merge_mark start_mark Ys6 Yag=true/\ Yft merge_mark start_mark Ys6 YjU=false/\ YeI merge_mark Yag=[Yba;Yba;Yba;Yba].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example start_incorporation_split:exists q,Yh guestFn_incorporate_tx_into_block=Seq Ybp q/\excludes_site start_mark Ys6 q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example start_marked:start_mark YjU=true.
Proof. reflexivity. Qed.
Example start_site_marks:merge_mark Yba=true/\start_mark Yba=false/\start_mark Ybp=false.
Proof. repeat split;reflexivity. Qed.
Lemma YlZ7 {F}(p:prog 64)(s t:state 64 F):code s=Yi ->evaluate(p,s)=(None,t) ->code t=Yi.
Proof. intros C E;exact(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Example sys_start_cut:forallb(cut_entry YkPS start_mark Ys6)(functions guestAst)=true/\ Yft YkPS start_mark Ys6 sys_body=true/\ Yft YkPS start_mark Ys6 YjU=false/\ YeI YkPS sys_body=[YeH;YeH].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_start_rest:exists q,YeH=Seq Yba q/\excludes_site start_mark Ys6 q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example start_rest_scope:excludes_site start_mark Ys6 YTy=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YjU YTy excludes_site.
Lemma YlZ8 {F}(s u:state 64 F)p:code s=Yi ->excludes_site start_mark Ys6 p=true ->reached p s YjU u ->False.
Proof. intros C E R;pose proof(YaS _ _(proj1 start_scope)p s _ u C E R)as Bad;rewrite start_marked in Bad;discriminate Bad. Qed.
Lemma YlZ9 {F}(z st:state 64 F):code z=Yi ->reached YjU z YjU st ->st=z.
Proof.
intros C R;pose proof R as R0;rewrite builder_entry_shape in R0 at 1;destruct(YkMb _ _ _ _ _ _ _ R0)as[(_&E)|(v&V&_&R1)];[exact E|].
exfalso;exact(YlZ8(set_var(strlit "idx")v z)st YTy C start_rest_scope R1).
Qed.
Theorem builder_origin {F}(sys st:state 64 F):code sys=Yi ->reached Yag sys YjU st ->exists inc b,reached Yag sys Yba inc/\reached Yba inc Ybp b/\ Yl b=Yl inc/\reached Ybp b YjU st/\Yl st=Yl b.
Proof.
intros C R;destruct start_merge_cut as(Closed&Root&Bad&Only);destruct start_site_marks as(_&N1&N2).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yba)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(YJ _ _ C _ _ Seen)as Ci.
destruct(YNi _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YjU=Yba)in E;rewrite<-E in N1;rewrite start_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct start_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Yba inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Yba inc Ybp b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof start_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YlZ8 t st q(YlZ7 _ _ _ Cb Et)Xq Later). }
destruct(YNi _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YjU=Ybp)in E;rewrite<-E in N2;rewrite start_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybp b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
rewrite E2 in In4,Enter2;change(Yh guestFn_update_builder_from_tx)with YjU in In4,Enter2.
pose proof(YlZ9 c st Cb In4)as ->.
exists inc,b;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact Enter2|reflexivity]]]].
Qed.
Theorem YlZA {F}(sys st:state 64 F):code sys=Yi ->reached sys_body sys YjU st ->exists inc b,reached sys_body sys YeH inc/\reached Yba inc Ybp b/\ Yl b=Yl inc/\reached Ybp b YjU st/\Yl st=Yl b.
Proof.
intros C R;destruct sys_start_cut as(Closed&Root&Bad&Only);destruct start_site_marks as(_&N1&N2).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YeH)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YJ _ _ C _ _ Seen)as Ci.
destruct sys_start_rest as(q0&Shape0&X0).
rewrite Shape0 in Path;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[Path1|(t0&Et0&Later0)]].
{ pose proof start_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YlZ8 t0 st q0(YlZ7 _ _ _ Ci Et0)X0 Later0). }
clear Path;rename Path1 into Path.
destruct(YNi _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YjU=Yba)in E;rewrite<-E in N1;rewrite start_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct start_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Yba inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Yba inc Ybp b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof start_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YlZ8 t st q(YlZ7 _ _ _ Cb Et)Xq Later). }
destruct(YNi _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YjU=Ybp)in E;rewrite<-E in N2;rewrite start_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybp b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
rewrite E2 in In4,Enter2;change(Yh guestFn_update_builder_from_tx)with YjU in In4,Enter2.
pose proof(YlZ9 c st Cb In4)as ->.
exists inc,b;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact Enter2|reflexivity]]]].
Qed.
End Qdoy.
Module Qdoz.
Import QTP Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu QuS QIg QfD Q9G QOy QOk Qpl QuX QcnT QcnU QMq Qsf QXg QLt Qtf.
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
Import Qag QCx.
Import QVS QXX.
Import Qdr QE3.
Import Qb7 Qb0 Qqx QRy QXE QQy QNn Qm9 QA8 QkZ QWD QVE QBi QrH Qk3 QAj QXq Qa7.
Import QL9 QUD.
Import Qat QXf QfA Qan QJv QgI Qai QGZ QG Qau QaT Qae QYk QN QT Qaf QJ QaP QcA QbT Qao QY Qab Qeg QTP Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu QuS QIg QfD Q9G QOy QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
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
Import Qb7 Qat QfA QT Qan QJv QgI Qai QJ Qb0 Qab Qqx QrH QQy QA8 QGZ QRy QNn QBi Qk3 QN Qau QG QAj QcA QbT Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr.
Import QE3 QVS QUD QXX QXf QaT QUE Qtm Qh6 QrH Qag Qaf QY Qab Qae Qau Qk3 QPq QI2 Qcon Qd0e QYk QNn QET Q6e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QfA Qda0 QnX Qcnl QdJ0 QcA.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdZx.
Import SiteTracker Qdom Qdon.
Theorem YlZB input ctxt s0 fuel(sys out en b first_head:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys Yba en ->reached Yba en Ybp b ->Yl b=Yl en ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->YkPO start sys out en packet bs pl rows n bo arr ->YlYR lower first_head.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya5 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbG b msg).
{ pose proof(YwI en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YB4 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnM b _ r p k R Piece);lia. }
pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdF b dir(YnN Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Yxo b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YT0 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(Y0q sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct Init as(X0&_&Reg0&Mk0).
destruct(YlYO _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord Low PL BO BOend(fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
do 18 eexists;exists X;eexists;exact(conj Rx(conj Wx(conj Sx(ex_intro _ packet(ex_intro _ stop(conj eq_refl(conj Ord(YlYP input ctxt s0 fuel out en b first_head hd y bs tx msg fence first _ q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly(proj1(proj1 Rx)))))))))).
Qed.
End Qdoz.
Module Qdp0.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw QcH Qb6 Qai Qak Qe7 QaJ QbV QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd QxI Q0x.
Open Scope N_scope.
Import Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp QcH Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qai QeF Qa7 QaP Qab Qw9 QiG QzE Qaf QaN QQ QbO QJ QN QG Qak Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QfD QAM QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QZ4 QdPn QdPr QdPp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QZ4 QfA Qb6Y QwL.
Import SiteTracker QJo Qdom Qdon Qdoy Qu7.
  Lemma YlZC {F} c p(s:state 64 F)q u:lchild p s q u ->lchild p(YdX c s)q(YdX c u).
Proof.
intro H;destruct H.
- apply(l_dec x sh e p(YdX c s)val);[unfold YdX;rewrite eval_set_clock;assumption|assumption].
- apply l_seql.
- apply l_seqr;apply Y1F;[assumption|discriminate].
- apply l_branch;unfold YdX;rewrite eval_set_clock;assumption.
- pose proof(l_wbody g p(YdX c s)w)as G;rewrite YkMW in G by assumption;apply G;[unfold YdX;rewrite eval_set_clock;assumption|assumption|unfold YdX;cbn;lia].
- pose proof(l_wnext g p(YdX c s)w r(YdX c u))as G;rewrite YkMW in G by assumption;apply G; [unfold YdX;rewrite eval_set_clock;assumption|assumption|unfold YdX;cbn;lia|apply Y1F;[assumption|match goal with H:_ \/_|-_=>destruct H as[-> | ->];discriminate end]|assumption].
- pose proof H as(? &_&_&T);pose proof(l_handler dst tag key h f args(YdX c s)body ls rt exn(YdX c u)sh(more_entry c _ _ _ _ _ _ H))as G;rewrite YkMW in G by exact T.
apply G;[apply(Y1F c body(set_locals ls(dec_clock s)));[assumption|discriminate]|assumption|assumption|unfold YdX;rewrite is_valid_value_set_clock;assumption].
- pose proof H as(? &_&_&T);pose proof(l_cont key sh f args q(YdX c s)body ls rt val(YdX c u)(more_entry c _ _ _ _ _ _ H))as G;rewrite YkMW in G by exact T.
apply G;[apply(Y1F c body(set_locals ls(dec_clock s)));[assumption|discriminate]|assumption|assumption].
Qed.
Lemma YlZD {F} c root(start:state 64 F)p s:lreach root start p s ->lreach root(YdX c start)p(YdX c s).
Proof. induction 1;[apply lr0|eapply lrs;[eassumption|apply YlZC;assumption]]. Qed.
Lemma more_rows {F} c g p(s x:state 64 F):rows_from g p s x ->rows_from g p(YdX c s)(YdX c x).
Proof.
induction 1 as[|x y r w Rx IH G Nz Ck E O];[apply rows_none|].
refine(rows_next g p _(YdX c x)_ r w IH _ Nz _ _ O);[unfold YdX;rewrite eval_set_clock;exact G|unfold YdX;cbn;lia|].
rewrite YkMW by exact Ck;apply Y1F;[exact E|destruct O as[-> | ->];discriminate].
Qed.
Lemma YlZE {F} c(y:state 64 F):YlYQ(YdX c y) ->YlYQ y.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&reserve&T&Wk&Sp&Rg).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X,reserve.
split;[exact(YPU reserve(YdX c y)y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl T)|split;[exact(YxT(YdX c y)y bs tx buf arr msg owns X eq_refl Wk)|split;[exact(YnJ(YdX c y)y msg eq_refl Sp)|exact Rg]]].
Qed.
Definition builder_rows {F}(lower:N)(s:state 64 F):Prop:=forall u,reached YjU s(While outer_guard YcB)u ->Yl u=Yl s ->YlYR lower u.
Lemma YlZF {F} c(s:state 64 F):builder_rows c(YdX c s) ->builder_rows 0 s.
Proof.
intros H u R E hd Rows w r v G Nz Ck Ev Cont _ q y L.
apply(YlZE c).
refine(H(YdX c u)(Yju c _ _ _ _ R)E(YdX c hd)(more_rows c _ _ _ _ Rows)w r(YdX c v)_ Nz _ _ Cont _ q _ _).
- unfold YdX;rewrite eval_set_clock;exact G.
- unfold YdX;cbn;lia.
- rewrite YkMW by exact Ck;apply Y1F;[exact Ev|destruct Cont as[-> | ->];discriminate].
- unfold YdX;cbn;lia.
- rewrite YkMW by exact Ck;exact(YlZD c _ _ _ _ L).
Qed.
Theorem YlZG input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMY start lower ->forall sys(s:S),reached QG.entry_call start Yag sys ->reached Yag sys YjU s ->builder_rows(lower+1)s.
Proof.
intros D start U P Scans sys s Root At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Tz:lower+1<=clock fh)by(pose proof(YlYN _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
destruct(builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3;pose proof(Yay _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(Yx7 input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdQ start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YJL start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(YjIE start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YZS out start sys o inc inc bo arr pl rows n bs cell M(Yab _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
refine(YlYS out input ctxt s0 k sys inc b fh bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat)_ Before hd Rs ww rr vv Gg Nz Ck Ev Cont Late).
intros o Init To;exact(YZS out start sys o inc b bo arr pl rows n bs cell M(Yab _ _ _ D)Root State Places Init Route Selected(YjWy out sys inc b bs pl rows n bo arr Frame Work)).
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem YlZH:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yag sys ->reached Yag sys YjU s ->builder_rows 0 s).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 1 _ YcE)(Ymk 1 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+1)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
pose proof(YkMa input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(YlZF 1 z(YlZG input ctxt s0(k+1)0 D U1 P1 Scans(YdX 1 sys) (YdX 1 z) (Yju 1 _ _ _ _ Root) (Yju 1 _ _ _ _ At))).
Qed.
End Facts.
End Qdp0.
Module Qdp1.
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
Import QT QJ QbX QQ Qai Qc4 QY QG.
Import alignment.
Import QVQ QaR QaJ QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QaJ QbX QiG Qat QHG QaN QG QT QJ QQ QbT Qaf Qai Qof QUp QaP QcH Qhi Qeg Qhl Qj0 QY QBb QaI Qab Qah Qaw Qao Qfp.
Import finite_map alist.
Import QT QqC QQ Qai Qaf QJ Qau QG.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE Qaf QaN QQ QbO QJ QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QZ4 QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qai QbV QbT Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw QcH Qb6 Qai Qe7 QaJ QbV QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd QxI Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QQ QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QZ4 QcL QdPp QbT QdPr.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe.
Import Qab QxI Qaf QdPt QdQ4 QdPs QdPu QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qu7 Qxd QcO QcN Qfe Qdq QdQ5 QdTg QdPp QdTh QdaA Qda4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QZ4 QfA SiteTracker Qu7.
Import Qdom Qdon Qdoy Qdoz Qdp0.
  Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbO start(lower+1).
Hypothesis Txs:Yfx start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem YlZI sys0(s:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YjU s ->builder_rows(lower+1+1)s.
Proof.
intros Root0 At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Time:lower+1+1<=clock fh)by(pose proof(YlYN _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
pose proof(Yab _ _ _ D)as Base.
destruct(YlZA sys0 s(YJ _ _(proj1 M)_ _ Root0)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(YkPR input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys Yba inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exact(YlZB input ctxt s0 k sys out inc b fh packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Facts hd Rs ww rr vv Gg Nz Ck Ev Cont ltac:(lia)).
Qed.
End At.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem system_rows:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YjU s ->builder_rows 0 s).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+2)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds:YbO(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
exact(YlZF 2 s(YlZI input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdX 2 sys)(YdX 2 s) (Yju 2 _ _ _ _ Root)(Yju 2 _ _ _ _ At))).
Qed.
End Facts.
End Qdp1.
Module Qdp2.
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
Import QN QT Qa6 QlW QQ Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QQ Qac Qaf Qag.
Import list.
Import QN QT Qbb QfC Qab QaP QQ QJ Qaf Qeg.
Import panSem.
Import QfA Qav Qaq QbJ QG Qaf QJ QaX QQ QaA QT QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import QG Qag QQ Qaf QJ QN QT Qbs QaI QaX Qaq Qac QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP Qat QtL.
Import SiteTracker.
Import alist.
Import Qch QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qdd Qbq.
Import Qfz Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qjc Qh8.
Import QN1 QKQ Qat Qav Qau Qbs QN QT QJ Qag QG QQ QaX Qac QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG QbJ QaX.
Import QN1 QZY Qb0z QQ QaI Qfx Qac QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qaf Qfp Qau QaA Qbs QhK QcYT QcYU QT QQ QaI Qac QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qch QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1 Qpc.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qdd Qbq.
Import Qfz.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke Qaq QBE Qsu Qag Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qaf Qav QIH QJd QG QaI QT Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O Qbq.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 QRs QbRT Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQA Q7d QcQY QcQb Q8M QcQB Qji QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qch Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY Qav PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qaf Qa5 QaA QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qag Qcw Qkc QcF Qbs Q2i QQ3 QcK Qac Qaq.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC Qbq QLr Qdd Qfz Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qjc Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV Qav.
Import Qeg.
Import Q73 QbRb Qac Qag.
Import QO2 QPC Qof Qaq Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom Qaf QaMh Qzs QQ Qch QCy Qcw QAm QbLX QcZO QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QN Qht QG.
Import Qag Qch Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qaf Qoj QqA Qht QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI Qab Qac QgA QfJ QmF Qa3 Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qsd Qht QoW Qmo QSD.
Import Qun.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import QcXN.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QaA QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q8A.
Import QcHx QiG.
Import Qcpo Qsf.
Import Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal QaX Qaq QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qjc Qdd Qh8.
Import QYx QY3.
Import QZk.
Import QZu QZJ Qac Qdr Qab QaP QT Qag QQ Qaf QJ QN QEx Qau Qiq Qat QG QaT Qav QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI.
Import Qrv Q9h QSE QbX QXm QPS QcqA Qtm.
Import QQ1 QcqF QG QJ QN QT QQ Qac Qaf QbX Qav QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK QaP QEx QbQ5 Qaq Qav Qc4 Qke Qpc Qao1 Qdr QqC QJ Qab QQ QG QN QT Qaf Qac QaT QcvF QcvH QctR Qau QdDw Qp8 QcqA QPS Qcq9 QcU QdE2 QcvA QdDg QdDh QdDi.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Qrv QXm.
Import QzZ Qtm QdDc QdE3 QaN QdDv QdDz QdE0 QdE4 QdE5 Qag QdES QdEo QdFk.
Import QdFo QdBm Qpc Qau.
Import QaR Qe3 QT QN QQ QdW Qgr QAQ QaA QJ QbY QaT Qau Qjc QcIx QcJ1 QdEo QcJb.
Import QdDc QdFo QcJL QcJV QdIT QdKF QsF QdKJ QdKL.
Import QA2 QuM Qp5 Qjf Qe7 Qe3 Qbq QhC Qfz Qav.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC.
Import QG.
Import QN Qf1 QZh.
Import Qdd.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8.
Import Qch SiteTracker QiQ.
Import QJ Qaf Qac Qeg Qab QaN Qjc Qag QT.
Import QaP ProtectedGlobal.
Import QaT.
Import QZA Qa7 Qau QQ QdVU Qc6 QcL QEu QdVP QdVQ QdVV QdVX.
Import extra.
Import Qdr QBq Qdon Qdoo Qdop Qdoq Qkr Qxu Qdor.
Import Qjc Qaq Qav SiteTracker Qdos.
Import Qag QdoE QEu IRPreSettled QdoH.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation asb:=YcB.
Local Abbreviation mark_of p:=(fun q:prog 64=>QW5.Ylo q p).
Definition users(f:mlstring):list mlstring:=Nat.iter 24 QCL.more_users[f].
Definition YlZJ(u:list mlstring)(g:mlstring):bool:=negb(Qm6.in_list u g).
Lemma YlZK {F}f p(safe:mlstring->bool)(x y:state 64 F):forallb(YaG(mark_of p)safe)(functions guestAst)=true ->excludes_site(mark_of p)(fun g=>bool_decide(g=f)||safe g)asb=true ->QWO.YJU p=true ->QW5.Ylo p p=true ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some p ->panSem.code x=Yi ->reached asb x p y ->exists c z args ls rt,lreach asb x c z/\YN c f args/\QJ.entry_call z f args p ls rt/\y=set_locals ls(dec_clock z).
Proof.
intros Closed Scope Own Self Port C At.
destruct(Qw0.Ykq(mark_of p)(fun g=>bool_decide(g=f))safe Closed asb x _ y C Scope At Self)as(g&c&z&args&b&ls&rt&N&L&Here&En&In).
apply bool_decide_spec in N;subst g.
pose proof(YJ _ _ C _ _(Yaa _ _ _ _ L))as Cz.
assert(b=p)as ->.
{ destruct En as(vs&_&Lk&_);unfold lookup_code in Lk;rewrite Cz in Lk;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|];[|discriminate Port].
cbn in Port;injection Port as ->;destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as ->_ _;reflexivity. }
exists c,z,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(QWO.Yp7 p(set_locals ls(dec_clock z))y Own Self Cz In).
Qed.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Definition YlZL:=Eval vm_compute in users(strlit "add_balance_change").
Example balance_closed:forallb(YaG(mark_of balance)(YlZJ YlZL))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example balance_scope:excludes_site(mark_of balance)(fun g=>bool_decide(g=strlit "add_balance_change")||YlZJ YlZL g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example balance_own:QWO.YJU balance=true/\QW5.Ylo balance balance=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YlZM:=Eval vm_compute in users(strlit "add_nonce_change").
Example nonce_closed:forallb(YaG(mark_of nonce)(YlZJ YlZM))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_scope:excludes_site(mark_of nonce)(fun g=>bool_decide(g=strlit "add_nonce_change")||YlZJ YlZM g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_own:QWO.YJU nonce=true/\QW5.Ylo nonce nonce=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YlZN:=Eval vm_compute in users(strlit "add_code_change").
Example code_closed:forallb(YaG(mark_of code_change)(YlZJ YlZN))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example code_scope:excludes_site(mark_of code_change)(fun g=>bool_decide(g=strlit "add_code_change")||YlZJ YlZN g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example code_own:QWO.YJU code_change=true/\QW5.Ylo code_change code_change=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YlZO:=Eval vm_compute in users(strlit "bal_remove_change").
Example drop_closed:forallb(YaG(mark_of drop)(YlZJ YlZO))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example drop_scope:excludes_site(mark_of drop)(fun g=>bool_decide(g=strlit "bal_remove_change")||YlZJ YlZO g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example drop_own:QWO.YJU drop=true/\QW5.Ylo drop drop=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition get_users:=Eval vm_compute in users(strlit "get_code").
Example get_closed:forallb(YaG(mark_of getc)(YlZJ get_users))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example get_scope:excludes_site(mark_of getc)(fun g=>bool_decide(g=strlit "get_code")||YlZJ get_users g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example get_own:QWO.YJU getc=true/\QW5.Ylo getc getc=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition kinds:=[BalanceList;NonceList;CodeList].
Definition YlZP(c:prog 64):bool:=let ok:=fun g(xs:list(exp 64))=>if bool_decide(g=strlit "bal_remove_change")then match xs with[_;panLang.Const a;panLang.Const b;_]=>existsb(fun k=>(w2n a=?Yu6 k)&&(w2n b=?Yul k))kinds|_=>false end else true in match c with panLang.Call _ g xs=>ok g xs|DecCall _ _ g xs _=>ok g xs|_=>true end.
Example drop_args_checked:forallb YlZP(Qch.subs asb)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlZQ c args:In c(Qch.subs asb) ->YN c(strlit "bal_remove_change")args ->exists e1 e4 k,args=[e1;panLang.Const(n2w(Yu6 k));panLang.Const(n2w(Yul k));e4].
Proof.
intros I Here;pose proof(proj1(List.forallb_forall _ _)drop_args_checked c I)as Ok.
assert(X:match args with[_;panLang.Const a;panLang.Const b;_]=>existsb(fun k=>(w2n a=?Yu6 k)&&(w2n b=?Yul k))kinds|_=>false end=true).
{ destruct c;try contradiction Here;destruct Here as(-> & ->);unfold YlZP in Ok;rewrite bool_decide_eq_true_2 in Ok by reflexivity;exact Ok. }
destruct args as[|e1[|e2[|e3[|e4[|]]]]];try discriminate X;destruct e2;try discriminate X;destruct e3;try discriminate X.
apply List.existsb_exists in X as(k&_&Q);apply andb_true_iff in Q as(A&B);apply N.eqb_eq in A,B.
exists e1,e4,k;rewrite<-A,<-B,!n2w_w2n;reflexivity.
Qed.
Lemma YlZR {F}(z:state 64 F)f args p ls rt ps:panSem.code z=Yi ->QJ.entry_call z f args p ls rt ->option_map fst(FLOOKUP Yi f)=Some ps ->exists vs,extra.OPT_MMAP(eval z)args=Some vs/\ls=FEMPTY|++ZIP(MAP fst ps,vs) /\List.Forall2(fun q v=>snd q=shape_of v)ps vs.
Proof.
intros C(vs&A&Lk&_)D;unfold lookup_code in Lk;rewrite C in Lk;destruct(FLOOKUP Yi f)as[[ps0[b0 r0]]|];[|discriminate D].
cbn in D;injection D as ->;destruct(_&&_)%bool eqn:Lc in Lk;[|discriminate Lk];injection Lk as _<- _.
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
exists vs;split;[exact A|split;[reflexivity|]];clear - Lr;induction Lr;constructor;auto.
Qed.
Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->YlYQ y.
Local Abbreviation rate:=Qdny.account_rate.
Lemma YlZS(y:state 64 F):YlYQ y ->Yzy(globals y).
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&reserve& ((Ts&_) &_) &_).
destruct Ts as(hp&old&fresh&warm&H&Al&_);exact(ex_intro _ hp(conj H Al)).
Qed.
Lemma site_state c z ls:lreach asb x c z ->let y:=set_locals ls(dec_clock z)in mapped z/\mapped y/\(exists acc records,YlYs y acc records) /\code_ready y/\Yzy(globals y).
Proof.
intros L y;pose proof(path_mapped _ _ _ _ Mx(Yaa _ _ _ _ L))as Mz;pose proof(Facts c z L)as Fz.
split;[exact Mz|split;[exact Mz|split;[|split]]].
- destruct(YlYu z Mz Fz)as(acc&records&T);exists acc,records;exact(YlYt z y acc records eq_refl T).
- exact(YlYw z y(YlYv z Fz)eq_refl eq_refl eq_refl eq_refl).
- exact(YlZS z Fz).
Qed.
  Lemma YlZT p:arena_check YlXY p=true ->floor_ok p=true ->forall(s t:state 64 F)r,mapped s ->has_heap s ->Yzy(globals s) ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s.
Proof.
intros Ck Fl s t r M H Al E S.
destruct(YeC p s t r Fl M H E(YTe r S))as(Le&Ht).
assert(Ok:successful r)by(destruct r as[[]|];try discriminate S;exact I).
assert(Keep:@Y7g Yzy F p).
{ refine(Yql _ Y6C _ _ _ Ck).
exact(Ypf YqS(@Yta Yzy F)(@YDk Yzy Y6C F)YlXX YM4 YbkB). }
pose proof(Keep s t r M Al E Ok)as At.
destruct(YlXa s H Al)as(a&Ea),(YlXa t Ht At)as(b&Eb);rewrite Ea,Eb in*;lia.
Qed.
Definition YlZU:list mlstring:=Eval vm_compute in strlit "bal_remove_change"::Qra.Yob drop.
Example drop_keeps:List.forallb(entry_ok(strlit "heap_ptr")(Qm6.in_list YlZU))(functions guestAst)=true/\ keeps_key(strlit "heap_ptr")(Qm6.in_list YlZU)drop=true.
Proof. vm_compute;split;reflexivity. Qed.
End Row.
End Qdp2.
Module Qdp3.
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
Import QU QT Qap QQ QN QcZ QbY QaA.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QdB.
Import QJ Qe3 Qap QaO QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPr.
Import HostMemory.
Import Qgr IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdom Qdoz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
  Theorem YlZV {F} C root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price terminal:YbF C root start body terminal -> (forall s n v r t k,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->evaluate(body,dec_clock s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->source_work YF body(dec_clock s)=Some k ->k+C*room t<=price+C*room s) -> (forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->Yeh C s(While g body) (terminal+YF(While g body)+(YF(While g body)+price)*n).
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
all:pose proof(Back s n v _ u j Re M H I G Nz K B ltac:(auto)J)as Stay;destruct next as(m&smaller&next);destruct(YaD YF(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
Lemma YlZW {F}(C terminal:N)root(start s:state 64 F)i upper body price bound:nested_stride i body=Some 1 ->nested_stride upper body=Some 0 ->YbF C root start body terminal ->(forall st v r t k,rows_from(Y4y i upper)body s st ->mapped st ->has_heap st ->eval st(Y4y i upper)=Some(ValWord v) ->v<>n2w 0 ->clock st<>0 ->evaluate(body,dec_clock st)=(r,t) ->(r=None \/r=Some panSem.Continue) ->source_work YF body(dec_clock st)=Some k ->k+C*room t<=price+C*room st) ->reached root start(While(Y4y i upper)body)s ->mapped s ->has_heap s ->Ya s i(n2w 0) ->Ya s upper bound ->Yeh C s(While(Y4y i upper)body)(terminal+YF(While(Y4y i upper)body)+(YF(While(Y4y i upper)body)+price)*w2n bound).
Proof.
intros Adv Pres Pay Back Re M H Zero Up.
set(inv:=fun(st:state 64 F)(n:N)=>rows_from(Y4y i upper)body s st/\exists v,Ya st i v/\Ya st upper bound/\n=Ye6 bound-Ye6 v).
eapply Y0K;[|apply N.add_le_mono_l,N.mul_le_mono_l,(Ye5H bound)].
refine(YlZV C root start(Y4y i upper)body inv price terminal Pay _ _ _ s Re M H(conj(rows_none _ _ _)(ex_intro _(n2w 0)(conj Zero(conj Up eq_refl))))).
{ intros st n v r t k _ Mt Ht(Rows&_);exact(Back st v r t k Rows Mt Ht). }
intros st n v r u Here Map(Rows&idx&Idx&Held0& ->)Test NZ Fuel Run OK.
pose proof(Ye5G _ _ _ _ _ _ Idx Held0 Test NZ)as Lt.
pose proof(YhZ _ _ _ Adv(dec_clock st)idx Idx)as Next.
pose proof(YhZ _ _ _ Pres(dec_clock st)bound Held0)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:Ye6(idx+n2w 1)%w=Ye6 idx+1).
{ apply(YQT _ 1(Ye6 bound));[exact Lt|].
assert(Ye6 bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
destruct r as[r|];[destruct r|];try solve[lia|contradiction].
all:exists(Ye6 bound-Ye6(idx+n2w 1)%w);split;[rewrite Step;lia|split;[refine(rows_next _ _ _ _ _ _ _ Rows Test NZ _ Run _);[lia|auto]|exists(idx+n2w 1)%w;exact(conj Next(conj Held eq_refl))]].
Qed.
  End Qdp3.
Module Qdp4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qbu Qap QaA.
Import string.
Import mlstring.
Import Ast.
Import Qbu Qap QaA QT.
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
Import Qap QaA QbQ Qbe Qbu FrameIterationWork QJ QbY.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qc6 QcL Qwz QbY QDX.
Import Qka QdWn.
Import QEu IRPreSettled QdKk Qdnw Qfc Qf5 QdJL.
Import QfA.
Import QEu IRPreSettled QdVP Qdov.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi evaluate source_work.
  Local Abbreviation Yia:=(Yh guestFn_idx_start_account).
Local Abbreviation YlZX:=(strlit "decode_account_from_leaf").
Local Abbreviation walk_name:=(strlit "ws_account_leaf").
Definition leaf_table:state2:=((fst accounted|+ (YlZX,QdZe.leaf_cost)) |+ (walk_name,QdZU.leaf_steps),snd accounted).
Lemma YlZY:option_map(fun d=>fst(snd d))(FLOOKUP Yi YlZX)=Some QdZe.leaf_body.
Proof. vm_compute;reflexivity. Qed.
Lemma YlZZ:option_map(fun d=>fst(snd d))(FLOOKUP Yi walk_name)=Some(Yh guestFn_ws_account_leaf).
Proof. vm_compute;reflexivity. Qed.
Local Opaque accounted QdZe.leaf_cost QdZU.leaf_steps QdZe.leaf_body.
Lemma YlZa {F} table f p n:@Ydp F(YaN table) ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some p ->@Yb9 F YF p n ->@Ydp F(YaN(table|+ (f,n))).
Proof. intros E D B;destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:L;[|discriminate D];cbn in D;injection D as ->;exact(QoO.YlN table f ps p sh n E L B). Qed.
Lemma YlZb {F}(a:state2)f g p q n m:good F a ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some p ->@Yb9 F YF p n ->option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some q ->@Yb9 F YF q m ->good F((fst a|+ (f,n)) |+ (g,m),snd a).
Proof. intros(Env&All)Df Bf Dg Bg;exact(conj(YlZa _ _ _ _(YlZa _ _ _ _ Env Df Bf)Dg Bg)All). Qed.
Lemma YlZc F:good F leaf_table.
Proof. exact(YlZb accounted YlZX walk_name QdZe.leaf_body(Yh guestFn_ws_account_leaf)QdZe.leaf_cost QdZU.leaf_steps(accounted_good F)YlZY(@QdZe.account_price F)YlZZ(QdZU.YlEM F)). Qed.
Definition YlZd:=[Sink 300 "ws_get_account_optional";Sink 300 "get_pre_tx_account"].
Definition YlZe:state2:=List.fold_left(YkgZ trial_text)YlZd leaf_table.
Lemma YlZf F:good F YlZe.
Proof. unfold YlZe;apply(Ykgb F _(trial_text_ok F)),YlZc. Qed.
Definition flat_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YNO trial_text YlZe 60 p[])else None.
Local Opaque YlZe.
Lemma YlZg {F} root(start:state 64 F)p n:flat_quote p=Some n ->YbF 0 root start p n.
Proof.
unfold flat_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YNO _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Ys1 _ _ _ _ _ Fl),YdP;intros s r t k M E Nt W;destruct(YlZf F)as(Nm&All).
exact(proj1(cost_sound(known(fst YlZe)(snd YlZe))_ 60 p s[]o(known_ok F(fst YlZe)(snd YlZe)Nm All)(YkgY F trial_text 60(fst YlZe)(snd YlZe)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Definition low_rate:N:=2000000000000.
Definition YIK:N:=3000000000000.
Definition YlZh:=List.map strlit["get_pre_tx_account";"record_pre_state_read";"ws_get_account_optional"].
Fixpoint at_call(f:mlstring)(p:prog 64):prog 64:=match p with|DecCall _ _ g _ q=>if bool_decide(g=f)then p else at_call f q|Dec _ _ _ q=>at_call f q|Seq a b=>match a with DecCall _ _ _ _ _=>at_call f a|_=>at_call f b end|_=>Skip end.
Definition YlZi:=Eval vm_compute in at_call(strlit "get_pre_tx_account")Yia.
Definition no_row(f:mlstring):option N:=None.
Definition no_site(f:mlstring)(args:list(exp 64)):option N:=None.
Definition quote_at(r:N)(p:prog 64):option N:=Qdou.site_quote r flat_quote YlZh no_row no_site 60 p.
Definition YlZj:=Eval vm_compute in match quote_at low_rate YlZi with Some n=>n|None=>0 end.
Lemma YlZk:quote_at low_rate YlZi=Some YlZj.
Proof. vm_compute;reflexivity. Qed.
Definition miss_fee:=Eval vm_compute in YlZj-(YIK-low_rate)*80.
Lemma YlZl:taken 60 YlZi=Some 80.
Proof. vm_compute;reflexivity. Qed.
Section Start.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma YlZm:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->no_row f=Some n ->YbF 0 root start body n.
Proof. intros f ps body rt n _ _ Q;discriminate Q. Qed.
Lemma YlZn r:forall f args n,no_site f args=Some n ->returned root start 0 r f args n.
Proof. intros f args n Q;discriminate Q. Qed.
Local Opaque Qdou.site_quote flat_quote YlZh no_row no_site YlZi YlZj.
Lemma YlZo r p n:quote_at r p=Some n ->settled root start 0 r p n.
Proof.
unfold quote_at;exact(Qdou.YlZ3 root start 0 r flat_quote YlZh(YlZg root start)no_row YlZm no_site(YlZn r)60 p n).
Qed.
Lemma YlZp:settled root start 0 YIK YlZi miss_fee.
Proof. refine(YlZ6 root start 0 YIK YlZi(YlZj-(YIK-low_rate)*80)miss_fee _ _);[|vm_compute;discriminate].
exact(YlZ5 root start low_rate YIK YlZi YlZj 80(YlZo low_rate YlZi YlZj YlZk)(Yl55 60 YlZi 80 YlZl)ltac:(vm_compute;discriminate)). Qed.
Lemma YlZq r f args b n:option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some b ->quote_at r b=Some n ->returned root start 0 r f args n.
Proof.
intros D Q;apply Yl6o;intros ps body rt L;rewrite L in D;cbn in D;injection D as ->;exact(YlZo r b n Q).
Qed.
  Lemma around k sh e a b m sm f args g h r na nb nf nh rest nr:quote_at r a=Some na ->quote_at r b=Some nb ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some g ->quote_at r g=Some nf ->quote_at r h=Some nh ->settled root start 0 r rest nr ->let call:=DecCall m sm f args(Seq h rest)in settled root start 0 r(Dec k sh e(Seq a(Seq b call)))(YF(Dec k sh e(Seq a(Seq b call)))+(1+(na+(1+(nb+(YF call+(nf+(1+(nh+nr))))))))).
Proof.
intros A B D G H R call.
apply Yl6l,Yl6m;[exact(YlZo r a na A)|].
apply Yl6m;[exact(YlZo r b nb B)|].
apply Yl6q;[exact(YlZq r f args g nf D G)|].
apply Yl6m;[exact(YlZo r h nh H)|exact R].
Qed.
End Start.
Definition YlZr(p:prog 64):N:=match p with|Dec k sh e(Seq a(Seq b(DecCall m sm f args(Seq h rest))))=>match quote_at YIK a,quote_at YIK b,FLOOKUP Yi f,quote_at YIK h with|Some na,Some nb,Some(_,(g,_)),Some nh=>match quote_at YIK g with|Some nf=>YF p+(1+(na+(1+(nb+(YF(DecCall m sm f args(Seq h rest))+(nf+(1+(nh+miss_fee)))))))) |None=>0 end|_,_,_,_=>0 end|_=>0 end.
Definition YlZs:N:=Eval vm_compute in YlZr Yia.
Theorem YlZt {F}(root:prog 64)(start:state 64 F):settled root start 0 YIK Yia YlZs.
Proof.
let v:=eval unfold guestFn_idx_start_account in Yia in let v:=eval vm_compute in v in match v with Dec ?k ?sh ?e(Seq ?a(Seq ?b(DecCall ?m ?sm ?f ?args(Seq ?h ?rest))))=>let g:=eval vm_compute in(match FLOOKUP Yi f with Some(_,(g,_))=>g|None=>Skip end)in let na:=eval vm_compute in(match quote_at YIK a with Some n=>n|None=>0 end)in let nb:=eval vm_compute in(match quote_at YIK b with Some n=>n|None=>0 end)in let nf:=eval vm_compute in(match quote_at YIK g with Some n=>n|None=>0 end)in let nh:=eval vm_compute in(match quote_at YIK h with Some n=>n|None=>0 end)in assert(Shape:Yia=Dec k sh e(Seq a(Seq b(DecCall m sm f args(Seq h YlZi)))))by(vm_compute;reflexivity);assert(Qa:quote_at YIK a=Some na)by(vm_compute;reflexivity);assert(Qb:quote_at YIK b=Some nb)by(vm_compute;reflexivity);assert(Qd:option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some g)by(vm_compute;reflexivity);assert(Qf:quote_at YIK g=Some nf)by(vm_compute;reflexivity);assert(Qh:quote_at YIK h=Some nh)by(vm_compute;reflexivity);pose proof(around root start k sh e a b m sm f args g h YIK na nb nf nh YlZi miss_fee Qa Qb Qd Qf Qh(YlZp root start))as Q end.
cbv zeta in Q;rewrite<-Shape in Q;refine(YlZ6 root start 0 YIK _ _ YlZs Q _);vm_compute;discriminate.
Qed.
End Qdp4.
Module Qdp5.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR Qpc QbY.
Import Qc6 Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA QZ Qa6 QuP QbY Qab.
Import QU QMm QtJ.
Import Qc6 QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QU QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV QZ Qgi Qcw QAm Qao QaX Qbr QbF Qab Qun QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG QT Qj5 QU Qer Qa5 QaP QQ QdP QG5 QIO QAZ QBo QgA Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI Qap QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu Qc6 QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QU QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QTw QnM.
Import Qdes.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ.
Import Parameters.
Import HostMemory.
Import Qat QT QU QQ QJ Qab QnN QN QaT QaL Qau Qkr QmN QZ QTw QW2 QAb Qnr QiX Qfc QdP.
Import QcK QCL QaC Qar QnM Q4q QQz.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR Qpc QbY.
Import Qc6 Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA QZ Qa6 QuP QbY Qab.
Import QU QMm QtJ.
Import Qc6 QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QU QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV QZ Qgi Qcw QAm Qao QaX Qbr QbF Qab Qun QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG QT Qj5 QU Qer Qa5 QaP QQ QdP QG5 QIO QAZ QBo QgA Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI Qap QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu Qc6 QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QU QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QTw QnM.
Import Qdes Q4q Qdeu.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdev Qdf5 Qkr QmN QAb QJ Qfc Qf5.
Import QaL QaC Qha QWO Qnr.
  Definition lean_rate:N:=3000000000000.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition pair_ret:=Comb[panLang.One;panLang.One].
Definition row_args(k:mlstring):list(exp 64):=[panLang.Load panLang.One(Op asm.Add[Var Global k;panLang.Const(n2w 48)]);Var Local(strlit "code_hash")].
Definition memeq_args:list(exp 64):=[Var Local(strlit "code_hash");Var Global(strlit "empty_code_hash");panLang.Const(n2w 32)].
Definition block_get:prog 64:=panLang.Call(Some(Some(Local,strlit "w"),None))(strlit "htab_get")(row_args(strlit "bs")).
Definition code_rest:prog 64:=match getc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition code_if1:prog 64:=match code_rest with Seq a _=>a|_=>panLang.Skip end.
Definition code_q2:prog 64:=match code_rest with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition code_if2:prog 64:=match code_q2 with Seq a _=>a|_=>panLang.Skip end.
Definition code_if3:prog 64:=match code_q2 with Seq _(Seq _(Seq a _))=>a|_=>panLang.Skip end.
Definition code_tail:prog 64:=match code_q2 with Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma code_layout:getc=DecCall(strlit "eq")panLang.One(strlit "memeq")memeq_args(Seq code_if1(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))).
Proof. vm_compute;reflexivity. Qed.
Lemma code_ifs:(exists e v,code_if1=If e(panLang.Return v)panLang.Skip) /\(exists e v,code_if2=If e(panLang.Return v)panLang.Skip).
Proof. split;do 2 eexists;vm_compute;reflexivity. Qed.
Definition same_as(o:option N)n:bool:=match o with Some m=>m=?n|None=>false end.
Lemma same_as_eq o n:same_as o n=true ->o=Some n.
Proof. destruct o as[m|];cbn;[intro H;apply N.eqb_eq in H;now subst|discriminate]. Qed.
Definition call_plan:list(mlstring*list rng):=[(strlit "sk_make",[top;top]);(strlit "ws_get_code",[top])].
Definition call_table:list YbU:=fold_live lean_rate(op_rows decoder_rows)op_loops[]200 call_plan[set_only_row].
Definition part_walk p:option N:=lwalk lean_rate(op_rows decoder_rows)op_loops[]call_table 200[]p.
Definition eq_walk:option N:=option_map fst(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)]).
Definition part_fees:=Eval vm_compute in(or_zero eq_walk,(or_zero(part_walk code_if1),(or_zero(part_walk code_if2),(or_zero(part_walk code_if3),or_zero(part_walk code_tail))))).
Definition eq_fee:N:=Eval vm_compute in fst part_fees.
Definition if1_fee:N:=Eval vm_compute in fst(snd part_fees).
Definition if2_fee:N:=Eval vm_compute in fst(snd(snd part_fees)).
Definition if3_fee:N:=Eval vm_compute in fst(snd(snd(snd part_fees))).
Definition tail_fee:N:=Eval vm_compute in snd(snd(snd(snd part_fees))).
Lemma parts_checked:same_as eq_walk eq_fee&&(same_as(part_walk code_if1)if1_fee&&(same_as(part_walk code_if2)if2_fee&&(same_as(part_walk code_if3)if3_fee&&same_as(part_walk code_tail)tail_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition code_sum:N:=YF getc+(eq_fee+((1+(if1_fee+ (YF(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))+(QdUn.get_60+ (1+(if2_fee+(1+((YF block_get+(QdUn.get_60+0))+(1+(if3_fee+tail_fee)))))))))) -lean_rate*0)).
Definition code_fee:N:=Eval vm_compute in code_sum.
Lemma code_sum_is:code_sum<=code_fee.
Proof. vm_compute;discriminate. Qed.
Definition code_row:YbU:=(strlit "get_code",([top;top],code_fee)).
  Definition code_here {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first,Yam e bs pl rows n bo arr tx log builder msg fence first.
Lemma code_here_same {F}(s t:state 64 F):code_here s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->code_here t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R)M G D B.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact(FirstDirectRows.Yhd s t _ _ _ _ _ _ _ _ _ _ _ _ R M G D B).
Qed.
Lemma get_entry {F}(u:state 64 F)key base c rest b ls rt:panSem.code u=Yi ->FLOOKUP(globals u)key=Some(ValWord base) ->QJ.entry_call u(strlit "htab_get")(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])::rest)b ls rt ->b=getb/\exists tab,Ya(set_locals ls(dec_clock u))(strlit "t")tab/\Yj u base c=panSem.Word tab.
Proof.
intros C Kb En.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One)],(getb,pair_ret)))by(vm_compute;reflexivity).
split;[exact(Qhq.lookup_body u _ _ _ _ _ _ _ _ C En D)|].
destruct En as(vs&Args&Lk&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(QCA.ld1 u _ v0 E0)as(ad&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Kb in A;cbn in A;injection A as<-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as<-.
assert(Ad:(base+(n2w c+n2w 0))%w=(base+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(base+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold Yj;exact Mt].
unfold lookup_code in Lk;rewrite C,D in Lk.
destruct(_&&_)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _<- _.
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end;try match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma row_get_alive {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->code_here u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->YcR lean_rate(set_locals ls(dec_clock u))b QdUn.get_60.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ru)Kk En.
pose proof Ru as(hp&old&fresh&warm&_&_&_&_&_&Fm&Mf&_&Bs&Ts&_).
assert(Sel:exists o,In(Build_record_table 48 32 32(match o with transaction_fields=>8|_=>32 end))(owner_rows o) /\FLOOKUP(globals u)k=Some(ValWord(owner_record o bs tx msg))).
{ destruct Kk as[->| ->];[exists transaction_fields|exists block_fields];(split;[cbn;tauto|assumption]). }
destruct Sel as(o&Row&Gk).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
set(en:=set_locals ls(dec_clock u)).
assert(Rn:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(FirstDirectRows.Yhd u en _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl).
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(unfold YS,QbS.Yai;right;split;reflexivity).
assert(In0:YA fence(w2n first-w2n fence)fence)by(split;[apply N.le_refl|lia]).
destruct(Qays.YeUg en bs pl rows n bo arr tx log builder msg fence first o _ tab fence(w2n first-w2n fence)fence Rn Row Cell Own In0 M T)as(hp' &r&Rd&_).
exact(QdUn.YW0 lean_rate en hp' r Rd H).
Qed.
Lemma get_step {F} k sh q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "htab_get")(row_args(strlit "ts"))q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "htab_get")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma eq_step {F} k sh a q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "memeq")a q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "memeq")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma top_ranged(u:panSem.v 64):ranged top u.
Proof. destruct u as[[w]| |];cbn;try exact I;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;unfold inside,top;cbn[fst snd];lia. Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
Lemma low_set_row {F}(root:prog 64)(start:state 64 F):(forall u,reached root start setb u ->set_ok u) ->Ybx lean_rate root start set_only_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd set_only_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok s At)as(hp&r&Rd).
refine(QTw.Ykbq lean_rate s hp r _ ltac:(vm_compute;discriminate)Rd H _).
rewrite Lo;reflexivity.
Qed.
Lemma call_table_hold {F}(root:prog 64)(start:state 64 F):(forall u,reached root start setb u ->set_ok u) ->List.Forall(Ybx lean_rate root start)call_table.
Proof.
intro Sets;unfold call_table;apply fold_live_ok;[exact(op_rows_hold root start decoder_rows(decoder_given root start))|apply op_loops_hold|constructor|].
constructor;[exact(low_set_row root start Sets)|constructor].
Qed.
Local Opaque call_table.
Theorem code_call_alive {F}(root:prog 64)(start:state 64 F): (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->code_here e) ->Ybx lean_rate root start code_row.
Proof.
intros Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start decoder_rows(decoder_given root start))as Ts.
pose proof(call_table_hold root start Sets)as Rs.
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->YcR lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(YjG _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-YcR _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(YeA _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(YEE lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows decoder_rows(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YGJ root start(op_rows decoder_rows)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(code_here_same s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply Ykc;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUn.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Yxy;[exact Me|intros b ls rt En;exact(row_get_alive en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(code_here_same en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply Ykc;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUn.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Ykc.
- apply alive_call;[exact M2|intros b ls rt En;exact(row_get_alive en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply Ykc;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
Import IRPreSettled.
Local Opaque op_rows.
  Lemma memeq_three {F}(root:prog 64)(start:state 64 F)a b w:w2n w=32 ->returned root start 0 lean_rate(strlit "memeq")[Var Local a;Var Local b;panLang.Const w]eq_fee.
Proof.
intros Wd s body ls rt z v j R M H En B J.
assert(w=n2w 32)as ->by(rewrite<-Wd,n2w_w2n;reflexivity).
pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
assert(Tq:exists ret,op_rows decoder_rows(strlit "memeq")[top;top;(32,32)]=Some(eq_fee,ret)).
{ pose proof parts_checked as K;apply andb_true_iff in K as(K&_);apply same_as_eq in K;unfold eq_walk in K.
destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|];[|discriminate K];cbn in K;injection K as ->;exists ret;reflexivity. }
destruct Tq as(ret&Tq).
assert(Le:j<=eq_fee).
{ refine(proj1(YGJ root start(op_rows decoder_rows)(op_rows_hold root start decoder_rows(decoder_given root start))(strlit "memeq")_ eq_fee ret _ vs body ls rt s[]_ z j _ R M(knows_none _ s)eq_refl V L B _ J));[|discriminate].
exact Tq. }
assert(body=Yh guestFn_memeq)as ->.
{ assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "memeq"))=Some(Yh guestFn_memeq))by(vm_compute;reflexivity).
unfold lookup_code in L;destruct(FLOOKUP Yi(strlit "memeq"))as[[ps[b0 r0]]|];[|discriminate L];cbn in D;injection D as ->.
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- _ _;reflexivity. }
destruct(YeC(Yh guestFn_memeq)(set_locals ls(dec_clock s))z _ ltac:(vm_compute;reflexivity)M H B eq_refl)as(Rz&Hz).
split;[change(room(set_locals ls(dec_clock s)))with(room s)in Rz;nia|exact Hz].
Qed.
End Qdp5.
Module Qdp6.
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
Import QN QT Qa6 QlW QQ Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QQ Qag.
Import list.
Import QN QT Qbb QfC Qab QaP QQ QJ Qeg.
Import panSem.
Import QfA QbJ QJ QaX QQ QaA QT QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import Qag QQ QJ QN QT Qbs QaI QaX QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker.
Import alist.
Import Qch QcK Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qes Qbq.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qjc Qh8.
Import QN1 QKQ Qat QQm Qau Qbs QN QT QJ Qag QQ QaX QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbJ QaX.
Import QN1 Qb0z QQ QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QaA Qbs QhK QcYT QcYU QT QQ QaI QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Q8L Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 QcY8 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qch QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1 Qpc.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QpM QSX Qvv QyQ QaR QfC Qa3.
Import Qes Qbq.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qag Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI QT Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx QvN.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O Qbq.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QR0 QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 Q8Z QRs Q4Y QbRT QgG Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQb Q8M Qji QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qch Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qag Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QR0 QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC Qbq QLr Qes Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qjc Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb Qag.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ Qch QCy Qcw QAm QbLX QcZO QcZP QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QN Qht QkH.
Import Qag Qch Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QqA Qht QT.
Import Qat QN QaI QJ.
Import FrameIterationWork.
Import Qa5 Qjv QkI Qab QgA QfJ QmF QgG Qa3 QpW Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qsd Qht QoW Qmo QSD.
Import Qun.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QaA QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF Q8A.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo Qsf QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qjc Qh8.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qdr Qab QaP QT Qag QQ QJ QN QEx Qau Qiq Qat QaT QDo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI.
Import Qrv Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QJ QN QT QQ QbX QiG.
Import Q0r Qcq8 QaX.
Import QaYo.
Import Qc3S.
Import QaZU QaY7.
Import Qc3I QQ1.
Import Qa7.
Import QcK QaP QEx QbQ5 Qc4 Qke Qpc Qao1 Qdr QqC QJ Qab QQ QN QT QaT QcvF QcvH QctR QGd Q63 Q2M Qau QdDw Qc3X Qp8 QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Q9R Qrv QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QdE3 QaN QdDv QdDz QdE0 QdE4 QdE5 QdDy Qag QdES QdEo QdFk.
Import QdFo QdBm Qpc Qau.
Import QaR Qe3 QT QN QQ QdW Qgr QAQ QaA QJ QbY QaT Qau Qjc QcIx QcJ1 QdEo QcJb.
Import QdDc QdFo QcJL QcJV QdIT QdKF QsF QdKJ QdKL.
Import QA2 QuM Qp5 Qjf Qe7 Qes Qe3 Qbq QhC.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC.
Import QN Qf1 QZh.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8.
Import Qch SiteTracker QiQ.
Import QJ Qeg Qab QaN Qjc Qag QT.
Import QaP ProtectedGlobal.
Import QaT.
Import QZA QTP Qa7 Qau QQ QdVU Qc6 QcL QEu QdVP QdVQ QdVV QdVX.
Import extra.
Import Qdr QBq Qdon Qdoo Qdop Qdoq Qkr Qxu Qdor.
Import Qjc SiteTracker Qdos.
Import Qag QdoE QEu IRPreSettled QdoH.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qdp2 Qdov Qdp4.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation asb:=YcB.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Definition one_rate:N:=1000000000000.
Definition list_open:=List.map strlit["bal_ensure_account";"lst_push";"htab_set";"htab_get"].
Definition no_fee(f:mlstring):option N:=None.
Definition no_call(f:mlstring)(args:list(exp 64)):option N:=None.
Definition list_quote(p:prog 64):option N:=Qdou.site_quote one_rate Qdny.scan_quote list_open no_fee no_call 60 p.
Lemma no_fee_ok {F}(root:prog 64)(start:state 64 F):forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->no_fee f=Some n ->YbF 0 root start body n.
Proof. intros f ps body rt n _ _ Q;discriminate Q. Qed.
Lemma no_call_ok {F}(root:prog 64)(start:state 64 F):forall f args n,no_call f args=Some n ->returned root start 0 one_rate f args n.
Proof. intros f args n Q;discriminate Q. Qed.
Section Quoted.
Local Opaque Qdou.site_quote Qdny.scan_quote list_open no_fee no_call.
Lemma list_quote_ok {F}(root:prog 64)(start:state 64 F)p n:list_quote p=Some n ->settled root start 0 one_rate p n.
Proof. unfold list_quote;exact(Qdou.YlZ3 root start 0 one_rate Qdny.scan_quote list_open(Qdny.scan_quote_ok root start)no_fee(no_fee_ok root start)no_call(no_call_ok root start)60 p n). Qed.
End Quoted.
Theorem YlZu {F}(e:state 64 F):mapped e ->has_heap e ->code_ready e -> (exists c a:word 64,locals e=FEMPTY|++ZIP(MAP fst[(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],[ValWord c;ValWord a])) ->YcR Qdp5.lean_rate e(Yh guestFn_get_code)Qdp5.code_fee.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R&O&Sk)(c&a&Lo).
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(Yh guestFn_get_code,pair_ret)))by(vm_compute;reflexivity).
refine(Qdp5.code_call_alive(Yh guestFn_get_code)e _ _ _ _ _ D0 e[ValWord c;ValWord a](reached_root _ _)M H Lo eq_refl _).
- intros u Au;exact(QWO.YlKq e u bs pl rows n bo arr tx log b msg fe fi M R O Sk Au).
- intros e2 Ae.
assert(e2=e)as ->by exact(QWO.Yp7(Yh guestFn_get_code)e e2(proj2 QWO.own_checked)ltac:(vm_compute;reflexivity)(proj1 M)Ae).
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact R.
- constructor;[apply top_ranged|constructor;[apply top_ranged|constructor]].
Qed.
Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->YlYQ y.
Local Abbreviation rate:=YIK.
Definition short_ok(p:prog 64):bool:=match list_quote p with Some n=>n<=?(YIK-one_rate)*8|None=>false end&&(floor_ok p&&arena_check YlXY p).
Example short_checked:short_ok balance&&(short_ok nonce&&short_ok code_change)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlZv:one_rate<=YIK.
Proof. vm_compute;discriminate. Qed.
Lemma short_parts p:short_ok p=true ->(exists n,list_quote p=Some n/\n<=(YIK-one_rate)*8) /\floor_ok p=true/\arena_check YlXY p=true.
Proof.
unfold short_ok;intro Ok;apply andb_true_iff in Ok as(Sh&Ok);apply andb_true_iff in Ok as(Fl&Ck);split;[|exact(conj Fl Ck)].
revert Sh;generalize(list_quote p);intros[n|]Sh;[exists n;split;[reflexivity|exact(proj1(N.leb_le _ _)Sh)]|discriminate Sh].
Qed.
Local Opaque list_quote YIK one_rate short_ok arena_check YlXY.
Lemma change_settled p b:short_ok p=true ->(forall s,reached asb x p s ->Yzy(globals s) /\calm s p b) ->settled asb x 0 rate p b.
Proof.
intros Ok Q;destruct(short_parts p Ok)as((n&Qq&Sh) &Fl&Ck).
assert(Gap:forall s t r,reached asb x p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s).
{ intros s t r R M H E S;exact(YlZT p Ck Fl s t r M H(proj1(Q s R))E S). }
exact(YlZ4 asb x one_rate YIK p n b 8(list_quote_ok asb x p n Qq)YlZv Sh Gap(fun s R=>proj2(Q s R))).
Qed.
Lemma balance_row:settled asb x 0 rate balance YlYh.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlZK(strlit "add_balance_change")balance _ x s balance_closed balance_scope(proj1 balance_own)(proj2 balance_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite balance_exact.
intros M H;refine(YlYj _ BalanceList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma code_row_settled:settled asb x 0 rate code_change YlYh.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(_&Sk).
apply(change_settled _ _ Sk);intros s R.
destruct(YlZK(strlit "add_code_change")code_change _ x s code_closed code_scope(proj1 code_own)(proj2 code_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3 as[|? v4 ? vs4 S4 Sh4];subst;inversion Sh4;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite code_exact.
intros M H;refine(YlYj _ CodeList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma nonce_row:settled asb x 0 rate nonce nonce_fee.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlZK(strlit "add_nonce_change")nonce _ x s nonce_closed nonce_scope(proj1 nonce_own)(proj2 nonce_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1.
intros M H;refine(YlYm _ records acc a M H Acc Ra Ou Li _ M H);reflexivity.
Qed.
  Lemma drop_row:settled asb x 0 rate drop drop_fee.
Proof.
intros s t r k R M H E S W.
destruct(YeC drop s t r ltac:(vm_compute;reflexivity)M H E(YTe r S))as(Rt&Ht);split;[|exact Ht].
pose proof(Yap _ _(proj1 drop_keeps)(drop,s)(proj1 M)(proj2 drop_keeps)_ _ E)as Same;cbn[snd]in Same.
assert(Eqr:room t=room s)by(unfold room,Yru;rewrite Same;reflexivity).
enough(k<=drop_fee)by(rewrite Eqr;lia).
enough(Q:calm s drop drop_fee)by exact(Q M H t r k E S ltac:(lia)W).
clear t r k E S W Rt Ht Same Eqr M H.
destruct(YlZK(strlit "bal_remove_change")drop _ x s drop_closed drop_scope(proj1 drop_own)(proj2 drop_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
destruct(YlZQ c args(Qch.lreach_sub asb x c z L)Here)as(e1&e4&kd& ->).
cbn[extra.OPT_MMAP eval]in A;destruct(eval z e1)as[v1|];[|discriminate A];destruct(eval z e4)as[v4|];[|discriminate A];injection A as<-.
inversion Sh as[|? a ? vs1 S1 Sh1];subst;destruct v1 as[[a]| |];try discriminate S1.
refine(YlYr _ kd records acc a My Acc Ra Ou Li _ _ _);reflexivity.
Qed.
Lemma get_row:settled asb x 0 rate getc Qdp5.code_fee.
Proof.
intros s t r k R M H E S W.
destruct(YlZK(strlit "get_code")getc _ x s get_closed get_scope(proj1 get_own)(proj2 get_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "code_hash",One);(strlit "addr",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? b ? vs2 S2 Sh2];subst;inversion Sh2;subst.
destruct a as[[a]| |];try discriminate S1;destruct b as[[b]| |];try discriminate S2.
refine(YlZu _ My H Cr(ex_intro _ a(ex_intro _ b eq_refl))r t k E _ W _);destruct r as[[]|];try discriminate S;try discriminate;reflexivity.
Qed.
  Definition row_site(f:mlstring)(args:list(exp 64)):option N:=if bool_decide(f=strlit "memeq")then match args with[Var Local _;Var Local _;panLang.Const w]=>if w2n w=?32 then Some Qdp5.eq_fee else None|_=>None end else if bool_decide(f=strlit "add_balance_change")then Some YlYh else if bool_decide(f=strlit "add_nonce_change")then Some nonce_fee else if bool_decide(f=strlit "add_code_change")then Some YlYh else if bool_decide(f=strlit "bal_remove_change")then Some drop_fee else if bool_decide(f=strlit "idx_start_account")then Some YlZs else if bool_decide(f=strlit "get_code")then Some Qdp5.code_fee else None.
Lemma row_site_ok f args n:row_site f args=Some n ->returned asb x 0 rate f args n.
Proof.
unfold row_site.
destruct(bool_decide(f=strlit "memeq"))eqn:Q0;[apply bool_decide_spec in Q0;subst f|clear Q0].
{ intro Q;cbv iota in Q;repeat(lazymatch type of Q with match ?e with _=>_ end=_=>destruct e eqn:? end;try discriminate Q).
injection Q as<-;lazymatch goal with Wd:(_=?32)=true|-_=>apply N.eqb_eq in Wd;exact(Qdp5.memeq_three asb x _ _ _ Wd)end. }
repeat lazymatch goal with|-(if ?b then _ else _)=_ ->_=>let Q:=fresh in destruct b eqn:Q;[apply bool_decide_spec in Q;subst f;intros[= <-];apply Yl6o;intros ps body rt D|clear Q]end;[..|discriminate].
all:lazymatch type of D with FLOOKUP _ ?g=_=>first[assert(body=Yh guestFn_idx_start_account)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some(Yh guestFn_idx_start_account))by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact(YlZt asb x) |assert(body=balance)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some balance)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact balance_row|assert(body=nonce)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some nonce)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact nonce_row|assert(body=code_change)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some code_change)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact code_row_settled|assert(body=drop)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some drop)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact drop_row|assert(body=getc)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some getc)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact get_row]end.
Qed.
End Row.
Definition row_open:list mlstring:=[].
Definition row_cost:=Qdou.site_quote YIK Qdny.scan_quote row_open(fun _=>None)row_site 60 asb.
Definition row_fee:N:=Eval vm_compute in match row_cost with Some n=>n|None=>0 end.
Lemma row_cost_ok:Qdou.site_quote YIK Qdny.scan_quote row_open(fun _=>None)row_site 60 asb=Some row_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma no_rows {F}(root:prog 64)(start:state 64 F):forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->(fun _:mlstring=>@None N)f=Some n ->YbF 0 root start body n.
Proof. intros f ps body rt n _ _ Q;discriminate Q. Qed.
Local Opaque Qdou.site_quote Qdny.scan_quote YIK row_fee YcB row_site.
Theorem row_settled {F}(x:state 64 F):mapped x ->(forall q y,lreach asb x q y ->YlYQ y) ->settled asb x 0 YIK asb row_fee.
Proof.
intros Mx Facts.
exact(Qdou.YlZ3 asb x 0 YIK Qdny.scan_quote row_open(Qdny.scan_quote_ok asb x)(fun _=>None)(no_rows asb x)row_site(row_site_ok x Mx Facts)60 asb row_fee row_cost_ok).
Qed.
End Qdp6.
Module Qdp7.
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
Import QT Qap QN QbY QaA.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7.
Import QlF QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QZ4 QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKl QdPr.
Import HostMemory.
Import Qgr IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QGR Qdom Qdp4 Qdp6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
  Local Opaque YIK.
Definition YlZw m tail:N:=YF YjU+(YF YTy+(YF YNU+(YF Y86+ (1+((account_row_price+YF account_loop+(YF account_loop+row_fee)*m)+tail))))).
Local Opaque row_fee account_row_price.
End Qdp7.
Module Qdp8.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 QcN Qgr Qzn Qxd Q0x Qap Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QU QqC QaK Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QiW QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qap QQ QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QlF QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QcL QdPm QdPp QdTe QdPq.
Import QdWo IRPreSettled Qda3.
Import words alignment.
Import QU QQ.
Import Qap QT.
Import option.
Import QN QT.
Import QQ Qap FrameIterationWork QJ.
Import QaN QU QdW Qfc Qii Qf5 QnI QdJL QcN Qgr QcL Qwz QbY QiW QDX.
Import IRPreSettled QdWo QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import Qda4 QdVX Qdnr Qdnt Qdnu QdVP IRPreSettled.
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
Import QT QN QJ QbX Qap QQ Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ QQ QU Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QU QqC QQ QJ QN Qau.
Import HostMemory.
Import QaK Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QQ QJ Qe7 QiW QfA QcN Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QlF QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QcL QdPm QdPp QdPq QdPr.
Import QcN Qgr IRBackCapBuilderShift.
Import Qab QdPt QdQ4 QdPs QdPu QdPq QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QcN QdQ5 QdTg QdPp QdWo.
Import QdXG IRPreSettled Qda3.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdo4 Qdo2.
Import QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdPn QdIm.
Open Scope N_scope.
Import Qa7 QaK Q0x.
Open Scope N_scope.
Import QdoO QdoS QdoU QdoV Qdoc Qdoj Qdoa Qda3.
Import QdoO Qdob Qdoa QdoZ Qdp1 Qdp0 Qdp7.
Open Scope N_scope.
  Definition loop_step:N:=Eval vm_compute in YF YMV.
Lemma YlZx e m c:tail_cost e m c<=tail_cost 0 0 0+(YF outer_loop+row_fixed)*m+(YF YMV+e)*(m*c).
Proof.
assert(Row:row_cost e c<=row_fixed+(YF YMV+e)*c).
{ unfold row_cost,row_fixed,Ykvd;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:tail_cost e m c=tail_cost 0 0 0+(YF outer_loop+row_cost e c)*m)by(unfold tail_cost;rewrite N.mul_0_r;lia).
rewrite A;pose proof(N.mul_le_mono_r _ _ m(proj1(N.add_le_mono_l _ _(YF outer_loop))Row))as Q.
eapply N.le_trans;[apply N.add_le_mono_l;exact Q|].
generalize(tail_cost 0 0 0)(YF outer_loop)row_fixed(YF YMV+e);intros base o fixed w.
replace((o+(fixed+w*c))*m)with((o+fixed)*m+w*(m*c))by ring;lia.
Qed.
Definition YlZy terminal e m c:N:=terminal+row_cost e c+e*m+tail_cost e m c.
Theorem YlZz {F}(C terminal:N)(z:state 64 F)e tx out m c:mapped z ->has_heap z ->FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yao z tx 32 out ->Yao z out 24 m -> (forall st,reached YbH z Ygz st ->0<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yao st ptr 24 d/\w2n d<=c) ->YbF C YbH z Yh0 terminal ->normal_paid C YbH z Yh0 e ->Yeh C z YbH(YlZy terminal e(w2n m)c).
Proof.
intros M H Ts Slot Cell All Pay Back.
refine(Y0K C z _ _ _(YlXT C z(terminal+row_cost e c)(e+row_cost e c)tx out m M H(YlEq C terminal YbH z e c Pay Back _)(YlXS C terminal YbH z e c Pay Back _)Ts Slot Cell)_).
1,2:intros st At;destruct(All st At(N.le_0_l _))as(ptr&d&P&Sd&Sum);exists ptr,d;split;[exact P|split;[exact Sd|exact Sum]].
unfold YlZy;assert(X:tail_once(terminal+row_cost e c)(e+row_cost e c)(w2n m)=terminal+row_cost e c+e*w2n m+tail_cost e(w2n m)c)by(unfold tail_once,tail_cost;ring).
rewrite X;apply N.le_refl.
Qed.
  Definition Y4n:N:=Eval vm_compute in 19*6291456+300000.
Definition Yla0:N:=Eval vm_compute in economical_price+row_fixed+(YF YMV+Y4n)*1747626+Y4n*1966078+tail_cost 0 0 0+(YF outer_loop+row_fixed)*1966078.
Definition system_price:N:=Eval vm_compute in YlZw 0 0+Yla0+YlXz.
Print Yla0.
Print system_price.
Lemma list_top a m d:YlY2 a m d<=6291456.
Proof. unfold YlY2;destruct(N.eqb d 0);[apply N.le_refl|]. apply N.Div0.div_le_upper_bound;lia. Qed.
Lemma Yla1:YF YMV<=100000.
Proof. vm_compute;discriminate. Qed.
Lemma Yla2 L:L<=6291456 ->Qdow.lean_price L<=Y4n.
Proof.
intro H;eapply N.le_trans;[apply Qdow.lean_price_small|].
change Y4n with(19*6291456+300000);lia.
Qed.
  Local Opaque YlZw Yla0 YlXz YlY0 Y4n YlZy system_price YlY2.
Lemma Yla3 {A}(P:A ->_ ->_ ->_ ->_ ->Prop):(forall a,covered_starts(P a)) ->covered_starts(fun input ctxt s0 k=>forall a,P a input ctxt s0 k).
Proof.
intros H input Gas out events Run Cov R P0 G L ctxt s0 k res t C D E O a.
exact(H a input Gas out events Run Cov R P0 G L ctxt s0 k res t C D E O).
Qed.
Section Systems.
  End Systems.
End Qdp8.
Module Qdp9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav Qak QfA QZ4 Qab QdIa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPr Qc6 QcL.
Import Lia.
Import QdWu Qac Qes QfM Qad.
Theorem Yla4 {F} (s z t:state 64 F)r:mapped s ->reached Yag s YjU z ->evaluate(Yag,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok YjU=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,Yru;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached Yag s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(proj1 YlAj)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YBS tail_mark Ys6(proj1 tail_scope)a x b y(YJ _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(YlAk _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(YeC _ _ _ _ BuilderFloor(path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
End Qdp9.
Module QdpA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qak QfA QZ4 Qab QdIa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPr Qc6 QcL.
Import Lia.
Import QdWu Qu7 Qdp9.
Lemma Yla5 {F} rate price byte(s:state 64 F):mapped s ->has_heap s ->floor_ok Yag=true -> (forall d,(forall z,reached Yag(YdX 1 s)YbH z ->room s<=room z+d) -> (forall z,reached Yag(YdX 1 s)YjU z ->room s<=room z+d) ->Yeh rate s Yag(price+byte*d)) ->Yeh(rate+byte)s Yag price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(YeC _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached Yag(YdX 1 s)YbH z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(YlAl(YdX 1 s)z(YdX 1 t)r M R(Y1F 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached Yag(YdX 1 s)YjU z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(Yla4(YdX 1 s)z(YdX 1 t)r M R(Y1F 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
Qed.
End QdpA.
Module QdpB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav QfA QZ4 Qab QdIa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPr Qc6 QcL.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav QfA QZ4 Qab QdIa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPr Qc6 QcL.
Import Lia.
Import Qac Qes QfM Qad.
Import QdWu Qu7.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma sys_follows:follows_scan sys_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma sys_floor:floor_ok sys_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sys_suffix {F} (s z t:state 64 F)r:mapped s ->reached sys_body s YbH z ->evaluate(sys_body,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,Yru;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached sys_body s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(sys_follows)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YBS tail_mark Ys6(proj1 tail_scope)a x b y(YJ _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(YlAk _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(YeC _ _ _ _(proj2(proj2(proj2 YlAj))) (path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
Theorem sys_builder_suffix {F} (s z t:state 64 F)r:mapped s ->reached sys_body s YjU z ->evaluate(sys_body,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok YjU=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,Yru;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached sys_body s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(sys_follows)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YBS tail_mark Ys6(proj1 tail_scope)a x b y(YJ _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(YlAk _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(YeC _ _ _ _ BuilderFloor(path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
  Lemma system_exchange {F} rate price byte(s:state 64 F):mapped s ->has_heap s ->floor_ok sys_body=true -> (forall d,(forall z,reached sys_body(YdX 1 s)YbH z ->room s<=room z+d) -> (forall z,reached sys_body(YdX 1 s)YjU z ->room s<=room z+d) ->Yeh rate s sys_body(price+byte*d)) ->Yeh(rate+byte)s sys_body price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(YeC _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached sys_body(YdX 1 s)YbH z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(sys_suffix(YdX 1 s)z(YdX 1 t)r M R(Y1F 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached sys_body(YdX 1 s)YjU z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(sys_builder_suffix(YdX 1 s)z(YdX 1 t)r M R(Y1F 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
Qed.
End QdpB.
Module QdpC.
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
Import Qau Qa7 QaP QaN QcA QJ Qab Qw9 QiG QzE.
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
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd QuX Qm9 QI2 QXZ QMq QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt Qcrs QOJ QtM QSE Qcsn Qcsh Que QFD QzS QkH.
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
Import QN QaN Qpl QcU QJ Qab QzE Q9y QEe QVT Q7T Qrv QtM QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD QkH QCf Qd3m Qd3l Qd69 Qd3d Qd2d Q81 Qd9E Qd9F Qd9G Qd9H QSV QUF Q6e Qd0f Qd9C Qd3a Qd94 Qd9I QdBc QdBd QdC0 QdCB QdCC QdDZ Qfg QdDa Qwh.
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
Import Q7H Q2M QKZ Qc3e QkH QUK QzE Q6c Q97 QSV.
Import Qbs QER QaP Qdr QN QJ QaT Qau Qat Qab ProtectedGlobal QT Q7R Q6X QaN QD1 Q8y QHG QiG Qpl Qb30 Q47 SiteTracker QbJ QXx Qp8 Qw9 QAM Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP QcA Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro Qap QaR.
Import QaX Q5u QVQ Qb13 Qh6 QdDZ Qd9F QdDa QUF QdOi QdPT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOn QdOo QdOm QdOr QcL QdPH Qgr QdPO QbX QdPU QdSY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW1.
Import QdWl Qwz QdWt.
Import QT QN QJ QcA QfA Qab QdIa QdPr QcL.
Import QdpB.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:N:=Eval vm_compute in match row_price[] (fun _=>None) []short_exit with Some n=>n|None=>0 end.
Definition merge_exit:prog 64:=Seq Y7Y short_exit.
Definition Yla6(merge:N):N:=1+(YF Y7Y+(merge+0)+exit_fee).
Definition Yla7(base merge:N):N:=1+(YF Ybp+(base+0)+Yla6 merge).
Lemma Yla8:row_price[] (fun _=>None) []short_exit=Some exit_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma nothing_known {F} root(x:state 64 F):Yik root x(fun _=>None).
Proof. intros f ps body rt m _ H;discriminate H. Qed.
  End QdpC.
Module QdpD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav QfA QZ4 Qab QdIa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPr Qc6 QcL.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav QfA QZ4 Qab QdIa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPr Qc6 QcL.
Import Lia.
Import Qac Qes QfM Qad.
Import QdWu Qu7.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma sys_follows:follows_scan sys_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma sys_floor:floor_ok sys_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sys_suffix {F} (s z t:state 64 F)r:mapped s ->reached sys_body s YbH z ->evaluate(sys_body,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,Yru;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached sys_body s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(sys_follows)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YBS tail_mark Ys6(proj1 tail_scope)a x b y(YJ _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(YlAk _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(YeC _ _ _ _(proj2(proj2(proj2 YlAj))) (path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
Theorem sys_builder_suffix {F} (s z t:state 64 F)r:mapped s ->reached sys_body s YjU z ->evaluate(sys_body,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok YjU=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,Yru;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached sys_body s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(sys_follows)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YBS tail_mark Ys6(proj1 tail_scope)a x b y(YJ _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(YlAk _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(YeC _ _ _ _ BuilderFloor(path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
  Lemma system_exchange {F} rate price byte(s:state 64 F):mapped s ->has_heap s ->floor_ok sys_body=true -> (forall d,(forall z,reached sys_body(YdX 2 s)YbH z ->room s<=room z+d) -> (forall z,reached sys_body(YdX 2 s)YjU z ->room s<=room z+d) ->Yeh rate s sys_body(price+byte*d)) ->Yeh(rate+byte)s sys_body price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(YeC _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached sys_body(YdX 2 s)YbH z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(sys_suffix(YdX 2 s)z(YdX 2 t)r M R(Y1F 2 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached sys_body(YdX 2 s)YjU z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(sys_builder_suffix(YdX 2 s)z(YdX 2 t)r M R(Y1F 2 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
Qed.
End QdpD.
Module QdpE.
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
Import Qau Qa7 QaP QaN QJ Qab Qw9 QiG QzE.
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
Import Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QuX Qm9 QI2 QXZ QMq Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS.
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
Import QN QaN QcU QJ Qab QzE Q9y QEe QVT Q7T Qrv QcvD QcvE QAv QIC QUE Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD QCf Qd3m Qd3l Qd69 Qd3d Qd2d Q81 Qd9E Qd9F Qd9G Qd9H Q6e Qd0f Qd9C Qd3a Qd94 Qd9I QdBc QdBd QdC0 QdCB QdCC QdDZ Qfg QdDa Qwh.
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
Import QzE.
Import Qbs QaP Qdr QN QJ QaT Qau Qat Qab ProtectedGlobal QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QbX QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 QcO QdDZ Qd9F QdDa QdPT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOn QdOo QdOm QdOr QcL QfM QdPH Qgr QdPO QbX QdPU QdSY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW1.
Import QdWl Qwz QdWt QGR.
Import QT QN QJ QfA Qab QdIa QdPr QcL.
Import QfM QdpB.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdpC.
  Lemma Yla9 {F} C D root(start:state 64 F)p n:C<=D ->floor_ok p=true ->YbF C root start p n ->YbF D root start p n.
Proof. intros Le Ok R s At M H;exact(YNC C D s p n Le Ok M H(R s At M H)). Qed.
Lemma YlaA C D p n:C<=D ->floor_ok p=true ->YAy C p n ->YAy D p n.
Proof.
intros L Fl P;refine(Ybn _ _ _ P);intros input ctxt s0 k Q;exact(Yla9 C D _ _ p n L Fl Q).
Qed.
End QdpE.
Module QdpF.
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
Import Qau Qa7 QaP QaN QcA QJ Qab QQ Qw9 QiG QzE.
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
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd QuX Qm9 QI2 QXZ QOy QMq QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt Qcrs QOJ QtM QSE Qcsn Qcsh Que QFD QzS QkH.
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
Import QG QN QQ QaN Qpl QcU QJ Qab QzE Q9y QEe QVT Q7T Qrv QtM QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD QkH QCf Qd3m Qd3l Qd69 Qd3d Qd2d Q81 Qd9E Qd9F Qd9G Qd9H QSV QUF Q6e Qd0f Qd9C Qd3a Qd94 Qd9I QdBc QdBd QdC0 QdCB QdCC QdDZ Qfg QdDa Qwh.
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
Import Q7H Q2M QKZ Qc3e QkH QUK QzE Q6c Q97 QSV.
Import Qbs QER QaP Qdr QQ QG QN QJ QaT Qau Qat Qab ProtectedGlobal QT Q7R Q6X QaN QD1 Q8y QHG QiG Qpl Qb30 Q47 SiteTracker QbJ QXx Qp8 Qw9 QAM Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP QcA Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 Qgj QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 Qh6 QcN QcO Qu7 QdDZ Qd9F QdDa QUF QdOi QdPT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOn QdOo QdOm QdOr QcL QfM QdOq QdPH QkB Qgr QdL8 QdPO QbX QdPU QdSY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW1.
Import QdWl Qwz QdWt.
Import QT QN QQ QJ QG QcA QfA Qab QdIa QdPr Qc6 QcL.
Import QfM Qu7 Qkb QZ4 QdpD.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdpC QdpE.
  Theorem YlaB C base byte mb merge(L:list(mlstring*N))rows plain n(x:S):List.Forall(Ya9 sys_body x)L ->Ycu C sys_body x(Ybu rows) -> (forall p m,plain p=Some m ->YbF C sys_body x p m) -> (forall d,(forall z,reached sys_body(YdX 2 x)YbH z ->room x<=room z+d) ->Yb0 sys_body x merge_program(merge+mb*d)) -> (forall d,(forall z,reached sys_body x YjU z ->room x<=room z+d) ->(forall z,reached sys_body x YbH z ->room x<=room z+d) ->YbF C sys_body x YcSq(base+byte*d)) ->surcharge(Yla7 0 merge)plain(YiL L) (Ybu rows)sys_body=Some n ->mapped x ->has_heap x ->Yeh(C+(byte+mb))x sys_body(n+base).
Proof.
intros Gl Paid Plain Merge Builder Quote Mx Hx.
refine(system_exchange C(n+base) (byte+mb)x Mx Hx sys_floor _).
intros d Outer Program.
assert(Bd:YbF C sys_body x YcSq(base+byte*d)).
{ apply Builder.
- intros z Rz;exact(Program(YdX 2 z)(Yju 2 _ _ _ _ Rz)).
- intros z Rz;exact(Outer(YdX 2 z)(Yju 2 _ _ _ _ Rz)). }
pose proof(Yz1 sys_body x L Gl)as E.
assert(Body:YbF C sys_body x(Yh guestFn_incorporate_tx_into_block) (Yla7 0 merge+(base+(byte+mb)*d))).
{ rewrite incorporation_body_exact.
assert(Ret:YbF C sys_body x short_exit exit_fee).
{ exact(YksF C sys_body x[] (fun _=>None) []short_exit exit_fee(nothing_known _ _) (List.Forall_nil _) (Ykts _ _ _)Yla8). }
assert(Exit:YbF C sys_body x merge_exit(Yla6(merge+mb*d))).
{ eapply YZT;[refine(paid_seq _ _ _ Y7Y short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(merge+mb*d)0).
+intros ps body rt H;pose proof Ykti as D;rewrite H in D;injection D as ->.
exact(Ys1 C sys_body x merge_program(merge+mb*d)ltac:(vm_compute;reflexivity) (Merge d Outer)).
+vm_compute;reflexivity.
+intros;discriminate.
- unfold Yla6,Y7Y;lia. }
eapply YZT;[refine(paid_seq _ _ _ Ybp merge_exit _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(base+byte*d)0).
+intros ps body rt H;pose proof Yktj as D;rewrite H in D;injection D as ->;exact Bd.
+vm_compute;reflexivity.
+intros;discriminate.
- unfold Yla7,Yla6,Ybp;rewrite N.mul_add_distr_r;lia. }
rewrite<-N.add_assoc.
exact(surcharge_ok(Yla7 0 merge)plain _ _ _ _ _ _ Plain E Paid Body sys_body n Quote x(reached_root _ _)Mx Hx).
Qed.
Theorem YlaC C D base byte mb merge L rows plain n:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->List.Forall(Ya9 sys_body sys)L/\Ycu C sys_body sys(Ybu rows) /\(forall p m,plain p=Some m ->YbF C sys_body sys p m) /\(forall d,(forall z,reached sys_body(YdX 2 sys)YbH z ->room sys<=room z+d) ->Yb0 sys_body sys merge_program(merge+mb*d))) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall d,(forall z,reached sys_body sys YjU z ->room sys<=room z+d) ->(forall z,reached sys_body sys YbH z ->room sys<=room z+d) ->YbF C sys_body sys YcSq(base+byte*d)) ->C+(byte+mb)<=D ->surcharge(Yla7 0 merge)plain(YiL L) (Ybu rows)sys_body=Some n ->YAy D sys_body(n+base).
Proof.
intros Tables Builder Le Quote.
refine(YlaA(C+(byte+mb))D sys_body(n+base)Le sys_floor _).
refine(Ybn _ _ _(Yae _ _ Tables Builder)).
intros input ctxt s0 k(T&B)sys Root Ms Hs.
destruct(T sys Root)as(Gl&Paid&Plain&Merge).
exact(YlaB C base byte mb merge L rows plain n sys Gl Paid Plain Merge(B sys Root)Quote Ms Hs).
Qed.
End QdpF.
Module QdpG.
Import Qcmt Qciu Qcms Qcmu Qns Qmi QDb QTu Q9G QOk QuX QcnT QcnU QMq Qsf QXg QLt Qtf Qar.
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
Import Qag.
Import QVS QXX.
Import Qdr QE3.
Import Qb7 Qqx QRy QXE QQy Qm9 QA8 QkZ QWD QVE QBi QrH QAj QbW QXq Qa7.
Import QL9 QUD.
Import Qew Qat QfA QG QJo Qau QaT Qae QYk QN QT Qaf QJ QaP QcA QbT Qao QY Qab Qeg Qcmt Qciu Qcms Qcmu Qns Qmi QDb QTu Q9G QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt Qar.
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
Import Qb7 QbW Qew Qat QfA QT QJ Qab Qqx QrH QQy QA8 QRy QBi QJo QN Qau QG QAj QcA QbT Qae QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr.
Import QE3 QVS QUD QXX QaT QUE Qtm QrH Qun Qag Qaf QY Qab Qae Qau QbW QPq QI2 Qcon Qd0e QJo QYk QET Q6e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QfA Qda0 QdZx.
Import Qdom SiteTracker QJo.
  Import Qc4G Qdon Qu7 Qb5z QbW Qar.
  Definition index_site {F}(y:state 64 F):Prop:=exists hp r buf,Yn y hp/\FLOOKUP(globals y)Ybt=Some(ValWord buf) /\w2n buf+64<=dimword 64/\ FLOOKUP(globals y)(Yaf false)=Some(ValWord(Yq r)) /\Yav r=28/\YaC y hp r/\ forall c n,YV r c n ->YU c n buf 64.
Definition YlaD {F}(y:state 64 F):Prop:=YlYQ y/\index_site y.
Definition YlaE {F}(lower:N)(first_head:state 64 F):Prop:=forall hd,rows_from outer_guard YcB first_head hd ->forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(YcB,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach YcB(dec_clock hd)q y ->YlaD y.
Lemma YlaF input ctxt s0 k(out en b first_head hd y:state 64 HostMemory.HostMemory)reserve bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X q w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->reached Ybp b(While outer_guard YcB)first_head ->reached(While outer_guard YcB)first_head(While outer_guard YcB)hd ->eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->lreach YcB(dec_clock hd)q y ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->w2n buf+64<=w2n tx ->YqM reserve y bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->index_site y.
Proof.
intros D start Root Sys Build Visit Rh G Nz Ck Ly KB Hi Rx.
pose proof(reached_child _ _ _ _ _ _ Rh(while_body_run _ _ _ _ G Nz Ck))as It.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit It)(SiteTracker.Yaa _ _ _ _ Ly))as Path.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as Cb.
assert(Ky:FLOOKUP(globals y)Ybt=Some(ValWord buf)).
{ rewrite(proj2(Yaj _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope Path));exact KB. }
destruct Rx as((_& (hp&segments&records&zones&old&fresh&index&H&_&_&_&_&_&_&Nm&Sz&_&Rd&_&Ap&_)) &_).
exists hp,index,buf;split;[exact H|split;[exact Ky|split;[pose proof(w2n_lt tx);lia|split;[exact Nm|split;[exact Sz|split;[exact Rd|]]]]]].
intros c n0 Seg;apply or_comm;exact(Ap buf 64 c n0(conj eq_refl eq_refl)Seg).
Qed.
Lemma YlaG {F} c(y:state 64 F):index_site(YdX c y) ->index_site y.
Proof.
intros(hp&r&buf&H&K&Fit&Nm&Sz&Rd&Ap);exists hp,r,buf.
split;[exact H|split;[exact K|split;[exact Fit|split;[exact Nm|split;[exact Sz|split;[|exact Ap]]]]]].
exact(Yetz(YdX c y)y eq_refl eq_refl eq_refl hp r Rd).
Qed.
End QdpG.
Module QdpH.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG.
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
Import Qh6 Qtm QDb Qmi QzZ QGd QMq QfD QAM Qpl QOJ QtM QSE Que QkH.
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
Import QN QQ QaN Qpl QcU QJ Qab QVT QtM QOJ Qh6 Qtm QfD Q7A Q4H QHI QBQ Que QkH Qd3m Qd3l Qd3d QSV QUF QdCB Qfg.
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
Import Q7H Q2M QKZ Qc3e QkH QUK Q6c Q97 QSV.
Import Qbs QER QaP Qdr QQ QN QaT Qau Qat Qab ProtectedGlobal QT Q7R Q6X QaN QD1 Q8y QHG QiG Qpl Q69 Qb30 Q47 SiteTracker QbJ QXx Q8z Qp8 Qw9 QAM Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP Qb3Y QcGS Q5S QcGd QcG6 QavO Qavb Qa7 Qhl Qc4 QgU Qfq QbXZ QcGN QcHp QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 Qh6 QUF QdOi QdOm QdOn QJ Qap QaA Qc6 QcL Qwz QDX QdOo QbY.
Import finite_map alist.
Import Qbu Qbe QbQ QZd Qap QQ Qc6 QcL QDX QdJG QVM QdVx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Lemma YlaH {F} m f ps p sh n:@Ydp F(YaN m) ->FLOOKUP Yi f=Some(ps,(p,sh)) ->@Yb9 F YF p n ->@Ydp F(YaN(m|+ (f,n))).
Proof.
intros Env Fn Budget name args body ret price D Q;unfold YaN in Q;rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[->|Dif];[rewrite Fn in D;injection D as _<- _;injection Q as<-;exact Budget|exact(Env _ _ _ _ _ D Q)].
Qed.
Definition set_rows:=Yaux|+ (strlit "htab_get",get_price) |+ (strlit "htab_set",QdVM.YL2).
Definition record_fee:N:=Eval vm_compute in match Ydr(YaN set_rows) (Yh guestFn_record_pre_state_read)with Some n=>n|None=>0 end.
Print record_fee.
Definition YlaI:=set_rows|+ (strlit "record_pre_state_read",record_fee).
Lemma YlaJ F:@Ydp F(YaN YlaI).
Proof.
assert(A:@Ydp F(YaN set_rows)).
{ unfold set_rows.
assert(Dg:exists ps sh,FLOOKUP Yi(strlit "htab_get")=Some(ps,(Yh guestFn_htab_get,sh)))by(eexists _,_;vm_compute;reflexivity).
assert(Ds:exists ps sh,FLOOKUP Yi(strlit "htab_set")=Some(ps,(Yh guestFn_htab_set,sh)))by(eexists _,_;vm_compute;reflexivity).
destruct Dg as(p1&s1&Dg);destruct Ds as(p2&s2&Ds).
refine(YlaH _ _ _ _ _ _(YlaH _ _ _ _ _ _(@Yauy F)Dg _)Ds(QdVM.YVW F)).
intros s r t k M E Nt W0;exact(@YLu F _ _ _ _ _ Dg YkTV s r t k M E Nt W0). }
assert(Dr:exists ps sh,FLOOKUP Yi(strlit "record_pre_state_read")=Some(ps,(Yh guestFn_record_pre_state_read,sh)))by(eexists _,_;vm_compute;reflexivity).
destruct Dr as(p3&s3&Dr);refine(YlaH _ _ _ _ _ _ A Dr _).
refine(fun s r t k M E Nt W0=>@YeF F _ A _ _ _ s r t k M E Nt W0);vm_compute;reflexivity.
Qed.
Definition step_fee p:N:=match Ydr(YaN YlaI)p with Some n=>n|None=>0 end.
Section Split.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Definition YlaK s p n:=forall v t k,evaluate(p,s)=(Some(panSem.Return v),t) ->source_work YF p s=Some k ->k<=n \/room t+56<=room s \/v=ValWord(n2w 1).
Lemma step_work s p n:mapped s ->Ydr(YaN YlaI)p=Some n ->Qb5.Ybr s p n.
Proof. intros M Q r t k E Nt W0;exact(@YeF F _(YlaJ F)_ _ Q s r t k M E Nt W0). Qed.
Lemma so_seq s a b na nb:mapped s ->has_heap s ->floor_ok a=true ->Qb5.Ybr s a na -> (forall u,evaluate(a,s)=(None,u) ->mapped u ->has_heap u ->YlaK u b nb) ->YlaK s(Seq a b) (1+(na+nb)).
Proof.
intros M H Fl A B v t k E W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF a s)as[j J];rewrite J in W.
- injection E as -> <-;pose proof(A _ _ _ L ltac:(discriminate)J)as X;injection W as<-;left;change(1+j<=1+(na+nb));lia.
- destruct(YaD YF b u)as[h Hw];rewrite Hw in W.
destruct(YeC a s u _ Fl M H L eq_refl)as(R1&Hu);pose proof(A _ _ _ L ltac:(discriminate)J)as X.
injection W as<-;change(1+(j+h)<=1+(na+nb) \/room t+56<=room s \/v=ValWord(n2w 1)).
destruct(B u eq_refl(YI _ _ _ _ L M)Hu v t h E Hw)as[Y|[Y|Y]];[left;lia|right;left;lia|right;right;exact Y].
Qed.
Lemma YlaL s key sh f args q p nc nq:mapped s ->has_heap s ->option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->floor_ok p=true ->@Yb9 F YF p nc -> (forall en,mapped en ->has_heap en ->YlaK en q nq) ->YlaK s(DecCall key sh f args q) (YF(DecCall key sh f args q)+(nc+nq)).
Proof.
intros M H D Fl P Q v t k E W0.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&R&T&_&Work).
destruct(Work k W0)as(j&h&J&Hw& ->);pose proof(Yl8x s _ _ body ls rt p M En D)as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
destruct(YeC p _ x _ Fl Me H B eq_refl)as(R1&Hx);change(room(set_locals ls(dec_clock s)))with(room s)in R1.
pose proof(YI _ _ _ _ B Me)as Mx;pose proof(P _ _ _ _ Me B ltac:(discriminate)J)as Pj.
destruct(Q(set_var key w(set_locals(locals s)x))Mx Hx v y h R Hw)as[Y|[Y|Y]];[left;lia|right;left|right;right;exact Y].
change(room(set_var key w(set_locals(locals s)x)))with(room x)in Y;rewrite(Yl8v y t T);lia.
Qed.
Lemma return_var s key v y r:evaluate(panLang.Return(Var Local key),set_var key v s)=(r,y) ->Yl8r r ->r=Some(panSem.Return v) /\room y=room s.
Proof.
intros E P;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;cbn[set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E.
destruct(decide _)as[_|Bad]in E;[|contradiction Bad;reflexivity].
repeat match type of E with context[match ?b with _=>_ end]=>destruct b end;injection E as<- <-;try destruct P;split;reflexivity.
Qed.
Lemma YlaM s key sh f args p n:mapped s ->option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p -> (forall ls,YlaK(set_locals ls(dec_clock s))p n) ->YlaK s(DecCall key sh f args(panLang.Return(Var Local key))) (YF(DecCall key sh f args(panLang.Return(Var Local key)))+(n+YF(panLang.Return(Var Local key):prog 64))).
Proof.
intros M D P v t k E W0.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&R&T&_&Work).
destruct(Work k W0)as(j&h&J&Hw& ->);pose proof(Yl8x s _ _ body ls rt p M En D)as ->.
destruct(return_var _ _ _ _ _ R Logic.I)as(V&Ry);injection V as ->.
assert(Mx:mapped(set_var key w(set_locals(locals s)x)))by exact(YI _ _ _ _ B(M:mapped(set_locals ls(dec_clock s)))).
assert(Rw:h=YF(panLang.Return(Var Local key):prog 64))by(rewrite YaW in Hw;cbn[work_layer]in Hw;injection Hw as<-;reflexivity).
rewrite(Yl8v y t T),Ry;change(room(set_locals(locals s)x))with(room x).
destruct(P ls w x j B J)as[Y|[Y|Y]];[left;lia|right;left;exact Y|right;right;exact Y].
Qed.
  Definition YlaN:prog 64:=(Yh guestFn_ws_get_account_optional).
Lemma YlaO s n:mapped s ->has_heap s ->YlaK s YlaN n.
Proof.
intros M H v t k E _;right.
assert(Shape:exists a1 e q,YlaN=DecCall(strlit "leaf") (Comb[One;One;One]) (strlit "ws_account_leaf")a1(Seq(If e(panLang.Return(panLang.Const(n2w 1)))panLang.Skip) (DecCall(strlit "a")One(strlit "alloc") [panLang.Const(n2w 56)]q)) /\floor_ok q=true)by(eexists _,_,_;split;[vm_compute;reflexivity|vm_compute;reflexivity]).
destruct Shape as(a1&e&q&Shape&Fq);rewrite Shape in E.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&R&T&_).
pose proof(Yl8x s _ _ body ls rt(Yh guestFn_ws_account_leaf)M En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
destruct(YeC(Yh guestFn_ws_account_leaf)_ x _ ltac:(vm_compute;reflexivity)Me H B eq_refl)as(R1&Hx);change(room(set_locals ls(dec_clock s)))with(room s)in R1.
pose proof(YI _ _ _ _ B Me)as Mx.
set(en:=set_var(strlit "leaf")w(set_locals(locals s)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R1.
assert(Test:forall r u,evaluate(If e(panLang.Return(panLang.Const(n2w 1)))panLang.Skip,en)=(r,u) ->(r=None/\u=en) \/r=Some(panSem.Return(ValWord(n2w 1))) \/~Yl8r r).
{ intros r u X;rewrite evaluate_eqn in X;cbn[evaluate_body]in X;destruct(eval en e)as[[[g]| |]|];try solve[injection X as<- _;right;right;intro Z;exact Z].
destruct(bool_decide(g=n2w 0));cbn[negb]in X;rewrite evaluate_eqn in X;cbn[evaluate_body eval]in X.
- injection X as<- <-;left;split;reflexivity.
- right;left;change((Some(panSem.Return(ValWord(n2w 1:word 64))),empty_locals en)=(r,u))in X;injection X as<- _;reflexivity. }
destruct(Yl8u _ _ _ _ _ R)as[(u&E1&E2)|(E1&_)].
- destruct(Test _ _ E1)as[(_& ->)|[Bad|Bad]];[|discriminate Bad|contradiction Bad;exact Logic.I].
left;destruct(bind_inv _ _ _ _ _ _ _ _ E2 Logic.I)as(b2&l2&r2&w2&x2&y2&En2&B2&Q2&T2&_).
destruct(alloc_arg en b2 l2 r2 Mx En2)as(-> &Arg).
assert(M2:mapped(set_locals l2(dec_clock en)))by exact Mx.
destruct(alloc_room _ _ _ M2 Hx Arg B2)as(Up&Hx2);change(room(set_locals l2(dec_clock en)))with(room en)in Up.
pose proof(YI _ _ _ _ B2 M2)as Mx2.
pose proof(proj1(YeC q(set_var(strlit "a")w2(set_locals(locals en)x2))y2 _ Fq Mx2 Hx2 Q2 eq_refl))as Down.
change(room(set_var(strlit "a")w2(set_locals(locals en)x2)))with(room x2)in Down.
rewrite(Yl8v y t T),(Yl8v y2 y T2);lia.
- destruct(Test _ _ E1)as[(Bad&_)|[Bad|Bad]];[discriminate Bad|right;injection Bad as ->;reflexivity|contradiction Bad;exact Logic.I].
Qed.
Definition pre_program:prog 64:=(Yh guestFn_get_pre_state_account_optional).
Definition YlaP:prog 64:=(Yh guestFn_get_account_optional).
Definition YlaQ:N:=QdVM.YL2+get_price+100.
Definition pre_fee:N:=Eval vm_compute in YlaQ+record_fee.
Definition YlaR:N:=Eval vm_compute in YlaQ+pre_fee+100.
Print YlaR.
Lemma YlaS s p a b:YlaK s p a ->a<=b ->YlaK s p b.
Proof. intros P L v t k E W;destruct(P v t k E W)as[Y|Y];[left;lia|right;exact Y]. Qed.
Lemma YlaT:@Yb9 F YF(Yh guestFn_htab_get)get_price.
Proof.
assert(Dg:exists ps sh,FLOOKUP Yi(strlit "htab_get")=Some(ps,(Yh guestFn_htab_get,sh)))by(eexists _,_;vm_compute;reflexivity).
destruct Dg as(p1&s1&Dg);intros s r t k M E Nt W0;exact(@YLu F _ _ _ _ _ Dg YkTV s r t k M E Nt W0).
Qed.
Definition YlaU:N:=Eval vm_compute in match YlaP with Seq _(DecCall _ _ _ _(Seq g _))=>step_fee g|_=>0 end.
Definition mark_fee:N:=Eval vm_compute in match pre_program with Seq _(DecCall _ _ _ _(Seq _(Seq r _)))=>step_fee r|_=>0 end.
Print YlaU.
Print mark_fee.
Ltac parts:=repeat split;vm_compute;reflexivity.
Lemma YlaV s key sh args q nq:mapped s ->has_heap s ->(forall en,mapped en ->has_heap en ->YlaK en q nq) ->YlaK s(DecCall key sh(strlit "htab_get")args q) (YF(DecCall key sh(strlit "htab_get")args q)+(get_price+nq)).
Proof.
intros M H Q.
assert(D:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "htab_get"))=Some(Yh guestFn_htab_get))by(vm_compute;reflexivity).
assert(Fl:floor_ok(Yh guestFn_htab_get)=true)by(vm_compute;reflexivity).
exact(YlaL s key sh _ args q _ _ _ M H D Fl YlaT Q).
Qed.
Lemma YlaW s:mapped s ->has_heap s ->YlaK s pre_program pre_fee.
Proof.
intros M H.
assert(Shape:exists c a1 g r a2,pre_program=Seq c(DecCall(strlit "w") (Comb[One;One]) (strlit "htab_get")a1(Seq g(Seq r(DecCall(strlit "a")One(strlit "ws_get_account_optional")a2(panLang.Return(Var Local(strlit "a"))))))) /\ (floor_ok c=true/\Ydr(YaN YlaI)c=Some(QdVM.YL2+7)) /\(floor_ok g=true/\Ydr(YaN YlaI)g=Some YlaU) /\(forall q,YF(DecCall(strlit "w") (Comb[One;One]) (strlit "htab_get")a1 q:prog 64)<=20) /\(forall q,YF(DecCall(strlit "a")One(strlit "ws_get_account_optional")a2 q:prog 64)<=20) /\ (floor_ok r=true/\Ydr(YaN YlaI)r=Some mark_fee))by(eexists _,_,_,_,_;split;[vm_compute;reflexivity|repeat apply conj;try(intro q;vm_compute;discriminate);vm_compute;reflexivity]).
destruct Shape as(c&a1&g&r&a2& -> & (Fc&Qc) & (Fg&Qg) &Sw&Sa& (Fr&Qr)).
assert(Dw:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "ws_get_account_optional"))=Some YlaN)by(vm_compute;reflexivity).
eapply YlaS.
{ eapply(so_seq s c _ _ _ M H Fc(step_work s c _ M Qc));intros u _ Mu Hu.
eapply(YlaV u _ _ _ _ _ Mu Hu);intros en Men Hen.
eapply(so_seq en g _ _ _ Men Hen Fg(step_work en g _ Men Qg));intros u2 _ M2 H2.
eapply(so_seq u2 r _ _ _ M2 H2 Fr(step_work u2 r _ M2 Qr));intros u3 _ M3 H3.
eapply(YlaM u3 _ _ _ _ YlaN 0 M3 Dw);intro ls;exact(YlaO(set_locals ls(dec_clock u3))0 M3 H3). }
cbv beta;match goal with|- context[YF(DecCall(strlit "w") ?sh ?f a1 ?q)]=>pose proof(Sw q)end.
match goal with|- context[YF(DecCall(strlit "a") ?sh ?f a2 ?q)]=>pose proof(Sa q)end.
assert(Sr:YF(panLang.Return(Var Local(strlit "a")):prog 64)<=20)by(vm_compute;discriminate).
unfold pre_fee,YlaU,mark_fee,QdVM.YL2,get_price in*;lia.
Qed.
Lemma opt_split s:mapped s ->has_heap s ->YlaK s YlaP YlaR.
Proof.
intros M H.
assert(Shape:exists c a1 g a2,YlaP=Seq c(DecCall(strlit "w") (Comb[One;One]) (strlit "htab_get")a1(Seq g(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")a2(panLang.Return(Var Local(strlit "a")))))) /\ (floor_ok c=true/\Ydr(YaN YlaI)c=Some(QdVM.YL2+7)) /\(floor_ok g=true/\Ydr(YaN YlaI)g=Some YlaU) /\(forall q,YF(DecCall(strlit "w") (Comb[One;One]) (strlit "htab_get")a1 q:prog 64)<=20) /\(forall q,YF(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")a2 q:prog 64)<=20))by(eexists _,_,_,_;split;[vm_compute;reflexivity|repeat apply conj;try(intro q;vm_compute;discriminate);vm_compute;reflexivity]).
destruct Shape as(c&a1&g&a2& -> & (Fc&Qc) & (Fg&Qg) &Sw&Sa).
assert(Dw:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "get_pre_state_account_optional"))=Some pre_program)by(vm_compute;reflexivity).
eapply YlaS.
{ eapply(so_seq s c _ _ _ M H Fc(step_work s c _ M Qc));intros u _ Mu Hu.
eapply(YlaV u _ _ _ _ _ Mu Hu);intros en Men Hen.
eapply(so_seq en g _ _ _ Men Hen Fg(step_work en g _ Men Qg));intros u2 _ M2 H2.
eapply(YlaM u2 _ _ _ _ pre_program pre_fee M2 Dw);intro ls;exact(YlaW(set_locals ls(dec_clock u2))M2 H2). }
cbv beta;match goal with|- context[YF(DecCall(strlit "w") ?sh ?f a1 ?q)]=>pose proof(Sw q)end.
match goal with|- context[YF(DecCall(strlit "a") ?sh ?f a2 ?q)]=>pose proof(Sa q)end.
assert(Sr:YF(panLang.Return(Var Local(strlit "a")):prog 64)<=20)by(vm_compute;discriminate).
unfold YlaR,YlaU,mark_fee,pre_fee,QdVM.YL2,get_price in*;lia.
Qed.
End Split.
End QdpH.
Module QdpI.
Import QcK Qat.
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
Import Qb5.
Definition YlaX {F} root(s:state 64 F):=forall e,reached root s(Yh guestFn_destroy_storage)e ->Qb5.Ybr e(Yh guestFn_destroy_storage)8000000000000.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmq Qcmm QbOl Qaao QEx Qai QG Qaf Qb7 Qah Qaav Qiq QSj QDu.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmr QdQz Qjl QhM QIx Qbs QTd Qaq Qra Qav Qch QY Qb5.
Local Abbreviation getter:=(Yh guestFn_get_account).
Definition wd_writer_ready {F}(s:state 64 F)addr:= (forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy) ->forall x,reached credit_body s writer_commit x ->exists en loaded value hp next,reached credit_body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\ evaluate(getter,en)=(Some(panSem.Return value),loaded) /\ Ya x(strlit "addr")addr/\Ya x(strlit "a")hp/\fresh_output loaded x hp next/\table_heap_frame loaded x hp next.
Definition wd_reach:=Eval vm_compute in Yob credit_body.
Example wd_paths:forallb(YtM[strlit "modify_state_commit"]Yll(no_destroy wd_reach))(functions guestAst)=true/\ excludes_site Yll(no_destroy wd_reach)credit_body=true/\ forallb(YaG other_commit(in_list wd_reach))(functions guestAst)=true/\ excludes_site other_commit(in_list wd_reach)credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_call:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Import Qav.
Theorem cheap_through {F} names allow root(s:state 64 F):forallb(YtM names Yll allow)(functions guestAst)=true ->excludes_site Yll allow root=true ->code s=Yi -> (forall f c x args b ls rt,named names f=true ->reached root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->YlaX b(set_locals ls(dec_clock x))) ->YlaX root s.
Proof.
intros Closed Ok C All e At.
destruct(YoH names Yll allow Closed root s(Yh guestFn_destroy_storage)e C Ok At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.
Theorem wd_credit_destroys input ctxt s0 k out s bo arr idx w ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out credit_body s ->withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->wd_writer_ready s ca ->YlaX credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Ready.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
assert(Read:forall g z val,reached credit_body s getter g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(getter,g)=(Some(panSem.Return val),z) ->withdrawal_complete_tables_layout z bo arr idx w).
{ intros g z val At E Key Run;exact(output_withdrawal_account_complete_layout input ctxt s0 k out g z bo arr idx w ca 0 val D Out(reached_trans _ _ _ _ _ _ Site At)(complete_tables_at_frame_layout s g _ _ _ _ E Input)Order Lo HiKey Key U P Run(N.le_0_l _)). }
destruct wd_paths as(Cl&Cr&Sites&Root).
refine(cheap_through[strlit "modify_state_commit"](no_destroy wd_reach)credit_body s Cl Cr(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qch.entry_body _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit_body)in Id;subst b0.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qav.YaS _ _ Sites credit_body s x0 x(proj1 M)Root Ac)as Not;unfold other_commit in Not.
assert(Inv:QCK.invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> &_);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
assert(Pos:forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->Ya en(strlit "addr")ca ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy).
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
{ refine(Yd2X z x bo arr idx w hp top(proj1(Read g z val Visit E Arg Get))H N Al Span _ Dom Byte _).
- intros key I;apply Names;intro Eq;subst key;cbn in I;intuition discriminate.
- intros a Old _;exact(table_older_words _ _ _ _ Frame a Old). }
intros e Path r t j Run Ok Work.
exact(Ykzf u e bo arr idx w ca hp(path_mapped _ _ _ _ M At) (YBG x u _ _ _ _ eq_refl After)Lo HiKey(proj1 A)(proj2 A)Path r t j Run Ok Work).
Qed.
End QdpI.
Module QdpJ.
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
Import QgW QUl Qbl1 Qbfi Qbf8 QdU Q1d Qat QT QU Qan Qah QQ QbO Qac Qai QJ Qb0 Qab Qaj QcRE QmM QfL Qpv QnN QY QN QG Qay Qaf.
Open Scope N_scope.
Import QlU Qkf Qau QJ QIH QJd QcK QW5 QHl QhM.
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
Import QT QaN QQ Qac Qab Qaf QJ QY Qbs Qak QN.
Import QTd QU QIx QCK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import Qjl QdRr QdRp QdRq Q8e Qcqu Qa4 Qb0 Qkg.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRs QdLM QdRo QdRn QdLQ Qcqh.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import Qcr0 Qcqg QdRt QdRv QdRy QdRx Q2U SiteTracker Qcrc Qcqy Qcqs QdSA QdRu Q6d.
Import lemmas.
Import Qaq Qcqw Qcm Qan QRw Qaj Qaw.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:YqG O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yus bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YVX bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YD bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list(stcname*struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start Yd0 caller.
Hypothesis Work:Ya5 start ws.
Variables(be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:YjCv O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(YGj O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv(u:S):=Before u/\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:reached Yb3 caller q x ->lreach Yd0 caller q x ->CreditInv x ->YN q(strlit "create_ether")args ->sender_args args=true ->QJ.entry_call x(strlit "create_ether")args b ls rt ->let en:=set_locals ls(dec_clock x)in b=credit/\Yyo start caller credit en/\mapped en/\amount_shaped en/\ exists key,Ya en(strlit "addr")key/\Pay key en.
Proof.
intros A Lex(Inv&Live)Here Good En u.
destruct(Qcr0.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x(strlit "create_ether")args b ls rt eq_refl Good A Inv En)as(Q&key&K&Addr).
pose proof(YbI _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(YbI _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rc(Yaa _ _ _ _ Lex))Here En)as At.
pose proof(YJ _ _(proj1 mapped0)_ _(reached_trans _ _ _ _ _ _ Rc(Yaa _ _ _ _ Lex)))as C.
destruct(Yl13 input ctxt s0 k false x args b ls rt D C En At)as(-> &Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:YKE O item bs arr tx msg(YyI bo rcs j).
Hypothesis Scratch:Yb5 caller Yc2 Yc1 YG.
Lemma credit_first(x y:S):reached Yb3 caller sender_credit x ->lreach Yd0 caller sender_credit x ->CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QRw.sender_operand;YipK "gra"]).
destruct(YjC5(strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
assert(Here:YN sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> &At&M&Sh&key&Addr&Live).
split.
- exact(YjD2 O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 Work)start caller mapped0(Yab _ _ _ D)Rc Scratch(fun u a rv w R Qu Au Ku E=>YjAl O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E(N.le_0_l _)Work Qu Au Ku)be0 rcs skey fee j Free Facts sender_credit x(strlit "create_ether")args credit ls rt v t eq_refl Here A(proj1 Inv)En Ev).
- pose proof(Yl18 create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High Yl16 input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach Yd0 caller q x ->YN q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k YWk ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc(I&J);split.
- exact(YjCy O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args(YJ _ _(proj1 mapped0)_ _ Rc) (conj(YjD4 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live)Lex Here)as(A&Inv&Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_& <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> &At&M&Sh&key&Addr&Pay0).
exact(paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qai Qak Qe7 QfA QcN QcO Qgr Qwh Qzn Qxd Q0x.
Open Scope N_scope.
Import QcU Qai QdJ6 QdQq QdQp QdIm QdIa QdQm Qaf Qab QQ.
Import QdR6 QdR7 QdR9 QdFz QdFn QdEo QU1 Qac SiteTracker Qaq.
Import QhM Qav QcK Qdq.
Import FrameIterationWork Qa5 QdRA.
Import words.
Import QdRC QdRE QdRF QdRm QdRZ.
Import finite_map.
Import Q6d QdOt QdP7 Qa4 QU QdRz Qd9B Qd7x Qab.
Import words.
Import QdS9 QdSJ QdSD.
Import QdTv Qdn6 QdRu QdS8 QdSA QdS1 IRBackCapBuilderShift.
Import Qdn7 QbEn QW5 Qch.
Definition erase_mark(p:prog 64):=Ylo p(Yh guestFn_clear_account_preserving_balance).
Definition erase_free(f:mlstring):=negb(named(List.map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_transaction";"run_attempt";"verify_stateless_new_payload";"clear_account_preserving_balance"])f).
Definition pre_erase(f:mlstring):=negb(bool_decide(f=YIc true)).
Example via_tx:forallb(YtM[strlit "process_transaction"]erase_mark pre_erase)(functions guestAst)=true/\ excludes_site erase_mark pre_erase QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example no_other:forallb(YaG erase_mark erase_free)(functions guestAst)=true/\ forallb(fun q=>negb(erase_mark q))(Qch.subs Yag)=true/\ forallb(fun f=>erase_free f||bool_decide(f=YIc true))(Qch.callees Yag)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem live_clears:covered_starts(fun _ _ s0 k=>forall e,reached QG.entry_call(set_clock k s0) (Yh guestFn_clear_account_preserving_balance)e ->cheap_destroys(Yh guestFn_clear_account_preserving_balance)e).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE live_writer)).
intros input ctxt s0 k(Facts&Work)e Path.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
assert(Mark:erase_mark(Yh guestFn_clear_account_preserving_balance)=true)by(vm_compute;reflexivity).
destruct(YoH[strlit "process_transaction"]erase_mark pre_erase(proj1 via_tx)_ _ _ _(proj1 M) (proj2 via_tx)Path Mark)as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QcK.YbI _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QdEo.YZO x _ args b ls rt Yag Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
destruct no_other as(Closed&No&Calls).
destruct(YfUn _ _ _ _ Inside)as[L|(a&z&g&xs&p&ys&sh&L&H&Ent&Rest)].
- pose proof(proj1(forallb_forall _ _)No _(Qch.lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite Mark in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YKs _ _ _ _(Qch.lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|Tag].
+pose proof(Yda _(set_locals ls(dec_clock x))_ _(proj1 Mx)L)as C.
pose proof(YeL _ _ Closed z g xs p ys sh C Ent A)as Ex.
pose proof(YaS _ _ Closed p(set_locals ys(dec_clock z))_ _ C Ex Rest)as Z.
rewrite Mark in Z;discriminate.
+apply bool_decide_spec in Tag;subst g.
pose proof(Work _ Body a z xs p ys sh L H Ent)as Price.
intros u R;exact(Price u(reached_trans _ _ _ _ _ _ Rest R)).
Qed.
End QdpJ.
Module QdpK.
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
Import QdW Qfc Qii Qf5 QnI Qln Qny QkB QhM QJ QN QT.
Open Scope N_scope.
Import QbQ.
Definition wd_clear:=(strlit "destroy_storage",QFx.YiB)::(strlit "decode_account_from_leaf",QdZu.leaf_cost)::(strlit "htab_set",QdVM.YL2)::QdiG.decoder_rows.
Definition names_wd:=List.map strlit["jset";"set_account";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"destroy_account";"modify_state_commit"].
Definition wd_map P:=List.fold_left(YkeL P)names_wd(YFW P).
Lemma wd_env_ok {F} root(start:state 64 F)P:List.Forall(Ya9 root start)P ->Yik root start(YaN(wd_map P)).
Proof.
intro G;unfold wd_map;apply(YkUi(YkeL P) (fun w=>Yik root start(YaN w)) (fun w f=>Y6D root start P w f)).
exact(YPo root start P G).
Qed.
Definition wd_cost P(p:prog 64):option N:=option_map Qfc.rc(Qf5.cost(Qfc.known(wd_map P)sharp_rows)Yfb 40 p[]).
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:List.Forall(Ya9 root start)P ->wd_cost P p=Some n ->Yb0 root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(Qf5.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as<-|discriminate Q].
exact(Qf5.Yajm root start Yqd Yfb YHT YkeO sharp_rows _ 40 _ o(YQS F) (wd_env_ok _ _ _ G)C).
Qed.
Import QdpJ QFx QdTv QkB.
Import ListNotations.
Local Abbreviation Erase:=(Yh guestFn_clear_account_preserving_balance).
Definition ep:=Eval vm_compute in match wd_cost wd_clear Erase with Some x=>x|None=>0 end.
Print ep.
Print QdVM.YL2.
Lemma YlaY:wd_cost wd_clear Erase=Some ep.
Proof. vm_compute;reflexivity. Qed.
Import QGY Qki QdOq QdPH QdOo.
Definition es:=((strlit "clear_account_preserving_balance",ep)::Yrj).
Definition live_row:N:=Eval vm_compute in match YIt[] (YiL es)deletion_row with Some n=>n|None=>0 end.
Print live_row.
Lemma YlaZ {F} root(start:state 64 F):List.Forall(Ya9 root start)Yrj -> (forall e,reached root start Erase e ->cheap_destroys Erase e) ->Yb0 root start deletion_row live_row.
Proof.
intros L A.
assert(E:Yb0 root start Erase ep).
{ intros s r t k At M Ev Nt W.
assert(G:List.Forall(Ya9 Erase s)wd_clear).
{ constructor;[|constructor;[|constructor;[|apply QdiG.decoder_given]]].
intros ps p sh Lookup.
assert(Decl:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite Decl in Lookup;injection Lookup as<- <- <-.
intros u r0 t0 k0 At0 _;exact(A s At u At0 r0 t0 k0).
refine(Qki.Yeq Erase s "decode_account_from_leaf" _ _ _(YdP _ _ _ _(@QdZu.account_price F))).
vm_compute;reflexivity.
refine(Qki.Yeq Erase s "htab_set" _ _ _(YdP _ _ _ _(QdVM.YVW F))).
vm_compute;reflexivity. }
exact(wd_cost_sound Erase s wd_clear Erase ep G YlaY s r t k(reached_root _ _)M Ev Nt W). }
assert(G:List.Forall(Ya9 root start)es).
{ constructor;[|exact L]. refine(Yeq _ _ "clear_account_preserving_balance" Erase ep _ E);vm_compute;reflexivity. }
refine(YSQ root start[]_(Yz1 _ _ _ G) (List.Forall_nil _)_ _ _);vm_compute;reflexivity.
Qed.
End QdpK.
Module QdpL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa1D Qgn Qa0X QfC Qbu Qap QaA Qbe QbQ QcL.
Import QdIq QdZt QbY.
Definition slow {F}(s:state 64 F):N:=match FLOOKUP(locals s)YeK with Some(Val(panSem.Word w)) =>if bool_decide(w=n2w 1)then 41500000000000 else 0|_=>0 end.
Lemma slow_max {F}(s:state 64 F):slow s<=41500000000000.
Proof. unfold slow;destruct(FLOOKUP(locals s)YeK)as[[[w]| |]|];try destruct(bool_decide(w=n2w 1));lia. Qed.
Definition other:=match snd Yis with If _ _ b=>b|_=>panLang.Skip end.
Definition other_price:N:=21287455584669.
Lemma other_quote:Ydr(YaN capped_prices)other=Some other_price.
Proof. vm_cast_no_check(eq_refl(Some other_price)). Qed.
Print other_price.
Lemma other_cost {F}(s t:state 64 F)j w:Ya s YeK w ->w<>n2w 1 ->mapped s ->evaluate(snd Yis,s)=(None,t) ->source_work YF(snd Yis)s=Some j ->j<=22000000000000.
Proof.
intros M Diff Map E W.
assert(G:eval s(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd Yis,s)=evaluate(other,s))by(apply Ym2;exact G).
rewrite A in E.
destruct(YaD YF other s)as[k K].
assert(B:@Yb9 F YF other other_price)by exact(YeF _(capped_prices_sound F)_ _ other_quote).
pose proof(B s None t k Map E ltac:(discriminate)K)as L.
change(source_work YF(If(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))YaHd other)s=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaW in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
End QdpL.
Module QdpM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU Qad QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qgn Qa0X Qa0Y QfC Qa1J Qbu Qap QaA QdKZ QdKY QdKa QcL Qc6 QdpL.
Lemma Ylaa {F}(s t:state 64 F)hp fp sp root fs mode j:Ysa s hp fp sp root fs mode ->evaluate(snd Yis,s)=(None,t) ->source_work YF(snd Yis)s=Some j ->j<=105000000000000 ->j+slow t<=63500000000000+slow s.
Proof.
intros(M&Ptr&O&Top&Md&Ch&Own&_)E W L.
destruct(bool_decide(n2w mode= (n2w 1:word 64)))eqn:A.
- apply(proj1(bool_decide_spec _))in A;rewrite A in Md.
destruct(QdbV.YlHI s t hp fp sp root fs M Ptr O Top Md Ch Own E)as(a&b&c&d&m&_&_&_&_&Next&_&_& [->| ->] &_);unfold slow;unfold Ya in Md,Next;rewrite Md,Next;change(j+0<=63500000000000+41500000000000);lia.
- assert(D:n2w mode<>(n2w 1:word 64))by(intro H;pose proof(proj2(bool_decide_spec _)H);congruence).
pose proof(other_cost s t j _ Md D M E W);pose proof(slow_max t);lia.
Qed.
Lemma scan_floor:floor_ok(snd Yis)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb9 F YF(snd Yis)price.
Hypothesis Fits:price<=105000000000000/\ 8000000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(8*n+8).
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d+slow s.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Yv7 s hp H(proj2 B));apply N.mul_le_mono_l.
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold YoK,residual;lia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YF witness_scan s=Some k ->k+owed C r t<=YF witness_scan+price+n.
Proof.
intros Start E Nt W.
refine(Ykdh C _ _ funded_inv price bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YeC _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
assert(Exit:j+owed C res u<=bank(YoK(residual hp)frames mode)+slow z+price).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHw _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
pose proof(Ylaa(dec_clock z)u hp fp sp root frames mode j Config Body J ltac:(lia))as Bill.
change(slow(dec_clock z))with(slow z)in Bill.
exists(bank d+slow u);fold witness_scan;split;[unfold bank;nia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*assert(S:YF witness_scan<=100)by(vm_compute;discriminate);unfold bank;nia.
Qed.
End Funding.
End QdpM.
Module QdpN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas Qad QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qgn Qa0X Qa0Y QfC Qa1J Qbu Qap QaA Qbe QdKZ QdKY QcL Qc6.
Import panProps.
Import QdpM QdpL QbY.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n: (forall v,eval s e=Some v ->Yeh C(set_var key v s)q n) ->Yeh C s(Dec key sh e q) (YF(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaW in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YF(Dec key sh e q)+j+owed C o z<=YF(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma scan_return(s:state 64 F)p e a:Yeh C s p a ->Yeh C s(Seq p(panLang.Return e)) (1+(a+YF(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YF(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YF(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YF(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.
Import QtT QdIq QdZt.
Definition witness_rate:N:=8000000000000.
Definition body_allowance C:=YF witness_scan+decoder_row+24*C+41500000000000.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaH s hp fp sp ->YbA hp fp sp ->Yeh C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yb9 F YF(snd Yis)decoder_row)by exact(YeF _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=105000000000000/\ 8000000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,Yeh C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->Yeh C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- Yeh _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(YoK(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysa;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry Ybv(n2w 0) /\ Ya entry YeK(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(YoK(residual hp) []1)+slow entry))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(Yv7 s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
pose proof(slow_max entry);unfold bank,YoK,residual,body_allowance in*;cbn[chain_work]in L;nia.
- exact(fun R=>proj2(YeC witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YF ?p] =>let x:=eval vm_compute in(YF p)in change(YF p)with x end;lia.
Qed.
End QdpN.
Module QdpO.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QcH Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN Qcj Qas QcL QdpN QcN QcO Qdq.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>YbF C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ybn _ _ _(Yae _ _ Ygi YcE)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.
assert(A:Y7 u).
{ refine(Yld scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End QdpO.
