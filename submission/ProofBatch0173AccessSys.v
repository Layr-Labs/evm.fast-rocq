(* Additive replacement prices. The proofs use the original guest and
   the original phase and heap contracts. All scopes are module-local. *)
From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0002 ProofBatch0003 ProofBatch0004 ProofBatch0005 ProofBatch0006 ProofBatch0007 ProofBatch0008 ProofBatch0009 ProofBatch0010 ProofBatch0011 ProofBatch0012 ProofBatch0013 ProofBatch0014 ProofBatch0015 ProofBatch0016 ProofBatch0017 ProofBatch0018 ProofBatch0019 ProofBatch0020 ProofBatch0021 ProofBatch0022 ProofBatch0023 ProofBatch0024 ProofBatch0025 ProofBatch0026 ProofBatch0027 ProofBatch0028 ProofBatch0029 ProofBatch0030 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0034 ProofBatch0035 ProofBatch0036 ProofBatch0037 ProofBatch0038 ProofBatch0039 ProofBatch0040 ProofBatch0041 ProofBatch0042 ProofBatch0043 ProofBatch0044 ProofBatch0045 ProofBatch0046 ProofBatch0047 ProofBatch0048 ProofBatch0049 ProofBatch0050 ProofBatch0051 ProofBatch0052 ProofBatch0053 ProofBatch0054 ProofBatch0055 ProofBatch0056 ProofBatch0057 ProofBatch0058 ProofBatch0059 ProofBatch0060 ProofBatch0061 ProofBatch0062 ProofBatch0063 ProofBatch0064 ProofBatch0065 ProofBatch0066 ProofBatch0067 ProofBatch0068 ProofBatch0069 ProofBatch0070 ProofBatch0071 ProofBatch0072 ProofBatch0073 ProofBatch0074 ProofBatch0075 ProofBatch0076 ProofBatch0077 ProofBatch0078 ProofBatch0079 ProofBatch0080 ProofBatch0081 ProofBatch0082 ProofBatch0083 ProofBatch0084 ProofBatch0085 ProofBatch0086 ProofBatch0087 ProofBatch0088 ProofBatch0089 ProofBatch0090 ProofBatch0091 ProofBatch0092 ProofBatch0093 ProofBatch0094 ProofBatch0095 ProofBatch0096 ProofBatch0097 ProofBatch0098 ProofBatch0099 ProofBatch0100 ProofBatch0101 ProofBatch0102 ProofBatch0103 ProofBatch0104 ProofBatch0105 ProofBatch0106 ProofBatch0107 ProofBatch0108 ProofBatch0109 ProofBatch0110 ProofBatch0111 ProofBatch0112 ProofBatch0113 ProofBatch0114 ProofBatch0115 ProofBatch0116 ProofBatch0117 ProofBatch0118 ProofBatch0119 ProofBatch0120 ProofBatch0121 ProofBatch0122 ProofBatch0123 ProofBatch0124 ProofBatch0125 ProofBatch0126 ProofBatch0127 ProofBatch0128 ProofBatch0129 ProofBatch0130 ProofBatch0131 ProofBatch0132 ProofBatch0133 ProofBatch0134 ProofBatch0135 ProofBatch0136 ProofBatch0137 ProofBatch0138 ProofBatch0139 ProofBatch0140 ProofBatch0141 ProofBatch0142 ProofBatch0143 ProofBatch0144 ProofBatch0145 ProofBatch0146 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0150 ProofBatch0151 ProofBatch0152 ProofBatch0153 ProofBatch0154 ProofBatch0155 ProofBatch0156 ProofBatch0157 ProofBatch0158 ProofBatch0159 ProofBatch0160 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0165 ProofBatch0166 ProofBatch0167 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0171.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang loopLang pan_common crepLang crep_to_loop crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps loopSem loopProps crepSem crepProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation SourceDeclarations SourceOrder.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.coretypes Require option pair.
Import Lia List Relations ZArith Classical_Prop NArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc Require misc.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops.

From Candidate Require Import ProofBatch0172Heap ProofBatch0172Rate10 ProofBatch0172EndRate ProofBatch0172TightEnd.

Module AccessSort.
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
Import Qa5 QhQ QaH Qay Qdt QT QN.
Import Qiz Qsx Qi2 QoY.
Import Qa9a QbFC Qrp Qu6 QSI QbMW QbRL QbMX QayZ.
Import Qyy QDB QE5 QpT Qb6 Qb3 QL7 QaLB QMp QJ QxP QU QaP QbB2 Qb1K QaAZ QaRD Qib QdG Qdx QQ QbLQ Qbym QAL QaRs.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Import Qaa QJ QbFc QaVK Qb7y Qbmv QbMs QbIx QbQU.
(* A completed sort can be charged to the following output loop.
   For an interrupted loop we retain the complete far-sort allowance. *)
Definition ticket (n:word 64) :=
  if w2n n <? half then N.min 385000000000000 (300000*w2n n) else 0.
Lemma ticket_max n: ticket n <= 385000000000000.
Proof. unfold ticket;destruct (_ <? _);lia. Qed.
Lemma ticket_done (i n:word 64): w2n i<half ->
  (if word_cmp asm.Less i n then n2w 1 else n2w 0:word 64)=n2w 0 ->
  ticket n<=300000*w2n i.
Proof.
  intros I G;destruct(Qbym.signed_false i n I G)as[A|A];unfold ticket.
  - destruct (_ <? _);lia.
  - rewrite(proj2(N.ltb_ge _ _)A);lia.
Qed.
Lemma price16 p n kd tm:
  sort_by[p;ValWord n;ValWord(n2w 16);kd;tm]<=60000+ticket n.
Proof.
  pose proof(sort_by_far_cost [p;ValWord n;ValWord(n2w 16);kd;tm])as Cap.
  unfold far_sort_cost in Cap.
  unfold panSem.ValWord in *;cbn[sort_by]in Cap|-*.
  change(w2n(n2w 16:word 64))with 16 in *.
  unfold ticket;destruct (w2n n <? half);[|lia].
  change (Yjg 16) with 620 in *.
  assert(Cn:Yjg(w2n n*16)<=300+320*w2n n)by(unfold Yjg;lia).
  assert(W:YIY(YTz 620(w2n n))<=50000+240000*w2n n).
  { unfold YIY,QaRD.row_cost,YTz,Yzk,step_price,Y3t.
    assert(S:YI(QaAZ.Yz5 QaAZ.YuA)<=20)by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
    generalize dependent(YI(QaAZ.Yz5 QaAZ.YuA));intros c S;lia. }
  lia.
Qed.
Lemma price24 p n kd tm:
  sort_by[p;ValWord n;ValWord(n2w 24);kd;tm]<=60000+ticket n.
Proof.
  pose proof(sort_by_far_cost [p;ValWord n;ValWord(n2w 24);kd;tm])as Cap.
  unfold far_sort_cost in Cap.
  unfold panSem.ValWord in *;cbn[sort_by]in Cap|-*.
  change(w2n(n2w 24:word 64))with 24 in *.
  unfold ticket;destruct (w2n n <? half);[|lia].
  change (Yjg 24) with 780 in *.
  assert(Cn:Yjg(w2n n*24)<=300+480*w2n n)by(unfold Yjg;lia).
  assert(W:YIY(YTz 780(w2n n))<=50000+240000*w2n n).
  { unfold YIY,QaRD.row_cost,YTz,Yzk,step_price,Y3t.
    assert(S:YI(QaAZ.Yz5 QaAZ.YuA)<=20)by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
    generalize dependent(YI(QaAZ.Yz5 QaAZ.YuA));intros c S;lia. }
  lia.
Qed.
Lemma price32 p n kd tm:
  sort_by[p;ValWord n;ValWord(n2w 32);kd;tm]<=60000+ticket n.
Proof.
  pose proof(sort_by_far_cost [p;ValWord n;ValWord(n2w 32);kd;tm])as Cap.
  unfold far_sort_cost in Cap.
  unfold panSem.ValWord in *;cbn[sort_by]in Cap|-*.
  change(w2n(n2w 32:word 64))with 32 in *.
  unfold ticket;destruct (w2n n <? half);[|lia].
  change (Yjg 32) with 940 in *.
  assert(Cn:Yjg(w2n n*32)<=300+640*w2n n)by(unfold Yjg;lia).
  assert(W:YIY(YTz 940(w2n n))<=50000+240000*w2n n).
  { unfold YIY,QaRD.row_cost,YTz,Yzk,step_price,Y3t.
    assert(S:YI(QaAZ.Yz5 QaAZ.YuA)<=20)by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
    generalize dependent(YI(QaAZ.Yz5 QaAZ.YuA));intros c S;lia. }
  lia.
Qed.
Lemma price40 p n kd tm:
  sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=60000+ticket n.
Proof.
  pose proof(sort_by_far_cost [p;ValWord n;ValWord(n2w 40);kd;tm])as Cap.
  unfold far_sort_cost in Cap.
  unfold panSem.ValWord in *;cbn[sort_by]in Cap|-*.
  change(w2n(n2w 40:word 64))with 40 in *.
  unfold ticket;destruct (w2n n <? half);[|lia].
  change (Yjg 40) with 1100 in *.
  assert(Cn:Yjg(w2n n*40)<=300+800*w2n n)by(unfold Yjg;lia).
  assert(W:YIY(YTz 1100(w2n n))<=50000+240000*w2n n).
  { unfold YIY,QaRD.row_cost,YTz,Yzk,step_price,Y3t.
    assert(S:YI(QaAZ.Yz5 QaAZ.YuA)<=20)by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
    generalize dependent(YI(QaAZ.Yz5 QaAZ.YuA));intros c S;lia. }
  lia.
Qed.

Lemma short_keys n: w2n n<=read_limit ->ticket n<=1050000000000.
Proof. unfold ticket,read_limit;intros;destruct(_ <? _);lia. Qed.
Definition sorted_price:N:=5100000000000.

(* Resolve the two unknown parts of a function signature without asking
   the kernel to reduce the guest lookup during unification. *)
Ltac lookup_body :=
  lazymatch goal with
  | |- FLOOKUP Yi ?f=Some(?args,(?body,?sh)) =>
    let a:=eval vm_compute in (option_map (fun t=> (fst t,snd(snd t))) (FLOOKUP Yi f)) in
    lazymatch a with
    | Some (?ps,?ret) => unify args ps;unify sh ret;vm_cast_no_check(eq_refl(Some(ps,(body,ret))))
    end
  end.

Lemma sorted_ok {F} root(start:state 64 F):
 Ybj9 root start(Yh guestFn_htab_keys)local_rows ->
 Qa6f.spec_ok root start(strlit "sorted_keys32")
    (priced(fun _=>sorted_price)(fun _=>key_rows)).
Proof.
  intro Small.
  eapply(QbQU.body_ok root start
   [(strlit "htab_keys",priced(fun _=>Y1j)(fun _=>local_rows));
    (strlit "sort_elems",fun vs w kx kr=>sort_need vs /\priced sort_by(fun _ _=>True)vs w kx kr)]
   20 _ _ _(Yh guestFn_sorted_keys32)).
  - intros s R;refine(Qa6f.specs_cons _ _ _ _ _(Ye8q _ _ read_limit _) _).
    + intros x t v At;exact(Small x t v (Yn _ _ _ _ _ _ R At)).
    + refine(Qa6f.specs_cons _ _ _ _ _(Qa6f.lift_spec _ _ _ _(sort_sized_spec F)) (Qa6f.specs_nil _ _)).
  - lookup_body.
  - reflexivity.
  - intros vs w kx kr Sh[Hx Hr].
    destruct vs as[|[[t]|?|? ?] [|tmp[|? ?]]];try discriminate Sh;clear Sh.
    unfold guestFn_sorted_keys32;wwalk.
    all:try exact(eq_refl:(15?=32)=Lt).
    all:try match goal with
    | S:?k<=sort_by[?p;panSem.Val(Word ?n);_;?kd;?tm] |- _ =>
      let A:=fresh in pose proof(N.le_trans _ _ _ S (price32 p n kd tm)) as A;
      let L:=fresh in assert(L:w2n n<=read_limit)by assumption;
      pose proof(short_keys n L)
    end.
    all:first[apply Hx;unfold after,Y1j,sorted_price in *;lia
      |apply Hr;[unfold after,Y1j,sorted_price in *;lia|
       first[assumption|left;unfold QaFc.rows_cap,read_limit in *;lia]]].
Qed.
Definition encode_table:specs:=[
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yr3(w2n n)|_=>0 end)YNy);
(strlit "rlp_encode_word",priced(fun _=>380) (fun vs v=>written 1 9(YHE vs)v));
(strlit "rlp_put_u256",priced(fun _=>YaxB) (fun vs v=>written 1 41(YHE vs)v));
(strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YGV 1 9));
(strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YHE vs)v));
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yjg(w2n n)|_=>0 end)copied);
(strlit "heap_mark",Ygt 100);(strlit "heap_release",Ygt 100);
(strlit "sorted_keys32",priced(fun _=>sorted_price) (fun _=>key_rows));
(strlit "htab_keys",priced(fun _=>Y1j) (fun _=>local_rows));
(strlit "htab_get",Ycn3);(strlit "htab_has",member_spec);
(strlit "u256_from_be",priced YXE(fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs /\priced sort_by(fun _ _=>True)vs w kx kr)].
Lemma encode_table_ok F root(start:state 64 F):
Ybj9 root start(Yh guestFn_htab_keys)local_rows ->quick_members root start ->Yc3n root start ->
Qa6f.specs_ok root start encode_table.
Proof.
intros R Quick Gets;unfold encode_table;repeat refine(Qa6f.specs_cons root start _ _ _ _ _).
all:try exact(Qa6f.specs_nil root start).
all:try exact(Ye8q root start _ R).
all:try exact(member_spec_ok F root start Quick).
all:try exact(YiVV F root start Gets).
all:try exact(sorted_ok _ _ R).
all:refine(Qa6f.lift_spec root start _ _ _).
exact(YaGX F). exact(YbYn F). exact(YcwT F). exact(Ybt3 F). exact(Ybej F). exact(YaaL F).
exact(YawN F). exact(Yas7 F). exact(YbZC F). exact(sort_sized_spec F).
Qed.
End AccessSort.

(* Replay the slot subloops with the scoped sorted-keys contract. *)
Module AccessItems.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK QbMs.
Import Qb7y.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
Import AccessSort.
Import QcoO.
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a(kx:N ->Prop)kb kn kr h:w2n r<=YcQ+60 ->
w2n cs0=w2n r+9 ->a<=h ->
(forall k,k<=h+item_rate*(YcQ+200) ->kx k) ->
(forall j cs w1 w' k,w2n r+9<=w2n cs<=YcQ+100 ->(w2n cnt<=w2n cs-(w2n r+9) \/half<=w2n cnt) ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->
kn(items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (inner 0(account_loop 0)) (items_env(n2w 0)cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp /\w2n r+9<=w2n cs<=YcQ+100 /\w2n j<=w2n cs-(w2n r+9) /\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold YcQ in *;lia|split;[change(w2n(n2w 0:word 64))with 0;lia|rewrite Hc,N.sub_diag;lia]]].
- intros l0 w2 a0(j & cs & w1 & -> & Fc & Jc & Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold item_rate,YcQ in *;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_ |- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|split;[rewrite(add_one j)by(unfold wrap,YcQ in *;lia);lia|numerals;lia]]].
+ apply Hn;[exact Fc| |unfold after;lia].
assert(Jh:w2n j<half)by(unfold half,YcQ in *;lia).
destruct(Qbym.signed_false j cnt Jh G)as[Q|Q];[left;lia|right;exact Q].
Qed.
End AccessItems.

Module AccessSlots.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK QbMs QcoO.
Import Qb7y.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
Import QcAI.
Import AccessSort.
Import AccessItems.
Theorem Yle8 n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200-w2n p)+1400000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold slots_env,encode_table;rewrite ?far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50+1400000000000000 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcQ in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ repeat first[match goal with |- Ycn3 _ _ _ _=>unfold Ycn3;cbv beta iota end|wstep].
all:rewrite ?be_steps_32 in *.
all:try match goal with S:?k9<=sort_by[_;panSem.Val(Word ?m9);_;_;_] |- _=>let P9:=fresh "Sorted" in pose proof(Yg8V _ _ _ _ _ S)as P9;generalize dependent P9;intro end.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with |- sort_need _=>exact(eq_refl:(15?=40)=Lt)end).

all:norm.
match goal with S:?k9<=60000+300000*w2n _ /\_ |- _=>destruct S as(Sa & Sb);refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+2000000000+k9)_ _ _ _ _)end.
* sums;unfold YcQ in *;lia.
* sums;reflexivity.
* numerals;lia.
* intros k9 Hk;apply Hp;numerals;lia.
* match goal with |- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=YcQ+41)by(sums;unfold YcQ in *;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Out Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).

eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End AccessSlots.

Module AccessLoops.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK QbMs QcoO QcAI.
Import Qb7y Qbmv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
Import Qdf5 AccessSort.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a(kx:N ->Prop)kb kn kr h:w2n cnt<=read_limit ->a<=h ->
(forall k,k<=h+read_rate*(read_limit+1)+get_price ->kx k) ->
(forall i kept w' k,w2n kept<=read_limit ->k<=h+10+read_rate*read_limit ->
kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 1) (tail_env(n2w 0) (panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q slots(ValWord sc)mark w1 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp /\w2n kept<=w2n i<=read_limit /\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold read_limit;split;lia].
- intros l0 w2 a0(i & kept & -> & (Ki & Ic) & Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,read_limit in *;lia|split;intro G].
+ change(EL 1[panSem.Val(Word ks);panSem.Val(Word cnt)])with(panSem.Val(Word cnt))in G;cbv beta iota in G.
apply signed_true in G;[destruct G as[G1 G2]|unfold read_limit,half in *;lia].
assert(Ci:w2n i+1<=read_limit)by(lia).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,YaO1,get_price,read_limit in *;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,read_limit in *;lia));assert(Ek:=add_one kept ltac:(unfold wrap,read_limit in *;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,YaO1,get_price in *;split;lia].
+ apply Hn;[lia|unfold after,read_rate,read_limit in *;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 2) (tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcQ in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold YcQ in *;lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.

(* The 300000 units per completed item pay its share of the sort.
   Before the loop terminates, retain the bounded ticket. *)
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h+ticket n2 ->
(forall k,k<=h+slot_rate*(YcQ+200-w2n p)+385000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcQ+50 /\w2n i<=w2n q-(w2n p+9) /\a0+300000*w2n i<=h+ticket n2+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|change(w2n(n2w 0:word 64))with 0;rewrite Hq,N.sub_diag;split;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Index & Co);unfold tail_env,encode_table;reduce.
pose proof(ticket_max n2)as MaxTicket.
assert(Small:w2n i<half)by(unfold YcQ,half in *;lia).
split;[apply Hx;unfold after,slot_rate,YcQ in *;lia|split;intro G].
+ assert(Ei:=add_one i ltac:(unfold wrap,YcQ in *;lia));wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].

all:eexists _,_,_;split;[reflexivity|rewrite Ei;split;[lia|split;[lia|numerals;lia]]].
+ pose proof(ticket_done i n2 Small G);apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h+ticket n3 ->
(forall k,k<=h+slot_rate*(YcQ+200-w2n p)+385000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcQ+50 /\w2n i<=w2n q-(w2n p+9) /\a0+300000*w2n i<=h+ticket n3+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|change(w2n(n2w 0:word 64))with 0;rewrite Hq,N.sub_diag;split;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Index & Co);unfold tail_env,encode_table;reduce.
pose proof(ticket_max n3)as MaxTicket.
assert(Small:w2n i<half)by(unfold YcQ,half in *;lia).
split;[apply Hx;unfold after,slot_rate,YcQ in *;lia|split;intro G].
+ assert(Ei:=add_one i ltac:(unfold wrap,YcQ in *;lia));wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].

all:eexists _,_,_;split;[reflexivity|rewrite Ei;split;[lia|split;[lia|numerals;lia]]].
+ pose proof(ticket_done i n3 Small G);apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h+ticket n4 ->
(forall k,k<=h+slot_rate*(YcQ+3000-w2n p)+385000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcQ+50 /\w2n i<=w2n q-(w2n p+9) /\a0+300000*w2n i<=h+ticket n4+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|change(w2n(n2w 0:word 64))with 0;rewrite Hq,N.sub_diag;split;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Index & Co);unfold tail_env,encode_table;reduce.
pose proof(ticket_max n4)as MaxTicket.
assert(Small:w2n i<half)by(unfold YcQ,half in *;lia).
split;[apply Hx;unfold after,slot_rate,YcQ in *;lia|split;intro G].
+ assert(Ei:=add_one i ltac:(unfold wrap,YcQ in *;lia));wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].

all:eexists _,_,_;split;[reflexivity|rewrite Ei;split;[lia|split;[lia|numerals;lia]]].
+ pose proof(ticket_done i n4 Small G);apply Hn;[exact Fc|unfold after;lia].
Qed.
End AccessLoops.

Module AccessEncode.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK QbMs QcoO QcAI Qdf5.
Import Qb7y Qbmv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Import QdVU AccessSort AccessLoops AccessSlots.
(* An unfinished account may stop in a sort. Only a successful return
   takes the reduced intercept forward to the next account. *)
Definition account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<YcQ /\1<=w2n c /\w2n d+w2n c<=YcQ+50 /\k<=85000000000000+account_rate*w2n c|_=>False end.

Ltac sort_credit :=
  try match goal with
  | S:_<=sort_by[?p;panSem.Val(Word ?n);_;?kd;?tm] |- _ =>
    let cap:=fresh "MaxSort" in pose proof(ticket_max n) as cap;
    let rate:=fresh "Sort" in
    first[pose proof(N.le_trans _ _ _ S(price16 p n kd tm))as rate
         |pose proof(N.le_trans _ _ _ S(price24 p n kd tm))as rate
         |pose proof(N.le_trans _ _ _ S(price32 p n kd tm))as rate
         |pose proof(N.le_trans _ _ _ S(price40 p n kd tm))as rate]
  end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in *;sort_credit;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=
let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;
destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia)ltac:(lia)In)as(E & T);apply Hr;unfold account_out;rewrite E in *.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<YcQ,Ep:w2n(?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied[panSem.Val(Word(?d+?h)%w);_;_]_,H1:1<=w2n ?h,H9:w2n ?h<=9 |- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Ltac joins_with G:=cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.

Ltac sorted_stage base p a HP HA :=
  match goal with st9:=_:word 64 |- _ =>
    match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcQ+9,
      Sort:_<=60000+ticket ?count |- goes _ _ _ _ _ ?a0 _ _ _ _ =>
      assert(HP:w2n st9+1<=w2n np<=YcQ+9)by lia;
      assert(HA:a0<=base+list_rate*(w2n np-w2n st9)+ticket count)by(numerals;lia);
      clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA
    end
  end.
Ltac encode_segment thm HA Hx :=
  match type of HA with _ <= ?price+ticket _=>eapply thm with(h:=price)end;
    [lia|sums;reflexivity|exact HA|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcQ ->w2n(d+n2w 9)%w+1<=w2n p<=YcQ+9 ->w2n p+9<=w2n q<=YcQ+50 ->
a<=75000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_base+account_rate*(YcQ+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 60 n)codes_rest((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in *.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcQ+9 |- _=>
let Ep:=fresh "Ep" in assert(Ep:w2n(np-(d+n2w 9))%w=w2n np-w2n st9)by(apply sub_value;change(w2n st9<=w2n np);lia);rewrite ?Ep in * end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.

Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcQ ->w2n(d+n2w 9)%w+1<=w2n p<=YcQ+9 ->w2n p+9<=w2n q<=YcQ+50 ->
a<=45000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_base+account_rate*(YcQ+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 170 n)kept_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in *.
runs Hx.
sorted_stage 55000000000000 pB aB PB HA2.
encode_segment balances_goes HA2 Hx.
intros iT qT wT xT kT FqT CkT;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
sorted_stage 65000000000000 pC aC PC HA3.
encode_segment nonces_goes HA3 Hx.
intros iU qU wU xU kU FqU CkU;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
sorted_stage 75000000000000 pD aD PD HA4.
encode_segment codes_goes HA4 Hx.
intros iV qV wV xV kV FqV CkV;cbv beta iota.
epose proof(codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcQ ->w2n(d+n2w 9)%w+1<=w2n p<=YcQ+9 ->
w2n kept<=read_limit ->a<=35000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) ->
(forall k,k<=account_base+account_rate*(YcQ+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA Kept HAR Hx Hr;pose proof(short_keys kept Kept)as Tiny;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in *.
runs Hx.
match goal with |- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply kept_goes with(h:=a0)end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
(forall k,k<=account_base+account_rate*(YcQ+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table 200(Yh guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite ?far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in *.
all:try solve[unfold sorted_price in *;paid Hx].
set(st9:=(d+n2w 9)%w)in *.
match goal with P:YNy _ _ |- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>
assert(Fp:w2n st9<YcQ /\w2n st9+1<=w2n p<=YcQ+31)by
(plain;split;[assumption|rewrite cursor_add by(unfold YcQ in *;lia);lia]);
assert(Ha:a<=15000000000000+list_rate*(w2n p-w2n st9))by(plain;unfold sorted_price in *;numerals;lia);
revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt & Pt)Ha.
refine(Yle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 25000000000000 pA aA PA HA1.
match goal with K:local_rows(panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]) |- _=>assert(Few:w2n y<=read_limit)by exact K;clear K end.
eapply reads_goes with(h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in *;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=35000000000000+list_rate*(w2n pA-w2n st9))by(clear Few;unfold read_rate,read_limit in *;lia).
clear CkR Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof(reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA Kk HAR Hx Hr)as G;cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End AccessEncode.

Module AccessTail.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c Qa7K Qbhd.
Import QaVI Qb6y.
Import finite_map alist.
Import Qa6c Qbhd Qa7L Qav0 Qae Qag5.
Import QdVM.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Import Qa0E QbMs.
Import QcoN AccessEncode.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_base+account_rate*(YcQ+10000-w2n(YHE vs+n2w 9)%w) ->kx k) /\forall v w' k,account_out(YHE vs)v k ->kr v w' k.
Definition account_turn:N:=95000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::Qa0E.count_table.
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac opened_specs:=match goal with |- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota | |- YbI3 _ _ _ _=>unfold YbI3;cbv beta iota end.
Ltac wstep:=first[exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac lwalk:=repeat first[third|match goal with |- Ybgm _ _ _ _=>unfold Ybgm;cbv beta iota | |- account_spec _ _ _ _=>unfold account_spec,YHE;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgV w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs)w k) ->
goes count_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgV w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::YvV va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(YfE(fun l0 w0 a0=>w0=w /\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgV w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs /\
inside(YgV w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> & j & total' & -> & In & Co);unfold count_table,Qa0E.count_table,list_table,YvV;reduce.
pose proof(YchP _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(QaFc.signed_true j _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Ei:=YahY j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:YaKz _ _ _ |- _=>destruct R as[R|R];[exfalso;lia|apply YcpM in R;pose proof(YbKA _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
Theorem code_sizes_few n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs)w' k) ->w2n j0=0 ->
goes count_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::YvV va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs /\
laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j & total' & -> & In & Co);unfold count_table,Qa0E.count_table,list_table,YvV;reduce.
pose proof(YdCE _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(QaFc.signed_true j _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Ei:=YahY j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w |- _=>rewrite YduW in R;pose proof(YdCF _ _ In ltac:(unfold rows_cap in *;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.

Theorem sizes_few n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=YNl ->a<=h ->
(forall k,k<=h+YCW*(YNl+1) ->kx k) ->
(forall i total' w' k,k<=h+10+YCW*YNl ->kn((strlit "total",ValWord total')::YvV(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes count_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::YvV(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::YvV(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs /\w2n i<=YNl /\a0<=h+YCW*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold YNl;split;lia].
- intros l0 w2 a0(i & total' & -> & Ir & Co);unfold count_table,Qa0E.count_table,list_table,YvV;reduce.
split;[apply Hx;unfold after,YCW,YNl,rows_cap in *;lia|split;intro G].
+ change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QaFc.signed_true i _ ltac:(unfold YNl,rows_cap,half in *;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=YNl)by lia.
assert(Ei:=YahY i ltac:(unfold YNl,rows_cap,half in *;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,YCW,YNl,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,YCW,YNl,rows_cap,get_price in *;lia|]end.
intros j t2 k9 Ck;unfold YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,YCW,YNl,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,YCW,YNl,rows_cap,get_price in *;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,YCW,YNl,rows_cap,get_price in *;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,YCW,get_price,YNl,rows_cap in *;split;lia].
+ apply Hn;unfold after,YCW,YNl,rows_cap in *;lia.
Qed.
Definition few_encode_cap:N:=account_turn*YNl+account_cap+10000000000000.
Theorem encode_few n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=YNl ->a<=h ->
(forall k,k<=h+few_encode_cap ->kx k) ->
(forall i p w' k,k<=h+few_encode_cap ->kn(YafP p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes count_table(Nat.add 60 n) (list_loop 3) (YafP p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i p:word 64,l0=YafP p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs /\w2n i<=YNl /\
(p=p0 \/w2n p0<=w2n p<=YcQ+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold YNl;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i & p & -> & Ir & Pp & Co);unfold count_table,Qa0E.count_table,list_table,YafP,YvV;reduce.
assert(Gap:w2n p-w2n p0<=YcQ+50)by(destruct Pp as[->|?];lia).
assert(Left:w2n p-w2n p0+(YcQ+10000-w2n(p+n2w 9)%w)<=YcQ+10000).
{ destruct Pp as[->|Pp];[lia|rewrite small_add by lia;lia]. }
assert(Turn:account_turn*w2n i<=account_turn*YNl)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcQ in *;lia|split;intro G].
+ change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QaFc.signed_true i _ ltac:(unfold YNl,rows_cap,half in *;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=YNl)by lia.
assert(Ei:=YahY i ltac:(unfold YNl,rows_cap,half in *;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _ |- _=>unfold account_out,YHE in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcQ in *;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcQ in *;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold YcQ in *;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,YcQ in *;destruct Pp as[->|?];lia.
+ apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcQ in *;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+YCW*(YNl+1)+2*YeNM+10*Y1j.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,YeNM,YCW,YNl,rows_cap,get_price,Y1j,account_turn,account_cap,account_base,account_rate,slot_rate,YcQ in *;lia.
Theorem tail_few ar i cap sr w(kx:N ->Prop):(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->w2n(YgV w(t+n2w 24)%w)<=YNl) ->
(forall k,k<=few_tail_cap ->kx k) ->
goes count_table 150 YPs[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,Qa0E.count_table,list_table;rewrite ?YjXa.
cbv beta iota zeta delta[YPs guestFn_build_block_access_list_rlp Yh panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,YgV ?v a=YgV w a,B:forall x,Yic x(strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v(strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>
assert(Few:w2n(YgV v(t+n2w 24)%w)<=YNl)by(rewrite A;apply Count;rewrite <-(B(strlit "bal_accounts")eq_refl);exact G)end.
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iA tA wA kA CA;unfold YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iB pB wB kB CB;unfold YafP,YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.
End AccessTail.

Module AccessAccount.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK Qa6c Qa7K Qbhd.
Import QaVI Qb6y.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Import Qa7L QbMs QdVV QcoN QbIx QbQU Qdf3 Qbfi.
Import AccessSort AccessEncode AccessTail.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->Qa6f.spec_ok YPs s(strlit "bal_encode_account")account_spec.
Proof.
intros Cap;eapply(QbQU.body_ok YPs s encode_table 200 _ _ _(Yh guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u(proj1(Cap u R)) (proj1(proj2(Cap u R))) (proj2(proj2(Cap u R))))|lookup_body|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End AccessAccount.

(* Retain both independent scan bounds. The smaller price enters at the tail. *)
Module AccessWork.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.
Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.
Import Qim.
Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.
Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.
Import Q6e.
Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.
Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.
Import QnP.
Import Q5m Qapy QaqI QI7.
Import QzT.
Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.
Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.
Import Qalt QdS.
Import list.
Import Qakc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.
Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.
Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.
Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.
Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.
Import Qa8X QMr QTg QgM Qgh.
Import Qbaj Qlt.
Import Qbbk QbcF.
Import Qbx0 Qcm QbO Qcu Qax QfC Qf1 QT.
Import QbBk QaRq QbEC QKS Qah QJ Qbbj.
Import Qyy QDB QE5 QaLB Qbym QaRs QAL QbFc QaVK Qa6c Qa7K Qbhd Qa7L.
Import Qag5 Qu6 Qrp Qb3 Qay QaH QdG.
Local Opaque source_work.
Local Abbreviation YbV:=(Qdx.YbV).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import Qc4 Qx1 Qco QfL Qav0 QbiV Qbfi Qa0E.
Local Definition sourceBase:N:=2701131776.
Import Qbms QbIx QbQU QbMs QcoN.
Import QdVZ QcoN AccessTail.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->
Qa6f.spec_ok YPs s(strlit "bal_encode_account")AccessTail.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->Qa6f.specs_ok YPs s count_table.
Proof. intros A;refine(Qa6f.specs_cons _ _ _ _ _(Accounts s A)_).
exact(Qa6f.YeE9 _ _ _(Qa0E.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YWW s tab YNl) ->
YbV s YPs few_tail_cap.
Proof.
intros Cap M(tab & Name & pos & Slot & Le).
destruct(YbAP F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs & L & En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QbQU.goes_work YPs s count_table 150 YPs s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm & Wg);destruct Slot as(_ & Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite <-Wg,Name in G;injection G as <-.
unfold YgV;rewrite <-Wm;unfold Yj in Slot;rewrite Slot;exact Le.
Qed.
Import QdVY.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
Yrc X en hp acc rows R out Q ->YCv X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
Yj en bs 8=Word(Yv r8) ->Yj en bs 24=Word(Yv r24) ->
Yay en hp r8 ->Yay en hp r24 ->Yas r8=20 ->Yas r24=52 ->
(forall b n,YV r8 b n ->X b n /\Y b n) ->(forall b n,YV r24 b n ->X b n /\Y b n) ->
Yj en(Yv r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yv r24)24=Word c24 ->w2n c24<=scan_limit ->
YbV en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QaGL.Ybm0 in *;unfold QaGL.first_part in *.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply Ydfm.
apply Y7z;intros sr E1.
pose proof(QaGL.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yv r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QaGL.one_shape _ _ _ E1)))as At1.
apply Y7z;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QaGL.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yv r24)24)=ValWord c24);refine(YaWN _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y7z;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as <-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in *.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YY9 X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yv r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply Ys3;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(YbDK X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_ & _ & CBs & _).
pose proof(Yao _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_cast_no_check(eq_refl true))_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QaGL.YbPv in *;apply Y7z;intros ar E5.
pose proof(QaGL.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YA.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx & _).
change(w2n(n2w 88:word 64))with 88 in *;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yv r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QaGL.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yv r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YV r8(Yv r8)88)by(unfold YV,YJE,Ytq;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YA.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx & _).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in *.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YY9 X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yv r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yv r8)24=Word c8)by exact Head.
clearbody s5;apply Ys3;[apply Ybbv|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply Ys3;[apply Ybbv|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YIl _ _ _ _ A6)as(c6 & E6 & ->);destruct(YIl _ _ _ _ A7)as(c7 & E7 & ->).
pose proof(YaWN _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as <-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in *.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YY9 X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yv r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply Ys3;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(YbDL X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite Ydcs;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(cataloged_pairs X Y en hp acc R out s8 Cat8)).
vm_cast_no_check(eq_refl few_scanned_cap).
Qed.

End Priced.
End AccessWork.

Module AccessListPrice.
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
Import Qdx Qa5 QhQ QU Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QQe QQj Qav0 QbiV.
Import Qay QaH QJ QdG QaO Qag5 Qe0 Qk2 Qa9 QaI Qar QaG QMQ QaD QhU Qat QY.
Import QauO QaAu Qaud Qa7L Qbfi.
Import Qb7 QaBd Qbku Qcb QWV Qad Qau Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation YbV:=(Qdx.YbV).
Import Qbms.
Import QdVS QdVW QdVZ.
Import QcRw AccessAccount AccessWork.
Theorem entry_few(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->
YbO caller bo arr pl rows n bs cell ->YbTb caller bs low arr ->
YbV(set_locals ls(dec_clock caller))listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in *.
destruct(YcJf caller bo arr pl rows n bs cell Mc Cat)as(Counts & _).
pose proof Cat as((Gb & Lp & Pb & _) & _ & (hq & lg & buf & items & rq & Hq & _ & _ & _ & _ & _ & All & (Fresh & _) & _) & _).
destruct Ready as(hr & acc & grows & R & out & Q & parts & records & zones & X & Y & Hr & Rd & Wc & Xb & Xl & Seg).
assert(E:hr=hq)by(unfold Yo in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaC]) ->exists r,YaP caller bs row r /\Yay caller hq r /\forall b m,YV r b m ->X b m /\Y b m).
{ intros row In;destruct(YbCZ caller bs items row All In)as(r & Ir & Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaO caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaC]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaC]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8 & (S8 & B8 & _) & I8 & X8);destruct(Item _ In24)as(r24 & (S24 & B24 & _) & I24 & X24).
destruct(Counts _ In8)as(t8 & T8 & c8 & K8 & L8);destruct(Counts _ In24)as(t24 & T24 & c24 & K24 & L24).
assert(E8:t8=Qar.Yv r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qar.Yv r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(AccessWork.list_work_few AccessAccount.account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24(catalog_keys X Y en hq acc R out)Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(YOV X caller en hq acc grows R out Q eq_refl Rd).
- exact(YapL X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);apply N.leb_le;vm_cast_no_check(eq_refl true).
- refine(N.le_trans _ _ _ L24 _);apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.
Definition few_list_literal:N:=Eval vm_compute in few_scanned_cap.

Lemma few_list_checked:few_scanned_cap=few_list_literal /\dead_cost listbody<=few_list_literal.
Proof. split;[vm_cast_no_check(eq_refl few_list_literal)|apply N.leb_le;vm_cast_no_check(eq_refl true)]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val & Dead).
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ YbWP Yf7)))).
intros input ctxt s0 k(D & (_ & Sites & _) & Arch & Meter & Runs & _)en r t j At Me E Good Work.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite Ybn in Work;exact(N.le_trans _ _ _(YaNp _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs & Gb)|No].
2:{ refine(nameless_few en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;apply N.leb_le;vm_cast_no_check(eq_refl true). }
destruct(YeFQ start en(proj1 M)At)as(caller & args & ls & rt & Enter & En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QbQz.YbS9 input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo & arr & pl & rows & n & cell & Cat & _).
pose proof Cat as(_ & (i & hj & key & lg & owner & tab & _ & _ & Jy & _ & _ & _ & LogBo & BoArr & (Bo & _ & _ & Fd) & _) & _).
set(low:=n2w(w2n lg+YH):word 64).
assert(Lw:w2n low=w2n lg+YH)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(Yad _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End AccessListPrice.

Module SystemOrigin.
Import Classical.
Import Ast HostMemory.
Import QAr QmW QbF0 QM2 QGl Qmb QLh Qtb Qwk Q1P QM4 QQr QXF QJa Qyb QYH QnZ QYG QYQ QEu QZF QRo QN8 QQc QJF QNm QRn QPR QRq QRZ QRC QlL QOM QPX QSe QPw QOi QNy QRI QRD QSs QSW QSt QRy QPU QRp Qtr QEY QBy QVM QTd QOl QOq QSo QUU QVr QVF QM6 QWc Qol Qvy QNt QWU QYK QDU QIY QVw QVp QTt QY5 Qkg QLK QU6 QXw QWT QjH QYw QYZ QU7 QLD QW3 QY6 QYn QZV QwL QDN QZD QBR QYl QVT QTB QDp QCT QPV QKp QZQ Q0s QUf QvH Qh5 QXG QQ3 Qnt Q1L Q0X QKN QIr Q1X QK4 Qvr QYd QPl QVU QL2 Qnu QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy QRu QDM QS6 Qv3 QJz Q0g QUl QVf QY2 Q0r QhK QhC QgD QAv QY7 QWd QAy QP5 QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QMN Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR QKB QZ7.
Import Q2Z Q3e QM7 Q0f QCv Qs2 QCm Qs0 Q3l Q2t Q1T QRP QQ0 QOH Q2b QBS QMJ QSY QMq QuT QNo QQR QVg QQ5 Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QRh QOS QPm QHq QV5 QIy QD6 QrE Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d QG8 Q2U QayP.
Import SourceSemantics.
Import finite_map.
Import Qpi Q5e Q3T QPi QDS QrA QakP QTJ QTU QT4 QUC Qals Q4D QF6 QXu Qs5 QFL QQq Qti QwR QakA Q23 Qala QaiQ QBA QakQ QajT Qzl QYj QUh QFe QWF QXE QakB Qmy Q6e QuL Qme QmE QmG QsR QuM QwW QHY QLC Q7t QajA QwH Q2i QagC Q2w Q0N Qak1 Qah6 QZa Qvx Q1D QHa Q1g Q27 QIC Q2V Q4p Q4q Q5B QJ1 Q1h QYM QYB Qaas Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF QMs QmM QPv QOV QPI Qtc QPJ QxJ QJ0 QNv QPp QP0 QPK QQz QQo QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qaoc Qani Qaec QGK QKv Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QBo QUQ Q7F QamJ QaaM Q7T Q5m Qapy QaqI Qqq QIJ QNn QSp QSB QO7 QarI QPj QRU QRf QS5 QUT Qao6 QagD QDf QLZ QarK Qasg QXW Q94 QadL Qag8 Q0O Qaad QafY Qapl Q75 Qaqh Qac1 Qalt Qagu QaQY QaQl QaRJ QaRA Qaym Qk2 QaOB QaJK Q3n QapV Qazj QaHT Q21 QaDm QaQ1 QaJI QaJJ QaII QaNS Q9o QaC2 QasJ QaHV QaDK QaCc QV0 Qg1 QRB Qiz QSS QJW Q51 Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QaDd QaKt QaPK Qpn Q34 Q4Y Q4r Q0c Q5b Qaat Q9b QaKz Qamo QXN QaNj QaRL QaO5 QaQs QaMP Qanc QaRM QanT QabY QOY QYV QR4 Qafc Qaft QaeI QMS QNk QOP QFl QsH QNH Qasd Qapk Qagc Qavq QavH QatH Qav3 Qawh Qazh QawE QayI Qav1 QazC QazY Qavi QatI Qaz1 Q80 QazX QaBU QaCB QayK QaAL QayJ QaAx QaDj QaK6 QaPM QaPN QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm Qas7 QQh QA4 QFT QagF Qaw1 Qazk QanY QajU QaUv QaWN QaQ3 QaMS QaMJ QaKc QaKw Q6N QatJ QaAi Qaqr QaE0 QamW QaLf QaPR QaO9 QaOC QpJ QaPS Qafv QaYI QaPT QaC3.
Import words alignment.
Import QyA QNM Qakc QaAG QaAH QaGi QaEl Q85 QaRl QaoG Q8B QaQO QaP9.
Import Base.
Import Qa9w Qv9 QWn Qawp Qbf6 Qbpk Q8q Q4N Qbz5 QaCi Qava QaJM QhX QaZ0 QaPa QacD Qa5p QbnH QaBI Qbf8 Qbpd QbD7 QaF7 QbD8 QbxD QbAH QbLj Qwq QbHW QbHX QbuT QbHQ Q67 Qaby Qaqn Qagh Q6o Q6c Q6T Qaf0 Q9m Qahb Q7R Q57 QW8 QagG QsJ Qadv Qapb QapE QaeK Qahn Qah8 QVl Qapp QaoM QagH QaqO Qapq QapF QakO QKy Q9N QaoW Q9k Qaqm Qapd Qaqs Qaqt Qakd QaeL Qabs QZp Q7u QadP Qajb QakD Qake Qaff QKj Qahg QmD Q8I Qadg Qakf Q7v Qaci Qanb QapW QapA Qao7 Qad4 Qgk QqR QZx QZJ QBH QajC Q2J QZK QDD QapU Q8o Qafu Qadh QHs Qanv Qapz Qwl QaqL Qapm QTv Q4U QaeH Qalp QGp Q16 QKr Qaj9 QaoJ Qaqu QPd Qao9 QaqQ QaqR QaqS QLH QPq Qzu Qaep Qalr QJX QpH QOW QanP Qanu QMi Qakx Qapn QafZ Qahl QaiA QahR QajQ Qx0 Qtl QanR Qaa1 QaoV QakN QOb QCd QagT QamH Qao8 Qaql Q3m QaqK Q28 QvB QzE Qq3 Qty QJ6 QDr QsL QLM QG1 QBh QLm QKQ QLB Q4H QXM QXj QI7 Q3S QFq QI9 QapB Qaqj Qaqk QNj QMu QN9 QHU Qatn Qate QRY QQg QRl QCt QNJ QI8 Qwx Qxw QA0 QBs Qui QDX Qato Qap7 Qaho Q3j Qarp Qat0 Q98 QawT QjB QCy QjN Qkj QFx QVs Qyu Q3v Qwd Qjn QY3 Qaxz Qaxb Qaxc QayD Q2l Qaxw Q4B Qavg Qau3 QlV Qr2 Qax9 Qax8 QaxA Q2E Qazs QVx Q36 QQZ Q7E QlC QMH QNe QanZ Qaoi Qaoj Qxz Qw2 QafE Q7N Q4F QafF Qafl QanL Qafa QaeB Qaj2 Qan7 QanM Qam2 Qzw Qanr Qzt Qanq Qzs Qanp QyK Qai1 Qan8 QaaO Q7r Q8w QaiL QalI Qalf Qaly Qamz Qale Qajx Qam3 QaaV QafG Q5v Qah3 QaaF QagA Qan9 Qahw Qak0 Qalg Qam4 Qais Qah2 Q8z QalJ Qaoa Qaj3 QaAF QZs QZC Qaj1 Qxm Qarw QPy QM3 QMG QAf QhJ QQ8 QKw Qabt QxG QPe Q9X QaaS Q5T QiN QZc QOm QBZ Q6Q Q9W Qnl Q4K QdY Q1m Qn5 Q97 QB0 QC6 QO6 Q3B QXt QadB Qaai QacF Qacl QZ4 QXv QVj Q8t QadE QKo Q7H QY0 Q7o Qaaj Qaak Qaal Q9U QaaP QQs Qacq QacL Qac9 Qado QadD QLP Q41 QBE Q1F Q1O QUB QaeM QE6 QFU QLO QJR QFV QNL Q33 Q4C QDH Q8Z QEv QSU QEA Qadk QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm Q0Q QagO QL9 QaaB Q7b Qaeu Q2O Qahq Qahj Qahk QagP QtE Qahr QYb QW2 QZg QWv QJh QAV QrW QXa Q9V QHN Qy7 QHM QO2 Qxx QpM QMk QMC Q8x Q2q QLr QHv QkY QG0 QD7 Qmq Qex QJZ QfX Qxv Qp0 QqF QtV Qut QqD QpK QNK QUS QzF Q9w QTx QCx Qaag QOU Q6d Qab0 QabA QabK QabL Q6q QzR Qmj Qid Qqs Qv6 Qj3 Qri QAe Qsy QtN QAX QBi QnL QAx Qqi QsY QCu QBP QAR QoL QtZ QAM QBJ QBD Qe0 QD4 Qzh QEV QFn QFg Qwg QFh QjR Qgx QzG QoB QkZ QCS Qpd QCe Qy8 QEI QK6 QH1 QLI Q29 QNx QDb Q0M Qtk QuJ QqE QDs Qxn Qpc QKC Qyj Q3I QBx Qyt Qkz QkE Qyp Qod Qq6 Q4z QW6 QXA QvA QkM Q5A QpT Q5z Q6B QPo QUo Qdn Q4G Q7i QUz QxP Qb6 Qf2 QFm Qdx Qu6 QA7 Qrp Q6b QaeG QU4 Q77 QiG Qr7 Qfb QAz Qvj MessageFields QL6 QVC QJp QJY QOd QU5 QA2 QJg QJo Qae3 QZd QAI Q37 QHo QRg QQQ QI4 QGu QSC QMz QBq QOG QMD QyP QHr Qafh Qyh QTM QUc Qafi Q9q Q9r QLs Q9x QQl QUY Qac3 QacE QsS Qagj QQt QeJ Qt3 QHg QHm QGN QJx QIS QlM QXb QZL QZY Qaf1 QPC Qx9 QVa QBw Qahs QahY QBL Qaib QaiI Qajt Qajg Qaju Qajv Qajw QTW QCr QEB QR0 QKR Qabg Qajp Qakb Qagf QaiM QagB QyW QVD QUN QGC Qpu QN4 QHe QLN QakW QGv QakX QFR Qah7 QJq QXi Qkw QO4 QEU Q0x Q2M QZI QOX Q2k QNq Q3c Q1i QXC QXk QBa QvX Qrd QwK QH6 Qun Qs4 QBM QBN QFP QHl QkS Qyd QHG QJ5 QAA QwQ Qq1 Qv5 QrV QDt QZo QLG Q15 QIe QJm Q2X QRS Qmo Q3s QXZ Q3i QwF QZf Q3C QXO QLw QSA QBm QKd Q1k QO3 QQX Qma QT2 QUi QQ4 QUr QQY QzD QAj QsG QAB QuE Q7Q QoJ Qp2 QWo QXP QyZ Qpf QOf Qaij Qaqi QYk QT7 QahF QR5 Q9y QTh Qr1 QxF Qamb Qam0 Qtj QabO QapL QabQ QapJ QWy QV2 QRe QapM Q8r QaqT QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QqM Qjz Q9B Q3t QaoF QKb QK7 Qkh Qy9 QE7 QxQ Q2a Qxu Qke Qp1 QYm Q5E QrT Qwh QuN QLx QVS QFj Qjf Qsg Que QVG QuH Q2Q QSV QxX QyH QWY QQy Qrq QoH Qm7 Qhk Q5u Qsb QpV QsK QeR QfY QnA QkW QVO Qi7 Qfq QjY Qj9 QZO QEZ QJt QUJ QLW Q2D Q5F Q5H Qor Qzy QPf QZP Qzr QRc QMB QVb Q5Z QaoQ Q8c QUt QaoP Qajm Qaru Qwe Q1C QCJ QarS Qyf QHd QGL QYs QMl QYW QZb QA5 QyS Q0d Qft QmN QOk QLi Qyc Qns QZ0 Q4i Qqv QT8 QQk QUP QUX QFs QfU QEM Q0v Qaau QMt Qn4 QOO QYN QsF QAg QnG Qabx QU9 QpO QkX Qhz QzA Q7j Qamm Q7q QTF Qary QaoO Qar8 QalS Qaqx Ql4 Q7W Q58 Q2p Qab5 Qaip QafQ QafR Qs9 QJ8 Qap2 Qaps Qada Q8i QadU QTz Q9E Qf7 Qm4 QKc QalU QOg Qams QTV QarV QarW Qarx Qacw QQ9 Qpb Qvk QTm Qai0 QaqU Qapt QarX QapI QalV Qafz Q6g Q45 Qb9 QGm QaqC QafS Q6i QakJ QaeU Q8N QalH Q2r QP7 QlB Q42 QPx Q7K Q0R Q69 Qqw QIp Qni Qaay Q9z QNA Qgn QWX Q4V Q9e Qaaz QaaA QaaQ Q44 Q79 Q43 Qfc Qre Qm3 QEw QmC QGF QqQ Qv8 Q68 QBO Qo9 Qic Q9Q Q6u QZe Q4M Q8U QOC Qov.
Import QOv Q9S Qaa2 Q63 Q6E QAo Q9T Q7a Q8J QMn Qis QRa QaaT QQv QPa QS7 QDK QBk QoF QRb QDh Qlb QiB Qf1 QGj QjF QcP Qkt QfF QiY Qer Qjg Qi6 QjP QdX Qh9 QsM QoK QsI RunInvCont Qnv QsP QhS QrS QCY QzX QDI QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf QvL Qxk QfT Qzq QfI QCb QA8 QBp QBK Qww Qtg Qt2 QtD Qs1 Qss Qrv QxU Ql8 QBt QCG QpR QCl QBU QhG Qvc Qt4 QBB QFz QDg QFE Qse Qw3 QBn QCi QCV QFi Qdr QgZ Qrm QnN Qoe Qks Qmn Qyg Quv Qwn Qs6 Qwt QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1 QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP QDY QE8 QD1 Qi9 QzB QFu QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qht Qe4 Qkb QE9 QC0 Qrw Qym QAp QrB QoD QBX QC5 Qrc QqY Qx8 QBj QsQ QAn QAY QuB QBv QF4 QgJ QtX QF5 Qm8 QFA QuF Qij QF2 QGD QGR QGA QHI QIl QHb QHQ QHS QIm QHT QID Qmv QIN QHR QIk QIw Qmh QHE QHD QIj QiX QiZ QbP Qj4 QGz QeS QmZ QhP Qhp Qll Qio Qjs Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1 Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6 QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx QGE QGM QGY QkI QGQ QHn QIx QH2 QIL QhL QfD Qc2 QcQ QmU Qf0 QhD Qne QpF QpQ Qi3 Qm6 QkP QrY Qq2 QzS Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi QJb QI2 QId Qx4 QxL QIE QIM QHp QGS QoM QIF QhZ Qwm QtR QJc QH3 QHh QGq QGd QFD QEL QFS QrR QnH QDR QzV Qzp QGc Qwi QH0 QhQ QmR QxH Qoy QAq QEG QHC QH9 Qu8 QvO Qvn QC9 QHc QiM QJd Qud Qlm QtH Qq8 QyO QBI QBV QBW QB4 QBC QBu QJi Qw0 Qwb QvF QsU QEg QJr QI3 Qpw Qn3 Qp3 QIO QDe QED QIG QJG Qwc QGt Qnp QAP QEh QFa QFI QlG QtL QCg Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect QJH QJs QHO Qny QpA Quq Qso QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa QJk QGX QtW QFF QJj Qyq QI1 QIt QJI QyI QJA QJJ QH5 QJT QDo QJU QJK QkK QnO Qra QlN QkN Qo2 QyX Qik Qdl QjK QbY QnW Qqa QCL QJL QFB QEK Qy3 QGT QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr QLV QG5 QLn QFG QIv QIc QIT QGZ Qu7 QCQ Qcd QKl QH4 Qie QD5 QGf QCw QzJ QLc QuG QBY QLk QxW QFy QwO Ql2 QLJ QEF QMV QEb QJB QDl QFW Qoi QLb QMO QNh QNz QJ7 QHP QGG Qx2 QF7 QMm QNU QFN QNc Qli QLt QNd QNV QG4 QrK QNl QkQ QnD Qjo QOB QN2 QNN QNE Qr3 Qsj QOD QzN QJl QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8 Qv2 QR7 Q6D QQO QQm Qbv Qc5 Qd1 QeL QOL Qbo QgR QGr QAC QjE Q4s Qjt Qgb Qd6 QG7 QbV QdE Qit Qiy QfZ Qkr Qa2 QdG Q9c Qn9 Qk9 QG9 QsO Q7k Qfi Qzz QacY Qnr Qabd QcE QcJ QCz Q6X QUq QacK QabP Qom SiteEm Qqo Qrf Qiq QjC Qj5 QlF QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF QrQ Qrr QrL Ql1 CoreSites3 QaX QpD QdP Qq9 Qln Qw6 Qw9 QnV QmX Qh7 QvK QAN Qpj Qhn Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn Qacs Qzo QOn QP1 QuS QoZ Qa3 QadS QcK QcZ QYc QIK QadG Qae5 Qaev Qaew QadF QaeN Qaex QBT QwM QacM QaeO QFK Qqk Qabj Qabk Qm5 QxN QP2 Qae6 QBc Qacr QmL QGO Qeg QGs Qqe Qup Qr9 Qkl Qch QcR QsD QOI QO5 QgW QyG QC3 Qfo QdC Qqj Q7L Qbg Qbr QOE QIP Q4O Q5R Qae4 QabN QafA QZz QafB Qaey QaeP Q1S Qxa QoX Qdy QrO Qsd Qld QQK QA3 Qadt QmV Qs8 Qoj QJM QJD Qou QvJ QKk QlA QnT QjZ QbD QKa QdQ QxT QvP Qgg QEy QML QbF Qow Qbw QbU QpY QCC Qkc QQ2 QB2 QagI Qky Qdu QbN QeO Qok QiT Qek Qox QyE QLA QaY QM0 Qoc QIh QX9 Qkp Qpp QtS Qj6 QAU Qags QwA QagY QOw QYE QpN Qyl Qjq QxC QLE Qvf Qro QPt Qu9 QPg Q2P QDF Qya Q2N QakU Qjb QRN Q8A Qarz Qasm Qia Qq7 QgS Qjp Qar7 QcW QzZ Qasi Qpa Qap QpG Qgw QarR Q7s QNG QZr QYT Qux Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU QkG QdW Qsu Qtz QeG QkT QoE QiU Qcl Qn1 Qet QlK QsB QmS QhH QkD QtK QkO Qkm QvT QuX Qwo Qys Qxs Qsc Qwz QxO QxA Qv4 Qyw Qyx Qyz QtC Qto Qvp Quy Qve Qvo Qvt QuW Qug Qvi QqP Qvh Qvs Qbp QoI QcL QnJ Qqx Ql3 QdN Qb8 Qk5 Qel QjM QjI QoT QmK QdS QhE Qcf QdO Qon Qru Qnq Qtv Qqd Qrs QtP Qj2 Qsr Qgf Quf Qpx Qca Qkf Qlg Qpz Qnz QlJ Qgt Qvb QpE QoW QvQ Qq5 QpU Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN QtF Qga Qji Qk7 QyQ QyR QFr Qmp Qku Ql7 QvS QwD Qkq QuC QvU QanD QCK QQn QeP Qk4 QcB QkF Qkx Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP QnM Qu4 Qju Q7Y QFJ QqT Qam5 QP6 QCk QN6 QaqA QaqV Qarg QalK QAD QkB QNB Q3w QuD Qjw Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm QapO Q6I QasF QPn QPF Qam1 QbQ QqV QPM Qfm Qho QjJ Qcj Qh8 QdI QiR QaK Qa1 Qbj Qqr Qa5 Qcy QcO Qe6 Qfg Qeo Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr Qlr QcY QcC QvV Qgd Qur QtQ QtY QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi QPZ Qsa QO0 QvD QyL Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 Qnh QMf Qep Qano Qcc Qacv Qvw QZ6 QeX QlI Qcz Qjy Qoq Qy4 QmO Qul QoQ Qi0 Qum BBCopy Qgj QuQ QnE Qxc Quh Qk6 QhR QiF QbE Quc Qtw QxV Qw1 QxR Qsp QwU QuK QuZ QxY Qc6 Qlc Qmk Qy6 QyM Qzk QwV QwJ QwE QwG QEd QazF Q6h Q7Z Qje QkL Qlv QcU Qih QMI QadT QgF Qag1 QTu QLS.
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
Import Qax3 Qaw9 Qaws QVe Qafj QahM QJO QpB Qtp QJe Qaxa Q2j QLf QpZ Qo4 Qqh QZ3 Qagm QadW QSO Q9I Qalw Q5Y QGI Qan6 Qms Qaok QiK QNW Qzg Qap8 Qarh QZE Qcx Q7x Qaxy QUw Qps QXr Qasb Q7f Q8j QMw QaFs QaB5 QaBr Qlo QiW QC4 Q0z QT3 Qei Q0p QKU Qtn QZA Q0A QSj Q0B QNs QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QmA Q0I Q1p Q1W Q2Y QFv QPc QOK Qxe Qsw QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Q25 Qim Qbd Qby Qa0 QaU QaB Qb4 Qgh QKt QeH QF3 QQf QY1 Qdf QZT QZM QqA QTb Q0C QWJ QMv Q0D Qsf Q0e QZk QQH Q09 QWb QV9 QZ5 QLU Q1x Q08 QhV Q1Q QW0 QeC Qwp QrZ Qb0 Qam Qcw QaN QaW Qey QdT Qpv QPr Qbs Qc0 Qbi Qej Qdm Qly QaL QtO Qb7 QmI Qc1 QdD QjX Qav QCp QcV QbX QaI Qge QaD Qck Qh0 QXe Qn7 Qp5 QbI Qdj QKS Qba Qos Qb5 Qbn QiO QvC QqG QaS Qcu Qt6 Q1R Q2f Qlj Qbk Q0V Qem Qrk QOJ QYL Q0W QeE Qjc Qdc QX3 QhA Q17 QfS QPu QP9 Q1J QVy QOj QPA QYA Q3x Q3W Q4l QEm QsX Q4y QiI Qmu QjS Qrg QhW QVh QaDW QLR QZN QaQ QaE QvY Qavn QatM QET QOo Qaqa Q3X QRL Qapi Qvq Qab7 QaM7 QaGk Qapv Qec QOa QafC QaQb Q9R.
Import panProps.
Import QVY QAO QW5 QjG QNX QTK QU0 QdU QqU Qes QcX QDz Qn2 QeU QgC QjO Qd2 QFd QM8 QWD QuV Qnw Quo Qjj QdJ QnS QMy QAQ QzT QU8 QT5 Qzi QMP QbA QUv QWq QWr Qcb QKM QTL QHk QUW QlH QVL QUj QQD QQT QUE QSl QTY QRO QE4 QVV QWf QP8 QK0 Qbm QbW QaG QT0 QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm Q3d QPO QYS QYJ Qva Qc4 Qaf7 QahN QVX Q7e QIg QaqZ Qae Qcm Qab Qmd Qac4 Qasn Qap9 Qajk QZu QaqD Qar9 QacQ Q7c QRj Qrh QasE QWs QaT QME QaoR QabC QZl Qmr Q0S Qaj4 QuY Qf3 Qbl QNI QgA QsT Qgp Qyn QBG Q46 Qbx QMQ QLT QdM QZ QUD Q6w Qy0 Q6v QPz QBr Qa4 Qus QF9 QaR QaA QcH Qn8 Quz QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qaq Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QfG QqW Qcg QbJ QCo Qad Qeu QdZ QCI Q6x Q2c QRF QSk QZU Qig Qah Qaf Qaa Qaj QQ Qa9 QY Qi4 QaO Qbb Q6H QAS QeW QLg QqJ Qlq QNu QUF QKL QSF QzP Qax QaDa.
Import QxM QaGG Q1K Qbn6 QaXh QaPm Qaro Qg6 QtA Qag2 QaZe Qau QiH Qbod Qboe Qavo Qad9 QbEA Qbaf Qajl Q5X QaeJ QX6 Qajy Qk1 QaPz QtG QUZ Qdh Qlz QaOh.
Import QC7.OpusSystemCutRun.
Import QC7.OpusSystemCutLate.
Import QC7.OpusSystemCutExtTarget.
Import QC7.OpusSystemCutEntry.
Import QwV QwJ QwG QwE Qmk QYS QYJ QaAG Qgp QlH QahN QBG Qa18 Q7N QafE Qix Qyn Qeu QaE1 QaO Qa3o Q4F Qa5 Q3V QaR QiS Qdp QbE Qi4 QaXd QaVz QafF Qafl Qafa QaeB Qab QaqX QdM Qyo QY Qx6 QhO QuY QZl.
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
Import Qcb QNj Q7Z QaGE Q6h QaA QcH Qn8 QbM Qew Qas Qcj QT QU QdI Qb7 Qdh Qau QbC Qan QZ Qbj QaE Qaj QaN Qej Qvv QET Qb4 QQ QbZ QaQ Qa6 Qcs Qcy QQA Qai QcO QeG Qaf QJ Qac Qqh QeW QaT1 Qa1p Q7r QLg QOa QD3 QmO QAS Qec QkL Qlr Qlv QcU QcP Qcx Qcl Qft QcY Qaa QN Qaq Qar QG Qbh Qaz QaeJ Qrk QUZ QfG Qcg Qapv QbJ Qlz QcC Qsw QaDa Q1K Qab7 Q5X Qae QVX QaoG QIg QPO QZu Qta QqZ QgK QAt Qb9 QaJq QaVA Qa2a Qahu Qc6 QaWl QaR7 QaND QaTo QqJ Qxh Q8B Qlq Qmr Qye Qad Qa3p Qa2b QRj QEd Qf3 Qg6 Qn2 QKL QsT Qaaa QaQO QaP9 QaJr Qaxd QazO QazP Qa4I Qa3s QhW Qo7 QgA QLT QCo Qa4J QaZ Qbz QbR Qb2 QbH Qahh Qih QlT Qic QaQM Qa4K QaGk QbEg QaM7 Qa2c Qaqa QOo Qbaf QaOh.
Import QC7.OpusSystemCutRun.
Import QC7.OpusSystemCutLate.
Import QC7.OpusSystemCutBind.
Import QbsJ.OpusSystemCutAreaPublication.
Import QbBj.OpusSystemCutLaterReady.
Import QaRp.OpusSystemCutHistoryDriverTables.
Import QaRp.OpusSystemCutHistoryLaunchHeap.
Import QaZ.
Import panLang.
Import Qad7 QB8 QCo QeB Qa5p QbtY QanY Qxh Qa5D QfR.
Import QaRp.OpusSystemCutFirstScan.
Import QaRp.OpusSystemCutFirstSeed.
Import QaRp.OpusSystemCutFirstMark.
Import QC7.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qa7H QdcB QdcC.
Import QC7.OpusSystemCutRun QC7.OpusSystemCutLate QC7.OpusSystemCutExtTarget QC7.OpusSystemCutEntry.
(* Both cuts retain the actual caller's heap. An existential choice of
   a different system activation would not suffice for delta charging. *)
Definition YdCQ(start inc sys:S):Prop:=exists b first,
reached QG.entry_call start YaW b /\reached YaW b body first /\
Y0G Yk9 b YqL first sys /\reached QG.entry_call start body sys /\
reached body sys YeX inc.
Definition YcIn(start inc sys:S):Prop:=exists b,
reached QG.entry_call start YaW b /\Yyx Yk9 b sys /\reached YaW b body sys /\
reached QG.entry_call start body sys /\reached body sys YeX inc.
Theorem Yert input ctxt s0 k lower inc sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start body sys ->reached body sys YeX inc ->lower<=clock inc ->
YcIn start inc sys \/YdCQ start inc sys.
Proof.
intros D start U P Rs Seen Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).

pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(YaH _ _ _ _ Seen)as Down.
assert(Late:YkN body sys(ValWord(n2w 0))inc)by(right;split;[vm_cast_no_check(eq_refl true)|exact Seen]).
destruct(YdS4 sys inc _(proj1 Ms)Late)as(target & Target).
destruct(Y9o input ctxt s0 k sys lower target D Rs Target ltac:(lia)U P)as(b & Rb & Path & _).
pose proof Path as Path2;rewrite(proj1 beacon_call_shape)in Path2.
destruct(YcOv Yk9 YqL b sys(path_mapped _ _ _ _ M Rb)Path2)as(first & Rf & _ & Entry & Cases).
assert(Rf2:reached YaW b body first)by(rewrite(proj1 beacon_call_shape);exact Rf);clear Rf Path2.
destruct Cases as[->|After];[left;exists b|right;exists b,first];repeat split;assumption.
Qed.
Lemma YjoQ input ctxt s0 k lower inc sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Yb3 start(lower+1) ->Ygd start(lower+1+1) ->lower+1+1<=clock inc ->YdCQ start inc sys ->
exists out packet bs pl rows n bo arr,reached QG.entry_call start Yaq out /\reached Yaq out body sys /\
reached body sys YeX inc /\YbhM start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Time(b & first & Rb & First & After & Rs & Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(YaH _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2 & P2).
assert(Late:YkN body sys(ValWord(n2w 0))inc)by(right;split;[vm_cast_no_check(eq_refl true)|exact Seen]).
assert(Target:exists target,Ya sys(strlit "target")target)by exact(YdS4 sys inc _(proj1 Ms)Late).
destruct(YeDS input ctxt s0 k(lower+1)D U2 P2(YAv input ctxt s0 k(lower+1)D U P Seeds)Txs
sys b first Rs ltac:(lia)Rb First After Target)as(bo & arr & pl & rows & n & bs & cell & Places & State).
destruct Places as(b1 & Rb1 & Pl & _ & _ & _ & Low & _ & KeyLo & _).
pose proof(YfZ start b b1(proj1 M)Rb Rb1)as <-.
pose proof State as((Cat & Cache & Link & Seed & Order) & Arch & Addr).
assert(Hist:reached YaW b body sys).
{ destruct Target as(target & Target);destruct(Y9o input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2 & B2 & Path & _).
pose proof(YfZ start b b2(proj1 M)Rb B2)as <-;exact Path. }
destruct(YIv start sys bs arr M(Yad _ _ _ D)Rs Cache)as(v & prev & hp & H & Al & _).
pose proof(Arch hp H Al)as Archive.
assert(Miss:YDI sys)
by exact(Ycqz input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(YjRp input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)
as(o & inc2 & packet & Root & To & Seen2 & Name2 & Scan).
pose proof(YGy sys inc inc2(proj1 Ms)Seen Seen2)as <-.
exists o,packet,bs,pl,rows,n,bo,arr;exact(conj Root(conj To(conj Seen Scan))).
Qed.
Lemma YhH8 input ctxt s0 k lower inc sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Yb3 start(lower+1) ->lower+1+1<=clock inc ->YcIn start inc sys ->
exists out packet bs pl rows n bo arr,reached QG.entry_call start Yaq out /\reached Yaq out body sys /\
reached body sys YeX inc /\YbhM start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Time(b & Rb & Entry & Hist & Rs & Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YaH _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:Yl sys=Yl b)by(destruct Entry as(vs & bd & ls & rt & _ & _ & ->);reflexivity).
assert(Late:YkN body sys(ValWord(n2w 0))inc)by(right;split;[vm_cast_no_check(eq_refl true)|exact Seen]).
destruct(YaEI input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)
as(bo & arr & pl & rows & n & bs & cell & _ & PlB & _ & CellFit & CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(Qb7.YyQ b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:YdZ start sys bs arr).
{ change(YdZ start(Yl sys)bs arr);rewrite Fr.
exact(YaTq input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(YE bs)).
{ destruct(YbIo input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2 & f2 & bo2 & B2 & R2 & _ & (bs2 & _ & _ & _ & _ & _ & Bs2 & _ & _ & Lo & _) & _).
pose proof(YfZ start b b2(proj1 M)Rb B2)as <-.
pose proof(Yam _ _(proj1 Qc8.block_pointer_after_init)YaW b _ f2(proj1 Mb)ltac:(vm_cast_no_check(eq_refl true))R2)as(_ & Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as <-;exact Lo. }
assert(Ready:Yalz start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(YfZ start b b2(proj1 M)Rb B2)as <-.
unfold Ya in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(YbUg input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_ & Seed & Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:YDI sys).
{ apply(YcpD input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(YfZ start b b1(proj1 M)Rb B1)as <-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,YaA sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b0 & hp & ws & bs0 & bo0 & item & At0 & _ & H & Hi & Bs0 & Early & Work & CacheB & _).
pose proof(YfZ start b b0(proj1 M)Rb At0)as <-.
rewrite Bs in Bs0;injection Bs0 as <-.
intros w q Live c l Seg;change(YaA(Yl sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h & P1 & _ & _ & _ & W & (_ & Ptr) & _ & _ & R).
change(Yay b h q)in R.
destruct CacheB as(W0 & (_ & Ptr0) & _ & _ & R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as <-.
assert(Eq:q=item).
{ refine(Ya6 b h hp q item(YaO _ _ _ R)(YaO _ _ _ R0)_).
change(Yj b ws 32=Word(Yv q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
assert(Block:YrC sys bs).
{ destruct(YajB input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b1 & f1 & hdr & bo1 & arr1 & pl1 & rows1 & n1 & bs1 & B1 & _ & F1 & _ & _ & (_ & Bs1 & _) & _ & _ & Init & _).
pose proof(YfZ start b b1(proj1 M)Rb B1)as <-.
rewrite Bs in Bs1;injection Bs1 as <-.
change(YrC(Yl sys)bs);rewrite Fr,<-F1;exact Init. }
destruct(Yb1m input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b1 & f1 & bs1 & pl1 & rows1 & n1 & bo1 & arr1 & lo & buf & hp & B1 & _ & F1 & _ & _ & _ & _ & _ & _ & Slab & Buf & _ & LoLow & _).
pose proof(YfZ start b b1(proj1 M)Rb B1)as <-.
assert(SlabSys:forall key,FLOOKUP(globals sys)Ybz=Some(ValWord key) ->initialized_builder_tables sys lo key Yvp).
{ intros key K;change(FLOOKUP(globals(Yl sys))(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Fr,<-F1 in K;change(FLOOKUP(globals f1)(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Buf in K;injection K as <-.
change(initialized_builder_tables(Yl sys)lo buf Yvp);rewrite Fr,<-F1;exact Slab. }
destruct(YgtT input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed
LowCache Block LoLow SlabSys)as(o & inc2 & packet & Ro & To & Seen2 & _ & Scan).
pose proof(YGy sys inc inc2(proj1 Ms)Seen Seen2)as <-.
exists o,packet,bs,pl,rows,n,bo,arr;exact(conj Ro(conj To(conj Seen Scan))).
Qed.
Theorem Ydca input ctxt s0 k lower inc sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Yb3 start(lower+1) ->Ygd start(lower+1+1) ->
reached QG.entry_call start body sys ->reached body sys YeX inc ->lower+1+1<=clock inc ->
exists out packet bs pl rows n bo arr,reached QG.entry_call start Yaq out /\reached Yaq out body sys /\
reached body sys YeX inc /\YbhM start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Rs Seen Time.
destruct(Yert input ctxt s0 k(lower+1)inc sys D U P Rs Seen ltac:(lia))as[First|Later].
- exact(YhH8 input ctxt s0 k lower inc sys D U P Seeds Time First).
- exact(YjoQ input ctxt s0 k lower inc sys D U P Seeds Txs Time Later).
Qed.
End SystemOrigin.

(* Recover the outer directory at the scan and carry its count to the merge. *)
Module SystemDirs.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT.
Import QWs Qapg.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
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
Import QVY.
Import Qig Qah.
Import QAO.
Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.
Import QDz Qbx Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.
Import QbR QqH QdL Qcs Qcn QqZ QgK QOy QOs Qta QAt QqW.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.
Import QKL QSF QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.
Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QD3 Qx6 QWf QEO QaR QG Qaz QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q Qdj.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.
Import Qac QdF.
Import Qc0.
Import QzP QeW.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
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
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW.
Import QNX Qrh QTK QU0 QdU Qd2 QcX.
Import QDz Qbx Qva QeU QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QZm.
Import Q5q Qdj.
Import QXx Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa.
Import Qac.
Import Qavv QhX Qv9 QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QzP QeW QUG QQa QajM Qad9 QaDF.
Import QbdJ QJ4 QXs QKY QLL QaR Qajl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Import QtB QrX Qvu QpJ QhO QcnE.
Import Qmd.
Import QaDa Qa7H Qcg.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaGn.
Import Qag2 QdTe Qth Qah QaT.
Theorem YjkE input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys Ybk en ->
reached Ybk en YbG b ->Yl b=Yl en ->
reached YbG b(While outer_guard Ydw)first_head ->Yl first_head=Yl b ->
evaluate(While outer_guard Ydw,first_head)=(None,z) ->lower<=clock z ->
reached YbG b YbX z ->YbhM start sys out en packet bs pl rows n bo arr ->
QcAE.outer_delta sys z.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site
(tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts).
cbv zeta in Facts.
destruct Facts as(Cache0 & KeyDir & DirBuf & Ord & Low & PL & BO & BOend & Msg & KB & NB & L & F & I & Before & Hi & Align & BoArr88 & ArrBuf & ArrFloor &
Order & TxPacket & PacketStop & Entry & Bands & Cache & SourcePub & Limits & Published & Iterator & OldCache & Move & Limit & Old & PLName & FitPacket & Key & InputOrder & Sponge & DirFloor & Words & Builder).
destruct(Builder b Build Frame)as(Rb & Fields & initialX & Cb & Warm & Pair & Origin & Index & Workspace & Input).
pose proof(Yn _ _ _ _ _ _ Root To)as RootSys.
pose proof(Yn _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YF)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS & world & q0 & _ & WorkS & (NameS & _) & _).
pose proof Entry as(ws & item & _ & Place & LiveEntry & _).
assert(Work:Yba start ws).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & KeyW & _).
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_cast_no_check(eq_refl true))ToEn)),NameS in KeyW.
injection KeyW as <-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yzy en b dir(w2n tx)Frame(proj1 Limits))
as(h & parts & records & zones & (H & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hp index Ptr Nm Ri a len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YH9 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YqX b _ r p k R Piece);lia. }
pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdE b dir(YpO Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(YDw b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(Yac6 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
pose proof(YatH sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q
(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(QdTe.Yk1M input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site
InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(OuterKept & h0 & outer & sources & Dir0 & Rt & All).
refine(QcAE.delta_from_directory sys z bs tx msg fence first _ h0 outer sources Limit _ Rt Dir0).
{ apply(Fields(Build_record_table 32 20 24 8));[unfold tx_rows;cbn[List.In];tauto|].
change(Yj b tx 32=panSem.Word(Yv outer));rewrite <-OuterKept;exact(proj2(proj1(proj2 Dir0))). }
Qed.
Theorem link input ctxt s0 fuel(sys out en b final s:S)packet bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys Ybk en ->
reached Ybk en YbG b ->Yl b=Yl en ->
evaluate(YbG,b)=(None,final) ->lower<=clock final ->Yl s=Yl final ->
YbhM start sys out en packet bs pl rows n bo arr ->
exists tx,FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Qcn5.Yg1R b s tx.
Proof.
intros D start Base U P Root To ToEn Build Frame Run Time Fe
(tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts).
cbv zeta in Facts.
destruct Facts as(Cache0 & KeyDir & DirBuf & Ord & Low & PL & BO & BOend & Msg & KB & NB & L & F & I & Before & Hi & Align & BoArr88 & ArrBuf & ArrFloor &
Order & TxPacket & PacketStop & Entry & Bands & Cache & SourcePub & Limits & Published & Iterator & OldCache & Move & Limit & Old & PLName & FitPacket & Key & InputOrder & Sponge & DirFloor & Words & Builder).
destruct(Builder b Build Frame)as(Rb & Fields & initialX & Cb & Warm & Pair & Origin & Index & Workspace & Input).
pose proof(Yn _ _ _ _ _ _ Root To)as RootSys.
pose proof(Yn _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YF)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS & world & q0 & _ & WorkS & (NameS & _) & _).
pose proof Entry as(ws & item & _ & Place & LiveEntry & _).
assert(Work:Yba start ws).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & KeyW & _).
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_cast_no_check(eq_refl true))ToEn)),NameS in KeyW.
injection KeyW as <-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yzy en b dir(w2n tx)Frame(proj1 Limits))
as(h & parts & records & zones & (H & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hp index Ptr Nm Ri a len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YH9 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YqX b _ r p k R Piece);lia. }
pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdE b dir(YpO Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(YDw b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YbhP input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator
OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run
InputOrder Sponge DirFloor Words(fun c l(J:Q c l)=>match J with end)Limit0
(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)
(fun c l(J:Q c l)=>match J with end))as(Finished & _).
destruct Finished as(mid & last & rv & hp0 & outer & sources & _ & Seen & _ &
(Ts & Slot & (Ready & _) & _) & _ & _ & _ & EvalMid & Eq & _ & _ & _ & _ & _ & _ & Keep).
assert(Fin:Yl s=Yl last)by exact(eq_trans Fe Eq).
exists tx;split.
{ change(FLOOKUP(globals(Yl s))(strlit "ts")=Some(ValWord tx));rewrite Fin.
  pose proof(YN _ _ Code _ _(Yn _ _ _ _ _ _ ToEn(Yn _ _ _ _ _ _ Build Seen)))as Cm.
  exact(eq_trans(Yao _ _(proj1 Qth.message_transaction_pointer)(YbX,mid)Cm
    ltac:(vm_cast_no_check(eq_refl true))_ _ EvalMid)Ts). }
exists mid,(Yv outer);split;[exact Seen|split;[exact Ts|split;[exact(proj2 Slot)|]]].
destruct Keep as(_ & _ & Tx & Wouter).
split.
- change(Yj(Yl s)tx 32=panSem.Word(Yv outer));rewrite Fin;exact(eq_trans Tx(proj2 Slot)).
- change(Yj(Yl s)(Yv outer)24=Yj mid(Yv outer)24);rewrite Fin.
exact(Qcn5.YfHR mid last hp0 outer Ready(Wouter hp0 outer Ready(proj2 Slot))).
Qed.
End SystemDirs.

(* The two extra ticks expose both intermediate sites even at the clock boundary. *)
Module SystemSites.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.
Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRl QbEN Qb0H QaGn Qat4.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition linked(sys s:S):Prop:=exists tx z tab,
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
reached sys_body sys YbX z /\FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\
Yj z tx 32=panSem.Word tab /\Yj s tx 32=panSem.Word tab /\Yj s tab 24=Yj z tab 24.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:Yb3 start(lower+1).
Hypothesis Txs:Ygd start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem Yjky sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YbX z ->lower+1+1<=clock z ->QcAE.outer_delta sys0 z.
Proof.
intros Root0 At Time.
pose proof(Yad _ _ _ D)as Base.
destruct(Yfcv sys0 z(YN _ _(proj1 M)_ _ Root0)At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaH _ _ _ _ Visit)as T2;pose proof(YaH _ _ _ _ Build)as T3.
destruct(SystemOrigin.Ydca input ctxt s0 k lower inc sys0 D U P Seeds Txs Root0 Route ltac:(lia))
as(out & packet & bs & pl & rows & n & bo & arr & Root & To & Seen & Facts).
assert(ToEn:reached sys_body sys0 Ybk inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exact(SystemDirs.YjkE input ctxt s0 k sys0 out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts).
Qed.
Theorem YcC8 sys0 inc(b:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YeX inc ->
reached Ybk inc YbG b ->Yl b=Yl inc ->lower+1+1<=clock inc ->QdYc.accounts_taken sys0 b.
Proof.
intros Root Route Build Frame Time.
destruct(SystemOrigin.Ydca input ctxt s0 k lower inc sys0 D U P Seeds Txs Root Route Time)
as(out & packet & bs & pl & rows & n & bo & arr & _ & _ & _ & (tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts)).
cbv zeta in Facts.
destruct Facts as(Cache0 & KeyDir & DirBuf & Ord & Low & PL & BO & BOend & Msg & KB & NB & L & F & I & Before & Hi & Align & BoArr88 & ArrBuf & ArrFloor &
Order & TxPacket & PacketStop & Entry & Bands & Cache & SourcePub & Limits & Published & Iterator & OldCache & Move & Limit & Old & PLName & FitPacket & Key & InputOrder & Sponge & DirFloor & Words & Builder).
destruct(Builder b Build Frame)as(_ & Fields & initialX & _ & _ & _ & _ & _ & _ & Input).
exact(QdYc.owned_taken sys0 b _ _ _ _ _ _ Limit Fields(proj1 Input)).
Qed.
Theorem before_merge sys0(s:S):reached QG.entry_call start sys_body sys0 ->
reached sys_body sys0 merge_program s ->lower+1+1<=clock s ->linked sys0 s.
Proof.
intros Root0 At Time.
pose proof(Yad _ _ _ D)as Base.
destruct(YltO sys0 s(YN _ _(proj1 M)_ _ Root0)At)as(inc & b & final & Route & Build & Frame & Run & Site & Fe & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(YaH _ _ _ _ Build)as T3.
destruct(SystemOrigin.Ydca input ctxt s0 k lower inc sys0 D U P Seeds Txs Root0 Route ltac:(lia))
as(out & packet & bs & pl & rows & n & bo & arr & Root & To & Seen & Facts).
assert(ToEn:reached sys_body sys0 Ybk inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(SystemDirs.link input ctxt s0 k sys0 out inc b final s packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Run ltac:(lia)Fe Facts)
as(tx & Name & z & tab & Reach & Tz & Oz & Os & Same).
exists tx,z,tab;exact(conj Name(conj(Yn _ _ _ _ _ _ ToEn(Yn _ _ _ _ _ _ Build Reach))(conj Tz(conj Oz(conj Os Same))))).
Qed.
End At.
Theorem paid_sites:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
(forall inc(b:S),reached sys_body sys YeX inc ->reached Ybk inc YbG b ->Yl b=Yl inc ->QdYc.accounts_taken sys b) /\
(forall z,reached sys_body sys YbX z ->QcAE.outer_delta sys z) /\
(forall s,reached sys_body sys merge_program s ->linked(YhN 2 sys)(YhN 2 s))).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
split.
- intros inc b Route Build Frame.
exact(QdYc.taken_clock 2 sys b(YcC8 input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YhN 2 sys)(YhN 2 inc)(YhN 2 b)
(You 2 _ _ _ _ Root)(You 2 _ _ _ _ Route)(You 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- split.
  + intros z At.
    exact(Yjky input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YhN 2 sys)(YhN 2 z)
      (You 2 _ _ _ _ Root)(You 2 _ _ _ _ At)(N.le_add_l _ _)).
  + intros s At.
    exact(before_merge input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YhN 2 sys)(YhN 2 s)
      (You 2 _ _ _ _ Root)(You 2 _ _ _ _ At)(N.le_add_l _ _)).
Qed.
End SystemSites.

Module SystemBuilder.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qdt QcB QsZ QsE Qod Qkz QkE Qcx Qwr QCB QvA.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QMc QKm QJV.
Import Qaca Q91.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import Qbap QbcO QbRa QwY QwS.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import Qbyb QiJ Qws QaRt.
Import Qa0F QaOU Qbbw QbkJ.
Import words alignment.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import Qiz QXz QaC.
Import Qg1 QqF.
Import QaP QRB.
Import QZ.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
Import option.
Import Qak QN QT.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import QUg Qt9 QiJ Qh4 QRM.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.
Import QDk.
Import Qws.
Import QbEW QQJ QOT.
Import QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Qdn.
Import Qbap QbcO QbVI Qbs2 Qb7v QceO QcoI Qbbt Qbbw QaOU Qbov.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.
Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Import QbEN Qb0H QaGn.
Import Qa0F QQJ QRx QOT.
Import Qbvo Qbbw QaOU QbkJ.
Import Qb0I QbQ9 Qbbt Qb7w QcAB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QcAC.
Import QcRp Qbyl QdfS Qb7x.
Import QcA8 QbkB.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Ysy sys ->
forall d,(forall z,reached Ysy sys Yro z ->room sys<=room z+d) ->
(forall z,reached Ysy sys YbX z ->room sys<=room z+d) ->
Ych account_rate Ysy sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ SystemSites.paid_sites
 (YaI _ _ YdBS(YaI _ _ economical_rate Qdhw.Ylus))))).
intros input ctxt s0 k(Facts & Sites & Tables & Rate & Normal)sys Root d Acc Bound s At Ms Hs.
destruct(Sites sys Root)as(Accounts & Delta & _).
destruct(Tables sys Root)as(_ & Joint).
change(reached Ysy sys Yro s)in At;change(Yga account_rate s Yro(low_builder+low_both*d)).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Ydb1 sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
destruct(Accounts inc b Seen Build Fb)as(_ & tx & acc & m & Ts & Slot & Cell & _ & Took).
change(room b)with(room(Yl b))in Took;rewrite <-Fs in Took;change(room(Yl s))with(room s)in Took.
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite <-Fs in Ts.
change(Yaj(Yl b)tx 16 acc)in Slot;rewrite <-Fs in Slot.
change(Yaj(Yl b)acc 24 m)in Cell;rewrite <-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(Yacf account_rate s Yro _ _(Qb7x.builder_counted s(YcaX+Qbyl.low_scan_byte*d)tx acc m Ms Hs Ts Slot Cell _)(low_counted(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_low account_rate sys z d);[exact Mz|exact Hz|exact(Joint z Z)|exact(Delta z Z)|exact(Bound z Z)| |].
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YPG QOT.witness_rate account_rate x _ _ _ _ Mx Hx _);[apply N.leb_le;vm_cast_no_check(eq_refl true)|exact scan_floor|].
exact(YoE _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Z x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
End SystemBuilder.

Module SystemMerge.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Open Scope N_scope.
Import QcQk Qcn5 Qbyb QbIw Qa83 QiJ QbBx QY QpJ QhO.
Import finite_map.
Import mlstring.
Import Qdd3 Qdd4 Q5k Q1c Qab.
Import words.
Import Qdd5 Qb6R QdTu.
Import QcPN Qgl QhM QkJ QbkB QbQJ QiJ.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y50.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QD0 QpJ QhO.
(* Each completed directory row occupies at least 128 bytes. The
   multiplication below uses a ceiling, not truncated division. *)
Definition merge_flat:N:=259324028395015.
Definition merge_bytes:N:=464609124263.
Lemma YjES m d:128*m<=d ->priced_merge(union_allowance inner_limit)m<=merge_flat+merge_bytes*d.
Proof.
intros D.
assert(Unit:QdTu.merge_step+union_allowance inner_limit<=merge_bytes*128)by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
assert(E:merge_flat=priced_merge(union_allowance inner_limit)0)by(vm_cast_no_check(eq_refl merge_flat)).
rewrite E;unfold priced_merge.
rewrite N.mul_0_r,N.add_0_r;apply N.add_le_mono_l.
eapply N.le_trans;[exact(N.mul_le_mono_r _ _ m Unit)|].
rewrite <-N.mul_assoc;apply N.mul_le_mono_l;exact D.
Qed.
Theorem Yfe0:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Ysy sys ->reached Ysy sys merge_program s ->
forall d,(forall z,reached Ysy(YhN 2 sys)YbX z ->room sys<=room z+d) ->
Qdx.YbV s merge_program(merge_flat+merge_bytes*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YhfH Ydh Yf7)
 (YaI _ _ SystemSites.paid_sites(YqP 2 _ SystemSites.paid_sites))))).
intros input ctxt s0 k(Facts & Seeds & Sites & Later)sys s Root At d Bound.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Seeds sys s Root At)as(bs & tx & arr & extra & H & Old & hp & old & others & Src & bw & ow & T & Seed & _).
destruct(Sites sys Root)as(_ & _ & Link).
destruct(Link s At)as(tx' & z & tab & Name & Rz & Tz & Oz & Os & Same).
change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx'))in Name.
pose proof T as(_ & _ & _ & _ & Ts & _);rewrite Ts in Name;injection Name as <-.
change(Yj s tx 32=panSem.Word tab)in Os;change(Yj s tab 24=Yj z tab 24)in Same.
destruct(Later(YhN 2 sys)(You 2 _ _ _ _ Root))as(_ & Delta & _).
destruct(Delta z Rz)
as(tx0 & tab0 & m & G & (_ & O) & (_ & Count) & Budget).
rewrite Tz in G;injection G as <-;rewrite Oz in O;injection O as <-.
pose proof(proj1(proj2 Seed))as Co;rewrite Os in Co;injection Co as <-.
change(room z+160+128*w2n m<=room sys)in Budget.
pose proof(Bound z Rz)as D.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof((YgoQ _ s hp _ bs tx arr old others Src bw tab M Site T Seed))as U.
pose proof(YjFs _ s hp _ bs tx arr old others Src bw tab m M Site T Seed(eq_trans Same Count))as Outer.
intros r t j E Good W;refine(N.le_trans _ _ _(priced_merge_work s(union_allowance inner_limit) (w2n m) (path_mapped _ _ _ _ M Site)U Outer r t j E Good W)_).
apply YjES;lia.
Qed.
End SystemMerge.

Module SystemDebit.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QbJ Qcg QkM QiW QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaUa QiJ Qh4.
Import Lia.
Import Qab QeS QnC QaS Qae QbBx QbkB QD0.
Theorem room_after {F} p0 (s z t:state 64 F)r:
floor_ok p0=true ->absent p0=false ->mapped s ->reached Ysy s p0 z ->evaluate(Ysy,s)=(r,t) ->
resumes r=true ->room t<=room z.
Proof.
intros Floor NotAbsent M R E Good.
assert(Hz:has_heap z \/ room t<=room z).
{ pose proof(room_cap t)as L;unfold room,YwO;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached Ysy s p u ->absent p=false ->follows_scan p=true /\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[vm_cast_no_check(eq_refl true)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YDk tail_mark YwL(proj1 tail_scope)a x b y(YN _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(Yhet _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R NotAbsent)as[_(a & w & Ev & G & K)].

destruct(Yip _ _ _ _ Floor (path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.

(* Resume paths return the unused credit. On a non-resuming path
   owed is zero, so the initial room suffices without a final heap. *)
Lemma settle {F} rate price byte(s:state 64 F):
mapped s ->has_heap s ->floor_ok Ysy=true ->
(forall d,(forall z,reached Ysy s Yro z ->room s<=room z+d) ->
(forall z,reached Ysy s YbX z ->room s<=room z+d) ->
(forall z,reached Ysy(YhN 2 s)YbX z ->room s<=room z+d) ->
Yga rate s Ysy(price+byte*d)) ->
Yga(rate+byte)s Ysy price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(Yip _ _ _ _ Fl M H E Good)as[Le _].
  assert(A:forall z,reached Ysy s Yro z ->room s<=room z+(room s-room t)).
  { intros z R;pose proof(room_after Yro s z t r ltac:(vm_cast_no_check(eq_refl true)) eq_refl M R E Good);lia. }
  assert(B:forall z,reached Ysy s YbX z ->room s<=room z+(room s-room t)).
  { intros z R;pose proof(room_after YbX s z t r (proj2(proj2(proj2 YdbR))) eq_refl M R E Good);lia. }
  assert(D:forall z,reached Ysy(YhN 2 s)YbX z ->room s<=room z+(room s-room t)).
  { intros z R;pose proof(room_after YbX(YhN 2 s)z(YhN 2 t)r (proj2(proj2(proj2 YdbR))) eq_refl M R(YaXf 2 _ _ _ _ E Nt)Good)as X.
    change(room t<=room z)in X;lia. }
  destruct(P _ A B D r t k E Nt W)as[L K];rewrite Good in K;split;[|exact K].
  unfold owed in *;rewrite Good in L|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[L K].
  rewrite Good in K;split;[|exact K].
  unfold owed in *;rewrite Good in L|-*;nia.
Qed.
End SystemDebit.

Module StableArray.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QLD QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Import QNt QIY.
Import QW3.
Import QaNF.

(* The older backing arrays remain allocated when lst_push doubles
   capacity. Their total size is measured from the stable header. *)
Definition tracked(l hp:word 64)c :=
 exists charged,HeapBloom.backing c charged /\w2n l+charged<=w2n hp.
Lemma raise_bound l hp top c:tracked l hp c ->w2n hp<=w2n top ->tracked l top c.
Proof. intros(q&B&L)D;exists q;split;[exact B|lia]. Qed.
Definition history {F}(s:state 64 F)l:=forall hp d n c,
 Yo s hp ->YfF s l d n c ->8*c<=w2n Yy ->tracked l hp c.
Lemma known {F}(s:state 64 F)l hp d n c:
 Yo s hp ->YfF s l d n c ->8*c<=w2n Yy ->tracked l hp c ->history s l.
Proof.
 intros H V L Budget h1 d1 n1 c1 H1 V1 L1.
 assert(hp=h1)by(unfold Yo in H,H1;rewrite H in H1;now injection H1).
 destruct(BloomLoop.YbmO s l d1 n1 c1 d n c V1 V L1 L)as(_&->);now subst h1.
Qed.
Theorem YgI8 {F}(s z t:state 64 F)(floor l d0:word 64)c0 key e rv value:
history s l ->mapped s ->Y4J floor l d0 c0 s ->
evaluate(Yh guestFn_lst_push,YR9 s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
Y4J floor l d0 c0 t /\history t l.
Proof.
intros Hist M(hp & data & n & cap & Heap & (FloorHp & Limit) & Words & Pos & Size & Cap0 & Header & End & Place)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
pose proof(Hist hp data n cap Heap Words ltac:(lia))as Old.
destruct Words as(B & Len & K).
destruct(YbiO(YR9 s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier & Gain).
destruct(YbMN s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
intros writer Val Write.
destruct(YbE writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_ & _ & Keep).
set(stop:=if n<?cap then hp else Yaa hp(n2w(8*cap*2)))in *.
assert(Shape:0<capacity /\n+1<=capacity /\c0<=capacity /\w2n l+24<=w2n base /\w2n base+8*capacity<=w2n stop /\
((base=data /\capacity=cap) \/w2n floor<=w2n base)).
{ unfold base,capacity,stop in *;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;try lia;solve[left;auto|right;lia]. }
destruct Shape as(Pos' & Size' & Cap' & Head' & End' & Place').
pose proof(w2n_lt stop).
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by lia;reflexivity).
assert(Ht:Yo t stop)by(unfold Yo;rewrite(proj2(Ybi _ _ _ _ Write));exact Frontier).
assert(Vt:YfF t l base(n+1)capacity).
{ destruct New as(B' & N' & K');unfold YfF,Yj in *.
  split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by lia;lia. }
split.
2:{ refine(known t l stop base(n+1)capacity Ht Vt ltac:(lia)_).
    destruct Old as(charged&Back&Fit0).
    unfold capacity,stop in *;destruct(n<?cap).
    - exists charged;split;[exact Back|lia].
    - exists(charged+16*cap);split;[exact(HeapBloom.doubled_array _ _ Back)|lia]. }
exists stop,base,(n+1),capacity;split;[exact Ht|split;[lia|split;[exact Vt|]]].
split;[exact Pos'|split;[exact Size'|split;[exact Cap'|split;[exact Head'|split;[exact End'|]]]]].
destruct Place' as[(E1 & E2)|Far];[|right;exact Far].
destruct Place as[(E3 & E4)|Far];[left;split;congruence|right;now rewrite E1].
Qed.
End StableArray.

Module StablePush.
Import QmF.
Import QAc QbW Qar Qcb QdL.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav QaM.
Import Qabu Qabl QcX Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5 Q9H Qag Qig QDP Qac.
Import QYI.
Import Qbx.
Import Qao Qqa QaL Qbi Qdu Qol QaI QfC Qf1 Qcu QbO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ.
Import Qdg QaF Qac QaJ Qax Qzn QU7 QLK QNt QOq QJa QaG4 QVw QTt QU6.
Import Qd9 QbY Qak QXf QAG QaM Qkg QcI QW3 QIY QOl Qqq QfB QaC QaY QbEd Qct QXw QVp.
Import Qbmf Qatg QbUz.
Import QaaG QaNF.
Import Qbd StableArray.
Lemma YgIT(c x t:S)bo l P(floor d0:word 64)c0:mapped c ->reached YbZ c stable_push x ->mapped x ->FLOOKUP(globals x)(strlit "bo")=Some(ValWord bo) ->
history x l ->Yaj x bo 72 l ->YC1 x l P ->Y4J floor l d0 c0 x ->evaluate(stable_push,x)=(None,t) ->
exists w u,history w l /\Y4J floor l d0 c0 w /\evaluate(YBF,w)=(None,u) /\(forall k,k<>strlit "rl" ->FLOOKUP(locals w)k=FLOOKUP(locals x)k) /\
(forall a,P a ->memory w a=memory x a) /\mapped w /\memaddrs w=memaddrs x /\be w=be x /\
(forall lo,YjF(YRx lo)x ->YjF(YRx lo)w) /\
Yx t=Yx u /\memaddrs t=memaddrs u /\be t=be u /\
(FLOOKUP(globals w)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") /\forall a,Yql a ->memory w a=memory x a) /\
reached stable_push x YBF w /\
forall q z,reached stable_push x q z ->YVp q=true ->reached YBF w q z.
Proof.
intros Mc From M Bo Hist(Dom & Ptr)Live Moved Run.
pose proof rows_push as Shape;rewrite Shape in Run;unfold YaJB in Run.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
pose proof(ex_intro _ vs(conj Args(conj Look(YIA _ _ _ _ _ _ _ Run))):QJ.entry_call x(strlit "lst_push")(Y1S true)pc ls rt)as Enter.
assert(Types:shape_of rv=One /\shape_of rv=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock x=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_ && _)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1 & S2).
destruct(Ya3 _ _ _ _ Tail)as(w & Store & Rest).
destruct(YaxN true x pc ls rt(proj1 M)Enter)as(actual & Operand & -> & Eq).
pose proof(YNt x _ _ _(Ydy x _ _ _ Bo)Dom Ptr)as Read.
change(eval x(Ya7(strlit "bo")(YR8 true))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
assert(Val:exists v,eval(set_var(YM8 true)rv(set_locals(locals x)z))(YakO true)=Some(ValWord v)).
{ destruct(Yuk _ _ _ _ Store)as(v & Ev).
refine((fun H=>_)(YbN2 c _(Var Local(strlit "rl"))(Var Local(strlit "stable_logs"))v(proj1 Mc)_ ltac:(cbn[YaY6 List.In];auto)Ev));
[destruct H as(w0 & ->);exists w0;exact Ev|].
change(panLang.Store(Var Local(strlit "rl"))(Var Local(strlit "stable_logs")))with(YadV true).
refine(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ From _)(seq_left_run _ _ _));rewrite Shape;unfold YaJB.
exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2). }
destruct Val as(v & Val).
pose proof Call as Call0;rewrite Eq in Call.
destruct(YdOf x z w l P(YM8 true)(YakO true)rv v M Live Call Val Store)as(_ & Keep).
destruct(StableArray.YgI8 x z w floor l d0 c0(YM8 true)(YakO true)rv v Hist M Moved Call Val Store)as(MovedW & HistW).
destruct(Ybi _ _ _ _ Store)as(Loc & Glob).
destruct(evaluate_invariants _ _ _ _ Call0)as(D1 & _ & B1 & _);destruct(evaluate_invariants _ _ _ _ Store)as(D2 & _ & B2 & _).
exists w,u;split;[exact HistW|]. split;[exact MovedW|];split;[exact Rest|split;[|split;[exact Keep|split;[|split;[exact(eq_trans D2 D1)|split;[exact(eq_trans B2 B1)|split]]]]]].
- intros k Ne;rewrite Loc;exact(Yav _ _ _ _ Ne)||(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]).
- exact(YP _ _ _ _ Store(YP _ _ _ _ Call0 M)).
- intros lo Top;unfold YjF;rewrite Glob.
pose proof rows_push_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1 & A2) & A3).
exact(Yczr _(set_locals ls(dec_clock x))z lo _(proj1 M)A1 A2 A3 Top Call0).
- split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]].
{ split;[rewrite Glob;exact(Ya5S x z(strlit "lst_push")_ _ _ _ _(proj1 M)eq_refl Enter Call0)|intros a Hi].
exact(YdOe x z w l P(YM8 true)(YakO true)rv v a M Live Call Val Store Hi). }
assert(Edge:reached stable_push x YBF w).
{ rewrite Shape;unfold YaJB;eapply reached_child;[eapply reached_child;[apply reached_root|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call0 S1 S2)]|exact(seq_right_run _ _ _ _ Store)]. }
split;[exact Edge|intros q y At Mark].
pose proof(proj1 before_checks)as Closed;rewrite Shape in At;unfold YaJB in At.
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(p & v0 & E1 & N1)];[discriminate Mark|].
inversion E1;subst.
+ match goal with E:QJ.entry_call x _ _ _ _ _,N:reached _ _ q y |- _=>
pose proof(Yeh YVp late Closed _ _ _ _ _ _(proj1 M)E eq_refl)as Quiet;
pose proof(YaT _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock x))=Yi)Quiet N);congruence end.
+ match goal with E:QJ.entry_call x _ _ ?b0 _ _ |- _=>destruct(entry_same _ _ _ _ _ _ _ _ _ Enter E)as(? & ? & ?);subst end.
match goal with X:evaluate(?b0,?e0)=(Some(panSem.Return ?w0),?z0) |- _=>rewrite Call0 in X;injection X as <- <- end.
destruct(Ya5 _ _ _ _ N1)as[(<- & _)|(p1 & v1 & E2 & N2)];[discriminate Mark|].
inversion E2;subst.
* destruct(Ya5 _ _ _ _ N2)as[(<- & _)|(p2 & v2 & E3 & _)];[discriminate Mark|inversion E3].
* match goal with X:evaluate(_,_)=(None,?v),N:reached _ ?v q y |- _=>pose proof(eq_trans(eq_sym Store)X)as Z;injection Z as Z;rewrite Z;exact N end.
Qed.
End StablePush.
(* Track the stable backing arrays alongside the existing raw log invariant. *)
Module StableLoop.
Import StableArray.
Import Qar Base Classical words finite_map string mlstring panSem panProps Ast lemmas panLang Parameters alignment SourceSemantics HostMemory asm extra Qig QY QT Qah.
Import QU Qan Qaj QQ Qab Qaf QJ Qnu Qaa QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q0y Qa8 Qbk QaU Qch QjH QaM Qabu Qabl Qnt Qar Qae Qnu Q9H Qag Qig Qac Qao Qqa QaI Qf1 QbO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q6y QacR QKN Q64 QKp QZ ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 Qacx QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ Qdg Qac.
Import QaJ Qax Qzn QU7 QNt QOq QTt QU6 QaM Qkg QW3 QIY QfB QaC QaY QbEd Qct QXw Qbmf Qatg QbUz QaaG.
Import QaNF Qbg QYn QaOi LedgerPush.
Local Opaque evaluate guestAst Yi.
Definition rows_state {F}(Good:word 64->Prop)(s:state 64 F)(raw stb:word 64):=Ycrq Good s raw 0 /\
forall d n c d2 n2 c2,YfF s raw d n c ->YfF s stb d2 n2 c2 ->8*c<=w2n Yy ->8*c2<=w2n Yy ->
YS d(8*c)d2(8*c2) /\forall h,Yo s h ->tracked stb h c2.
Section Rows.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yvj bs tx msg fence first).
Hypothesis Layout:YrO O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YF<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(YAD bo rcs j).
Local Abbreviation Inv0:=(YIm O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation YiZ:=(QaaG.YiZ bo rcs j raw rd stb sd rc sc).
Local Abbreviation Steady:=(steady O bs log YiZ).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first YiZ caller).
Hypothesis Free:YN7 O item bs arr tx msg YiZ.
Hypothesis Facts:QaaG.Yayd O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Hypothesis Headers:YS raw 24 sd(8*sc).
Hypothesis Apart:YS rd(8*rc)sd(8*sc).
Variable Good:word 64->Prop.
Hypothesis RowsC:YbZX Good caller rd rn.
Hypothesis RdIn:forall i,i<rc ->Steady0(rd+n2w(8*i))%w.
Hypothesis AlRd:(rn=0 \/aligned 3 rd) /\funded raw tx rn rc 0.
Hypothesis StorageCost:StableArray.tracked stb tx sc.
Definition Yg8X(z:S):=exists hz lp c0,Yo z hz /\Ya z(strlit "lp")lp /\Ya z(strlit "nl")(n2w c0) /\Ya z(strlit "i")(n2w 0) /\
c0<=4294967296 /\w2n tx+64*c0<=w2n hz /\forall i,i<c0 ->let a:=(lp+n2w(i*8))%w in(w2n a+8<=w2n hz /\outside YiZ a \/Yql a) /\
exists w,Yj z lp(i*8)=Word w /\Good w.
Definition vectors_after(z w:S):=exists hz,Yo z hz /\
(Y4J hz raw rd rc w /\Y4J hz stb sd sc w) /\YjF(YRx(w2n hz))w /\
(forall k,List.In k(strlit "bs"::strlit "ts"::YZR) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z /\be w=be z /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hz ->outside YiZ a ->memory w a=memory z a.
Theorem YkWB z t:Yg8X z ->Inv0 z ->reached YbZ caller Yti z ->evaluate(Yti,z)=(None,t) ->
exists w u,rows_state Good w raw stb /\vectors_after z w /\reached YbZ caller YBF w /\Carry w /\
FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") /\evaluate(YBF,w)=(None,u) /\
Yx t=Yx u /\memaddrs t=memaddrs u /\be t=be u /\
(forall q y,reached Yti z q y ->YVp q=true ->reached YBF w q y) /\
forall c,Ya z(strlit "nl")c ->8*w2n c<dimword 64 ->held z w.
Proof.
intros Source Inv At Run;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz&Kz&Sz)&Lz);destruct Facts as(Raw&Stb&Hdr&Data).
destruct(Yaml O ws item bs pl rows n bo arr tx log buf msg fence first Writes0 caller z(proj1 Inv))as(hp&H&Al&Lim).
assert(Names:forall p s k,List.In k fixed_names ->reached YbZ caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(YaVs YbZ p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
assert(Oct:forall o,List.In o[0;8;16] ->o<=16)by(intros o Io;cbn in Io;clear -Io;intuition lia).
destruct(Ybzi[strlit "out"]store_leaf YsL(fun f _=>YaWL f)Yti z
(fun s=>FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals s)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr"))
ltac:(intros s0 t0 D _ _ L(E&G);split;[rewrite L by(left;reflexivity);exact E|exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)G)])
ltac:(intros p s0 t0 Lf _(E&G)Ev;destruct p;try discriminate Lf;split;[rewrite(proj1(Ybi _ _ _ _ Ev));exact E|rewrite(proj2(Ybi _ _ _ _ Ev));exact G])
ltac:(intros p u0 f args b ls rt v t0 Lr _ Au(E&G)Enter Ev;split;[exact E|exact(eq_trans(Ya5S u0 t0 f args b ls rt v(YN _ _(proj1 Mz)_ _ Au)Lr Enter Ev)G)])
Yti stable_push rows_scan z t(reached_root _ _)(conj eq_refl eq_refl)Run)as(x&t1&Path&(Out&Ptr)&Push&D1&D2&D3).
pose proof(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Path))as Atx.
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
inversion Path;subst.
match goal with A:evaluate(YtP,z)=(None,?m),B:caller_path _ _ _ YEr ?m |- _=>rename m into u1,A into Loop,B into Path1 end.
pose proof(YP _ _ _ _ Loop Mz)as M1.
set(P1:=fun a=>w2n a+8<=w2n hp /\(outside YiZ a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w)).
set(P2:=fun a=>w2n a+8<=w2n hp /\(outside YiZ a \/exists o,List.In o[0;8;16] /\a=(raw+n2w o)%w)).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);pose proof(Oct o Io);lia. }
assert(HeadRaw:forall o,List.In o[0;8;16] ->w2n(raw+n2w o)%w=w2n raw+o).
{ intros o Io;destruct Raw as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt rd);pose proof(Oct o Io);lia. }
assert(Below:forall b len,YiZ b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_&(hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit)&_).
pose proof(Yc7 z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2)&_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:YiZ raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:YiZ rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:YiZ stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:YiZ sd(8*sc))by(right;right;right;split;reflexivity).
destruct(QaaG.Y3L O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi&[Free1|(o&Io&->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YS in Hdr,Data;pose proof(Oct o Io);lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yapm O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(QaaG.YSH O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
destruct(YbwR z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_&Keep1).
assert(Start:forall l d count cap off,YfF z l d count cap ->0<cap ->count<=cap ->w2n l+24<=w2n d ->YiZ d(8*cap) ->off=0 ->Y4J hp l d cap z).
{ intros l d count cap off V Pos0 Size0 Hd0 Rd _;pose proof(Below _ _ Rd).
exists hp,d,count,cap;split;[exact H|split;[lia|split;[exact V|split;[exact Pos0|split;[exact Size0|split;[lia|split;[exact Hd0|split;[lia|left;auto]]]]]]]]. }
assert(Wz:forall l d count cap,YfF caller l d count cap ->(forall o,List.In o[0;8;16] ->Steady0(l+n2w o)%w) ->YfF z l d count cap).
{ intros l d count cap(V1&V2&V3)Hw;unfold YfF,Yj in *;rewrite !Sz by(apply Hw;cbn;auto);auto. }
pose proof Raw as(_&_&VRaw&PosRaw&SizeRaw&HdRaw&WRaw).
pose proof Stb as(_&_&VStb&PosStb&SizeStb&HdStb&WStb).
pose proof(YgKV z u1 bo hp raw rd rc P1 Mz Bz Slot40 Slot1 Live1(Start raw rd rn rc 0(Wz _ _ _ _ VRaw WRaw)PosRaw SizeRaw HdRaw Rrd eq_refl)Loop)as MovedRaw1.
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2)&A3).
pose proof(YbxV YtP z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2)&A3).
destruct stable_loop_routes as(_&_&_&Replace&_).
destruct Top1 as(hp1&H1&(Grow1&Lim1)&Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct Source as(hs&lp&c0&Hs&Lp&Nl&Iz&C0&Debit&Src).
pose proof(Yc7 z hp hs H Hs)as Ehs;subst hs.
assert(Capped:w2n hp<=w2n Yy)by exact Lim.
assert(QState:Ycrq Good z raw(c0-0)).
{ exists hp,rd,rn,rc;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact(Wz _ _ _ _ VRaw WRaw)|split;[exact PosRaw|split;[exact SizeRaw|split;[exact HdRaw|split;[exact(Below _ _ Rrd)|split;[split;[exact(proj1 AlRd)|destruct AlRd as(_&Budget);unfold funded in *;lia]|]]]]]]]]].
intros i I;destruct(RowsC i I)as(w&Cw&Gw);exists w;split;[|exact Gw].
unfold Yj in *;rewrite(Sz _(RdIn i ltac:(lia)));exact Cw. }
assert(QInv:loop_inv Good P1 z bo raw lp c0 z).
{ split;[exact Mz|split;[exact Bz|split;[exact Slot1|split;[exact Live1|split;[reflexivity|split;[exact Lp|split;[exact Nl|exists 0;split;[lia|split;[exact Iz|exact QState]]]]]]]]]. }
assert(QSrc:forall i,i<c0 ->(P1(lp+n2w(i*8))%w \/Yql(lp+n2w(i*8))%w) /\exists w,Yj z lp(i*8)=Word w /\Good w).
{ intros i I;destruct(Src i I)as([(A&B)|A]&R);(split;[|exact R]);[left;split;[exact A|left;exact B]|right;exact A]. }
destruct(YkqC Good P1 z bo raw lp c0 QSrc ltac:(lia)Slot40 z u1 QInv Loop)as(_&_&_&_&_&_&_&jFinal&_&_&(qh&qd&qn&qc&Qh&_&_&Qw&Qpos&Qsize&Qhd&Qend&Qal&Qrows)).
pose proof(Yc7 u1 hp1 qh H1 Qh)as Eqh;subst qh.
assert(QPlace:(qd=rd /\qc=rc) \/w2n hp<=w2n qd).
{ destruct MovedRaw1 as(h2&d2&n2&c2&Hh2&(_&Lh2)&Vq&_&_&_&_&Eq2&Pl).
destruct(BloomLoop.YbmO u1 raw qd qn qc d2 n2 c2 Qw Vq ltac:(lia)ltac:(lia))as(->&->);exact Pl. }
clear Src QSrc QInv QState.
destruct(Yblh u1 x stable_site hp1 M1 H1 Lim1
(cut_path_reaches _ _ _ _ _(Yatd YsL stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_&Keep2).
assert(NoInit:forall p s args,reached YEr u1 p s ->YJ p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qao.YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
pose proof(YaZE YEr u1(w2n hp)(proj1 M1)NoInit YsL rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi&_);lia);exact(Keep1 a I). }
pose proof Top2 as(hx&Hx&(Growx&Limx)&_).
destruct(QaaG.Y3L O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72&Slot72)&(hz&dz&nz&cz&Hz&Vz&Pos&Size&Hd&(End&_)&Sep)).
{ intros a(Hi&[Free1|(o&Io&->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia.
- pose proof(HeadRaw o Io)as E;unfold YS in Hdr,Headers;pose proof(Oct o Io);lia. }
pose proof(Yc7 z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yaj x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite <-(proj2 Mz);exact Dom72|unfold Yj in *;rewrite Kept;[exact Slot72|]].
destruct Stb as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yapm O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(QaaG.YSH O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
set(P3:=fun a=>P2 a \/(w2n qd<=w2n a /\w2n a+8<=w2n qd+8*qc)).
assert(Growx1:w2n hp1<=w2n hx).
{ pose proof(YaZE YEr u1(w2n hp1)(proj1 M1)NoInit YsL rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as(h3&Hh3&(G3&_)&_).
pose proof(Yc7 x hx h3 Hx Hh3)as Eh3;(rewrite Eh3 in G3||rewrite<-Eh3 in G3);exact G3. }
assert(Edz:dz=sd /\cz=sc).
{ pose proof(Below _ _ Rsd);exact(BloomLoop.YbmO z stb dz nz cz sd sn sc Vz(Wz _ _ _ _ VStb WStb)ltac:(lia)ltac:(lia)). }
destruct Edz as(->&->).
assert(Live2:YC1 x stb P3).
{ exists hx,sd,nz,sc;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
unfold YfF,Yj in *;rewrite !Hw by(cbn;auto);exact Vz.
- intros a[I|(I1&I2)];[destruct(Sep a I);split;[lia|assumption]|].
pose proof(Below _ _ Rstb);pose proof(Below _ _ Rsd);split;[lia|].
destruct QPlace as[(->&->)|Far];[|lia].
unfold YS in Hdr,Data,Apart;lia. }
assert(HistX:StableArray.history x stb).
{ refine(StableArray.known x stb hx sd sn sc Hx _ _ (StableArray.raise_bound stb tx hx sc StorageCost ltac:(lia))).
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
  { intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
  pose proof(Wz _ _ _ _ VStb WStb)as Vq;unfold YfF,Yj in *;rewrite !Hw by(cbn;auto);exact Vq.
- pose proof(Below _ _ Rsd);lia. }
assert(StbX:Y4J hx stb sd sc x).
{ exists hx,sd,sn,sc;split;[exact Hx|split;[lia|split;[|split;[exact PosStb|split;[exact SizeStb|split;[lia|split;[exact HdStb|split;[pose proof(Below _ _ Rsd);lia|left;auto]]]]]]]].
assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
pose proof(Wz _ _ _ _ VStb WStb)as Vq;unfold YfF,Yj in *;rewrite !Hw by(cbn;auto);exact Vq. }
assert(MovedStb:Y4J hp stb sd sc x).
{ refine(Yd38 hp stb sd sc z x hx(Start stb sd sn sc 0(Wz _ _ _ _ VStb WStb)PosStb SizeStb HdStb Rsd eq_refl)Hx ltac:(lia)_ _).
- intros h Hh;rewrite <-(Yc7 z h hp Hh H);lia.
- intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
destruct(StablePush.YgIT caller x t1 bo stb P3 hx sd sc Mc Atx Mx Bx HistX Slot72x Live2 StbX Push)as(w&u&HistW&MovedWX&Rest&Lw&Kw&Mw&Dw&Bw&Topw&E1&E2&E3&(Pw&Sw)&Edge&Sites).
pose proof(Yn _ _ _ _ _ _ Atx Edge)as Atw.
pose proof(BloomLoop.YjJX hx hp stb sd sc w Growx MovedWX)as MovedW.
assert(MovedRaw:Y4J hp raw rd rc w).
{ pose proof(YaZE YEr u1(w2n hp1)(proj1 M1)NoInit YsL rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw&Hw&(Groww&Limw)&_).
refine(Yd38 hp raw rd rc u1 w hw MovedRaw1 Hw Limw _ _).
- intros h Hh;rewrite <-(Yc7 u1 h hp1 Hh H1);exact Groww.
- intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);pose proof(Oct o Io);lia).
rewrite Kw by(left;split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Step:(forall k,List.In k(strlit "bs"::strlit "ts"::YZR) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z /\be w=be z /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->outside YiZ a ->memory w a=memory z a).
{ split;[|split;[|split]].
+ intros k I;rewrite(Names _ w k ltac:(right;right;exact I)Atw);symmetry;exact(Names _ z k ltac:(right;right;exact I)At).
+ rewrite(proj2 Mw);exact(eq_sym(proj2 Mz)).
+ rewrite Bw;exact(reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
+ intros a _ Hi Free1;rewrite Kw by(left;exact(conj Hi(or_introl Free1)));apply Kept;exact(conj Hi(or_introl Free1)). }
assert(Extra:rows_state Good w raw stb).
{ pose proof(YaZE YEr u1(w2n hp1)(proj1 M1)NoInit YsL rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw&Hw&(Groww&Limw)&Alw).
assert(Same:forall o,List.In o[0;8;16] ->memory w(raw+n2w o)%w=memory u1(raw+n2w o)%w).
{ intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);pose proof(Oct o Io);lia).
rewrite Kw by(left;split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Vw:YfF w raw qd qn qc)by(unfold YfF,Yj in *;rewrite !Same by(cbn;auto);exact Qw).
split.
- exists hw,qd,qn,qc;split;[exact Hw|split;[exact Alw|split;[exact Limw|split;[exact Vw|split;[exact Qpos|split;[exact Qsize|split;[exact Qhd|split;[lia|split;[split;[exact(proj1 Qal)|exact(advance _ _ _ _ _ _ _ Groww (proj2 Qal)(N.le_0_l _))]|]]]]]]]]].
intros i I;destruct(Qrows i I)as(v&Cv&Gv);exists v;split;[|exact Gv].
assert(Ei:w2n(qd+n2w(8*i))%w=w2n qd+8*i)by(rewrite Yq;[reflexivity|pose proof(w2n_lt hp1);lia]).
unfold Yj in *;rewrite Kw by(right;rewrite Ei;lia);rewrite Keep2 by(rewrite Ei;lia);exact Cv.
- intros dA nA cA dB nB cB V V2 Lc Lc2.
split;[|intros h0 H0;exact(HistW h0 dB nB cB H0 V2 Lc2)].
destruct(BloomLoop.YbmO w raw dA nA cA qd qn qc V Vw Lc ltac:(lia))as(->&->).
destruct MovedWX as(h3&d3&n3&c3&Hh3&(_&Lh3)&V3&_&_&_&_&Eq3&Pl).
destruct(BloomLoop.YbmO w stb dB nB cB d3 n3 c3 V2 V3 Lc2 ltac:(lia))as(->&->).
pose proof(Below _ _ Rsd).
destruct Pl as[(->&->)|Far];[|left;lia].
destruct QPlace as[(->&->)|Far];[exact Apart|right;lia]. }
exists w,u;split;[exact Extra|];split;[exists hp;exact(conj H(conj(conj MovedRaw MovedW)(conj(Topw _ Top2)Step)))|];split;[exact Atw|split;[|split;[|split;[exact Rest|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|split;[exact(eq_trans D3 E3)|split]]]]]]].
- assert(Cz:Carry z).
{ split;[exact Pz|split;[exact Kz|intros a A;exact(Sz a(QaaG.YSH O bs bo log rcs j raw rd stb sd rc sc a A))]]. }
destruct Step as(St1&St2&St3&St4).
exact(YbDI O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early YiZ Free caller z w hp Cz H(Topw _ Top2)St1 St2 St3 St4).
- rewrite Lw by discriminate;rewrite Out;apply Lz;cbn;auto.
- intros q y Aty Mark.
destruct(Y5q YsL YVp late(proj1 before_checks)_ _ rows_sites z y q(proj1 Mz)Aty Mark)as(v&Pv&Inside).
destruct(Yb52 _ _ _ _ _ _ _ Path Pv)as(_&<-).
exact(Sites q y Inside Mark).
-
intros c Nl0 Fit;split;[exact(eq_trans Pw Ptr)|intros a(Hi&_)].
assert(Nu:Ya u1(strlit "nl")c)by(unfold Ya;rewrite(Qcw.YeV(strlit "nl")(YtP,z)YbOX _ _ Loop(or_introl eq_refl));exact Nl0).
rewrite(Sw a Hi).
rewrite(YcCd u1 x stable_site hp1 c M1 H1 Lim1 Nu Fit
(cut_path_reaches _ _ _ _ _(Yatd YsL stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl a Hi).
exact(Ycxh z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop a Hi).
Qed.
End Rows.
End StableLoop.
Module StablePrefix.
Import QbO Qcu QfC Q73 Qauw Qar Base Classical words finite_map string mlstring panSem panProps Ast lemmas panLang Parameters alignment SourceSemantics HostMemory asm.
Import extra Qig QY QT Qah QU Qan Qaj QQ Qab Qai Qaf QJ Qcn Qnu Qaa QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q0y Qa8 Qbk QaU Qch QjH QaM Qabu Qabl Qnt Qaz QaD Qar Qae Qnu Q9H Qag Qig Qac Qax Qbz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q6y QacR QKN Q64 QKp QZ ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 Qacx QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg.
Import QavY QaY Qapw QaM Qkg Q6S Qai5 QavD Qqa QfB Qac QaOi QaOR QaPA LedgerPush StableLoop.
Local Opaque evaluate guestAst Yi.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk0:=(fun O=>Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Pk:=(Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yvj bs tx msg fence first).
Hypothesis Layout:YrO O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YF<=w2n ws.
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(YiZ bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname * struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yex caller.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis Pairs:YB QG.entry_call start lower.
Hypothesis World:Yba start ws.
Hypothesis Storage:YWm O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(YbZ,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yl cut=Yl u.
Hypothesis Headers:YS raw 24 sd(8*sc).
Hypothesis Caps:3<=rc /\3<=sc.
Hypothesis Apart:YS rd(8*rc)sd(8*sc).
Variable Good:word 64->Prop.
Hypothesis RowsC:YbZX Good caller rd rn.
Hypothesis RdIn:forall i,i<rc ->steady O bs log(YAD bo rcs j)(rd+n2w(8*i))%w.
Hypothesis AlRd:(rn=0 \/aligned 3 rd) /\funded raw tx rn rc 0.
Hypothesis StorageCost:StableArray.tracked stb tx sc.
Hypothesis Source:forall z,YIm O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z ->(del<>n2w 0 ->held caller z) ->
reached YbZ caller Yti z ->Yg8X bo tx rcs j raw rd stb sd rc sc Good z.
Theorem prefix_rows:rows_state Good u raw stb.
Proof.
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Run Time)as Held.
destruct(early_exit O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as(z&t&Path&Inv&Hz&Tail&D1&D2&D3).
pose proof(proj2(YcwI O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run))as Small.
pose proof(YeSr O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as Whole.
pose proof Storage as(_&Free&Before&Rows&Scan&_).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YkWB O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Before)rcs j raw rd stb sd rn rc sn sc Free Rows Headers Apart Good RowsC RdIn AlRd StorageCost z t(Source z Inv Hz At)Inv At Tail)
as(w&v&RowsW&(hz&H&(Mraw&Mstb)&Ptr&Nm&Dm&Bt&Wr)&Atw&C&Out&Last&E1&E2&E3&_&Keep).
assert(Cw:YaZP O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w).
{ split;[exact C|intro Nz;refine(YaHH caller z w(Hz Nz)_)].
destruct(Yc7q z t Tail)as(cnt&Cnt);exact(Keep cnt Cnt(Small Nz z cnt At Cnt)). }
pose proof(proj1(proj1 Inv):Pk z)as Pz.
destruct(Yf1I O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early W Free z w hz Pz H Ptr Nm Dm Bt Wr)as(stop&Stop&Grow&Pw).
set(Y:=Yd5m O hz stop)in *.
assert(Inc:forall b len,O b len ->Y b len)by(intros;left;assumption).
pose proof(YcVU O ws item bs pl rows n bo arr tx log buf fence first Layout Y Inc)as LayY.
pose proof(prefix_query Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World LayY Run Time)as QueryY.
set(J:=carry Y ws item bs pl rows n bo arr tx log buf msg fence first(fun _ _=>False)w).
assert(JData:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->J s ->J t)
by(intros s q A1 A2 A3 A4;exact(Yaz9 Y ws item bs pl rows n bo arr tx log buf msg fence first _ w s q A1 A2 A3 A4)).
assert(Jv:J v).
{ refine(Yg1E O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Held Scan J JData _ w v Atw Cw(Yego Y ws item bs pl rows n bo arr tx log buf msg fence first _ w Pw)Out Last).
intros p x f args b ls rt key r y Writer Here Ax Enter _ Kx Addr Jx Ex.
destruct(YcF5 Y ws item bs pl rows n bo arr tx log buf msg fence first LayY start caller M0 Base Root QueryY p x f args b ls rt Writer Here Ax Enter(proj1 Jx)key Kx Addr r y Ex)as(_&Pt&Kt).
exact(Ydl2 Y ws item bs pl rows n bo arr tx log buf msg fence first _ w x y Jx Pt(YaAZ bs tx log msg fence first x y ls Kt)). }
assert(F1:Yx u=Yx cut)by exact(f_equal(@Yx HostMemory.HostMemory) (eq_sym Frame)).
assert(F2:memaddrs u=memaddrs cut)by exact(f_equal(@memaddrs 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(F3:be u=be cut)by exact(f_equal(@be 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(Ju:J u)by exact(JData v u(eq_trans F1(eq_trans D1 E1))(eq_trans F2(eq_trans D2 E2))(eq_trans F3(eq_trans D3 E3))Jv).
destruct Rows as(Raw&Stb&_).
assert(Hw:Yo w stop)by exact Stop.
assert(HSame:forall off l d count cap,YaCe O bs bo log caller rcs j raw rd stb sd rc sc off l d count cap ->
forall o,List.In o[0;8;16] ->memory u(l+n2w o)%w=memory w(l+n2w o)%w).
{ intros off l d count cap(_&_&_&_&_&_&Head)o Io;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct(proj1(Head o Io))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest). }
pose proof(HSame 40 raw rd rn rc Raw)as SameR;pose proof(HSame 72 stb sd sn sc Stb)as SameS.
destruct(proj1(proj2 Pz))as(h&_&_&_&Hh&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yc7 z hz h H Hh)as E;subst h.
destruct(proj1(proj2(proj1 Ju)))as(top&_&_&_&Htop&Altop&Max&_&_&_&_&_&_&_&_&_&_&_&_&BoundY).
destruct RowsW as((hw&d&n1&c&Hhw&Alw&Lw&Vw&Pos&Size&Hd&End&AlD&RowsD)&ApartW).
pose proof(Yc7 w stop hw Hw Hhw)as E;subst hw.
assert(Up:w2n stop<=w2n top).
{ pose proof(path_mapped _ _ _ _ Mc Atw)as Mw.
destruct(YbxV YBF w v(w2n stop)None(proj1 Mw)
 ltac:(vm_cast_no_check(eq_refl true)) ltac:(vm_cast_no_check(eq_refl true))
 ltac:(vm_cast_no_check(eq_refl true))
 (ex_intro _ stop(conj Hw(conj(conj(N.le_refl _)Lw)Alw)))Last Logic.I)
 as(hv&Hv&(FloorV&_)&_).
assert(Gv:globals u=globals v)by exact(f_equal (@snd _ _) (eq_trans F1(eq_trans D1 E1))).
unfold Yo in Htop;rewrite Gv,Hv in Htop;injection Htop as <-;exact FloorV. }
assert(Place:((d=rd /\c=rc) \/w2n hz<=w2n d) /\rc<=c).
{ destruct Mraw as(h2&d2&n2&c2&Hh2&(_&Lh2)&V2&_&_&C2&_&Eq2&Pl).
destruct(BloomLoop.YbmO w raw d n1 c d2 n2 c2 Vw V2 ltac:(lia)ltac:(lia))as(->&->);split;[exact Pl|exact C2]. }
destruct Place as(Place&Three).
assert(Low:w2n log+YH<=w2n hz /\w2n(YE bs)+64<=w2n hz).
{ destruct Raw as(_&_&_&_&_&_&Head).
destruct(proj1(Head 0 ltac:(cbn;auto)))as(b&len&Ob&L1&L2&_);pose proof(Bounds b len Ob);lia. }
assert(EndU:w2n d+8*c<=w2n top).
{ destruct Place as[(->&->)|Far].
- destruct(Free rd(8*rc)(or_intror(or_introl(or_intror(conj eq_refl eq_refl)))))as((B&L&I&Fit)&_);pose proof(BoundY B L(Inc _ _ I));lia.
- assert(I:Y d(8*c))by(right;lia);pose proof(BoundY d(8*c)I);lia. }
assert(DSame:forall i,i<n1 ->memory u(d+n2w(8*i))%w=memory w(d+n2w(8*i))%w).
{ intros i I;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct Place as[(->&->)|Far].
- destruct(proj1(RdIn i ltac:(lia)))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest).
- exists d,(8*c);split;[right;lia|split;[lia|split;[lia|]]].
unfold YA;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
split.
- exists top,d,n1,c;split;[exact Htop|split;[exact Altop|split;[exact Max|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[exact EndU|split;[split;[exact(proj1 AlD)|exact(advance _ _ _ _ _ _ _ Up(proj2 AlD)(N.le_0_l _))]|]]]]]]]]].
+ unfold YfF,Yj in *;rewrite !SameR by(cbn;auto);exact Vw.
+ intros i I;destruct(RowsD i I)as(g&Cg&Gg);exists g;split;[|exact Gg];unfold Yj in *;rewrite(DSame i I);exact Cg.
- intros d1 m c1 d2 m2 c2 V1 V2 L1 L2.
  assert(V1w:YfF w raw d1 m c1)by(unfold YfF,Yj in *;rewrite <-!SameR by(cbn;auto);exact V1).
  assert(V2w:YfF w stb d2 m2 c2)by(unfold YfF,Yj in *;rewrite <-!SameS by(cbn;auto);exact V2).
  destruct(ApartW d1 m c1 d2 m2 c2 V1w V2w L1 L2)as(SepW&BudgetW).
  split;[exact SepW|intros top' Htop'].
  pose proof (Yc7 u top' top Htop' Htop) as Etop; subst top'; exact(StableArray.raise_bound _ _ _ _ (BudgetW stop Hw)Up).

Qed.
End Exit.
End StablePrefix.
Module StableTx.
Import Qauw Base Classical words finite_map string mlstring panSem panProps Ast lemmas panLang Parameters alignment SourceSemantics HostMemory asm extra Qig QY QT Qah.
Import QU Qan Qaj QQ Qai Qaf QJ Qcn Qaa QaR QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q0y Qa8 Qbk QaU Qch QjH QaM Qabu Qabl Qaz QaD Qae Qh5 Q9H Qig Qac Qax Qbz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q6y QacR QKN Q64 QKp QZ ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 Qacx QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg.
Import QavY QaY Qapw QaM Q6S Qai5 QavD Qqa QaR Qac QaOi QaOR Qau QaPA QgA QfR Qait Qt8 QxB QxS Qtb QSb.
Import QKB QLL QlT QN Qad Qako QCv QbiJ QbsP Qcd9 LedgerPush StableLoop StablePrefix QdR0 FunctionalExtensionality.
Local Opaque evaluate guestAst Yi.
Definition Ya8V(hc w:word 64):=w2n YF<=w2n w /\w2n w+40<=w2n hc.
Lemma YkWG O ws item(bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee:word 64)jn(raw rdata stable sdata:word 64)rn rcap sn0 scap(packet del:word 64)
input ctxt s0 k lower(caller cut u:S)(hc:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yex caller ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YbZ,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->Yo caller hc ->
Yba start ws ->YrO O ws item bs pl rows n bo arr tx log buf fence first ->
YWm O item bs bo arr tx log msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del caller ->
Ype O ws item bs pl rows n bo arr tx log buf msg fence first caller ->
(forall b len,YiZ bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx) ->w2n tx<=w2n packet ->
YZ caller bs tx msg fence first(fun p l=>p=packet /\l=96) ->YaxP caller packet ->
w2n YF<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->w2n raw+24<=w2n rdata ->w2n rdata+8*rcap<=w2n tx ->
w2n raw+24<=w2n stable ->w2n stable+24<=w2n sdata ->3<=rcap ->3<=scap ->
YS rdata(8*rcap)sdata(8*scap) ->((rn=0 \/aligned 3 rdata) /\funded raw tx rn rcap 0) ->StableArray.tracked stable tx scap ->YbZX(Ya8V hc)caller rdata rn ->
O rdata(8*rcap) ->w2n log+YH<=w2n rdata ->w2n(YE bs)+64<=w2n rdata ->
(forall en,reached YbZ caller(Yh guestFn_encode_receipt)en ->Ybjp en) ->
(del=n2w 0 ->Yj caller packet 16=Word(n2w 0)) ->(del<>n2w 0 ->Yb9k caller packet) ->
rows_state(Ya8V hc)u raw stable.
Proof.
intros D start M0 Base Root U P Run Time Frame Ends Hc0 World Lay Stor Pk Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd StorageCost RowsC RdO LogRd KeyRd Logs NoTable Table.
refine(prefix_rows O ws item bs pl rows n bo arr tx log buf msg fence first Lay(proj1 World)be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller cut D M0 Base Root U P World Stor Pk Run Time u Frame ltac:(left;lia)(conj RCap SCap)Apart
(Ya8V hc)RowsC _ AlRd StorageCost _).
- intros i I;pose proof(w2n_lt tx)as SmallT.
assert(Ei:w2n(rdata+n2w(8*i))%w=w2n rdata+8*i)by(apply Yq;lia).
split.
+ exists rdata,(8*rcap);split;[exact RdO|split;[exact LogRd|split;[exact KeyRd|unfold YA;lia]]].
+ intros b len(->&[(c1&C1&->)|(h1&->)]);right.
* assert(c1<=48)by(cbn in C1;intuition lia).
rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
* assert((if h1 then 8 else 0)<=8)by(destruct h1;lia).
rewrite Yq by lia;lia.
- intros z Inv Hz Az.
destruct(ReceiptSource.supply O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller D M0 Base Root U P World Lay Stor Pk Ends Older2 After OwnO Sponge Front BoRcs ltac:(lia)Logs NoTable Table hc z Hc0 Inv Hz Az)
as(lp&c0&Lp&Nl&Iz&Small0&Debit&Cells).
pose proof(proj1(proj2(proj1(proj1 Inv))))as(hz&_&_&_&Hhz&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BoundZ).
exists hz,lp,c0;split;[exact Hhz|split;[exact Lp|split;[exact Nl|split;[exact Iz|split;[exact Small0|split;[exact(Debit hz Hhz)|]]]]]].
intros i I a;destruct(Cells i I)as(Place&w&Hw&Good);split;[|exists w;exact(conj Hw Good)].
destruct Place as[(((b&len&Ob&_&_&Fit)&_)&Up)|Sc];[left|right;exact Sc].
split.
+ pose proof(BoundZ b len Ob);fold a in Fit;destruct Fit;lia.
+ intros b1 len1 I1;right;pose proof(Older2 b1 len1 I1);fold a in Up;lia.
Qed.
Theorem YkWs input ctxt s0 k lower(caller cut u:S)bs pl rows n bo arr tx log buf msg fence first Private Inner
c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held(X:word 64->N->Prop) (packet stop:word 64)jn(hc:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yex caller ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YbZ,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->
Yo caller hc ->Ya caller(strlit "out")packet ->
Yae5 start caller bs pl rows n bo arr tx log buf msg fence first Private Inner ->Ybx caller msg ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held caller ->
3<=rcap ->3<=scap ->w2n raw+24<=w2n stable ->
(forall b len,Yi3 raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->
YZ caller bs tx msg fence first X ->X packet(w2n stop-w2n packet) ->96<=w2n stop-w2n packet ->w2n tx<=w2n packet ->
Ya caller(strlit "index")(n2w jn) ->Yj caller bo 32=Word rcs ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->
w2n YF<=w2n bo ->w2n log+YH<=w2n rdata ->w2n(YE bs)+64<=w2n rdata ->
YS rdata(8*rcap)sdata(8*scap) ->((rn=0 \/aligned 3 rdata) /\funded raw tx rn rcap 0) ->StableArray.tracked stable tx scap ->YbZX(Ya8V hc)caller rdata rn ->
Ycx4 caller(fun _=>True) ->
(Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)) ->
(Yj caller packet 24<>Word(n2w 0) ->Yb9k caller packet) ->
rows_state(Ya8V hc)u raw stable.
Proof.
intros D start Root U P Run Time Frame Ends Hc0 OutC(O&ws&item&be0&rcs0&skey&fee&j&raw1&rd&stb&sd&rn0&rc&sn0&sc&out&del&World&Lay&Stor&Pk&Gaps&Older&_)
WarmC((_&hp&_&VA&_)&(Rt1&_)&_&(hp2&H2&OwnL)&_)RCap SCap Heads Vtx BoArr ArrTx RtX Res Size After Index Rcs BoRcs RowRaw Front LogRd KeyRd Apart AlRd StorageCost RowsC Inputs NoTable Table.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
set(V:=Yi3 raw rdata rcap stable sdata scap)in *.
pose proof VA as(Hh&_&(_&Sraw)&(_&Sstb)&((Vr1&Vr2&Vr3)&PosR&SzR&HdR&EdR)&((Vs1&Vs2&Vs3)&PosS&SzS&HdS&EdS)&_&_&(Low88&_)&_).
pose proof(proj1(proj2 Pk))as Own.
pose proof Own as(h&_&_&_&Hc&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yc7 caller hp h Hh Hc)as E0;subst h.
pose proof Stor as(_&Free&_&(((_&Tr)&_&(Wr1&Wr2&Wr3)&Pr&Zr&Hr&_)&((_&Ts)&_&(Ws1&Ws2&Ws3)&Ps&Zs&Hs&_)&_)&_).
assert(raw1=raw)by(rewrite Sraw in Tr;congruence);subst raw1.
assert(stb=stable)by(rewrite Sstb in Ts;congruence);subst stb.
assert(rd=rdata)by(rewrite Vr1 in Wr1;congruence);subst rd.
assert(sd=sdata)by(rewrite Vs1 in Ws1;congruence);subst sd.
pose proof(w2n_lt hp)as Small.
assert(Cut:forall l m,YiZ bo rcs0 j raw rdata stable sdata rc sc l m ->w2n l+m<=w2n hp).
{ intros l m I;destruct(Free l m I)as((B&L&Ob&Fit)&_);pose proof(Bounds B L Ob);lia. }
assert(rc=rcap).
{ rewrite Vr3 in Wr3;assert(E:(n2w rcap:word 64)=n2w rc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut rdata(8*rc)ltac:(right;left;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in *;lia);congruence. }
assert(sc=scap).
{ rewrite Vs3 in Ws3;assert(E:(n2w scap:word 64)=n2w sc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut sdata(8*sc)ltac:(right;right;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in *;lia);congruence. }
subst rc sc.
set(VL:=fun b len=>V b len \/(b=bo /\len=Yc5 bo arr)).
assert(OwnV:YZ caller bs tx msg1 fence1 first1 VL).
{ refine(Yd4 caller bs tx msg1 fence1 first1 owns VL _ Rt1);intros b len[I|I];[exact(OwnL b len(or_introl I))|exact(OwnL b len(or_intror(or_introl I)))]. }
assert(VLtx:forall b len,VL b len ->w2n b+len<=w2n tx).
{ intros b len[I|(->&->)];[exact(Vtx b len I)|unfold Yc5;lia]. }
pose proof(YQ4 caller bs tx msg fence first O VL X(Ye3S caller bs tx msg fence first msg1 fence1 first1 O VL Own WarmC OwnV VLtx)RtX)as OwnAll.
set(O1:=fun b len=>O b len \/(VL b len \/X b len))in *.
assert(Inc:forall b len,O b len ->O1 b len)by(intros;now left).
pose proof(YcCC O item bs bo arr tx log msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del O1 Inc caller Stor)as Stor1.
pose proof(YcVU O ws item bs pl rows n bo arr tx log buf fence first Lay O1 Inc)as Lay1.
pose proof(conj(proj1 Pk)(conj OwnAll(proj2(proj2 Pk))):Ype O1 ws item bs pl rows n bo arr tx log buf msg fence first caller)as Pk1.
pose proof Stor1 as(_&_&(_&_&_&Index0&(Rcs1&_)&_)&_&(Out0&DelC&_)&_).
assert(rcs0=rcs)by(unfold Yj in Rcs,Rcs1;rewrite Rcs in Rcs1;now injection Rcs1);subst rcs0.
assert(out=packet)by(unfold Ya in Out0,OutC;rewrite OutC in Out0;now injection Out0);subst out.
assert(Ej:(n2w j:word 64)=n2w jn).
{ unfold Ya in Index,Index0;rewrite Index in Index0.
apply(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>n2w 0 end))in Index0;exact(eq_sym Index0). }
pose proof(w2n_lt raw)as SmallRaw.
assert(TxP:w2n rdata+8*rcap<=w2n tx)by(apply Vtx;right;left;auto).
pose proof(BloomTx.Yll5 O1 item bs bo arr tx log msg fence first be0 rcs skey fee j jn raw rdata stable sdata rn0 rcap sn0 scap packet del caller Ej ltac:(lia)Stor1)as Stor2.
assert(Older2:forall b len,YiZ bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx)
by(intros b len I;apply Older;rewrite(BloomTx.YgFr bo rcs j jn raw rdata stable sdata rcap scap Ej);exact I).
assert(OwnO:YZ caller bs tx msg fence first(fun p l=>p=packet /\l=96)).
{ refine(Yg0b caller bs tx msg fence first X _ RtX _);intros b len(->&->);split;[lia|].
exists packet,(w2n stop-w2n packet);split;[exact Res|split;[exact(N.le_refl _)|lia]]. }
assert(rn0=rn).
{ rewrite Vr2 in Wr2;assert(E:(n2w rn:word 64)=n2w rn0)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in *;lia);congruence. }
subst rn0.
destruct Inputs as(o&Oo&_&Sponge&Logs).
assert(o=packet)by(unfold Ya in Oo,OutC;rewrite OutC in Oo;now injection Oo);subst o.
exact(YkWG O1 ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller cut u hc D M0 Base Root U P Run Time Frame Ends Hc0 World Lay1 Stor2 Pk1 Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd StorageCost RowsC
ltac:(right;left;left;right;left;auto)LogRd KeyRd(fun en Re=>Logs Logic.I en Re)
(fun Z=>NoTable(eq_trans DelC(f_equal Word Z)))(fun Nz=>Table(fun Eq=>Nz ltac:(rewrite DelC in Eq;now injection Eq)))).
Qed.
End StableTx.
Module StableRows.
Import Q3d Q2c QYS QYJ QUD Qaf7 QLg Q7e QaqZ Qasn QZu Qar9 QZl Q0S Qei QKU Qcq Qd8 Qct QeZ ProtectedGlobal Qfa.
Import QbO QcS Qef QdR Qat QcN Qgy Qaw Qd5 QLR QaC QaP Qh3 Qi5 QiE Qls Qd0 Qjd Qa0 QKt QeH Qdf.
Import Q0e Qb0 Qcw Qdc QX3 QazP Qaxd QazO QaAW QaQa QaBc QaoG QaB6 QasE QaqD QaCT QawV Qaso QpX QbUC Qauw Q0y.
Import Qch Qiw Qabu Qabl Q9H Qbz Q6y ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qacx Qadq Qabm QafH QadY QafU QafI Qafn Qag3 Qag4 Qahx Qaga.
Import Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY QaY Qapw Q6S Qai5 QavD QfB QaOi QaOR QaPA QSb Qauc.
Import QaDD QasD Qaid QarZ QRj Qaaa Qag2 Qar0 QWs QKM QhO QNu Qye QOs Qyo QOd QJp Qax QaZ Qahh QWD QU8.
Import QT5 QWq QKL QUF QSF QW5 Qbb QXs QPO Q3V QqJ Q0u QajM Qait QaGJ Q7y Qaj5 Qant alist QT QU Qan.
Import Qad Qaq Qbu Qae Qaf alignment Ql7 Qtr Q92 Q6j QUG Qn2 QqZ Qr6 QsT QuY Qnw Qde QQa Q9u QT6 QSx.
Import Qxb Qbk QaU Qba Qah Qig Qaq0 QapP QgF Qdv QZ QTP Qaq1 QarA Qaqb QVe QamB QalA QMR Qaa Base Classical.
Import words lemmas finite_map extra string mlstring asm Lia Ast HostMemory SourceSemantics Parameters panLang panSem panProps QG QN Qai QQ QY QaM Qb2.
Import Qb7 Qam Qa8 Qbt QJ Qac QCA QagS QG8 Q1A Qafb QtG Qaj Qab Qaiu QaoH QNC QRA QXx Qk1 Qvq QfG.
Import Q1y Qzn QDN Qat2 QSa Qafo Qago Qaiv QabD Q6J QabR Qab9 Qahy QKB QCn Qtb Qt8 QxB QxS QLL Qly QKP.
Import Qn7 Qahz Qaig QaFb QaHL QavF QaNH QbEH QcdM Qbkw Qari QbLA Qako Qasp Qans QcG QI5 QaOk QaUS Qcd9 Qddm QcPL.
Import QbsP LedgerPush StableLoop Qddn Qddo StableTx Qbvk Qddl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition block_rows(raw stable:word 64)(s:S):=exists hp d n c d2 n2 c2,
Yo s hp /\w2n hp<=w2n Yy /\
YfF s raw d n c /\0<c /\n<=c /\w2n raw+24<=w2n d /\w2n d+8*c<=w2n hp /\((n=0 \/aligned 3 d) /\funded raw hp n c 0) /\YbZX(Ya8V hp)s d n /\
YfF s stable d2 n2 c2 /\w2n stable+24<=w2n d2 /\w2n d2+8*c2<=w2n hp /\YS d(8*c)d2(8*c2) /\StableArray.tracked stable hp c2.
Lemma YibG(a b0:N):(n2w a:word 64)=n2w b0 ->8*a<=w2n Yy ->8*b0<=w2n Yy ->a=b0.
Proof. exact(BloomLoop.YfzS a b0). Qed.
Lemma Ye3l(hp top w:word 64):w2n hp<=w2n top ->Ya8V hp w ->Ya8V top w.
Proof. unfold Ya8V;lia. Qed.
Lemma YhLV raw stable(s t:S)hp top:Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yy ->
(forall a,w2n raw<=w2n a \/w2n stable<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->block_rows raw stable s ->block_rows raw stable t.
Proof.
intros H T Span Keep(h0&d&n&c&d2&n2&c2&H0&_&(A1&A2&A3)&Pos&Fit&Hd&Ed&Al&Good&(B1&B2&B3)&Hd2&Ed2&Apart&Budget).
assert(h0=hp)by(unfold Yo in H,H0;rewrite H in H0;now injection H0);subst h0.
pose proof(w2n_lt hp)as Small.
exists top,d,n,c,d2,n2,c2.
assert(K:forall(l:word 64)o,w2n raw<=w2n l \/w2n stable<=w2n l ->w2n l+o+8<=w2n hp ->memory t(l+n2w o)%w=memory s(l+n2w o)%w).
{ intros l o L E;assert(Eo:w2n(l+n2w o)%w=w2n l+o)by(apply Yq;lia).
apply Keep;rewrite Eo;[destruct L;[left|right];lia|lia]. }
split;[exact T|split;[exact(proj2 Span)|split;[|split;[exact Pos|split;[exact Fit|split;[exact Hd|split;[lia|split;[split;[exact(proj1 Al)|exact(advance _ _ _ _ _ _ _(proj1 Span)(proj2 Al)(N.le_0_l _))]|split;[|split;[|split;[exact Hd2|split;[lia|exact(conj Apart(StableArray.raise_bound _ _ _ _ Budget(proj1 Span)))]]]]]]]]]]]].
- unfold YfF,Yj in *;rewrite !K by(first[left;exact(N.le_refl _)|lia]);auto.
- intros i I;destruct(Good i I)as(w&Hw&Bw);exists w;split;[|exact(Ye3l hp top w(proj1 Span)Bw)].
unfold Yj in *;rewrite K by(first[left;lia|lia]);exact Hw.
- unfold YfF,Yj in *;rewrite !K by(first[right;exact(N.le_refl _)|lia]);auto.
Qed.
Theorem YkWR input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymr start bo pl bs cell ->reached QG.entry_call start YaW first ->
YbO first bo arr pl rows n bs cell ->
Yj first bo 40=Word raw ->Yj first bo 72=Word stable ->Yj first bo 32=Word rcs ->
reached QG.entry_call start Yar en ->
evaluate(Yar,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
count_state start en bo arr pl rows n bs cell ->
YCR start bo arr pl rows n bs cell raw stable rcs en ->
YaSk en fin rv lower site ls mid val caller z u mark ->
Yha0 start lower en caller u fin bo arr pl rows n bs cell raw stable rcs ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->
Yemt start low ->message_rows start low ->YcY6 start low ->YeBb start(low+13) ->
(forall caller,reached QG.entry_call start Yex caller ->Ycx4 caller(fun _=>True)) ->
block_rows raw stable en ->block_rows raw stable fin.
Proof.
intros D start lower U P Places Rb Cat Raw St Cell Root Tx Cut State StateE Path Lists Ends Kept Rows0 None0 Returned Callers RowsE.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Path as(_&Seen&Enter&Body&_&Name&Visit&_).
pose proof(Yn _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
destruct Lists as(tx&rdata&rn&rcap&sdata&sn&scap&log1&buf&dir1&floor1&msg1&fence1&first1&packet1&stop1&owns1&held&rdata1&rn1&rcap1&sdata1&sn1&scap1&cut&top &
Pt&(RCap&SCap)&VecE&World&(LogBo&Heads0&BoArr&ArrTx&KeyBo&HRaw&Front)&Vtx&Run&Frame&Tc&New&PtF&Lim&Rise&DataF).
destruct New as(topU&PU&_&_&((R1&R2&R3)&RPos&RSz&RHd&REd&RCapU)&((S1&S2&S3)&SPos&SSz&SHd&SEd&_)).
pose proof(Rise topU PU)as RiseU.
pose proof(proj1 World)as ReadyC.
set(V1:=Yi3 raw rdata1 rcap1 stable sdata1 scap1)in *.
assert(HdRS:w2n raw+24<=w2n rdata /\w2n rdata+8*rcap<=w2n tx /\w2n sdata+8*scap<=w2n tx).
{ pose proof(Vtx rdata(8*rcap)(or_intror(or_introl(conj eq_refl eq_refl))));pose proof(Vtx sdata(8*scap)(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));destruct VecE as(?&_&_&_&(_&_&_&?&_)&_);auto. }
destruct HdRS as(HdR&EdR&EdS).
pose proof(Yn _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))
by(eapply reached_child;[exact RSite|eapply bound_run;exact Enter]).
destruct(YCf _ _ _(YN _ _(proj1 M)_ _ Msg)Body)as(packet&Ev&_);subst val.
pose proof(Ends _ _ _ _ Msg Body)as Tmid.
assert(EndsL:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t)
by(intros p s r t A1 A2;pose proof(Ends p s r t A1 A2);unfold lower;lia).
pose proof Visit as Visit1;rewrite Name in Visit1.
pose proof Cont as Cont1;rewrite Name in Cont1.
destruct(Returned first en site mid ls packet bo arr pl rows n bs cell raw stable rcs Places Rb Cat Raw St Cell Root State
(Ya55 _ _ _ _ _ _ _ _ _ _ _ _ StateE)Seen Enter Body Visit1 ltac:(lia))
as(tx3&log3&buf3&dir3&floor3&msg3&fence3&first3&stop3&j3&rd3&sd3&rc3&sc3&Inputs).
rewrite<-Name in Inputs.
destruct Inputs as((_&_&Own3&_&_&Warm3)&_&_&_&_&_&Arch3&_&_&Pt3&_&_&_&Lg3&_ &
_&_&_&_&_&_&_&_&_&_&Room3&Size3).
assert(tx3=tx)by(unfold Yo in Pt,Pt3;rewrite Pt in Pt3;now injection Pt3);subst tx3.
pose proof World as(_&_&_&_&(Jc&_)&_).
assert(log3=log1).
{ rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(YN _ _(proj1 M)_ _ Root)
(eq_refl:keeps_key(strlit "journal")Ydm Yar=true)Visit)),Lg3 in Jc;now injection Jc. }
subst log3.
destruct RowsE as(he&d&nn&cc&d2&n2&c2&He&LimE&WR&PosR&FitR&HdR0&EdR0&AlR&GoodE&WS&HdS0&EdS0&ApartE&StorageCost).
assert(he=tx)by(unfold Yo in He,Pt;rewrite Pt in He;now injection He);subst he.
pose proof VecE as(hE&_&(_&SlE40)&(_&SlE72)&(VWr&_&FRn&_&(EdR1&_))&(VWs&_&_&_&(EdS1&_))).
destruct(BloomLoop.YbmO en raw d nn cc rdata rn rcap WR VWr ltac:(lia)ltac:(lia))as(->&->).
destruct(BloomLoop.YbmO en stable d2 n2 c2 sdata sn scap WS VWs ltac:(lia)ltac:(lia))as(->&->).
assert(nn=rn).
{ destruct WR as(_&Q1&_);destruct VWr as(_&Q2&_);unfold Yj in Q1,Q2;rewrite Q1 in Q2.
apply(f_equal(fun o:word_lab 64=>match o with Word w=>w end))in Q2.
exact(YibG nn rn Q2 ltac:(lia)ltac:(lia)). }
subst nn.
pose proof State as(((CatEn&_)&_)&_).
pose proof CatEn as(_&(idx9&h9&key9&log9&bs9&tab9&_&_&_&_&_&_&_&_&Fields9&_)&_).
assert(BoSite:FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _(YN _ _(proj1 M)_ _ Root)
(eq_refl:keeps_key(strlit "bo")YnH Yar=true)Seen));exact(proj1 Fields9). }
destruct(Kept site ls mid packet en first bo raw rdata rn rcap stable sdata sn scap rcs RSite Enter Body ltac:(lia)Cont1 Root Seen Rb BoSite Cell SlE40 SlE72 VWr VWs ltac:(lia)ltac:(lia))
as(SameM&jn&Ix&RowRaw&BoRcs).
pose proof ReadyC as(_&hC&LimC&(HcC&_)&_&RcsC).
pose proof Own3 as(ho&_&_&_&Ho&_&_&_&TxF3&FM3&MF3&FH3&_).
assert(ho=hC)by(unfold Yo in Ho,HcC;rewrite Ho in HcC;now injection HcC);subst ho.
assert(MemC:forall a,memory caller a=memory mid a)by(intro a;rewrite Name;reflexivity).
assert(GoodC:YbZX(Ya8V hC)caller rdata rn).
{ intros i I;destruct(GoodE i I)as(w&Hw&Bw);exists w;split;[|refine(Ye3l tx hC w _ Bw);lia].
unfold Yj in *;rewrite MemC,(SameM rdata(8*rcap)(rdata+n2w(8*i))%w).
- exact Hw.
- right;left;split;reflexivity.
- pose proof(w2n_lt tx);unfold YA;rewrite Yq by lia;lia. }
assert(OutC:Ya caller(strlit "out")packet).
{ rewrite Name;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]. }
assert(IxC:Ya caller(strlit "index")(n2w jn)).
{ rewrite Name;unfold Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;discriminate|exact Ix]. }
assert(NoT:Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)).
{ unfold Yj;rewrite !MemC;exact(None0 site ls mid packet RSite Enter Body ltac:(lia)). }
assert(Tab:Yj caller packet 24<>Word(n2w 0) ->Yb9k caller packet).
{ rewrite Name;intro Nz;exact(Rows0 site ls mid packet RSite Enter Body ltac:(lia)Nz). }
assert(Avoid:Ybbo(fun _ _=>False)(fun _=>False)bo rcs j3 raw rd3 stable sd3 rc3 sc3).
{ intros b len[[]|(q&[]&_)]. }
assert(RowsU:rows_state(Ya8V hC)u raw stable).
{ refine(YkWs input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log1 buf3 msg3 fence3 first3 _ _ cell raw rdata rn rcap stable sdata sn scap rcs
log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _ packet stop3 jn hC
D Cont U P Run ltac:(lia)Frame EndsL HcC OutC(Arch3 _ _ Avoid)Warm3 World RCap SCap Heads0 Vtx BoArr ArrTx Own3
(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)IxC RcsC BoRcs RowRaw Front ltac:(lia)ltac:(lia)ApartE AlR StorageCost GoodC(Callers caller Cont)NoT Tab). }
destruct RowsU as((hU&dU&nU&cU&HU&_&LU&WU&PU0&FU&HdU&EdU&AlU&GoodU)&ApartU).
assert(hU=topU)by(unfold Yo in HU,PU;rewrite HU in PU;now injection PU);subst hU.
destruct(BloomLoop.YbmO u raw dU nU cU rdata1 rn1 rcap1 WU(conj R1(conj R2 R3))ltac:(lia)ltac:(lia))as(->&->).
pose proof(YdoP caller cut u(proj1 Mc)Run Frame hC topU HcC LimC PU)as RiseP.
assert(KF:forall(l:word 64)len o,V1 l len ->o+8<=len ->w2n l+len<=w2n topU ->memory fin(l+n2w o)%w=memory u(l+n2w o)%w).
{ intros l len o J O1 O2;pose proof(w2n_lt topU);apply(DataF l len _ J);unfold YA;rewrite Yq by lia;lia. }
exists top,rdata1,nU,rcap1,sdata1,sn1,scap1.
split;[exact PtF|split;[exact Lim|split;[|split;[exact PU0|split;[exact FU|split;[exact HdU|split;[lia|split;[split;[exact(proj1 AlU)|exact(advance _ _ _ _ _ _ _ RiseU(proj2 AlU)(N.le_0_l _))]|split;[|split;[|split;[exact SHd|split;[lia|]]]]]]]]]]]].
- destruct WU as(Q1&Q2&Q3);unfold YfF,Yj in *.
rewrite(KF raw 24 0),(KF raw 24 8),(KF raw 24 16)by(first[left;split;reflexivity|lia]);auto.
- intros i I;destruct(GoodU i I)as(w&Hw&Bw);exists w;split;[|refine(Ye3l hC top w _ Bw);lia].
unfold Yj in *;rewrite(KF rdata1(8*rcap1)(8*i))by(first[right;left;split;reflexivity|lia]);exact Hw.
- unfold YfF,Yj in *;rewrite(KF stable 24 0),(KF stable 24 8),(KF stable 24 16)by(first[right;right;left;split;reflexivity|lia]);auto.
- destruct(ApartU rdata1 rn1 rcap1 sdata1 sn1 scap1(conj R1(conj R2 R3))(conj S1(conj S2 S3))ltac:(lia)ltac:(lia))as(SepU&BudgetU).
  exact(conj SepU(StableArray.raise_bound _ _ _ _ (BudgetU topU PU)RiseU)).
Qed.
End StableRows.
Module StableExit.
Import Qan QY.
Import QaH Qay Qaw Qct Qa5 QaZ Qcw Qb0 Q49 Qc2 QYs QfT Qi5 QA5 Qt2 QcQ Qap Qft QaDF Qa8d QaZT Qa8c.
Import QaC Qat QcG QeZ Qana QaP QlA Qbe Qyb Qd1 Qbw QaS2 Qaq7 Qei Qs1 QbK ProtectedGlobal Qa9r QDI Qarn QaYd Qdj.
Import Qcs Q0y Qch Qabu Qabl Q9H Qax Qbz Q6y ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qacx Qadq Qabm QafH QadY QafU QafI Qafn Qag3 Qag4.
Import Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Q6S Qapw Qai5 QavD Q7y QPG QRG QawW QbBc QaUS QbcB.
Import Qa1t Qb6i Qddj Qcd9 Qb0c alist QT QU Qbu Qae Qaf alignment Ql7 Qtr Q92 Q6j QI5 QUG Qn2 QqZ Qr6 QsT.
Import QuY Qnw Qde QQa Q9u QT6 QSx Qxb Qbk QaU Qah Qig Qaq0 QapP QgF QTP Qaq1 QarA Qaqb QVe QamB QalA.
Import QMR Qcx Qaa Base Classical words lemmas finite_map extra string mlstring asm Lia Ast HostMemory SourceSemantics panLang panSem panProps QG QN Qai.
Import QQ QaM Qb2 Qec Qam Qa8 QJ Qac QCA QagS QG8 Q1A Qafb QtG Qau Qaj Qaiu QaoH QNC QRA QXx Qk1.
Import QfG Q1y Qzn QDN Qat2 QSa Qago Qaiv QabD Qari Q6J QabR Qahy QKB QCn Qtb Qt8 QxB QxS Qako QLL Qly.
Import QKP Qn7 Qms QRw QaKV QaIx QaKW Qafo Qab9 QaMv QayF QmW Qdv QaL8 QaOl QX6 Qad9 Qajl Qawf QaL7 QaOm QaL9.
Import QaOo QavF QaM9 Qaz9 Qwr Qazw QaBs QbEz QCB QjQ QaBL QaNH QaLA Qasp Qahz QcyU QdC QcB Qgi QC8 Qbvk StableTx.
Import Qddl StableRows Qddn Qddo Qddm QcPL QbsP QcnG QbiU Qddq Qddr QdR4 QaUe Qa84 Qczo QJV Qgl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YcrX(start:S)(lower:N):=
forall b last,reached QG.entry_call start YaW b ->reached YaW b Ygg last ->lower<=clock last ->
exists bo arr pl rows n bs c raw stable rcs nib cap,
YaFR start bo arr pl rows n bs c raw stable rcs /\
Ya last(strlit "pl")pl /\
FLOOKUP(globals last)YaD=Some(ValWord nib) /\FLOOKUP(globals(YcA start))YaD=Some(ValWord nib) /\
w2n nib+64<=w2n c /\w2n nib+64<=w2n pl /\
QaMx.Yai8 start last bo arr pl rows n bs c /\
YCR start bo arr pl rows n bs c raw stable rcs last /\
Qbhh.Yacd last bo arr /\Yj last stable 16=Word(n2w cap) /\cap<=8388608.
Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>YlS d s0 k ->YcrX(set_clock k s0)(1+1)).
Lemma fresh_rows bo arr raw stable(t:S):YbrS bo arr raw stable t ->block_rows raw stable t.
Proof.
intros(rdata&sdata&(hp&H&_&_&(WR&_&_&HdR&(EdR&Lim))&(WS&_&_&HdS&(EdS&_)))&Ra&As).
exists hp,rdata,0,16,sdata,0,16.
split;[exact H|split;[exact Lim|split;[exact WR|split;[lia|split;[lia|split;[exact HdR|split;[exact EdR|split;[split;[left;reflexivity|unfold LedgerPush.funded;lia]|split;[|split;[exact WS|split;[exact HdS|split;[exact EdS|]]]]]]]]]]]].
- intros i I;exfalso;lia.
- split;[left;lia|exists 128;split;[exact HeapBloom.initial_array|lia]].
Qed.
Definition rows_ready(start:S)(low:N):=
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) /\
Yemt start low /\message_rows start low /\YcY6 start low /\YeBb start(low+13) /\
(forall caller,reached QG.entry_call start Yex caller ->Ycx4 caller(fun _=>True)).
Theorem YkWw input ctxt s0 k high bo arr pl rows n bs c raw stable rcs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->YhD start(high+1) ->Ygd start(high+1) ->
Y7q start(high+1) ->YanX start(high+1) ->rows_ready start high ->
YaFR start bo arr pl rows n bs c raw stable rcs ->
YbJI start(high+1)bo arr pl rows n bs c raw stable rcs(block_rows raw stable).
Proof.
intros D start U P Seeds Prior Txs Scans Writes(Ends&Kept&Rows0&None0&Returned&Callers) (Places&first&Rb&Cat&Praw&Pstable&Prcs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
destruct(YcH _ _ _ U P)as(U1&P1).
pose proof Places as(b0&_&_&_&_&_&_&_&KeyLo&BoLo).
assert(Tplaces:YNB start bo arr pl rows n bs c)by exact(conj Places(ex_intro _ first(conj Rb Cat))).
split;[|split].
- intros s t hp top _ H T Span _ _ _ Keep _ Vs Rs.
destruct(Yb7Z start bo arr pl rows n bs c raw stable rcs BoLo KeyLo s Vs)as(_&_&_&_&BsLow&_).
destruct Vs as(_&((rdata&rn&rcap&sdata&sn&scap&_&_&(_&h9&_&(_&_&_&_&_&_&_&_&(Hi&_)&_)&_))&_)).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
pose proof(Hi stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))as StHi.
refine(YhLV raw stable s t hp top H T Span _ Rs).
intros a La Ea;apply Keep;[destruct La;lia|exact Ea|right;destruct La;lia].
- intros h t Rh Run Rt Tt _.
exact(fresh_rows bo arr raw stable t(YhkJ input ctxt s0 k high D U P Seeds bo arr pl rows n bs c raw stable rcs first h t Places Rb Cat Praw Pstable Prcs Rh Run Rt Tt)).
- intros u v rv Ru Run Tv(Cu&Lu)Ys(Cv&_).
destruct(Yczz start u v(high+1)rv M Ru Run Tv)as(site&ls&mid&val&caller&z&w&mark&la&Path&ToAfter&After&Same).
refine(YkWR input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark
D U1 P1 Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Lu Path _ Ends Kept Rows0 None0 Returned Callers Ys).
refine(YlA2 input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark la
D U1 P1(fun hi Hi=>Seeds hi ltac:(lia))Prior _ Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Cv Lu Path ToAfter After Same _ _).
+ intros bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 T1 C1;exact(Txs bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 ltac:(lia)C1).
+ exact(Scans bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(Ya55 _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
+ exact(Writes bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(Ya55 _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
Qed.
Theorem YiF2 input ctxt s0 k low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ypg start ->YOA start ->low+17<=clock start ->
YC QG.entry_call start(low+1) ->YB QG.entry_call start(low+1) ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+17<=clock t) ->YcrX start(low+1+1).
Proof.
intros D start Meter Runs Time U P Ends.
destruct(YcH _ _ _ U P)as(U1&P1).
destruct(proj2 Meter low U P)as((_&Facts)&_);destruct(Facts ltac:(lia))as((Seeds&(_&_&Rest&_)&_)&_).
destruct(Runs low ltac:(lia)U P)as(Txs&Count).
pose proof(Ya9c input ctxt s0 k(low+1)D U P Count)as Scans.
pose proof(writes_from_count input ctxt s0 k(low+1)D U P Count)as Writes.
assert(Ready:rows_ready start(low+1)).
{ assert(High:low+1+16<=clock start)by lia.
apply(BloomExit.YkWN input ctxt s0 k(low+1)D Meter Runs High U1 P1).
intros p s r t A E;pose proof(Ends p s r t A E);lia. }
intros b last Rb Rl Tl.
destruct(YiF1 input ctxt s0 k(low+1)(fun _ _ _ _ _ _ _ raw stable _=>block_rows raw stable)D U P Seeds Rest Txs Scans Writes
(fun bo arr pl rows n bs c raw stable rcs At=>YkWw input ctxt s0 k(low+1)bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Scans Writes Ready At)
b last Rb Rl Tl)
as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&At&Pl&N1&N2&N3&N4&Reads&Loop&Apart&Rows).
pose proof Loop as((rdata&rn&rcap&sdata&sn&scap&_&_&Rdy)&_).
destruct Rdy as(_&h9&_&(_&_&_&_&_&_&_&_&(Hi&_)&_)&_).
pose proof(Hi stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))as StHi.
pose proof(proj1 At)as Places;destruct Places as(b0&_&_&_&_&Sp&Cb&_&_&BoLo).
destruct Rows as(hp&d&nr&cr&d2&ns&cs&_&Lim&_&_&_&_&_&_&_&(_&_&Slot)&_&_&_&(q&Back&Used)).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib,cs.
assert(Small:cs<=8388608).
{ apply(HeapBloom.vector_limit cs cs q Back);[|lia].
  change(w2n Yy)with 2952790016 in Lim;change(w2n YF)with 2701132496 in *;lia. }
exact(conj At(conj Pl(conj N1(conj N2(conj N3(conj N4(conj Reads(conj Loop(conj Apart(conj Slot Small)))))))))).
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem YcMI:covered_exit_facts_late 17.
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh Yf7))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U&P).
destruct(YcH _ _ _ U P)as(U1&P1).
assert(E:forall p s r t,reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->0+17<=clock t)
by(intros p s r t A Q;exact(Ya5H 17 s0 k p s r t Late A Q)).
assert(Time:0+17<=clock(set_clock k s0)).
{ destruct Late as(res&t&Run&_&Bound);pose proof(evaluate_clock _ _ _ _ Run);lia. }
exact(YiF2 input ctxt s0 k 0 D Meter Runs Time U1 P1 E).
Qed.
End Facts.
End StableExit.

(* Transport the stable capacity at offset 16 across the withdrawal writes. *)
Module StableRequests.
Import Base Classical words alignment lemmas finite_map extra string mlstring asm
 panLang panSem panProps SourceSemantics Ast HostMemory Parameters.
Import QN QT QQ QJ QG Qaa Qaj Qau QU Qdt QY Qgl QmQ Qgi QhM QkJ QC8 Q0y Qcw QZ
 Qahz QLL Qk1 QaMx QaUe QrZ Qb0 QddC Qb7 Qdj QmL Qbhh QaKX QO1 QbSc Qcx QcP4
 Qa3 QdC QcB Qb0C QzD Qa7O Qczo QdSA QaLA Qa3C.
Import QaNH QTe QaTI Qcs Qaig Qji QaN Qb2 QbM QaMN Qec Qaxe Qab.
Import Qaq Qai Qad Qae Qan.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yi.
Theorem loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs cell raw stable rcs nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->YcFK start(high+1) ->
YaFR start bo arr pl rows n bs cell raw stable rcs ->
reached QG.entry_call start YaW b ->reached YaW b Ygg last ->
Ya last(strlit "pl")pl ->
FLOOKUP(globals last)YaD=Some(ValWord nib) ->FLOOKUP(globals(YcA start))YaD=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n nib+64<=w2n pl ->
Yai8 start last bo arr pl rows n bs cell ->
YCR start bo arr pl rows n bs cell raw stable rcs last ->Yacd last bo arr ->(exists cap,Yj last stable 16=panSem.Word(n2w cap) /\cap<=8388608) ->
lreach Ygg last QrZ.request_site e ->high+1<=clock e ->
exists bo0 st count,FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo0) /\ Yj e bo0 72=panSem.Word st /\ Yj e st 8=panSem.Word(n2w count) /\ count<=8388608.
Proof.
intros D start U0 P0 Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart (cap & AtLast & Cap) Way Cut.
pose proof VecAt as(Places & _).
pose proof Places as(b1 & _ & _ & _ & _ & Sw & Low & SpPl & KeyLo & BoLo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(Yn _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
rewrite tail_shape in Way,At,Tail.
destruct(past_leaf YUc _ _ _ ltac:(vm_cast_no_check(eq_refl true))ltac:(discriminate)Way)as(s1 & E1 & W1).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_cast_no_check(eq_refl true))ltac:(discriminate)W1)as(s2 & E2 & W2).
destruct(past_leaf YiW _ _ _ ltac:(vm_cast_no_check(eq_refl true))ltac:(discriminate)W2)as(s3 & E3 & W3).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_cast_no_check(eq_refl true))ltac:(discriminate)W3)as(s4 & E4 & W4).
assert(Id:e=s4)by exact(Ya59 QrZ.request_site s4 e ltac:(intros;discriminate)W4);subst e.
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;injection E2 as <-.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;injection E4 as <-.
assert(T1:reached YaW b(Seq panLang.Skip(Seq YiW(Seq panLang.Skip(Seq YF0 Yz8))))s1)
by(eapply reached_child;[exact Tail|apply seq_right_run;exact E1]).
assert(T2:reached YaW b(Seq YiW(Seq panLang.Skip(Seq YF0 Yz8)))s1)
by(eapply reached_child;[exact T1|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T3:reached YaW b(Seq panLang.Skip(Seq YF0 Yz8))s3)
by(eapply reached_child;[exact T2|apply seq_right_run;exact E3]).
assert(T4:reached YaW b(Seq YF0 Yz8)s3)
by(eapply reached_child;[exact T3|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(M1:mapped s1)by exact(YP _ _ _ _ E1 Ml).
assert(M3:mapped s3)by exact(YP _ _ _ _ E3 M1).

pose proof(YejW start bo arr pl rows n bs cell BoLo KeyLo last s1 Ml E1 Count)as Count1.
assert(Pl1:Ya s1(strlit "pl")pl)by(unfold Ya in *;exact(eq_trans(YeV(strlit "pl")(YUc,last)eq_refl _ _ E1(or_introl eq_refl))Pl)).
assert(G1:exists v,s1=set_global(strlit "bal_index")v last).
{ change YUc with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in E1.
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;destruct(eval last(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in E1;[|discriminate E1].
destruct(is_valid_value _ _ _ _)in E1;[injection E1 as <-;exists v;reflexivity|discriminate E1]. }
destruct G1 as(v1 & G1).
assert(Keys1:forall key,List.In key(YaD::strlit "heap_ptr"::strlit "ws"::Yae true::Yhc) ->FLOOKUP(globals s1)key=FLOOKUP(globals last)key).
{ assert(No:~List.In(strlit "bal_index")(YaD::strlit "heap_ptr"::strlit "ws"::Yae true::Yhc))by(unfold Yhc;cbn[List.In];intuition discriminate).
intros key In;rewrite G1;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst key;contradiction|reflexivity]. }
pose proof(YaDF _ _ _ _ _ _ _ _ _(proj1 Count))as State0.
assert(Step1:YYU start bo arr pl rows n bs cell raw stable rcs last s1).
{ destruct(YcjB start bo arr pl rows n bs cell BoLo KeyLo last Count)as(hp & H & Lim & _).
refine(proj2(YbSh start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo last s1 hp hp Ml H _(conj(N.le_refl _)Lim)(fun A=>A)_ _ _ _ State0 Loop)).
- unfold Yo in *;rewrite(Keys1 _(or_intror(or_introl eq_refl)));exact H.
- rewrite G1;reflexivity.
- rewrite G1;reflexivity.
- intros a _ _ _;rewrite G1;reflexivity.
- intros key In;exact(Keys1 key(or_intror(or_intror In))). }
pose proof(eq_trans(Keys1 _(or_introl eq_refl))Nib)as Nib1.

assert(At3:reached QG.entry_call start YiW s1)
by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Rb T2)|apply seq_left_run]).
assert(ArrLo:w2n bs+80<=w2n arr).
{ pose proof(proj1(proj1 State0))as(_ & (i2 & h2 & k2 & l2 & o2 & t2 & _ & _ & _ & _ & _ & _ & _ & G2 & _) & _);lia. }
destruct(Ycdx start s1 bo arr pl rows n bs cell ArrLo(YaDF _ _ _ _ _ _ _ _ _(proj1 Count1)))as(_ & Cat48 & Cat56).
destruct(Yd5r input ctxt s0 k s1 s3(high+1)bo arr pl rows n bs cell nib D U P At3 E3 ltac:(lia)Pl1 Sw Low
Nib1 Nib0 NibC SpPl NibPl KeyLo Cat48 Cat56(proj1 Count1))as(Q3 & Z3 & _).
assert(Count3:Yai8 start s3 bo arr pl rows n bs cell)by exact(conj Q3(eq_trans Z3(proj2 Count1))).
pose proof(Withdraw bo arr pl rows n bs cell raw stable rcs nib s1 s3 VecAt At3 E3 ltac:(lia)Pl1 Nib1 Nib0 NibC NibPl Count1 Count3(proj1 Step1))as Step3.
pose proof(proj1(proj1 Step1))as V1.
destruct V1 as(rd1 & rn1 & rc1 & sd1 & sn1 & sc1 & _ & _ & Ready1).
pose proof(YaoC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready1)as Vec1.
assert(Stable16:Yj s3 stable 16=panSem.Word(n2w cap)).
{ unfold Yj;rewrite(proj2 Step3 stable 24 _).
  - rewrite G1;exact AtLast.
  - exists raw,rd1,rn1,rc1,stable,sd1,sn1,sc1;split;[exact Vec1|right;right;left;auto].
  - destruct Vec1 as(hp1 & _ & _ & _ & _ & _ & _ & _ & Hd & Ed & _).
    unfold YA;rewrite Yq by(pose proof(w2n_lt hp1);lia);lia. }
destruct(proj1(proj1 Step3))as(rd & rn & rc & sd & sn & sc & _ & _ & _ & hp & _ & V & _).
destruct V as(_ & Prior & _ & (_ & Slot) & _ & ((_ & Cnt & CapWord) & _ & Fits & _ & Upper & Limit) & _ & _ & (Loc & _) & _).
destruct Prior as(_ & (idx & h & key & log & bs1 & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _) & _) & _).
exists bo,stable,sn;split;[exact Bo|split;[exact Slot|split;[exact Cnt|]]].
rewrite Stable16 in CapWord;injection CapWord as Eq.
assert(sc=cap).
{ rewrite !N.mod_small in Eq;[lia|change(w2n Yy)with 2952790016 in *;change(dimword 64)with 18446744073709551616;lia|change(w2n Yy)with 2952790016 in *;change(dimword 64)with 18446744073709551616;lia]. }
lia.
Qed.
Definition Ykzc(s:S) :=exists e bo st n,
reached QrZ.request_site e YPJ s /\ mapped e /\
FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\ Yj e bo 72=panSem.Word st /\ Yj e st 8=panSem.Word(n2w n) /\ n<=8388608.
Lemma Ykzd:covered_starts(fun _ _ s0 k=>YlS 17 s0 k ->
forall s r t,reached QG.entry_call(set_clock k s0)YPJ s ->
evaluate(YPJ,s)=(r,t) -> Ykzc s).
Proof.
pose proof(StableExit.YcMI QhM.Ydh QkJ.Yf7)as Exits.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ YaIa(YaI _ _ Yf7 Exits)))).
intros input ctxt s0 k(D & (Funds & Output & Next & Steps & Writers & Arrays & Withdrawals & Layout) & (Meter & _) & Exit)Late s r t As E.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in *.
assert(Roots:YaEJ start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n & Pot & _);exists n;exact Pot).
pose proof(YaZZ input ctxt s0 k D Roots Next)as Records.
destruct(Ya1C input ctxt s0 k D Output Layout Records)as(Sites & Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Yajx start).
{ apply(Ya31 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(Ycfp input ctxt s0 k D Sites Entries)as Inputs.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH QG.entry_call start 0 U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _);destruct(Inside(N.le_0_l _))as((Seeds & _) & _).
destruct(YkyQ start s M As)as(b & last & e & Rb & Tail & Way & Rest).
assert(Ce:1+1<=clock e).
{ pose proof(Ya5H 17 s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(YaH _ _ _ _ Rest)as Z;lia. }
assert(Cl:1+1<=clock last)by(pose proof(YaH _ _ _ _(Yac _ _ _ _ Way));lia).
destruct(Exit Late b last Rb Tail Cl)as(bo & arr & pl & rows & n & bs & cell & raw & stable & rcs & nib & cap & V & Pl & Nib & N0 & Nc & Np & C & L & A & V16 & Small).
destruct(loop_tail_to_requests input ctxt s0 k 1 b last e bo arr pl rows n bs cell raw stable rcs nib D U1 P1 Seeds(Yde3 input ctxt s0 k 1 D U1 P1)V Rb Tail Pl Nib N0 Nc Np C L A (ex_intro _ cap(conj V16 Small)) Way Ce)as(bo0 & st & cnt & Props).
exists e,bo0,st,cnt;split;[exact Rest|split;[|exact Props]].
exact(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Rb)Tail) (Yac _ _ _ _ Way)).
Qed.
End StableRequests.

Module StableReceipt.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.
Import QRB Qb3 Qay.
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
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3 Qiz Qsx Qi2 QoY.
Import Qyy QE5 QAL QbBt Qa3C QaOT Qa7I Qaxk Qboq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QcP6 QcP7 QbLZ Qb6.
Import QddE QdSH.
Import QcP5.

Definition receipt_extra:N:=Eval vm_compute in(100+log_extra)+(4+(100+log_extra))*8388608+(YbHy*37+Yc5T).
Theorem limited_receipt {F}(s t:state 64 F)n i r h:n<=8388608 ->Ybdu n s i ->
mapped s ->evaluate(YPJ,s)=(r,t) ->r<>Some TimeOut ->
source_work YI YPJ s=Some h ->h<=4+receipt_extra.
Proof.
intros Small Cur M E good W.
set(cost:=YI(While Ybxa YTF)).
set(fuel:=fun(st:state 64 F)j=>(cost+(100+log_extra))*(n-j)+balance st).
assert(bound:h<=cost+(100+log_extra)+fuel s i).
{ refine(Ycbl YI Ybxa YTF(fun st k=>mapped st /\ exists j,Ybdu n st j /\ k=fuel st j) (100+log_extra)_(fuel s i)s r t(conj M(ex_intro _ i(conj Cur eq_refl)))E good h W).
intros st k v res u(Map & x & Ix & ->)G nz clk B nt j J.
pose proof(row_fee F(dec_clock st)res u j Map B nt J)as Last. change(balance(dec_clock st))with(balance st)in Last.
destruct res as[res|];[destruct res|];cbn[left]in Last;try solve[unfold fuel;rewrite N.add_0_r in Last;eapply N.le_trans;[exact Last|rewrite N.add_comm;apply N.add_le_mono_r,N.le_add_l]].
- pose proof(YhS(strlit "i")YTF 1 eq_refl(dec_clock st)_(proj1(proj2 Ix)))as Delta;rewrite B in Delta;contradiction.
- pose proof(YeXE st u n x v _ ltac:(lia) Ix G nz B ltac:(auto))as Next;
pose proof(proj1 Next)as Lt;assert(Pos:0<cost)by(change(0<4);lia);
assert(L0:(cost+(100+log_extra))*(n-(x+1)+1)=(cost+(100+log_extra))*(n-x))by(f_equal;lia);
rewrite N.mul_add_distr_l,N.mul_1_r in L0;
exists(fuel u(x+1));unfold fuel;fold cost;rewrite <-L0;split;[lia|split;[exact(conj(YP _ _ _ _ B Map)(ex_intro _(x+1)(conj Next eq_refl)))|lia]].
}
assert(C:potential(value_at s)<=37)by(unfold potential,YaMu;destruct(value_at s)as[[m]| |];lia).
pose proof(Yfn9(Ya3X s(strlit "dep")) (Ya3X s(strlit "dep_n")))as D.
unfold fuel,balance,money in bound;change cost with 4 in bound.
change receipt_extra with((100+log_extra)+(4+(100+log_extra))*8388608+(YbHy*37+Yc5T));unfold Yc5T;nia.
Qed.
End StableReceipt.

Module StableScan.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QPr Qp5 QmI QbJc Qb0 QaZ QaN Qai.
Import Qa3 QrZ QcP4 Qa3C QPx Qax.
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Qa7O.
Import QdSA QdSB QdSC Qb6Q Qgl QC8 QmQ QY.
Import StableRequests StableReceipt.
Theorem YicP:Yjj YPJ(4+StableReceipt.receipt_extra).
Proof.
refine(YcjK 17 _ _ _).
refine(Yb9 _ _ _ Ykzd).
intros input ctxt s0 k Sites Late s r t j At M E Nt W.
destruct(Sites Late s r t At E)as(e & bo & st & n & Path & Me & Bo & Slot & Count & Small).
destruct(YkyM e s Me Path)as(en & Run & G & Mem).
destruct(YikK n en s bo st ltac:(rewrite G;exact Bo)ltac:(unfold Yj;rewrite Mem;exact Slot)ltac:(unfold Yj;rewrite Mem;exact Count)ltac:(lia) Run)as(i & Cur).
exact(StableReceipt.limited_receipt s t n i r j Small Cur M E Nt W).
Qed.
End StableScan.

Module StableFees.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaC Qat QaP QaL QaF QZ Qad Qtc Qaf QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak.
Import QdR Qgt Qsj Qcq QkP QaT Qcu Qpw Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QiB QcA QfE Qf9.
Import Qcm Qn0 Qab QaJ Qf1 QaW Qfw QaKY QaMI.
Import QgV Qb3 Qac QhD QbG Qib Qag Qaa Qau QdC QcB Qai QaN.
Import Qcx Qwr QCB QvA QpJ QhO QKW QJP QLF QD0.
Import QGn QMc QKm QJV Q7g Qaca Q91.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT QaH Qay Qtt QN QT QQ QJ Qaj QeI.
Import QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv.
Import Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ Qyp.
Import QLY QMU QM1 Qa1 QwN Qxn Qtk QhZ QcS QNf Qdn.
Import QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam.
Import QkM Qqt QkE QsZ QjV Qgi Qgl QrN Qqf QhM Qaq2 QI6.
Import Qml Qb6.
Import string.
Import QUo QLl Qdt QG3 QbP QpT QPo QsE Q5z Q6B QD7 QDk.
Import QDB QbEK QbBr QvI QoY QXL QmQ QaDZ.
Import Qu1 QnN QaX Qae QcL Qaw QiJ Qh4 QaRr QnC QaKr Qyy QAL Qa3C Qb0t.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qa4S Qb6Q.
Local Opaque StableReceipt.receipt_extra Yl0 YPe.
Section Price.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis env:Ykr root start YPe.
Theorem requests_paid c t:Ycj root start YPJ(4+StableReceipt.receipt_extra) ->Ych C root start(Yh guestFn_process_checked_system_transaction)c ->YayX c=Some t ->
Ych C root start YaoM(200+StableReceipt.receipt_extra+t).
Proof.
intros Budget S Q.
pose proof(Ybi0 C _ _ _ root start(fun p n H=>YQU _ _ _ 2 env p n H)env(Yaki C root start _ _ _ _ _ _ YdmE(no_rate C root start)S)_ _ _ Q)as Tail.
pose proof(YFS C root start YPJ _ ltac:(vm_cast_no_check(eq_refl true))Budget)as Loop.
assert(Alloc:forall ps body rt,FLOOKUP Yi(strlit "alloc")=Some(ps,(body,rt)) ->Ych C root start body 84).
{ intros ps body rt D;rewrite QNp.alloc_decl in D;injection D as _ <- _;apply alloc_paid. }
refine(Y8r _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(YaPT _ _ _ _ _ _ _ _ _ _ Alloc
(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_seq _ _ _ _ _ _ _ Loop Tail))))))))_).
repeat match goal with |-context[YI ?p]=>let v:=eval vm_compute in(YI p)in change(YI p)with v end;lia.
Qed.
End Price.
End StableFees.

Module SystemPrice.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
Import QTu.
Import QLS.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q0K Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaSb QcL Qaw QdC Qax.
Import QdVu QcQn QbkB Qbmp Qa4S Qws Q5l QbEN Qa2v QaRr Qbmu Qbvo QOT QNZ.
Import Qded Qdef.
Import QbQ9.
Import QdVB.
Import Qcg QpJ QhO QiJ QbQS Qb6W QcA8 SystemMerge Qgl Qgi QhM QkJ.
(* The two additional coefficients are summed before the single
   application of SystemDebit.settle. *)
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (Yh7 YoU) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YOa(row_price[] (Yh7 YoU) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YI Y51+(merge_flat+0)+exit_fee).
Definition small_entry:=Eval vm_compute in 1+(YI YbG+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+merge_bytes.
Definition C_min:=QNZ.lean_rate+both_bytes.
Lemma fits_base:C_min<=98000000000000.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.

Local Abbreviation plain := (row_price[] (Yh7 YoU)low_rows).
Local Abbreviation system_quote :=
  (QbQS.surcharge small_entry plain (Yh7 YoU)(Ydb low_rows)Ysy).
Definition system_flat:N:=Eval vm_compute in match system_quote with Some n=>n|None=>0 end.
Lemma quote_ok:system_quote=Some system_flat.
Proof. vm_cast_no_check(eq_refl(Some system_flat)). Qed.
Local Opaque Yh7 YoU low_rows row_price QbQS.surcharge Ydb.
Lemma paid_at(start x:state 64 HostMemory.HostMemory)
 (G:List.Forall(Ycg QG.entry_call start)YoU)
 (Rx:reached QG.entry_call start Ysy x)
 (Paid:Yfq QNZ.lean_rate Ysy x(Ydb low_rows)) d
 (Builder:Ych QNZ.lean_rate Ysy x YaiT(low_builder+low_both*d))
 (Cheap:Ycj Ysy x merge_program(merge_flat+merge_bytes*d)):
 Ych QNZ.lean_rate Ysy x Ysy(system_flat+both_bytes*d).
Proof.
assert(Gl:List.Forall(Ycg Ysy x)YoU).
{ refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Ysy x YoU Gl)as E.
assert(Plain:forall p n,plain p=Some n ->Ych QNZ.lean_rate Ysy x p n).
{ intros p n;exact(Yatu QNZ.lean_rate Ysy x[] (Yh7 YoU)low_rows p n E(List.Forall_nil _)Paid). }
assert(Body:Ych QNZ.lean_rate Ysy x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ych QNZ.lean_rate Ysy x short_exit exit_fee).
{ exact(Yatu QNZ.lean_rate Ysy x[] (Yh7 YoU) []short_exit exit_fee E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ych QNZ.lean_rate Ysy x YbuC(small_exit+merge_bytes*d)).
{ eapply Y8r;[refine(paid_seq _ _ _ Y51 short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(merge_flat+merge_bytes*d)0).
+ intros ps body rt H;pose proof YaNq as D;rewrite H in D;injection D as ->.
exact(YFS QNZ.lean_rate Ysy x merge_program(merge_flat+merge_bytes*d)ltac:(vm_cast_no_check(eq_refl true))Cheap).
+ vm_cast_no_check(eq_refl true).
+ intros;discriminate.
- unfold small_exit,Y51;lia. }
eapply Y8r;[refine(paid_seq _ _ _ YbG YbuC _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+ intros ps body rt H;pose proof Ybp9 as D;rewrite H in D;injection D as ->;exact Builder.
+ vm_cast_no_check(eq_refl true).
+ intros;discriminate.
- change small_entry with(1+(YI YbG+(low_builder+0)+small_exit)).
unfold YbG,both_bytes;rewrite N.mul_add_distr_r;lia. }
exact(QbQS.surcharge_ok small_entry plain(Yh7 YoU)(Ydb low_rows)QNZ.lean_rate Ysy x(both_bytes*d)
 Plain E Paid Body Ysy system_flat quote_ok).
Qed.
Import QbEO Qb0z Qced.
Theorem system_paid C:C_min<=C ->YGj C Ysy system_flat.
Proof.
intro Le;refine(Yb9 _ _ _(YaI _ _(QdVu.low_lists(YaUP YaTe YaXD)QbEO.sharp_blob_price)
 (YaI _ _ SystemBuilder.low_heap_delta SystemMerge.Yfe0))).
intros input ctxt s0 k((L & Rows) & Build & Merge)x Rx M H.
assert(Fl:floor_ok Ysy=true)by(vm_cast_no_check(eq_refl true)).
refine(YPG C_min C x Ysy system_flat Le Fl M H _).
refine(SystemDebit.settle QNZ.lean_rate system_flat both_bytes x M H Fl _).
intros d A B D.
assert(Cheap:Ycj Ysy x merge_program(merge_flat+merge_bytes*d)).
{ intros s r t j At _;exact(Merge x s Rx At d D r t j). }
exact(paid_at _ _ L Rx(Rows x Rx)d(Build x Rx d A B)Cheap x(reached_root _ _)M H).
Qed.
Definition checked:=Eval vm_compute in match QcBc.YdmI system_flat with Some k=>k|None=>0 end.
Definition tail:=Eval vm_compute in match Qa4S.YayX checked with Some k=>k|None=>0 end.
Definition request_fee:=200+StableReceipt.receipt_extra+tail.
Lemma check_ok:QcBc.YdmI system_flat=Some checked.
Proof. vm_cast_no_check(eq_refl(Some checked)). Qed.
Lemma tail_ok:Qa4S.YayX checked=Some tail.
Proof. vm_cast_no_check(eq_refl(Some tail)). Qed.
Theorem request_paid C:C_min<=C ->YGj C QdgP.request_program request_fee.
Proof.
intro Le;refine(Yb9 _ _ _(YaI _ _(YaI _ _ QaKr.covered_table QcBc.Ykzs) (YaI _ _ (system_paid C Le) StableScan.YicP))).
intros input ctxt s0 k((Env & Recent) & Sys & Scan).
exact(StableFees.requests_paid C _ _ Env checked tail Scan
 (QcBc.checked_paid C _ _ Recent system_flat checked Sys check_ok)tail_ok).
Qed.
End SystemPrice.

(* Public phase and pool arguments, followed by numeric regression checks. *)
Module AccessSys.
Import Base Classical Ast QmQ Qgi Qgl QnC Qh4 QbkB QdgP.
Open Scope N_scope.
Definition access_list:=AccessListPrice.few_list_literal.
Definition phases:=replaced QdYO.YaHO AccessList access_list.
Theorem phases_ok:YHQ phases.
Proof. exact(YBZ _ _ _ (QdYO.Yf9F Qdhw.Ylus) AccessListPrice.access_list_few). Qed.
Definition receipt_extra:=StableReceipt.receipt_extra.
Definition C_min:=SystemPrice.C_min.
Definition system_flat:=SystemPrice.system_flat.
Definition request_fee:=SystemPrice.request_fee.
Theorem system_paid C:C_min<=C ->YGj C Ysy system_flat.
Proof. exact(SystemPrice.system_paid C). Qed.
Theorem request_paid C:C_min<=C ->YGj C request_program request_fee.
Proof. exact(SystemPrice.request_paid C). Qed.

Theorem system_at_base:YGj 98000000000000 Ysy system_flat.
Proof. exact(system_paid _ SystemPrice.fits_base). Qed.
Theorem request_at_base:YGj 98000000000000 request_program request_fee.
Proof. exact(request_paid _ SystemPrice.fits_base). Qed.

(* Regression checks keep the projections separate from the quote proofs. *)
Lemma scan_rate_value:QdVY.scan_rate=17967001350420.
Proof. vm_cast_no_check(eq_refl 17967001350420). Qed.
Lemma deposit_value:QbBt.YZh=12209.
Proof. vm_cast_no_check(eq_refl 12209). Qed.
Lemma original_merge:Qdef.YcDe=187076543053754288856.
Proof. vm_cast_no_check(eq_refl 187076543053754288856). Qed.
(* Cancelling the common terminal cost and one unfinished row
   isolates the fixed part and the two per-row prices. *)
Definition builder_gap:N:=348179482711755536468+
  2097152*(QcRp.scan_fee+QaRt.row_fixed).
Lemma builder_split:QdVB.low_system_literal=QcA8.low_builder+builder_gap.
Proof. vm_cast_no_check(eq_refl QdVB.low_system_literal). Qed.
Lemma original_access:QdYO.YaHO AccessList=4531945092648422709816.
Proof. vm_cast_no_check(eq_refl 4531945092648422709816). Qed.
Lemma original_system:QbBP.system_flat=635949852000928033528.
Proof. vm_cast_no_check(eq_refl 635949852000928033528). Qed.
Lemma original_receipts:Qb6Q.receipt_extra=472620293092954740680.
Proof. vm_cast_no_check(eq_refl 472620293092954740680). Qed.
Lemma original_requests:QdYO.request_fee=3016427954608107982288.
Proof. vm_cast_no_check(eq_refl 3016427954608107982288). Qed.
Lemma list_value:access_list=373690122648422709816.
Proof. vm_cast_no_check(eq_refl 373690122648422709816). Qed.
Lemma receipt_value:receipt_extra=126043607702692829128.
Proof. vm_cast_no_check(eq_refl 126043607702692829128). Qed.
Lemma end_value:TightEnd.end_allowance(Y0L phases)=2699821190097254025617.
Proof. rewrite TightEnd.allowance_split;vm_cast_no_check(eq_refl 2699821190097254025617). Qed.
Definition savings:=QdYO.YaHO AccessList+2*QbBP.system_flat+QdYO.request_fee-
 (access_list+2*system_flat+request_fee).
End AccessSys.
