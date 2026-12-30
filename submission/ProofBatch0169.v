From Candidate Require Import ProofBatch0008 ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0001 ProofBatch0017 ProofBatch0019 ProofBatch0010 ProofBatch0009 ProofBatch0168 ProofBatch0016 ProofBatch0004 ProofBatch0005 ProofBatch0042 ProofBatch0119 ProofBatch0156 ProofBatch0041 ProofBatch0020 ProofBatch0026 ProofBatch0060 ProofBatch0157 ProofBatch0158 ProofBatch0038 ProofBatch0013 ProofBatch0011 ProofBatch0006 ProofBatch0012 ProofBatch0015 ProofBatch0018 ProofBatch0159 ProofBatch0155 ProofBatch0167 ProofBatch0021 ProofBatch0162 ProofBatch0040 ProofBatch0035 ProofBatch0039 ProofBatch0027 ProofBatch0045 ProofBatch0022 ProofBatch0068 ProofBatch0028 ProofBatch0034 ProofBatch0052 ProofBatch0024 ProofBatch0023 ProofBatch0076 ProofBatch0030 ProofBatch0043 ProofBatch0044 ProofBatch0070 ProofBatch0047 ProofBatch0029 ProofBatch0032 ProofBatch0048 ProofBatch0073 ProofBatch0031 ProofBatch0059 ProofBatch0049 ProofBatch0065 ProofBatch0152 ProofBatch0149 ProofBatch0161 ProofBatch0025 ProofBatch0037 ProofBatch0036 ProofBatch0046 ProofBatch0033 ProofBatch0139 ProofBatch0118 ProofBatch0075 ProofBatch0053 ProofBatch0061 ProofBatch0066 ProofBatch0050 ProofBatch0056 ProofBatch0054 ProofBatch0057 ProofBatch0095 ProofBatch0080 ProofBatch0067 ProofBatch0063 ProofBatch0064 ProofBatch0103 ProofBatch0069 ProofBatch0125 ProofBatch0055 ProofBatch0051 ProofBatch0062 ProofBatch0058 ProofBatch0074 ProofBatch0071 ProofBatch0084 ProofBatch0093 ProofBatch0089 ProofBatch0120 ProofBatch0078 ProofBatch0090 ProofBatch0124 ProofBatch0077 ProofBatch0129 ProofBatch0114 ProofBatch0104 ProofBatch0105 ProofBatch0094 ProofBatch0130 ProofBatch0127 ProofBatch0128 ProofBatch0126 ProofBatch0123 ProofBatch0087 ProofBatch0131 ProofBatch0091 ProofBatch0099 ProofBatch0081 ProofBatch0083 ProofBatch0082 ProofBatch0072 ProofBatch0088 ProofBatch0092 ProofBatch0100 ProofBatch0101 ProofBatch0097 ProofBatch0106 ProofBatch0122 ProofBatch0121 ProofBatch0086 ProofBatch0085 ProofBatch0098 ProofBatch0138 ProofBatch0116 ProofBatch0117 ProofBatch0132 ProofBatch0135 ProofBatch0133 ProofBatch0111 ProofBatch0079 ProofBatch0112 ProofBatch0137 ProofBatch0136 ProofBatch0141 ProofBatch0150 ProofBatch0151 ProofBatch0140 ProofBatch0163 ProofBatch0166 ProofBatch0146 ProofBatch0102 ProofBatch0148 ProofBatch0147 ProofBatch0142 ProofBatch0144 ProofBatch0134 ProofBatch0165 ProofBatch0160.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop pan_simp pan_globals pan_to_crep crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps crepSem crepProps pan_commonProps loopSem loopProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceDeclarations SourceOrder SourceFacts SourceAllocation.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission BaselineCertificate.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof pan_globalsProof pan_simpProof pan_structsProof pan_to_crepProof.
From Stdlib Require ZArith FunctionalExtensionality Arith Lia List Classical Relations.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops FrontendSimplify FrontendStructs FrontendGlobals.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend.semantics Require targetProps targetSem.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.

Module Qbvy.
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
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import Qdgv QJ9 QmR QaNb QaY QD7.
 
Definition sha_loop_guard:exp 64:=match Y2j with Seq _(Dec _ _ _(Seq(While g _)_))=>g|_=>Const(n2w 0)end.
Lemma sha_shape:Y2j=Seq(match Y2j with Seq a _=>a|_=>panLang.Skip end) (Dec(strlit "i")One(Const(n2w 0)) (Seq(While sha_loop_guard YTQ) (match Y2j with Seq _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end))).
Proof. reflexivity. Qed.
Definition sha_loop_work:N:=4290000000000.
Lemma YlaI F:@Ycm F YI YTQ 8100.
Proof.
intros s r t k M E G W;refine(N.le_trans _ _ _(Ye7 _(YbP2 F)YTQ 8078 _ s r t k M E G W)_);vm_compute;first[reflexivity|discriminate].
Qed.
Lemma sha_loop_fine F:@Ycm F YI(While sha_loop_guard YTQ)sha_loop_work.
Proof.
intros s r t k M E Ok W.
set(inv:=fun(st:state 64 F)n=>mapped st /\ n=1+YbV2 st).
eapply N.le_trans.
- eapply(YnI YI sha_loop_guard YTQ inv 8100);[|exact(conj M eq_refl)|exact E|exact Ok|exact W].
intros st n v ret u[T ->]guard nz pos Run Good;split.
+ intros j;exact(YlaI F(dec_clock st)ret u j T Run Good).
+ destruct ret as[ex|];[destruct ex|];try lia.
* exfalso;exact(Ya6A YTQ eq_refl _ _ Run).
* exists(1+YbV2 u);split;[|split;[exact(YP _ _ _ _ Run T)|reflexivity]].
apply N.add_lt_mono_l;exact(Yh1W(dec_clock st)u T Run).
- assert(Cap:YbV2 s<=chunks 0)by(unfold YbV2;destruct(eval s YEy)as[[[w]| | ]|];try lia;unfold chunks;apply N.Div0.div_le_mono;lia).
apply N.le_trans with(m:=YI(While sha_loop_guard YTQ)+(YI(While sha_loop_guard YTQ)+8100)*(1+chunks 0));[apply N.add_le_mono_l,N.mul_le_mono_l;lia|vm_compute;discriminate].
Qed.
Definition sha_env(f:mlstring):=if bool_decide(f=strlit "sha256_finish")then Some 417 else YcaR f.
Lemma sha_env_sound F:@Ydk F sha_env.
Proof.
intros f args p sh n D;unfold sha_env;destruct(bool_decide _)eqn:B;[|exact(YbP2 F f args p sh n D)].
apply bool_decide_spec in B;subst f;intros[= <-];exact(QaNb.sha_env_sound F _ _ _ _ _ D eq_refl).
Qed.
Definition sha_quote:=normal_quote_using(fun _ _=>Some sha_loop_work)sha_env Y2j.
Definition sha_price:N:=Eval vm_compute in match sha_quote with Some k=>k|None=>0 end.
Print sha_price.
Example sha_quote_checked:sha_quote=Some sha_price.
Proof. vm_compute;reflexivity. Qed.
Lemma some_value(a b:N):Some a=Some b ->a=b.
Proof. intro E;injection E as E;exact E. Qed.
Theorem sha_work F:@Ycm F YI Y2j sha_price.
Proof.
refine(@YAk F(fun _ _=>Some sha_loop_work)sha_env(sha_env_sound F)Y2j sha_price _ sha_quote_checked).
rewrite sha_shape;cbn[loop_obligations].
split;[vm_compute;repeat split|split;[|vm_compute;repeat split]].
intros extra H;apply some_value in H;subst extra;intros s r t k M E Nt W;pose proof(sha_loop_fine F s r t k M E Nt W);lia.
Qed.
Local Transparent Yi guestAst.
Lemma sha_decl:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Y2j,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition requests_table:specs:=[(strlit "heap_mark",Ygt 2);(strlit "heap_release",Ygt 5);(strlit "alloc",Ygt 84);(strlit "sha256",Ygt sha_price)].
Lemma requests_table_ok F:@specs_ok F requests_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ Yc5f);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[exact(YyI F _ _ _ _ _ sha_decl(sha_work F))|apply specs_nil].
Qed.
Local Opaque sha_price.
Definition slice_step:N:=sha_price+100.
Definition requests_hash_price:N:=slice_step*1944059872+sha_price+1000.
Definition slice_state a n(o:panSem.v 64)c m a0(l:env) (_:world) (k:N):Prop:=exists i,inside a(16*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "cat",ValWord c);(strlit "mark",ValWord m);(strlit "arr",ValWord a);(strlit "n",n);(strlit "out",o)] /\k<=a0+slice_step*i.
Lemma next_slice p i:inside p(16*i) ->ordinaryDomain(p+n2w i*n2w 16)%w ->ordinaryDomain(p+(n2w i*n2w 16+n2w 8))%w ->inside p(16*(i+1)).
Proof.
intros In A B;rewrite word_mul_n2w in *;pose proof(Y70 _ _ In)as Top;unfold YjN in Top.
assert(V:w2n(n2w(i*16):word 64)=16*i)by(rewrite small_word;unfold wrap;lia).
destruct(YbcZ p(n2w(i*16))8 16 ltac:(rewrite V;exact In)eq_refl eq_refl A B)as[Next _].
rewrite V in Next;replace(16*(i+1))with(16*i+16)by lia;exact Next.
Qed.
Theorem requests_hash_work F:@Ycm F YI(Yh guestFn_compute_requests_hash)requests_hash_price.
Proof.
refine(Yta F requests_table 30 _[strlit "arr";strlit "n";strlit "out"]_(requests_table_ok F)_).
intros vs w L;destruct vs as[|arr[|n[|o[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=requests_hash_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=requests_hash_price).
assert(Hx:forall k,k<=requests_hash_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=requests_hash_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=requests_hash_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_compute_requests_hash,requests_table;open_step;gwalk;try(apply Hx;unfold after,requests_hash_price in *;lia).
destruct arr as[[arr]|?|? ?].
all:match goal with
| |- goes _ _(While _ _) [_;(_,panSem.Val(Word ?c));(_,panSem.Val(Word ?m));(_,panSem.Val(Word ?z));(_,?y);_]_ ?b _ _ _ _=>apply(YfE(slice_state z y o c m b))
| |- goes _ _(While _ _) [_;(_,?c);(_,?m);(_,?z);(_,?y);_]_ ?b _ _ _ _=>
apply(YfE(fun l' _ a'=>(exists i:word 64,l'=[(strlit "i",panSem.Val(Word i));(strlit "cat",c);(strlit "mark",m);(strlit "arr",z);(strlit "n",y);(strlit "out",o)]) /\a'=b))end.
{ exists 0;split;[left;reflexivity|split;[reflexivity|lia]]. }
{ intros l u a(i & In & -> & Pay);pose proof(Y70 _ _ In)as Top;unfold YjN in Top.
assert(Rest:a+slice_step<=requests_hash_price-900)by(unfold requests_hash_price,slice_step in *;unfold after in *;nia).
reduce;split;[apply Hx;unfold after,slice_step in *;lia|split;intro G].
- gwalk;try(apply Hx;unfold after,slice_step in *;lia).
match goal with A:ordinaryDomain(arr+n2w i*n2w 16)%w,B:ordinaryDomain(arr+(n2w i*n2w 16+n2w 8))%w |- _=>pose proof(next_slice arr i In A B)as In' end.
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|unfold after,slice_step in *;lia]].
- gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,slice_step in *;lia. }
all:try(split;[eexists;reflexivity|reflexivity]).
all:intros zz uz az[[iz ->] ->];reduce;split;[apply Hx;unfold after,requests_hash_price in *;lia|split;intro G];gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,requests_hash_price in *;lia.
Qed.
End Qbvy.

Module Qbvz.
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
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Definition bloom_marks(p:prog 64):option N:=if YCB p then Some bloom_call_price else None.
Section Marked.
Variable marks:prog 64->option N.
Variable symbolic:exp 64->prog 64->option YadG.
Fixpoint marked_open(env:mlstring->option YadG)(p:prog 64):option YadG:=
match marks p with Some n=>Some(Y4v n)|None=>
Yc2g(YI p)(match p with
|Dec _ _ _ q=>marked_open env q
|Seq a b=>YbzP(marked_open env a)(marked_open env b)
|If _ a b=>Ycqb YcXG(marked_open env a)(marked_open env b)
|DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>YbzP(env f)(marked_open env q)
|panLang.Call _ f _=>env f
|While g b=>symbolic g b
|_=>Some(Y4v 0)end)end.
Theorem marked_correct loops prices env callee:(forall g b,YU1 prices(symbolic g b)(loops g b)) ->(forall f,YU1 prices(env f)(callee f)) ->
forall p,YU1 prices(marked_open env p)(region_quote marks loops callee p).
Proof.
intros Loops Calls;fix IH 1;intro p;destruct p;cbn[marked_open region_quote];(destruct(marks _)as[n|];[exact(Yaew prices(Some n))|]);
apply YdMV;try solve[exact(Yaew prices(Some 0))|apply Loops|apply IH|apply Ya0D;apply IH|apply YdFT;apply IH|apply Ya0D;[apply Calls|apply IH]].
destruct o as[[dst[[tag[key h]]|]]|];try apply Calls;apply Ya0D;[apply Calls|apply IH].
Qed.
End Marked.

Definition block_known(f:mlstring):=if bool_decide(f=strlit "compute_requests_hash")then Some Qbvy.requests_hash_price else Qbon.block_known f.
Lemma block_known_sound F:@Ydk F block_known.
Proof.
intros f args p sh n D Q;unfold block_known in Q;destruct(bool_decide _)eqn:B;[|exact(Qbon.block_known_sound F _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f;injection Q as <-;rewrite QaUU.requests_decl in D;injection D as _ <- _;exact(Qbvy.requests_hash_work F).
Qed.
Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))Y9P then Some(0,[f])else option_map Y4v(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))Y9P then Some(cost f)else block_known f.
Definition log_block_price:N:=Eval vm_compute in match marked_open bloom_marks(fun _ _=>Some(0,[Yady]))known_symbol Yjd with Some(n,_)=>n|None=>0 end.
Print log_block_price.
Lemma log_structure:marked_open bloom_marks(fun _ _=>Some(0,[Yady]))known_symbol Yjd=Some(log_block_price,YaFP).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma marked_regions_hold {F}(valid:prog 64->state 64 F->Prop)marks:(forall q n,marks q=Some n ->YCE valid q n) ->forall p,region_checks valid marks p.
Proof.
intro H;fix IH 1;intro p;destruct p;cbn[region_checks];(destruct(marks _)as[n|]eqn:E;[exact(H _ _ E)|]);try exact I;try solve[apply IH|split;apply IH].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Lemma loops_checks {F}root(start:state 64 F)loop:forall p,reached_loops root start loop p ->context_checks(reached root start)(fun _=>true)loop p.
Proof.
fix IH 1;intros p;destruct p;cbn[reached_loops context_checks];intro H;split;try reflexivity;
try solve[exact H|apply IH,H|destruct H as[L R];split;apply IH;assumption].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH,H.
Qed.
Local Opaque block_known log_block_price bloom_call_price.
Theorem log_calculation cost:region_quote bloom_marks(fun _ _=>Some(cost Yady))(known_env cost)Yjd=Some(open_value cost(log_block_price,YaFP)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ log_structure).
- intros;apply named_quote.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply Yaew].
Qed.
Theorem log_block_work(start:state 64 HostMemory.HostMemory)cost:let root:=QG.entry_call in
mapped start ->Ycj root start YyD bloom_call_price ->
Yafd root start cost ->Ycj root start YeU(4+cost Yady) ->
Ycj root start Yjd(open_value cost(log_block_price,YaFP)).
Proof.
intros root M Bloom Calls Loop.
refine(Yabo bloom_marks(fun _ _=>Some(cost Yady))(known_env cost)(reached root start)(fun _=>true)_ _ Yjd _ _ _(log_calculation cost)).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Y9P)eqn:H.
+ intros[= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(Yfu root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YCB q)eqn:Mk;[injection Q as <-|discriminate Q].
pose proof(Yc9 YCB _ _ _ _(proj1 M)At Mk)as In;change(List.In q(YeS YCB QG.entry_call))in In;rewrite YbCX in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks;unfold Yjd,Yh;cbn[guestFn_execute_block body reached_loops].
repeat apply conj;try exact I;intros extra H;apply some_value' in H;subst extra;exact Loop.
Qed.

Import Qgi Qgl QjV QrN Qqf Qxn.
Theorem log_block_phase_late d:2<=d ->covered_exit_facts_late d ->phase_ok Block log_block_price.
Proof.
intros Two Exits;refine(Yb9 _ _ _(YaI _ _ Yh1(covered_bloom_call_late d Two Exits))).
intros input ctxt s0 k(D & Bloom);cbv zeta;intros cost Calls Loop.
unfold start_setup in D.
assert(M:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
exact(log_block_work _ cost M Bloom Calls Loop).
Qed.


Theorem log_block_closed:phase_ok Block log_block_price.
Proof. exact(log_block_phase_late 17 ltac:(lia) (Qb6F.YcMI QhM.Ydh QkJ.Yf7)). Qed.
End Qbvz.

Module QbVL.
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
Import Parameters.
Import Qg1 QRB Qd3.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Fixpoint loops(p:prog 64):list(exp 64*prog 64):=match p with
| Dec _ _ _ q|DecCall _ _ _ _ q=>loops q | Seq a b|If _ a b=>loops a++loops b | While e q=>(e,q)::loops q | _=>[]end.
Definition tx_row:=Eval cbv[loops Yh guestFn_block_rlp_length body Datatypes.app List.nth snd]in snd(List.nth 0(loops(Yh guestFn_block_rlp_length)) (Const(n2w 0),Skip)).
Definition wd_row:=Eval cbv[loops Yh guestFn_block_rlp_length body Datatypes.app List.nth snd Datatypes.app]in snd(List.nth 1(loops(Yh guestFn_block_rlp_length)) (Const(n2w 0),Skip)).

Definition YaoW {F}(s:state 64 F) (e:exp 64):N:=
match eval s e with Some(Val(Word w))=>heapEnd-w2n w|_=>0 end.
Lemma YdTt {F}(s t:state 64 F)e w d:
eval s e=Some(ValWord w)->eval t e=Some(ValWord(w+n2w d)%w)->
w2n w<heapEnd->0<d<=64->YaoW t e<YaoW s e.
Proof.
intros A B H D;unfold YaoW;rewrite A,B;cbn[ValWord].
unfold word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616.
assert(heapEnd<1099511627776)by(vm_compute;reflexivity).
rewrite(N.mod_small d)by lia;rewrite N.mod_small by lia;lia.
Qed.
Theorem Yb6X {F} g b e n:
@Ycm F YI b n->
(forall(s t:state 64 F)r,mapped s->evaluate(b,s)=(r,t)->(r=None \/ r=Some panSem.Continue)->YaoW t e<YaoW s e)->
@Ycm F YI(While g b) (YI(While g b)+(YI(While g b)+n)*(1+heapEnd)).
Proof.
intros Fee Step s r t k M E Nt W.
set(inv:=fun(u:state 64 F)j=>mapped u /\ j=1+YaoW u e).
eapply N.le_trans.
- refine(YnI YI g b inv n _ _ s r t(conj M eq_refl)E Nt k W).
intros u l v o z(Map & ->)G Nz Cl B Good;split.
+ exact(fun j=>Fee(dec_clock u)o z j Map B Good).
+ assert(Q:o=None \/ o=Some panSem.Continue -> exists m,m<1+YaoW u e /\ inv z m).
{ intro Active;exists(1+YaoW z e);split;[|exact(conj(YP _ _ _ _ B Map)eq_refl)].
pose proof(Step(dec_clock u)z o Map B Active)as D;unfold YaoW,dec_clock in D;rewrite eval_set_clock in D;apply N.add_lt_mono_l;exact D. }
destruct o as[o|];[destruct o;try lia|];apply Q;auto.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold YaoW;destruct(eval s e)as[[[w]|fs|nm fs]|];lia.
Qed.
Print tx_row. Print wd_row.
End QbVL.

Module Qdgw.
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
Import Parameters.
Import Qg1 QRB Qd3.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import QbVL.

Definition YbrG(fn:decl 64):=snd(List.nth 0(QbVL.loops(Yh fn)) (Const(n2w 0),Skip)).
Definition YeL9:=YbrG guestFn_ssz_check_offsets.
Definition split_row:=YbrG guestFn_ssz_split_var_list.
Definition Ybou:=YbrG guestFn_decode_bytes_list.
Definition YdRL:=YbrG guestFn_decode_requests.
Definition YdzN:=YbrG guestFn_decode_stateless_input.
Definition reading {F}(p:prog 64)byte a:=forall(s t:state 64 F)r,
evaluate(p,s)=(r,t)->(r=None \/ r=Some panSem.Continue)->exists v,eval s(Yba0 byte a)=Some v.
Lemma YilX F x sh a es tail:
@reading F(Dec x sh(Op Or(LoadByte a::es))tail)true a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Op _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(LoadByte a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval extra.OPT_MMAP]in V;cbn[eval]in Z;rewrite Z in V;discriminate.
Qed.
Lemma Yhdg F dst a es tail:
@reading F(Seq(Store dst(Op Or(LoadByte a::es)))tail)true a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body].
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s dst)as[[[w]|fs|nm fs]|];try solve[intros E[->| ->];discriminate].
destruct(eval s(Op _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(LoadByte a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval extra.OPT_MMAP]in V;cbn[eval]in Z;rewrite Z in V;discriminate.
Qed.
Lemma YdsR {F} p base d byte:
@reading F p byte(indexed_address base(strlit "i")d)->
nested_stride base p=Some 0->nested_stride(strlit "i")p=Some 1->0<d<=64->
forall(s t:state 64 F)r,mapped s->evaluate(p,s)=(r,t)->(r=None \/ r=Some panSem.Continue)->
YaoW t(indexed_address base(strlit "i")d)<YaoW s(indexed_address base(strlit "i")d).
Proof.
intros Read Base Step D s t r M E A.
destruct(Read s t r E A)as(v & V).
destruct(Y5V _ _ s _(proj2 M)V)as(w & W & _ & H).
refine(YdTt s t _ _ d W _ H D).
destruct(YajT _ _ _ _ _ W)as(b & i & B & I & J);injection J as ->.
pose proof(YhS _ _ _ Base s b B)as B'.
pose proof(YhS _ _ _ Step s i I)as I'.
rewrite E in B',I';destruct A as[->| ->];[|contradiction].
rewrite(proj1 WORD_ADD_0)in B';rewrite(Yud _ _ _ _ _ d B' I'),Yans,N.mul_1_l;reflexivity.
Qed.
Lemma YjQc F:@reading F YeL9 false(indexed_address(strlit "offs")(strlit "i")8).
Proof. intros s t r;apply Ya4K;reflexivity. Qed.
Lemma Ylhg F:@reading F split_row true(indexed_address(strlit "p")(strlit "i")4).
Proof. unfold split_row,YbrG;cbn[Yh body guestFn_ssz_split_var_list loops List.nth snd app];apply YilX. Qed.
Lemma YkIk F:@reading F YdRL true(indexed_address(strlit "p")(strlit "i")4).
Proof. unfold YdRL,YbrG;cbn[Yh body guestFn_decode_requests loops List.nth snd app];apply Yhdg. Qed.
Lemma Yi7j F:@reading F YdzN true(indexed_address(strlit "wp")(strlit "i")4).
Proof. unfold YdzN,YbrG;cbn[Yh body guestFn_decode_stateless_input loops List.nth snd app];apply Yhdg. Qed.
End Qdgw.

Module QdWB.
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
Import Parameters.
Import Qg1 QRB Qd3.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import QbVL.

Import Qdgw QaP.
Definition Yeb4:exp 64:=RField 0(Var Local(strlit "r")).
Definition Ydlk:exp 64:=Op Add[Yeb4;Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma Ykuk F x a yes no tail:
@reading F(Seq(If(Cmp Lower x(panLang.Load One a))yes no)tail)false a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body];rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Cmp _ _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(panLang.Load One a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval]in V,Z;rewrite Z in V;destruct(eval s x)as[[[w]|fs|nm fs]|];discriminate.
Qed.
Lemma YhSl F:@reading F Ybou false Ydlk.
Proof. unfold Ybou,YbrG;cbn[Yh body guestFn_decode_bytes_list loops List.nth snd app];apply Ykuk. Qed.
Definition addr e:exp 64:=Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma YhSk {F} (s t:state 64 F)e w:
eval s(addr e)=Some(ValWord w)->eval t e=eval s e->evaluate(Ybou,s)=(None,t)->
eval t(addr e)=Some(ValWord(w+n2w 16)%w).
Proof.
intros A B E;unfold addr in *;cbn[eval extra.OPT_MMAP]in A|-*;rewrite B.
destruct(eval s e)as[[[p]|fs|nm fs]|]eqn:P;
destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|fs1|nm1 fs1]|]eqn:I;try discriminate A.
pose proof(YhS(strlit "i")Ybou 1 eq_refl s i I)as I'.
rewrite E in I';unfold Ya in I';rewrite I';injection A as <-.
change(Some(ValWord(p+(((i+n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((p+((i*n2w 16)+(n2w 8+n2w 0)))+n2w 16)%w)).
f_equal;unfold ValWord;f_equal;f_equal;stack_removeProof.wring.
Qed.
Import Qdf.
Lemma YhSf {F}(s t:state 64 F)r:mapped s->evaluate(Ybou,s)=(r,t)->(r=None \/ r=Some panSem.Continue)->YaoW t Ydlk<YaoW s Ydlk.
Proof.
intros M E Active;destruct(YhSl F s t r E Active)as(v & V).
destruct(Y5V _ _ s _(proj2 M)V)as(w & A & _ & H).
refine(YdTt s t Ydlk w 16 A _ H ltac:(lia)).
pose proof(YfQ Ybou eq_refl _ _ _ E)as Exit.
destruct Active as[->| ->];[|contradiction].
refine(YhSk s t Yeb4 w A _ E).
pose proof(Ybl(strlit "r")Ybou eq_refl s t None E I)as R.
unfold Yeb4;cbn[eval];rewrite R;reflexivity.
Qed.
End QdWB.

Module QdWC.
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
Import Parameters.
Import Qg1 QRB Qd3.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import QbVL.
Import Qdgw QdWB Qb6 Qdn QqD QVB.
Definition cap(_:exp 64)(_:prog 64):=Some 100000000000000.
Definition table0:=Yezm.
Lemma sound0 F:@Ydk F(YaZ table0).
Proof. exact Yf8o. Qed.
Definition amount1:=Eval vm_compute in match normal_quote_using cap(YaZ table0) (Yh guestFn_ssz_split_var_list)with Some n=>n|None=>0 end.
Print amount1.
Definition row1:=Eval vm_compute in match YdL(YaZ table0)split_row with Some n=>n|None=>0 end.
Definition table1:=table0 |+ (strlit "ssz_split_var_list",amount1).
Lemma sound1 F:@Ydk F(YaZ table1).
Proof.
refine(YmI _ _ _(Yh guestFn_ssz_split_var_list)_ _(sound0 F)_ _).
- vm_compute;reflexivity.
- refine(YAk cap _(sound0 F)_ _ _ _).
+ unfold Yh;cbn[guestFn_ssz_split_var_list body loop_obligations];repeat split.
intros extra Q;injection Q as <-;intros s r t k M E Nt W.
eapply N.le_trans.
* refine(Yb6X _ split_row _ row1 _(YdsR _ _ _ _(Ylhg F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(Ye7 _(sound0 F)_ _ _);vm_compute;reflexivity.
* vm_compute;discriminate.
+ vm_compute;reflexivity.
Qed.
Definition amount2:=Eval vm_compute in match normal_quote_using cap(YaZ table1) (Yh guestFn_decode_bytes_list)with Some n=>n|None=>0 end.
Print amount2.
Definition row2:=Eval vm_compute in match YdL(YaZ table1)Ybou with Some n=>n|None=>0 end.
Definition table2:=table1 |+ (strlit "decode_bytes_list",amount2).
Lemma sound2 F:@Ydk F(YaZ table2).
Proof.
refine(YmI _ _ _(Yh guestFn_decode_bytes_list)_ _(sound1 F)_ _).
- vm_compute;reflexivity.
- refine(YAk cap _(sound1 F)_ _ _ _).
+ unfold Yh;cbn[guestFn_decode_bytes_list body loop_obligations];repeat split.
intros extra Q;injection Q as <-;intros s r t k M E Nt W.
eapply N.le_trans.
* refine(Yb6X _ Ybou _ row2 _ YhSf s r t k M E Nt W).
refine(Ye7 _(sound1 F)_ _ _);vm_compute;reflexivity.
* vm_compute;discriminate.
+ vm_compute;reflexivity.
Qed.
Definition amount3:=Eval vm_compute in match normal_quote_using cap(YaZ table2) (Yh guestFn_ssz_check_offsets)with Some n=>n|None=>0 end.
Print amount3.
Definition row3:=Eval vm_compute in match YdL(YaZ table2)YeL9 with Some n=>n|None=>0 end.
Definition table3:=table2 |+ (strlit "ssz_check_offsets",amount3).
Lemma sound3 F:@Ydk F(YaZ table3).
Proof.
refine(YmI _ _ _(Yh guestFn_ssz_check_offsets)_ _(sound2 F)_ _).
- vm_compute;reflexivity.
- refine(YAk cap _(sound2 F)_ _ _ _).
+ unfold Yh;cbn[guestFn_ssz_check_offsets body loop_obligations];repeat split.
intros extra Q;injection Q as <-;intros s r t k M E Nt W.
eapply N.le_trans.
* refine(Yb6X _ YeL9 _ row3 _(YdsR _ _ _ _(YjQc F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(Ye7 _(sound2 F)_ _ _);vm_compute;reflexivity.
* vm_compute;discriminate.
+ vm_compute;reflexivity.
Qed.
Definition amount4:=Eval vm_compute in match normal_quote_using cap(YaZ table3) (Yh guestFn_decode_payload)with Some n=>n|None=>0 end.
Print amount4.
Definition table4:=table3 |+ (strlit "decode_payload",amount4).
Lemma sound4 F:@Ydk F(YaZ table4).
Proof.
refine(YmI _ _ _(Yh guestFn_decode_payload)_ _(sound3 F)_ _).
- vm_compute;reflexivity.
- refine(YAk cap _(sound3 F)_ _ _ _).
+ unfold Yh;cbn[guestFn_decode_payload body loop_obligations];repeat split.
+ vm_compute;reflexivity.
Qed.
Definition amount5:=Eval vm_compute in match normal_quote_using cap(YaZ table4) (Yh guestFn_decode_requests)with Some n=>n|None=>0 end.
Print amount5.
Definition row5:=Eval vm_compute in match YdL(YaZ table4)YdRL with Some n=>n|None=>0 end.
Definition table5:=table4 |+ (strlit "decode_requests",amount5).
Lemma sound5 F:@Ydk F(YaZ table5).
Proof.
refine(YmI _ _ _(Yh guestFn_decode_requests)_ _(sound4 F)_ _).
- vm_compute;reflexivity.
- refine(YAk cap _(sound4 F)_ _ _ _).
+ unfold Yh;cbn[guestFn_decode_requests body loop_obligations];repeat split.
intros extra Q;injection Q as <-;intros s r t k M E Nt W.
eapply N.le_trans.
* refine(Yb6X _ YdRL _ row5 _(YdsR _ _ _ _(YkIk F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(Ye7 _(sound4 F)_ _ _);vm_compute;reflexivity.
* vm_compute;discriminate.
+ vm_compute;reflexivity.
Qed.
Definition amount6:=Eval vm_compute in match normal_quote_using cap(YaZ table5) (Yh guestFn_decode_stateless_input)with Some n=>n|None=>0 end.
Print amount6.
Definition row6:=Eval vm_compute in match YdL(YaZ table5)YdzN with Some n=>n|None=>0 end.
Definition table6:=table5 |+ (strlit "decode_stateless_input",amount6).
Lemma sound6 F:@Ydk F(YaZ table6).
Proof.
refine(YmI _ _ _(Yh guestFn_decode_stateless_input)_ _(sound5 F)_ _).
- vm_compute;reflexivity.
- refine(YAk cap _(sound5 F)_ _ _ _).
+ unfold Yh;cbn[guestFn_decode_stateless_input body loop_obligations];repeat split.
intros extra Q;injection Q as <-;intros s r t k M E Nt W.
eapply N.le_trans.
* refine(Yb6X _ YdzN _ row6 _(YdsR _ _ _ _(Yi7j F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(Ye7 _(sound5 F)_ _ _);vm_compute;reflexivity.
* vm_compute;discriminate.
+ vm_compute;reflexivity.
Qed.
End QdWC.

Module Qdgx.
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
Import Qa0 QU QT QaeY Qb6 Qfi Qu6 Qdx Qay QQ QN Qdt.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qi1 QbMy Qrp Qdn QmE.
Import panProps.
Import QbRm QaX Qat Qav QA7 QAi QaBP.
Local Opaque evaluate Yi.
Import Qb1m Qa5 QbRk.
Import QcSF QcSG QpK.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QVB QSI QpK QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.

Import Qai7 QJ QzL QBz QaNK Qgi QmQ QbVm QdWC QG Qtk.
Definition decoder_call_price:=Eval vm_compute in match YdL(YaZ table6)YemT with Some k=>k|None=>0 end.
Example decoder_call_quote:YdL(YaZ table6)YemT=Some decoder_call_price.
Proof. vm_compute;reflexivity. Qed.
Definition mapped_host_price:=1+((YI Y6e+1823)+(YI YaV5+(YeIe+decoder_call_price))).
Theorem mapped_host_decoder_work {F} (s:state 64 F):
mapped s -> sh_memaddrs s=sharedDomain ->
Qdx.YbV s(Yh guestFn_decode_host_input)mapped_host_price.
Proof.
intros M Dom;change(Yh guestFn_decode_host_input)with(Seq Y6e YaV5).
apply Ys3.
- apply YaGI;intros vs p ls sh[= <-]L;unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
intros r t k;exact(Yg9L(set_locals ls(dec_clock s))r t k M).
- intros mid A;pose proof(YP _ _ _ _ A M)as Mm;destruct(evaluate_invariants _ _ _ _ A)as(_ & Sh & _).
unfold YaV5;apply YaNr with(post:=fun _=>True);[exact Mm| |].
+ intros ps p ret ls D;rewrite input_blob_decl in D;injection D as <- <- <-;split;[|auto].
exact(YgmQ(set_locals ls(dec_clock mid))Mm(eq_trans Sh Dom)).
+ intros u ls Mu _ r t k;exact(Ye7 _(sound6 F)_ _ decoder_call_quote(set_locals ls u)r t k Mu).
Qed.
Definition caught_decode_price:=YI Ygc+(mapped_host_price+YduP).
Lemma caught_decoder_work {F}:@Yg6s F Ygc caught_decode_price.
Proof.
intros s M D;apply Yb0c;[exact M| |exact YesG].
intros ps p ret ls Fn.
assert(Decl:FLOOKUP Yi(strlit "decode_host_input")=Some([], (Yh guestFn_decode_host_input,One)))by(vm_compute;reflexivity).
rewrite Decl in Fn;injection Fn as _ <- _;exact(mapped_host_decoder_work(set_locals ls(dec_clock s))M D).
Qed.
Definition main_marks(p:prog 64):option N:=match p with
| panLang.Call(Some(_,Some _))_ _=>Some caught_decode_price
| panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "memzero")then YbgO p else None
| DecCall _ _ f _ _=>if bool_decide(f=strlit "serialize_result")then Some YbzO else None
| _=>None end.
Definition main_clear_price:=YI Ybpf+scan_steps 36 65 32.
Example main_sites:marked_regions main_marks Ybg5=
[(Ybpf,main_clear_price);(Ygc,caught_decode_price);(YdbO,YbzO)].
Proof. vm_compute;reflexivity. Qed.
Definition main_callees hash verify f:=
if bool_decide(f=strlit "htr_new_payload_request")then Some hash else
if bool_decide(f=strlit "verify_stateless_new_payload")then Some verify else YaZ Yavt f.
Definition main_tail_quote hash verify:=region_quote main_marks(fun _ _=>None) (main_callees hash verify)Ybg5.
Definition main_tail_fixed:=Eval vm_compute in caught_decode_price+1886.
Lemma main_tail_affine h v:main_tail_quote h v=Some(main_tail_fixed+h+v).
Proof.
change(Some(2+(84+(2+(84+(1+(299+(2+(2+(1+(caught_decode_price+(2+(84+(1+((3+h)+(2+(v+YbzO))))))))))))))))=Some(main_tail_fixed+h+v)).
f_equal;change YbzO with 1317.
assert(E:main_tail_fixed=caught_decode_price+1886)by(vm_compute;reflexivity);rewrite E;lia.
Qed.
Local Opaque YaZ Yavt main_marks caught_decode_price YaBN mapped_host_price.
Theorem initial_main {F} root(start:state 64 F)hash verify:
sh_memaddrs start=sharedDomain ->
Ycj root start(Yh guestFn_htr_new_payload_request)hash ->
Ycj root start(Yh guestFn_verify_stateless_new_payload)verify ->
Ycj root start(Yh guestFn_main) (YaBN+(main_tail_fixed+hash+verify)).
Proof.
intros Shared Hash Verify;apply(reached_prefix_sound root start 14 _ Yfed _ _ _ _ checked_initial).
apply(Yabo main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+ apply bool_decide_spec in H;subst f;injection Q as <-.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;exact Hash.
+ destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
* apply bool_decide_spec in V;subst f;injection Q as <-.
assert(Fn:FLOOKUP Yi(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yh guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;exact Verify.
* apply Yfu;exact(Ybq6 _ _ _ _ _ D Q).
- apply Y3M;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as <- <-.
+ apply Yfu;intros s r t k M;exact(Ycig s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+ intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(Ybi8 _ _ _ _ Reach)Shared)r t k).
+ apply Yfu,Yfb5.
- apply YeLn.
- exact(main_tail_affine hash verify).
Qed.
Theorem startup_phases:phase_ok Oversized YcUa /\phase_ok Main(YaBN+main_tail_fixed).
Proof.
split;[exact Yf99|].
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome hash verify H V.
pose proof(initial_main QG.entry_call(set_clock k s0)hash verify(YaU9 guestAst _ s0 D)H V)as W.
rewrite <-!N.add_assoc in *;exact W.
Qed.

Print main_tail_fixed.
End Qdgx.

Module Qdgy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw QaBv.
Import QaK0 QaBQ Qfx Q8D QaC QaY QbN QaFN Qa2F QaP Qa7.
Import QaK1 QddH.
Definition residual(hp:word 64):N:=(2952790016-w2n hp)/8.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbK next fp sp ->
w2n hp+8*(Ybe2 f+2)<=w2n next ->
Ynk(residual next) (f::fs)2 < Ynk(residual hp)fs 1.
Proof.
intros(_ & H & _)Fund;change(w2n next<=2952790016)in H.
unfold Ynk,residual;cbn[chain_work];lia.
Qed.
Theorem Yimu {F} (s t:state 64 F)hp fp sp root fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s Yhp(n2w 1) ->
witness_chain(memory s) (w2n sp)scratchEnd root fs -> branch_owners(memory s)root fs(w2n hp) ->
evaluate(snd YmS,s)=(None,t) ->
exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\
YaL t hp' fp sp' /\ YbK hp' fp sp' /\ Ya t YbF root' /\
Ya t Yhp(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\
branch_owners(memory t)root' fs' (w2n hp') /\
(mode=2 \/ mode=0) /\
Ynk(residual hp')fs' mode < Ynk(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaU7 s Mode)in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite(proj1 M)in L.
destruct(YgAV _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next & Rise & Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbF root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with |- ?goal => assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] -> w2n child+32<=w2n next ->
YaL z next fp sp -> YbK next fp sp ->
witness_chain(memory z) (w2n sp)scratchEnd root fs -> branch_owners(memory z)root fs(w2n next) -> goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaTU entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k -> Ya(set_var Yhp(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->
Ya(YcP s(set_var Yhp(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)
by(intros;apply YcI;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;reflexivity.
- unfold Ynk,residual;lia. }
destruct Post as[(Val & Pt & Ot & Ch & Own)|[(child & Val & Room & Pt & Ot & Ch & Own)|(f & Fund & New & q0 & V0 & Owner & Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor & _);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q & Val & NZ & Floor & Room & Pt & Ot & Fields & Ch).
rewrite Val in V0;injection V0 as <-;rewrite Val in D.
pose proof(Ybju entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_ & _ & _ & _ & B & _);exact B).
destruct(Ybge entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)
as(Live & Top' & Mode' & Slot & G & Rank).
pose proof(YcUz entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaL u next fp q);unfold YaL;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcI;[discriminate|exact Top']|split;[apply YcI;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;reflexivity|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End Qdgy.

Module QcRQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QaGp QbN QaK1 Qa7S QaPI QaFN Qfx QaBQ Q8D QaBv QmR Qaix QaY Qf2.
Import QaHN Qb3 Qay QaH QpK Qb6 Qdn.
Import QbIt QbET QbEU Qh4 QiJ.

Import Qaq2 QcoJ Qdgy QdG.
Definition slow {F}(s:state 64 F):N:=
match FLOOKUP(locals s)Yhp with Some(Val(panSem.Word w)) =>
if bool_decide(w=n2w 1)then 41500000000000 else 0 | _ => 0 end.
Lemma Ye88 {F}(s:state 64 F):slow s<=41500000000000.
Proof. unfold slow;destruct(FLOOKUP(locals s)Yhp)as[[[w]| |]|];try destruct(bool_decide(w=n2w 1));lia. Qed.
Definition other:=match snd YmS with If _ _ b=>b|_=>panLang.Skip end.
Definition Yc0d:N:=21287455584669.
Lemma YjWH:YdL(YaZ capped_prices)other=Some Yc0d.
Proof. vm_cast_no_check(eq_refl(Some Yc0d)). Qed.
Print Yc0d.
Lemma YjWG {F}(s t:state 64 F)j w:
Ya s Yhp w -> w<>n2w 1 ->mapped s ->
evaluate(snd YmS,s)=(None,t) ->
source_work YI(snd YmS)s=Some j -> j<=22000000000000.
Proof.
intros M Diff Map E W.
assert(G:eval s(Cmp Equal(Var Local Yhp)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd YmS,s)=evaluate(other,s))by(apply Yn1;exact G).
rewrite A in E.
destruct(YaQ YI other s)as[k K].
assert(B:@Ycm F YI other Yc0d)by exact(Ye7 _(capped_prices_sound F)_ _ YjWH).
pose proof(B s None t k Map E ltac:(discriminate)K)as L.
change(source_work YI(If(Cmp Equal(Var Local Yhp)(panLang.Const(n2w 1)))YbdC other)s=Some j)in W.
rewrite Ybn in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite Ybn in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+Yc0d);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
End QcRQ.

Module Qdgz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QaGp QbN QaK1 Qa7S QaPI QaFN Qfx QaBQ Q8D QaBv QmR Qaix QaY Qf2.
Import QaHN Qb3 Qay QaH QpK Qb6 Qdn.
Import QbIt QbET QbEU Qh4 QiJ.
Import QcRQ.

Lemma Ygp3 {F}(s t:state 64 F)hp fp sp root fs mode j:
YEq s hp fp sp root fs mode -> evaluate(snd YmS,s)=(None,t) ->
source_work YI(snd YmS)s=Some j ->j<=105000000000000 ->
j+slow t<=63500000000000+slow s.
Proof.
intros(M & Ptr & O & Top & Md & Ch & Own & _)E W L.
destruct(bool_decide(n2w mode = (n2w 1:word 64)))eqn:A.
- apply(proj1(bool_decide_spec _))in A;rewrite A in Md.
destruct(Qdgy.Yimu s t hp fp sp root fs M Ptr O Top Md Ch Own E)
as(a & b & c & d & m & _ & _ & _ & _ & Next & _ & _ & [->| ->] & _);
unfold slow;unfold Ya in Md,Next;rewrite Md,Next;
change(j+0<=63500000000000+41500000000000);lia.
- assert(D:n2w mode<>(n2w 1:word 64))by(intro H;pose proof(proj2(bool_decide_spec _)H);congruence).
pose proof(YjWG s t j _ Md D M E W);pose proof(Ye88 t);lia.
Qed.
Lemma scan_floor: floor_ok(snd YmS)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Ycm F YI(snd YmS)price.
Hypothesis Fits:price<=105000000000000 /\ 8000000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(8*n+8).
Definition funded_inv(s:state 64 F)n:=has_heap s /\ exists d,funded s d /\ n=bank d+slow s.
Lemma bank_room s n:funded_inv s n -> C*room s<=n.
Proof.
intros((lo & hp & H & B) & d & E & ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(YD9 s hp H(proj2 B));apply N.mul_le_mono_l.
change(w2n Yy)with 2952790016.
destruct E as[((p & fp & sp & (P & _) & ->) & _)|(p & fp & sp & root & fs & mode & (_ & (P & _) & _) & ->)];
rewrite P in H;injection H as <-;unfold Ynk,residual;lia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->
source_work YI witness_scan s=Some k ->
k+owed C r t<=YI witness_scan + price+n.
Proof.
intros Start E Nt W.
refine(YevO C _ _ funded_inv price bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H & d & I & ->).
destruct I as[(_ & Stopped)|(hp & fp & sp & root & frames & mode & Config & ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as <-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(Yip _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true -> room u<=room z /\ has_heap u)in Room.
assert(Exit:j+owed C res u<=bank(Ynk(residual hp)frames mode)+slow z+price).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L & _);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+ destruct exit;try exact Exit;exfalso;exact(YcFQ _ _ Body).
+ destruct(Yf2r(dec_clock z)u hp fp sp root frames mode Config Body)as(d & Lt & Next).
pose proof(Ygp3(dec_clock z)u hp fp sp root frames mode j Config Body J ltac:(lia))as Bill.
change(slow(dec_clock z))with(slow z)in Bill.
exists(bank d+slow u);fold witness_scan;split;[unfold bank;nia|split].
* split;[exact(proj2(Room eq_refl))|exists d;auto].
* assert(S:YI witness_scan<=100)by(vm_compute;discriminate);unfold bank;nia.
Qed.
End Funding.
End Qdgz.

Module QdWD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QaGp QbN QaK1 Qa7S QaPI QaFN Qfx QaBQ Q8D QaBv QmR Qaix QaY Qf2.
Import QaHN Qb3 Qay QaH QpK Qb6 Qdn.
Import QbEU QcRQ Qdgz Qh4.
Section RowPrice.
Context {F:Type}.
Variable price:N.
Hypothesis Paid:@Ycm F YI(snd YmS)price.
Hypothesis Max:price<=105000000000000.
Definition YcbK:=YI witness_scan+63500000000000.
Definition scan_cost_from_row n := YI witness_scan+price+41500000000000+YcbK*n.
Definition running(s:state 64 F)n:=exists d,YW2 s d /\ n=YcbK*d+slow s.
Theorem ranked_scan_from_row(s:state 64 F)rank :
YW2 s rank -> forall r t k,evaluate(witness_scan,s)=(r,t) -> r<>Some TimeOut ->
source_work YI witness_scan s=Some k -> k<=scan_cost_from_row rank.
Proof.
intros Start r t k E Nt W.
assert(I:running s(YcbK*rank+slow s))by(exists rank;auto).
assert(L:k+owed 0 r t<=YI witness_scan+price+(YcbK*rank+slow s)).
{ refine(YevO 0 _ _ running price _ _ _ s r t I E Nt _ W).
- intros;lia.
- intros z n v res u(d & Inv & ->)Guard NZ Clock Body Good j J.
destruct Inv as[(_ & Stopped)|(hp & fp & sp & root & frames & mode & Config & ->)].
+ change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as <-;contradiction.
+ pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
destruct res as[exit|].
* destruct exit;try(unfold owed;destruct(resumes _);lia);exfalso;exact(YcFQ _ _ Body).
* destruct(YbmI(dec_clock z)u hp fp sp root frames mode Config Body)as(m & Lt & Next).
pose proof(Ygp3(dec_clock z)u hp fp sp root frames mode j Config Body J ltac:(lia))as Bill.
change(slow(dec_clock z))with(slow z)in Bill.
exists(YcbK*m+slow u);fold witness_scan.
assert(S:0<YI witness_scan)by(vm_compute;reflexivity).
split;[unfold YcbK;nia|split;[exists m;auto|unfold YcbK;nia]]. }
pose proof(Ye88 s);unfold scan_cost_from_row;lia.
Qed.
Theorem ordered_scan_from_row(s:state 64 F)hp fp sp :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
after_declarations s(Yh guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) -> r<>Some TimeOut -> source_work YI witness_scan u=Some k -> k<=scan_cost_from_row(scratchEnd-scratchStart+2)).
Proof.
intros M P O;cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with |- forall _ _ _,evaluate(_,?st)=_ -> _ => set(entry:=st)end.
assert(Rank:YW2 entry(Ynk(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold YEq;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbF(n2w 0) /\ Ya entry Yhp(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W;pose proof(ranked_scan_from_row entry _ Rank r t k E Nt W)as Price.
assert(Bound:Ynk(w2n sp-w2n fp) []1 <= scratchEnd-scratchStart+2).
{ unfold Ynk;cbn[chain_work];destruct O as(_ & _ & Low & Ord & High & _);lia. }
eapply N.le_trans;[exact Price|];unfold scan_cost_from_row;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.


End RowPrice.
End QdWD.

Module QdWE.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qdn Qcfz Qcpq QEW Qa3J QbIK QcfA Qb6 Qaix Qdx Qaw QT QN QQ Qay Qf2 QbvH Q8D Qb3.
Import Qq6 QJ.
Import Qaq2.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QqD Qbot QbVJ Qas3 Qyy.

Import words.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qcfz Qdx QT Qaw Qaix QQ Qrp QaH QOO.
Import QcoJ QdWD.
Lemma YkV3:decoder_row<=105000000000000.
Proof. vm_compute;discriminate. Qed.
Definition decoder_from_row price:=declaration_work(Yh guestFn__decode_witness_node_body)
(1+scan_cost_from_row price(scratchEnd-scratchStart+2)+(1+operand_steps(Var Local(strlit "result")))).
Lemma decoder_from_row_sound {F} price(s:state 64 F)hp fp sp:
@Ycm F YI(snd YmS)price -> price<=105000000000000 ->
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Qdx.YbV s(Yh guestFn__decode_witness_node_body) (decoder_from_row price).
Proof.
intros Paid Max M P O;apply YVM.
eapply Ydhg;[|exact(ordered_scan_from_row price Paid Max s hp fp sp M P O)].
intros u bound r t k;exact(YaA5 witness_scan(Var Local(strlit "result"))u t r k _ bound).
Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Ycdp(YaZ capped_prices) (Yaxu(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Ycdp(YaZ capped_prices) (Yaxu(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaZ decoder_from_row Yaxu decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3Y F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Ycm F YI(snd YmS)decoder_row)by exact(Ye7 _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@YaaY F(strlit "_decode_witness_node") (Yaxu(decoder_from_row decoder_row))).
{ apply(Yboe _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YdI2 F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row YkV3)). }
exact(Yb4W _ _ _(capped_prices_sound F) (Yb7p _ _ _(capped_prices_sound F)Node)YcrR _ _ _ capped_decoder_checked).
Qed.
 
Theorem reached_decoder {F} root(start:state 64 F):
(forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y7 s) ->
Ycj root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QdWE.

Module QdgA.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM Qaq2 QI6 Qml Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QDk QdWE.
Theorem decoder_capped:Yjj decoder_body capped_decoder_price.
Proof.
refine(Yb9 _ _ _ Ydh);intros input ctxt s0 k(_ & _ & _ & _ & _ & _ & _ & _ & _ & W).
exact(reached_decoder _ _ W).
Qed.
Definition capped_state_init:N:=Eval vm_compute in match YdZb capped_decoder_price with Some k=>k|None=>0 end.
Print capped_state_init.
Example capped_init_checked:YdZb capped_decoder_price=Some capped_state_init.
Proof. vm_compute;reflexivity. Qed.
Theorem init_capped:phase_ok Init capped_state_init.
Proof. refine(YbDd _ _ _ _ _ decoder_capped);intros start D;exact(YgMh _ start _ _ capped_init_checked D). Qed.
End QdgA.

Module QbVM.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import Qbi8 Qbhn Qbi9 Qbja Qbjb Qbjc.
Local Open Scope fmap_scope.
Import Qbi6 Qce3 QcoT.
Import Qbs7.
Section Free.
Context {a:N} {F:Type}.
Fixpoint ticks_only(p:crepLang.prog a):bool:=match p with
|crepLang.Tick=>true |crepLang.Seq x y=>ticks_only x && ticks_only y |_=>false end.
Definition rebate(p:crepLang.prog a):N:=if ticks_only p then 1 else 0.
Fixpoint free_layer(lower : grader) (p : crepLang.prog a) (s : crepSem.state a F) {struct p} : N :=
match p with
| crepLang.Dec v e q => Yaji s v e(free_layer lower q)
| crepLang.Seq q r => sequence_price q s(free_layer lower q s-rebate q) (free_layer lower r)
| crepLang.If e q r => YbF2 s e q r(free_layer lower q s) (free_layer lower r s)
| crepLang.While e q => loop_grade(free_layer lower q) (lower p)e q s
| crepLang.Call k name es => let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YzP k hc
| _ => match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint free_grade(fuel : nat) : grader :=
match fuel with
| Datatypes.O => free_layer(fun _ _=>0)
| Datatypes.S n => free_layer(free_grade n)end.
Definition free_steps p(s : crepSem.state a F) := free_grade(N.to_nat(crepSem.clock s))p s.
End Free.
End QbVM.

Module Qb07.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import Qbi8 Qbhn Qbi9 Qbja Qbjb Qbjc.
Local Open Scope fmap_scope.
Import Qbi6 Qce3 Qbs7.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Import QbVM.
Section Segments.
Context {a : N}.
Variable fee : funname -> N.
Variable rate : N.
Fixpoint span(p:crepLang.prog a):N:=match p with
|crepLang.Tick=>rate|crepLang.Seq x y=>span x+span y|_=>0 end.
Fixpoint seg(p:crepLang.prog a) (post:N) : N :=
match p with
| crepLang.Tick => 1+(post-rate)
| crepLang.Dec _ e q => comparison_cost e + seg q post
| crepLang.Seq q r => if ticks_only q then seg r post-span q else seg q(seg r post)
| crepLang.If e q r => comparison_cost e + N.max(seg q(post+1)) (seg r(post+1))
| crepLang.While e q => comparison_cost e + 2 + N.max rate post
| crepLang.Call k name es => comparisons es + match k with
| None=>fee name-rate | Some(_,None)=>(1+fee name+(post-rate)-rate) | Some(_,Some(_,h))=>(3+fee name+N.max(post-rate) (seg h post)-rate)end
| crepLang.Return es => comparisons es + rate
| crepLang.Raise _ => 0
| crepLang.Break _ | crepLang.Continue _ => rate
| _ => (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.

Fixpoint surplus(p:crepLang.prog a)(post:N):N:=match p with
|crepLang.Tick=>rate-post
|crepLang.Seq x y=>if ticks_only x then span x-seg y post+surplus y post else surplus x(seg y post)
|crepLang.Dec _ _ x=>surplus x post
|_=>0 end.
Definition invoice n p:=seg p 0+(N.of_nat(entry_fee n)-surplus p 0).
Fixpoint cycles(p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => cycles q
| crepLang.Seq q r | crepLang.If _ q r => N.max(cycles q) (cycles r)
| crepLang.While e q => N.max(comparison_cost e+seg q rate-rate) (cycles q)
| crepLang.Call(Some(_,Some(_,h)))_ _ => cycles h
| _=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post
| Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate | _=>0 end.
Context {F : Type}.
Variable code0 : fmap funname(list N * crepLang.prog a).
Definition table_rate := forall name ns p,FLOOKUP code0 name=Some(ns,p) ->
invoice name p<=fee name /\ cycles p<=rate.
Lemma ticks_none p(s:crepSem.state a F)r t:ticks_only p=true ->
crepSem.evaluate(p,s)=(r,t)->r<>Some crepSem.TimeOut ->r=None.
Proof.
revert s r t;induction p;intros st z u H E G;try discriminate H;
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
- apply Bool.andb_true_iff in H as[L R];rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,st))as[[w|]v]eqn:A.
+ injection E as <- <-;exact(IHp1 _ _ _ L A G).
+ exact(IHp2 _ _ _ R E G).
- destruct(crepSem.clock st=?0);injection E as <- _;congruence.
Qed.
Definition segment_bound(g : @grader a F)cap := forall p s r u post,
crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
g p s + due r post + surplus p post <= seg p post + rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> cycles(crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate(crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
free_layer lower(crepLang.Call k name es)s + due r post <= seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok nt.
cbn[free_layer];unfold call_parts;cbn[seg].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as <- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as <- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as <- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as <- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ injection E as <- <-;congruence. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s))in *.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok : br<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b : crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok ltac:(intros ->;injection E as <- _;congruence))as bound.
unfold invoice in base_p.
assert(paid : N.of_nat(entry_fee name)+lower p sb + due br 0 + rate <= fee name + rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | | n | n | vs | eid | f]|];try(injection E as <- _;congruence).
all: destruct k as[[rts[[tag h]|]]|];cbn[YzP due]in *.
all: repeat match type of E with context[if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] => destruct(OPT_MMAP f xs)eqn:? in E |- * end.
all: try solve[injection E as <- _;congruence].
all: try solve[injection E as <- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock due];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in *.
assert(Cmid : crepSem.code sh=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u post Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok nt)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in *.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma Ylgh lower p(s:crepSem.state a F)st :
ticks_only p=true ->crepSem.evaluate(p,s)=(None,st) ->
free_layer lower p s=1 /\ rate*(crepSem.clock s-crepSem.clock st)=span p.
Proof.
revert s st;induction p;intros s st T E;try discriminate T;
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
- cbn[ticks_only]in T;apply Bool.andb_true_iff in T as[L R]. rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,s))as[[v|]m]eqn:A;[discriminate|].
destruct(IHp1 _ _ L A)as[X Y];destruct(IHp2 _ _ R E)as[U V].
cbn[free_layer span];unfold sequence_price,rebate;rewrite A,X,U,L;split;[reflexivity|].
pose proof(crepSem.evaluate_clock _ _ _ _ A);pose proof(crepSem.evaluate_clock _ _ _ _ E).
rewrite <-Y,<-V,<-N.mul_add_distr_l;f_equal;lia.
- destruct(crepSem.clock s=?0)eqn:Z;[discriminate|]. apply N.eqb_neq in Z;injection E as <-.
split;[reflexivity|]. change(rate*(crepSem.clock s-(crepSem.clock s-1))=rate).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;apply N.mul_1_r.
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u post,crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
free_layer lower p s + due r post + surplus p post <= seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok nt;
try solve[cbn[surplus seg free_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];
try solve[cbn[surplus];rewrite N.add_0_r;eapply call_segment;eassumption].
all: cbn[surplus seg free_layer cycles]in *;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;
rewrite ?crepSem.fcl_evaluate in E.
all: try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn[due free_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;
repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;
injection E as <- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold Yaji. destruct(crepSem.eval s e)as[w|]; [|injection E as <- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s |+ (v,w))s)in *.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as <- <-.
specialize(IHp st x t post C R cap_ok run ok nt). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay : o<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
unfold rebate.
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay ltac:(intros ->;injection E as <- _;congruence))as left.
destruct o as[o|].
{ assert(Hfalse:ticks_only p1=false).
{ destruct(ticks_only p1)eqn:TT;[|reflexivity].
pose proof(ticks_none _ _ _ _ TT A ltac:(intros[= ->];injection E as <- _;congruence));discriminate. }
rewrite Hfalse. destruct o;injection E as <- <-;cbn[due]in *;lia. }
destruct(ticks_only p1)eqn:T;[destruct(Ylgh lower _ _ _ T A)as[One Paid]|].
all: cbn[due]in left;pose proof(crepSem.evaluate_clock _ _ _ _ A);pose proof(crepSem.evaluate_clock _ _ _ _ E).
all:assert(cs : crepSem.code st=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
all:specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok nt);replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- unfold YbF2. destruct(crepSem.eval s e)as[[w]|]; [|injection E as <- _;congruence].
destruct(negb _)eqn:T;rewrite E;
[specialize(IHp1 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)|specialize(IHp2 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)];
destruct outcome as[[| | | | | | ]|];cbn[due]in *;lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as <- _;congruence].
destruct(negb _)eqn:guard; [|injection E as <- <-;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock s));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [injection E as <- <-;reflexivity || (cbn[due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in *.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok : x<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
assert(entry_clock : crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st rate C ltac:(lia)ltac:(lia)body body_ok ltac:(intros ->;injection E as <- _;congruence))as body_bound.
assert(paid : comparison_cost e+free_layer lower p entry + due x rate <= rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs : crepSem.code st=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YHf due]in *;try solve[injection E as <- <-;cbn[due];lia].
all: pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok nt)as more;
cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;
rewrite N.mul_add_distr_l;lia.
- destruct(crepSem.clock s=?0)eqn:Z;injection E as <- <-;cbn[due crep_block_ticks].
+ congruence.
+ apply N.eqb_neq in Z. change(crepSem.clock(crepSem.dec_clock s))with(crepSem.clock s-1).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem free_steps_bound : table_rate -> forall p(s : crepSem.state a F)r u,crepSem.code s=code0 -> cycles p<=rate ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
free_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all : forall n,segment_bound(free_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok nt;cbn[free_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok nt. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok nt). unfold free_steps;lia.
Qed.
End Segments.
End Qb07.

Module Qa7R.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbgK.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Definition levy(f:funname):nat:=
if bool_decide(f=strlit "bswap64")then 1%nat else
if bool_decide(f=strlit "st_le32")then 1%nat else
if bool_decide(f=strlit "st_be32")then 1%nat else
if bool_decide(f=strlit "u256_from_word")then 1%nat else
if bool_decide(f=strlit "u256_is_zero")then 1%nat else
if bool_decide(f=strlit "u256_bit")then 0%nat else
if bool_decide(f=strlit "u256_add_carry")then 1%nat else
if bool_decide(f=strlit "u256_add")then 1%nat else
if bool_decide(f=strlit "u256_sub")then 2%nat else
if bool_decide(f=strlit "mul64x64")then 1%nat else
if bool_decide(f=strlit "u256_mul")then 2%nat else
if bool_decide(f=strlit "u256_mul_full")then 4%nat else
if bool_decide(f=strlit "u256_divmod")then 1%nat else
if bool_decide(f=strlit "u256_div")then 1%nat else
if bool_decide(f=strlit "u256_to_be32")then 1%nat else
if bool_decide(f=strlit "sha256_block")then 66%nat else
if bool_decide(f=strlit "sha256_pair")then 107%nat else
if bool_decide(f=strlit "keccak_f1600")then 220%nat else
if bool_decide(f=strlit "htab_item")then 1%nat else
if bool_decide(f=strlit "fp_mul")then 20%nat else
if bool_decide(f=strlit "fp_sqr")then 13%nat else
if bool_decide(f=strlit "mod_half")then 1%nat else
if bool_decide(f=strlit "ec_double")then 1%nat else
if bool_decide(f=strlit "ec_add_affine")then 1%nat else
if bool_decide(f=strlit "lst_push")then 1%nat else
if bool_decide(f=strlit "stack_pop")then 1%nat else
if bool_decide(f=strlit "rmd_f")then 2%nat else
if bool_decide(f=strlit "blake2_g")then 1%nat else
if bool_decide(f=strlit "p256_fp_mul")then 19%nat else
if bool_decide(f=strlit "p256_fp_sqr")then 11%nat else
if bool_decide(f=strlit "p256_ec_double")then 1%nat else
if bool_decide(f=strlit "p256_ec_add_affine")then 1%nat else
if bool_decide(f=strlit "fq_mul")then 35%nat else
if bool_decide(f=strlit "bls_fp_add_raw")then 1%nat else
if bool_decide(f=strlit "bls_fp_sub_raw")then 1%nat else
if bool_decide(f=strlit "bls_fp_add")then 1%nat else
if bool_decide(f=strlit "bls_fp_sub")then 1%nat else
if bool_decide(f=strlit "bls_fp_mul")then 22%nat else
if bool_decide(f=strlit "bls_fp_shr1")then 1%nat else
if bool_decide(f=strlit "bls_fp_half_can")then 1%nat else
if bool_decide(f=strlit "bls_fp_from_be48")then 2%nat else
if bool_decide(f=strlit "fp2_set_one")then 1%nat else
if bool_decide(f=strlit "fp2_add")then 2%nat else
if bool_decide(f=strlit "fp2_mul")then 1%nat else
if bool_decide(f=strlit "fp2_mul_xi")then 1%nat else
if bool_decide(f=strlit "fp2_scale")then 1%nat else
if bool_decide(f=strlit "fp6_sub")then 1%nat else
if bool_decide(f=strlit "g1_add")then 1%nat else
if bool_decide(f=strlit "withdrawal_rlp_len")then 2%nat else
if bool_decide(f=strlit "fn_mul")then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["extract_deposit_data";"bal_sort_gt";"keccak256";"_collapse_branch";"bal_sort_gt";"bn_divmnu";"_node_rlp_begin";"ssz_check_offsets";"ssz_fixed_list_count"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["ssz_split_var_list"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["nlz32";"rlp_read_length"]then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["tx_scalar_word";"hdr_word_field";"tx_scalar_u256";"hdr_u256_field"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bal_sort_gt";"tx_scalar_item";"hdr_uint_field"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_step";"_resolve_step";"finish_child"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["is_valid_delegation";"finish_child"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bswap64";"u256_from_word";"u256_add_carry";"u256_divmod";"ec_set_infinity";"ec_set_affine";"p256_set_infinity";"bls_fp_add_raw";"bls_fp_sub_raw";"bls_fp_shr1"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["rmd_f"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bls_fp_mul"]then 6%nat else
if bool_decide(f=strlit "u256_sub")then 1%nat else
if bool_decide(f=strlit "mul64x64")then 1%nat else
if bool_decide(f=strlit "sha256_block")then 49%nat else
if bool_decide(f=strlit "sha256_pair")then 79%nat else
if bool_decide(f=strlit "keccak_f1600")then 137%nat else
if bool_decide(f=strlit "fp_mul")then 15%nat else
if bool_decide(f=strlit "fp_sqr")then 11%nat else
if bool_decide(f=strlit "blake2_g")then 1%nat else
if bool_decide(f=strlit "p256_fp_mul")then 13%nat else
if bool_decide(f=strlit "p256_fp_sqr")then 7%nat else
if bool_decide(f=strlit "fq_mul")then 27%nat else
if bool_decide(f=strlit "op_dispatch")then 5%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["memcpy";"memzero";"memeq";"rlp_item";"htab_find_leaf";"u256_lt"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["sha256_pair";"sha256_block";"memcpy";"memzero";"u256_is_zero";"u256_lt";"nlz32";"bit_length64";"rlp_read_length";"rlp_item_header";"htab_find_leaf";"_collapse_branch";"_node_rlp_finish";"rmd_f";"bls_fp_lt_raw"]then 1%nat else O.
Definition reserve(f:funname) :nat:=
if List.existsb(fun n=>bool_decide(f=strlit n))["modexp"]then 5%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["sort_elems";"is_valid_versioned_hashes";"_rlp_validate_items_body";"_node_rlp_fill";"run_frames";"execute_block";"u256_exp";"htab_first_diff";"htab_truncate";"fp_pow";"fn_pow";"_node_rlp_finish";"state_restore";"set_delegation";"ripemd160_block";"fq12_sqr";"ecp_mul"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_witness_node_body";"htr_request_list";"encode_execution_requests"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bn254_pairing_check";"bn254_pairing_check";"bls_fp_inv_raw";"run_frames"]then 3%nat else
if bool_decide(f=strlit "merkleize")then 4%nat else
if bool_decide(f=strlit "compute_jumpdests")then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["divmnu";"bn_divmnu";"modinv_bin";"trie_walk";"bls_fp_inv_raw";"modexp";"merkleize_progressive";"_decode_witness_node_body"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_mpt_insert_node";"bn254_pairing_check";"block_rlp_length";"is_valid_versioned_hashes";"u256_from_be";"ssz_check_offsets";"ssz_split_var_list";"fq12_mul";"memeq";"divmnu";"run_frames";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with
|Dec _ _ _ q=>calls_pair q
|Seq a b|If _ a b=>calls_pair a || calls_pair b
|Call _ f _=>bool_decide(f=strlit "sha256_pair")
|DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") || calls_pair q
|_=>false end.
Definition cheap(q:prog 64):bool:=match q with
|Seq(Assign _ x _)_=>bool_decide(x=strlit "again")
|Seq(Store(Op _(Var _ x::_))_)_=>bool_decide(x=strlit "q")
|Dec x _ _ _=>bool_decide(x=strlit "left")
|_=>false end.
Fixpoint short_go(q:prog 64):bool:=match q with
|If _ p r=>short_go p || short_go r
|Assign _ x _=>bool_decide(x=strlit "go")
|_=>false end.
Fixpoint delay(q:prog 64):prog 64:=match q with
|If e p r=>If e(delay p)(delay r)
|Assign _ _ _=>q
|_=>Seq Tick q end.
Definition YdCV(q:prog 64):prog 64:=match q with
|Seq(If e(panLang.Return v)panLang.Skip)t=>Seq(If e(panLang.Return v)panLang.Skip)(Seq Tick t)
|_=>Seq Tick q end.
Fixpoint late_many(i:nat) (q:prog 64):=match i with O=>q|Datatypes.S j=>YdCV(late_many j q)end.
Definition sparse(l:nat)(q:prog 64):prog 64:=
match l with O=>q|Datatypes.S i=>if short_go q then prefix i(delay q)else late_many l q end.
Definition YfWT(p:prog 64):bool:=match p with
|Dec x _ _ _=>bool_decide(x=strlit "mid")
|Seq(If _(panLang.Return _)panLang.Skip) (Seq(If _(panLang.Return _)panLang.Skip)_)=>true
|_=>false end.
Definition toll n q:=if cheap q then O else if match q with Dec x _ _ _=>bool_decide(x=strlit "nd")|_=>false end then 2%nat else if Nat.eqb n 2 && YfWT q then 3%nat else if Nat.eqb n 1 && YfWT q then 3%nat else if Nat.eqb n 5 then 4%nat else if Nat.eqb n 4 then(if calls_pair q then 2%nat else O)else n.
Definition settle(p:prog 64):nat:=match p with
|If(Cmp asm.NotEqual(Var Local x)_)_ _=>if bool_decide(x=strlit "result")then 2%nat else O
|If(Cmp asm.Lower(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "op") && N.leb(w2n v)96 then 1%nat else O
|Assign Local x(panLang.Const v)=>if bool_decide(x=strlit "adv") && N.eqb(w2n v)2 then 1%nat else O
|If(Cmp asm.NotEqual(panLang.Load _(Var Local x)) (panLang.Load _(Var Local y))) (panLang.Return _)panLang.Skip=>if bool_decide(x=strlit "a") && bool_decide(y=strlit "b")then 2%nat else O
|If(Cmp asm.Equal(Op asm.And(Op asm.Or _::_))_)_ _=>O
|If(Cmp asm.Equal(Var Local x) (panLang.Const v))_ _=>
if bool_decide(x=strlit "child")then 1%nat else if bool_decide(x=strlit "result")then 2%nat else if(bool_decide(x=strlit "k") && N.eqb(w2n v)0)then 2%nat else if(bool_decide(x=strlit "op") && List.existsb(fun k=>N.eqb(w2n v)k) [2;5;8;10;16;21;26;49;52;55;57;65;69;74;80;82;87;92;241;245]) ||
(bool_decide(x=strlit "n") && (N.eqb(w2n v)20 || N.eqb(w2n v)32))then 1%nat else O
|If _(Seq(Assign _ x _)_)_=>if bool_decide(x=strlit "adv")then 1%nat else O
|_=>O end.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with
|Dec v sh e q=>Dec v sh e(mark n q)
|Seq a b=>Seq(mark n a)(prefix(settle a) (mark n b))
|If e a b=>If e(mark n a)(mark n b)
|While e q=>While e(sparse(toll n q)(mark n q))
|Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es
|DecCall v sh f es q=>DecCall v sh f es(mark n q)
|_=>p end.
Definition stamp(d:decl 64):=match d with
|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;
body:=prefix(levy(name f))(mark(reserve(name f))(body f));fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End Qa7R.

Module QdgB.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbi6 Qbs7 QbVM Qb07.
Import Qa7R.
Definition prgs:=List.map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))Qa7R.down.
Definition fee_step r(f:funname->N):=
let m:=alist_to_fmap(List.map(fun p=>(fst p,invoice f r(fst p) (snd p)))prgs)in
fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r(n:nat):funname->N:=match n with O=>fun _=>0 | Datatypes.S k=>fee_step r(fees r k)end.
Definition fee5:=fees 5 26.
Definition entry_ok(f:funname->N) (p:funname * crepLang.prog 64):=
andb(N.leb(invoice f 5(fst p) (snd p)) (f(fst p))) (N.leb(cycles f 5(snd p))5).
Lemma checked_table:List.forallb(entry_ok fee5)prgs=true /\ fee5(strlit "main")<=5.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate5 : table_rate fee5 5(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Qa7R.down)).
Proof.
intros name ns p H;rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct(ALOOKUP Qa7R.down name)as[[args body]|]eqn:L; [|discriminate]. injection H as <- <-.
apply ALOOKUP_In in L.
pose proof(proj1 checked_table)as T.
rewrite List.forallb_forall in T.
specialize(T(name,crep_arith.simp_prog body) (List.in_map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))_ _ L)).
unfold entry_ok in T. rewrite Bool.andb_true_iff,!N.leb_le in T. exact T.
Qed.
End QdgB.

Module Qb7C.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbgK.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Definition reserve(f:funname) :nat:=
if bool_decide(f=strlit "merkleize")then 4%nat else
if bool_decide(f=strlit "run_frames")then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["merkleize_progressive";"process_general_purpose_requests"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["memeq";"validate_headers";"_decode_witness_node_body";"trie_walk";"sort_elems";"compute_jumpdests";"is_valid_versioned_hashes"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with
|Dec _ _ _ q=>calls_pair q
|Seq a b|If _ a b=>calls_pair a || calls_pair b
|Call _ f _=>bool_decide(f=strlit "sha256_pair")
|DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") || calls_pair q
|_=>false end.
Definition toll n q:=if Nat.eqb n 4 then(if calls_pair q then 1%nat else O)else n.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with
|Dec v sh e q=>Dec v sh e(mark n q)
|Seq a b=>Seq(mark n a)(mark n b)
|If e a b=>If e(mark n a)(mark n b)
|While e q=>While e(prefix(toll n q)(mark n q))
|Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es
|DecCall v sh f es q=>DecCall v sh f es(mark n q)
|_=>p end.
Definition stamp(d:decl 64):=match d with
|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;
body:=mark(reserve(name f))(body f);fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End Qb7C.

Module QcoV.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import Qbi8 Qbhn Qbi9 Qbja Qbjb Qbjc.
Local Open Scope fmap_scope.
Import QaQT.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Section Meter.
Context {a:N} {F:Type}.
Definition entry_fee(n:funname):nat:=
if bool_decide(n=strlit "sha256_block")then 25%nat else
if bool_decide(n=strlit "sha256_pair")then 43%nat else
if bool_decide(n=strlit "fq_mul")then 8%nat else O.
Fixpoint cticks(k:nat)(p:crepLang.prog a) :=
match k with O=>p | Datatypes.S j=>crepLang.Seq crepLang.Tick(cticks j p)end.
Definition billed(m:fmap funname(list N*crepLang.prog a)):=
FMAP_MAP2(fun '(name,(ns,p))=>(ns,cticks(entry_fee name)p))m.
Definition charge(s:crepSem.state a F):=crepSem.set_code(billed(crepSem.code s))s.
Definition code_rel ctxt m :=crep_to_loopProof.code_rel ctxt(billed m).
Definition rels(s:crepSem.state a F) (t:loopSem.state a F)ctxt l:=
state_rel s t /\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
globals_rel(crepSem.globals s) (globals t) /\ code_rel ctxt(crepSem.code s) (code t) /\
locals_rel ctxt l(crepSem.locals s) (locals t).
Lemma rels_clock s t ctxt l :rels s t ctxt l -> crepSem.clock s=clock t.
Proof. intros(S&_);apply S. Qed.
Lemma billed_lookup m f ns p:FLOOKUP m f=Some(ns,p) ->
FLOOKUP(billed m)f=Some(ns,cticks(entry_fee f)p).
Proof. intros H;unfold billed;rewrite FLOOKUP_FMAP_MAP2,H;reflexivity. Qed.
Lemma eval_charge s:crepSem.eval(charge s)=crepSem.eval s.
Proof. apply crepProps.eval_set_code. Qed.
End Meter.
Definition simulation_within {a F} (p : crepLang.prog a) (s : crepSem.state a F)budget :=
forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) -> res<>Some crepSem.Error -> rels s t ctxt l ->
exists ck u,ck<=budget /\
evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(nc_res res,u) /\
state_rel s1 u /\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\
nc_post ctxt l res s1 u.


Definition atomic {a}(p:crepLang.prog a):Prop:=match p with
| crepLang.Dec _ _ _|crepLang.Seq _ _|crepLang.If _ _ _|crepLang.While _ _|crepLang.Call _ _ _=>False
| _=>True end.
Lemma atom_code {a F} p(s:crepSem.state a F)r u:atomic p ->
crepSem.evaluate(p,s)=(r,u) -> crepSem.evaluate(p,charge s)=(r,charge u).
Proof.
destruct p;cbn[atomic];intros A E;try contradiction;
rewrite crepSem.evaluate_eqn in E|-*;cbn[crepSem.evaluate_body]in E|-*;
rewrite ?eval_charge;
try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;
cbn[charge crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];
repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;
try solve[injection E as <- <-;reflexivity].
Qed.
Section Source.
Context {a:N} {F:Type}.
Theorem source_block_simulation(p:crepLang.prog a)b : crep_block_ticks p=Some b ->
atomic p -> forall s:crepSem.state a F,simulation_within p s b.
Proof.
intros P A s r u t ctx l E ok R.
destruct(Qbi8.source_block_simulation p b P(charge s)r(charge u)t ctx l
(atom_code _ _ _ _ A E)ok R)as(k&v&B&T&S&M&G&C&Post).
exists k,v;repeat(split;[assumption|]);destruct r as[[]|];exact Post.
Qed.
Theorem comp_exp_preserves_eval : forall(s:crepSem.state a F) (e : crepLang.exp a)v t ctxt tmp l p le ntmp nl,
crepSem.eval s e = SOME v /\
state_rel s t /\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
globals_rel(crepSem.globals s) (globals t) /\
code_rel ctxt(crepSem.code s) (code t) /\
locals_rel ctxt l(crepSem.locals s) (locals t) /\
compile_exp ctxt tmp l e = (p, (le, (ntmp,nl))) /\
vmax ctxt < tmp ->
exists ck st,evaluate(nested_seq p,set_clock(clock t + ck)t) = (NONE,st) /\
eval st le = SOME(wlab_wloc v) /\
state_rel s st /\ mem_rel(crepSem.memory s) (memory st) (crepSem.memaddrs s) /\
globals_rel(crepSem.globals s) (globals st) /\
code_rel ctxt(crepSem.code s) (code st) /\
locals_rel ctxt nl(crepSem.locals s) (locals st).
Proof.
intros s e v t ctxt tmp l p le ntmp nl H.
pose proof(crep_to_loopProof.comp_exp_preserves_eval(charge s)e v t ctxt tmp l p le ntmp nl)as X.
rewrite eval_charge in X. exact(X H).
Qed.
End Source.
End QcoV.

Module QdWF.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import Qbi8 Qbhn Qbi9 Qbja Qbjb Qbjc.
Local Open Scope fmap_scope.
Import QaQT.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Import QcoV.
Lemma expression_clock_witness {a F} ps price(s : crepSem.state a F)t ctxt l ck st :
YaCb ps=Some price -> rels s t ctxt l ->
evaluate(nested_seq ps,set_clock(clock t+ck)t)=(None,st) ->
crepSem.clock s=clock st -> ck=price.
Proof. exact(QaGM.expression_clock_witness ps price(charge s)t ctxt l ck st). Qed.
Section Grades.
Context {a : N} {F : Type}.

Theorem sequence_simulation(c1 c2:crepLang.prog a) (s:crepSem.state a F)m n :
simulation_within c1 s m ->
(forall u,crepSem.evaluate(c1,s)=(None,u) -> simulation_within c2 u(n u)) ->
simulation_within(crepLang.Seq c1 c2)s(sequence_price c1 s m n).
Proof.
intros first next res s1 t ctxt l H Hne Hr. unfold sequence_price.
rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H.
rewrite crepSem.fcl_evaluate in H.
destruct(crepSem.evaluate(c1,s))as[r1 st]eqn:E1.
assert(ok : r1<>Some crepSem.Error)by(intros ->;injection H as <- _;exact(Hne eq_refl)).
destruct(first r1 st t ctxt l E1 ok Hr)as(ck1 & t1 & B1 & T1 & R1 & R2 & R3 & R4 & P1).
destruct r1 as[r|].
- injection H as <- <-. exists ck1,t1;split; [exact B1|]. split.
+ cbn[compile];rewrite ev_Seq,T1. destruct r;reflexivity.
+ repeat(split; [assumption|]);exact P1.
- cbn[nc_res nc_post]in T1,P1.
destruct(next st eq_refl res s1 t1 ctxt l H Hne(conj R1(conj R2(conj R3(conj R4 P1)))))
as(ck2 & t2 & B2 & T2 & S1 & S2 & S3 & S4 & P2).
exists(ck1+ck2),t2;split; [lia|]. split.
+ assert(ok1 : (None : option(result a))<>Some TimeOut)by discriminate.
pose proof(evaluate_add_clock_eq _ _ _ _ ck2(conj T1 ok1))as T.
rewrite set_clock_set_clock in T;cbn[clock set_clock]in T;rewrite <-N.add_assoc in T.
cbn[compile];rewrite ev_Seq,T;exact T2.
+ repeat(split; [assumption|]);exact P2.
Qed.
End Grades.
Section Grades.
Context {a : N} {F : Type}.
Theorem branch_simulation(s : crepSem.state a F)e c1 c2 m n :
simulation_within c1 s m -> simulation_within c2 s n ->
simulation_within(crepLang.If e c1 c2)s(branch_price s e m n).
Proof.
intros yes no res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold branch_price.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as <- _;congruence].
set(c := if negb(bool_decide(w = n2w 0))then c1 else c2)in H.
pose proof Hr as before. destruct Hr as(R1 & R2 & R3 & R4 & R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt + 1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok & Le & El).
assert(Hv : vmax ctxt < vmax ctxt + 1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt + 1)l np le tmp nl
(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))
as(ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert(fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yamt e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np R5 Ok S5)as Hl'.
set(st' := set_var tmp(Word w)st).
assert(Hr' : rels s st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
assert(choose : simulation_within c s(if negb(bool_decide(w=n2w 0))then m else n)).
{ unfold c;destruct(negb _);assumption. }
destruct(choose res s1 st' ctxt l H Hne Hr')
as(ck2 & t1 & B & T & Q1 & Q2 & Q3 & Q4 & P).
assert(Hbr : forall k,evaluate(nested_seq(np ++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (compile ctxt l c1) (compile ctxt l c2)l]),
set_clock(clock t + (ck1 + k))t) =
let '(r,s0) := cut_res l(evaluate(compile ctxt l c,set_clock(clock st + k)st'))
in match r with NONE => evaluate(Skip,s0) | _ => (r,s0)end).
{ intros k. assert(Hnt : (NONE : option(result a)) <> SOME TimeOut)by discriminate.
rewrite(ev_nested_app _ _ _ _(ev_add1 _ _ _ _ _ E Hnt k)). cbn[nested_seq].
rewrite ev_Seq, (ev_Assign _ _ _(Word w))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite ev_Seq. rewrite evaluate_eqn;cbn[evaluate_body].
cbn[set_var set_locals set_clock locals get_var_imm]. rewrite lookup_insert.
destruct(decide(tmp = tmp))as[_|]; [|congruence]. cbv beta iota zeta.
cbn[word_cmp]. unfold c. destruct(negb _);reflexivity. }
destruct res as[r|].
- exists(ck1 + ck2),t1. split; [lia|]. split.
+ rewrite Hbr. change(clock st)with(clock st'). rewrite T.
destruct r;reflexivity.
+ repeat(split; [assumption|]). exact P.
- cbn[nc_res nc_post]in T,P.
assert(Hnt : (NONE : option(result a)) <> SOME TimeOut)by discriminate.
pose proof(ev_add1 _ _ _ _ _ T Hnt 1)as T1.
exists(ck1 + (ck2 + 1)),
(dec_clock(set_locals(inter(locals t1)l) (set_clock(clock t1 + 1)t1))).
split; [lia|]. split.
+ rewrite Hbr. change(clock st)with(clock st'). rewrite T1.
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|exfalso;apply Hn;apply P].
match goal with |- context[(clock ?x =? 0)] =>
replace(clock x =? 0)with false
by(symmetry;apply N.eqb_neq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. apply ev_Skip.
+ split.
{ destruct Q1 as(A1 & A2 & A3 & A4 & A5 & A6 & A7). unfold state_rel. loop_cbn.
repeat split;try assumption. lia. }
split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
Qed.
End Grades.
Section Grades.
Context {a : N} {F : Type}.
Theorem declaration_simulation(s : crepSem.state a F)v e prog b :
(forall w,crepSem.eval s e=Some w ->
let u:=crepSem.set_locals(crepSem.locals s |+ (v,w))s in simulation_within prog u(b u)) ->
simulation_within(crepLang.Dec v e prog)s(Yaji s v e b).
Proof.
intros IH res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold Yaji.
destruct(crepSem.eval s e)as[value|]eqn:Ee; [|injection H as <- _;congruence].
set(sv := crepSem.set_locals(crepSem.locals s |+ (v,value))s)in H.
destruct(crepSem.evaluate(prog,sv))as[r0 st0]eqn:Ep. injection H as <- <-.
pose proof Hr as before. destruct Hr as(R1 & R2 & R3 & R4 & R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt + 1)l e)as[p[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok & Le & El).
assert(Hv : vmax ctxt < vmax ctxt + 1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt + 1)l p le tmp nl
(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))
as(ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert(fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yamt e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ p R5 Ok S5)as Hl'.
set(st1 := set_var tmp(wlab_wloc value)st).
assert(Hvt : vmax ctxt < tmp)by lia.
assert(Hr1 : rels sv st1(dec_ctxt ctxt v tmp) (insert tmp tt l)).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply dec_locals_rel;assumption. }
destruct(IH value eq_refl r0 st0 st1 _ _ Ep Hne Hr1)
as(ck2 & t1 & bound & T & Q1 & Q2 & Q3 & Q4 & P).
exists(ck1 + ck2),t1. split; [lia|]. split.
{ rewrite ev_Seq.
assert(Hnt : (NONE : option(result a)) <> SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ E Hnt ck2). cbv beta iota.
rewrite ev_Seq, (ev_Assign _ _ _(wlab_wloc value))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite set_var_set_clock. change(clock st)with(clock st1).
exact T. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].

assert(Hpost : (r0 = NONE \/ (exists n,r0 = SOME(crepSem.Break n)) \/
(exists n,r0 = SOME(crepSem.Continue n))) ->
locals_rel ctxt l(crepSem.res_var(crepSem.locals st0)
(v,FLOOKUP(crepSem.locals s)v)) (locals t1)).
{ intros Hr0.
assert(P' : locals_rel(dec_ctxt ctxt v tmp) (insert tmp tt l) (crepSem.locals st0) (locals t1))
by(destruct Hr0 as[->|[[n ->]|[n ->]]];exact P).
apply(dec_post ctxt l v tmp); [apply R5|apply R5|exact Hvt|exact P'|].
intros pv Hpv. destruct(proj2(proj2(proj2 R5))v pv Hpv)as(n0 & Hn0 & Hn0d & _).
exists n0. split; [exact Hn0|]. split; [exact Hn0d|].
pose proof(lookup_of_locals_rel ctxt l _ _ v pv n0 Hl' Hpv Hn0)as Hlk.
assert(Hn0t : n0 <> tmp)by(pose proof(proj1(proj2 R5)_ _ Hn0);lia).
rewrite(unassigned_vars_evaluate_same(compile(dec_ctxt ctxt v tmp) (insert tmp tt l)prog)
(set_clock(clock st1 + ck2)st1) (nc_res r0)t1 n0(wlab_wloc pv)).
- cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0 = tmp)); [contradiction|exact Hlk].
- split; [exact T|]. split.
{ destruct Hr0 as[->|[[n ->]|[n ->]]];cbn[nc_res];
[left;reflexivity|right;right;eexists;reflexivity|right;left;eexists;reflexivity]. }
split.
{ cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0 = tmp)); [contradiction|exact Hlk]. }
split.
{ apply not_mem_context_assigned_mem_gt. split; [apply dec_ctxt_max; [apply R5|exact Hvt]|].
split; [|cbn[dec_ctxt vmax];pose proof(proj1(proj2 R5)_ _ Hn0);lia].
intros v' m Hf. cbn[dec_ctxt vars]in Hf. rewrite FLOOKUP_UPDATE in Hf.
destruct(decide(v = v'))as[->|Hne'].
- injection Hf as <-. exact Hn0t.
- intros Heq. apply Hne'. rewrite <- Heq in Hf.
exact(proj1 R5 v v' n0 n0(conj Hn0(conj Hf eq_refl))). }
apply member_cutset_survives_comp_prog. unfold pred_set.IN in *. rewrite domain_insert.
right;exact Hn0d. }
destruct r0 as[[]|];cbn[nc_post];try exact Logic.I.
- congruence.
- apply Hpost;right;left;eexists;reflexivity.
- apply Hpost;right;right;eexists;reflexivity.
- apply Hpost;left;reflexivity.
Qed.
End Grades.
Section WhilePrice.
Context {a : N} {F : Type}.
Variable e : crepLang.exp a.
Variable c : crepLang.prog a.
Variables budget body : crepSem.state a F -> N.
Theorem while_step s limit :
(forall w,crepSem.eval s e=Some(panSem.Word w) -> w<>n2w 0 -> crepSem.clock s<>0 ->
simulation_within c(crepSem.dec_clock s) (body(crepSem.dec_clock s))) ->
(crepSem.eval s e=Some(panSem.Word(n2w 0)) -> comparison_cost e+2<=limit) ->
(forall w r st,crepSem.eval s e=Some(panSem.Word w) -> w<>n2w 0 ->
crepSem.clock s<>0 -> crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->
comparison_cost e+body(crepSem.dec_clock s)+YHf r(budget st)<=limit /\
((r=None \/ r=Some(crepSem.Continue 0)) -> simulation_within(crepLang.While e c)st(budget st))) ->
simulation_within(crepLang.While e c)s limit.
Proof.
intros priced_body exit_price Yagh.
intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as <- _;congruence].
assert(Hk : crepSem.clock s = clock t)by apply(rels_clock _ _ _ _ Hr).
assert(Hsub : domain l SUBSET domain(locals t))by apply Hr.
destruct Hr as(R1 & R2 & R3 & R4 & R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt + 1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok & Le & El).
assert(Hv : vmax ctxt < vmax ctxt + 1)by lia.
destruct(negb(bool_decide(w = n2w 0)))eqn:Ew.
- destruct(crepSem.clock s =? 0)eqn:Ec.
+  
injection H as <- <-. apply N.eqb_eq in Ec.
exists 0, (set_locals LN(set_locals(inter(locals t)l)t)).
split; [lia|]. rewrite set_clock_add0. split.
{ rewrite ev_Loop_eq. cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with |- context[(clock ?x =? 0)] =>
replace(clock x =? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_locals];lia)end.
reflexivity. }
split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
reflexivity.
+  
apply N.eqb_neq in Ec.
set(u := dec_clock(set_locals(inter(locals t)l)t)).
assert(Hru : rels(crepSem.dec_clock s)u ctxt l).
{ split; [unfold u;pose proof R1 as R1';srel R1'|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
assert(Ee' : crepSem.eval(crepSem.dec_clock s)e = SOME(panSem.Word w))
by(rewrite crepProps.eval_dec_clock;exact Ee).
pose proof Hru as before. destruct Hru as(U1 & U2 & U3 & U4 & U5).
destruct(comp_exp_preserves_eval(crepSem.dec_clock s)e _ u ctxt(vmax ctxt + 1)l np le tmp nl
(conj Ee' (conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))
as(ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert(fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yamt e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
set(st' := set_var tmp(Word w)st).
assert(Hr' : rels(crepSem.dec_clock s)st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
destruct(crepSem.evaluate(c,crepSem.dec_clock s))as[r s1']eqn:Ecv.
assert(Hrne : r <> SOME crepSem.Error)
by(intros ->;cbn in H;injection H as <- _;congruence).
assert(nw : w<>n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
destruct(Yagh _ _ _ eq_refl nw Ec eq_refl)as[cost next].
destruct(priced_body w eq_refl nw Ec r s1' st' ctxt l Ecv Hrne Hr')
as(ck2 & t2 & B2 & T & Q1 & Q2 & Q3 & Q4 & P).
set(q:=nc_res r)in T.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
assert(Htop : forall K,evaluate(Loop l(nested_seq(np ++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,set_clock(clock t + (ck1 + K))t) =
match(let '(r,s0) := cut_res l(evaluate(Seq(compile ctxt l c) (loopLang.Continue 0),
set_clock(clock st' + K)st'))in
match r with NONE => evaluate(Skip,s0) | _ => (r,s0)end)with
| (NONE,s) => evaluate(Loop l(nested_seq(np ++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,s)
| (SOME(Continue 0),s) => evaluate(Loop l(nested_seq(np ++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,s)
| (SOME(Break 0),s) => cut_res l(NONE,s)
| (res,s) => (exit_loop res,s)
end).
{ intros K. rewrite ev_Loop_eq,cut_entry by(first[exact Hsub|rewrite <- Hk;exact Ec]).
cbv beta iota. change(dec_clock(set_locals(inter(locals t)l)t))with u.
rewrite HB. reflexivity. }
assert(Hnt : forall r',q = SOME r' -> r' <> TimeOut ->
forall j,evaluate(compile ctxt l c,set_clock(clock st' + (ck2 + j))st') =
(q,set_clock(clock t2 + j)t2))
by(intros r' -> Hr'' j;apply ev_add1; [exact T|intros Hc;injection Hc as Hc;exact(Hr'' Hc)]).
destruct r as[[ | | k | k | vs | eid | f]|];subst q.
* congruence.
*  
injection H as <- <-. exists(ck1 + ck2),t2. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
destruct k as[|k].
-- injection H as <- <-.
exists(ck1 + (ck2 + 1)), (set_locals(inter(locals t2)l)t2). split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Break 0)eq_refl ltac:(discriminate)1).
cbn beta iota. cbn[cut_res IS_SOME]. apply cut_exit. apply P. }
split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
-- injection H as <- <-. exists(ck1 + ck2),t2. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' + ck2)with(clock st' + (ck2 + 0))by lia.
rewrite(Hnt(Break(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*  
destruct k as[|k].
-- destruct(next ltac:(auto)res s1 t2 ctxt l H Hne
(conj Q1(conj Q2(conj Q3(conj Q4 P)))))
as(ck3 & t3 & B3 & T3 & W1 & W2 & W3 & W4 & P3).
exists(ck1 + (ck2 + ck3)),t3. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Continue 0)eq_refl ltac:(discriminate)ck3).
cbn[nc_res cut_res IS_SOME]. cbv beta iota zeta. cbn[compile]in T3.
rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-- injection H as <- <-. exists(ck1 + ck2),t2. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' + ck2)with(clock st' + (ck2 + 0))by lia.
rewrite(Hnt(Continue(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*  
injection H as <- <-. exists(ck1 + ck2),t2. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
injection H as <- <-. exists(ck1 + ck2),t2. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
injection H as <- <-. exists(ck1 + ck2),t2. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
destruct(next ltac:(auto)res s1 t2 ctxt l H Hne(conj Q1(conj Q2(conj Q3(conj Q4 P)))))
as(ck3 & t3 & B3 & T3 & W1 & W2 & W3 & W4 & P3).
exists(ck1 + (ck2 + ck3)),t3. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq.
assert(Hnt0 : (NONE : option(result a)) <> SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ T Hnt0 ck3). cbv beta iota.
unfold_eval. cbv beta iota. cbn[cut_res IS_SOME]. cbv beta iota zeta.
cbn[compile]in T3. rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-  
injection H as <- <-.
set(u := set_locals(inter(locals t)l)t).
assert(Hru : rels s u ctxt l).
{ split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
pose proof Hru as before. destruct Hru as(U1 & U2 & U3 & U4 & U5).
destruct(comp_exp_preserves_eval s e _ u ctxt(vmax ctxt + 1)l np le tmp nl
(conj Ee(conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))
as(ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert(fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yamt e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
set(st' := set_var tmp(Word w)st).
assert(Hl2 : locals_rel ctxt l(crepSem.locals s) (locals st'))
by(apply locals_rel_insert_gt_vmax;split; [exact Hl'|lia]).
assert(wz : w=n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
pose proof Ee as zero_guard;rewrite wz in zero_guard;pose proof(exit_price ltac:(congruence))as exit_bound.
exists(ck1 + 2), (set_locals(inter(locals st')l)st'). split; [lia|]. split.
{ rewrite ev_Loop_eq. replace(clock t + (ck1 + 2))with(clock t + ((ck1 + 1) + 1))by lia.
rewrite cut_entry2 by exact Hsub. cbv beta iota. change(set_locals(inter(locals t)l)t)with u.
rewrite HB. unfold_eval. cbv beta iota.
cbn[cut_res IS_SOME]. cbv beta iota.
change(set_clock(clock st + 1) (set_var tmp(Word w)st))with(set_clock(clock st' + 1)st').
apply cut_exit. apply Hl2. }
split; [unfold st';srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_cut;exact Hl2.
Qed.
Hypothesis priced_body : forall s,simulation_within c s(body s).
Hypothesis exit_price : forall s,crepSem.eval s e=Some(panSem.Word(n2w 0)) ->
comparison_cost e + 2 <= budget s.
Hypothesis Yagh : forall s w r st,crepSem.eval s e=Some(panSem.Word w) -> w<>n2w 0 ->
crepSem.clock s<>0 -> crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->
comparison_cost e + body(crepSem.dec_clock s) + YHf r(budget st) <= budget s.
End WhilePrice.
End QdWF.

Module QdWG.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import Qbi8.
Local Open Scope fmap_scope.
Import Qbjc QcoV.
Section Calls.
Context {a : N} {F : Type}.
Definition priced_execution p(s : crepSem.state a F)budget :=
forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) -> res<>Some crepSem.Error -> rels s t ctxt l ->
exists ck q u,ck<=budget /\
evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(q,u) /\
state_rel s1 u /\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\
q=nc_res res /\ nc_post ctxt l res s1 u.
Lemma execution_price p s b : priced_execution p s b <-> simulation_within p s b.
Proof.
split;intros R res st t ct l H ok entry;destruct(R _ _ _ _ _ H ok entry).
- destruct H0 as(q & u & B & E & S & M & G & C & -> & P).
eexists;exists u;repeat(split; [eassumption|]);exact P.
- destruct H0 as(u & B & E & S & M & G & C & P).
eexists;exists(nc_res res),u;repeat(split; [eassumption|]);auto.
Qed.
Lemma pay_body ctx live(p:crepLang.prog a)k(t:loopSem.state a F)n q u:
evaluate(compile ctx live p,set_clock n t)=(q,u) ->
evaluate(compile ctx live(cticks k p),set_clock(n+N.of_nat k)t)=(q,u).
Proof.
intros R;induction k;[rewrite N.add_0_r;exact R|].
cbn[cticks compile];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fcl_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body clock set_clock].
rewrite(proj2(N.eqb_neq(n+N.of_nat(Datatypes.S k))0)ltac:(lia)).
cbv beta iota. unfold dec_clock;cbn[clock set_clock].
replace(n+N.of_nat(Datatypes.S k)-1)with(n+N.of_nat k)by lia. exact IHk.
Qed.
Theorem reachable_call_simulation(s : crepSem.state a F)caltyp fname argexps callee handler :
(forall p st,call_entry s fname argexps p st -> simulation_within p st callee) ->
(forall rts eid ph p st u,caltyp=Some(rts,Some(eid,ph)) -> call_entry s fname argexps p st ->
crepSem.evaluate(p,st)=(Some(crepSem.Exception eid),u) ->
simulation_within ph(crepSem.set_locals(crepSem.locals s)u)handler) ->
simulation_within(crepLang.Call caltyp fname argexps)s
(comparisons argexps + (if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee fname)) + callee + YzP caltyp handler).
Proof.
intros child handle. apply execution_price. intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(OPT_MMAP(crepSem.eval s)argexps)as[args|]eqn:Ea;
[|injection H as <- _;congruence].
destruct(crepSem.lookup_code(crepSem.code s)fname args(LENGTH args))
as[[prog0 newlocals]|]eqn:Elc; [|injection H as <- _;congruence].
unfold crepSem.lookup_code in Elc.
destruct(FLOOKUP(crepSem.code s)fname)as[[ns prog]|]eqn:Ecode; [|discriminate].
destruct(LENGTH ns =? LENGTH args)eqn:Elen; [|discriminate].
destruct(ALL_DISTINCT ns)eqn:Edn; [|discriminate].
cbn[andb]in Elc. injection Elc as <- <-.
cbv beta iota in H. rewrite ?crepSem.fix_clock_evaluate in H.
destruct(match caltyp with NONE => false | SOME(rts,_) => negb(ALL_DISTINCT rts)end)
eqn:Ert; [injection H as <- _;congruence|].
pose proof Hr as Hr0. destruct Hr as(R1 & R2 & R3 & R4 & R5).
pose proof(billed_lookup _ _ _ _ Ecode)as Ebill.
destruct(proj2 R4 fname ns _ Ebill)as(loc & len & Hf & Hlen & _).
apply N.eqb_eq in Elen.
cbn[compile].
destruct(compile_exps ctxt(vmax ctxt + 1)l argexps)as[p[les[tmp nl]]]eqn:C.
destruct(call_args(charge s)t ctxt l argexps args p les tmp nl Hr0(eq_trans(f_equal(fun e=>OPT_MMAP e argexps) (eval_charge s))Ea)C)
as(ck1 & st2 & Eargs & Hgv & S1 & S2 & S3 & S4 & S5 & Hlles).
change(state_rel s st2)in S1.
change(code_rel ctxt(crepSem.code s) (code st2))in S4.
assert(fee : ck1<=comparisons argexps).
{ pose proof(Eargs 0)as E. assert(delta : YaGT(p++MAP2 Assign(gen_temps tmp(LENGTH les))les)=Some(comparisons argexps)).
{ rewrite <-(N.add_0_r(comparisons argexps));apply YclL; [apply Yctr;eapply YclM; [apply Forall_forall;intros;apply Yamt|exact C]|apply YdG6]. }
pose proof(YdFb _ _ delta _ _ _ E).
assert(same : clock t=clock st2)by(rewrite <- (rels_clock _ _ _ _ Hr0);apply S1).
cbn[clock set_clock]in *;lia. }
assert(Hdest : find_lab ctxt fname = loc)by(unfold find_lab;rewrite Hf;reflexivity).
rewrite Hdest.
set(lns := GENLIST I len)in *.
set(nargs := gen_temps tmp(LENGTH les))in *.
set(env := fromAList(ZIP(lns,MAP wlab_wloc args))).
set(nctxt := ctxt_fc(target ctxt) (funcs ctxt)ns lns).
set(body := ocompile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog)).
assert(Hlns : LENGTH lns = len)by(unfold lns;apply LENGTH_GENLIST_c).
assert(Hcode2 : lookup loc(code st2) = SOME(lns,body)).
{ destruct(proj2 S4 fname ns _ Ebill)as(loc' & len' & Hf' & Hlen' & Hlook').
rewrite Hf in Hf'. injection Hf' as <- <-. exact Hlook'. }
assert(Hfind : forall k,find_code(SOME loc) (MAP wlab_wloc args) (code(set_clock k st2)) =
SOME(env,body)).
{ intros k. cbn[find_code code set_clock]. rewrite Hcode2.
replace(LENGTH(MAP wlab_wloc args) =? LENGTH lns)with true; [reflexivity|].
symmetry;apply N.eqb_eq. rewrite Hlns, <- Hlen,Elen, !LENGTH_length,length_map.
reflexivity. }
assert(Hgv' : forall k,get_vars nargs(set_clock k st2) = SOME(MAP wlab_wloc args))
by(intros k;rewrite get_vars_set_clock;exact Hgv).
assert(Hk : crepSem.clock s = clock st2)by apply S1.
assert(Hsub : domain l SUBSET domain(locals st2))by apply S5.
assert(Hseq : forall extra rt1 rt2,
evaluate(nested_seq(p ++ MAP2 Assign nargs les ++ [Call rt1(SOME loc)nargs rt2]),
set_clock(clock t + (ck1 + extra))t) =
let '(r,s0) := evaluate(Call rt1(SOME loc)nargs rt2,set_clock(clock st2 + extra)st2)in
match r with NONE => evaluate(Skip,s0) | _ => (r,s0)end).
{ intros extra rt1 rt2. rewrite app_assoc, (ev_nested_app _ _ _ _(Eargs extra)).
cbn[nested_seq]. apply ev_Seq. }
assert(Hrd : forall rts,ALL_DISTINCT rts = true ->
ALL_DISTINCT(rt_vars(vars ctxt)rts(vmax ctxt + 1)) = true)
by(intros rts Hrts;apply all_distinct_ctxt_lookup_all_distinct;split; [exact Hrts|apply R5]).
destruct(crepSem.clock s =? 0)eqn:Eck.
{  
injection H as <- <-. apply N.eqb_eq in Eck.
destruct caltyp as[[rts hdl]|].
- cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
exists ck1, (SOME TimeOut), (set_locals LN(set_locals(inter(locals st2)l)st2)). split; [cbn[YzP];lia|]. split.
+ replace ck1 with(ck1 + 0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. rewrite(Hrd rts Ert). cbn[negb].
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with |- context[(clock ?x =? 0)] =>
replace(clock x =? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+ split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity.
- exists ck1, (SOME TimeOut), (set_locals LN st2). split; [cbn[YzP];lia|]. split.
+ replace ck1 with(ck1 + 0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. cbn[IS_SOME].
match goal with |- context[(clock ?x =? 0)] =>
replace(clock x =? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+ split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity. }
apply N.eqb_neq in Eck.
match type of H with context[crepSem.evaluate(prog, ?sb0)] =>
destruct(crepSem.evaluate(prog,sb0))as[rb stb]eqn:Eb;set(sb := sb0)in * end.
set(tb := set_clock(clock st2 - 1) (set_locals env st2)).
assert(Hrb : rels sb tb nctxt(list_to_num_set lns)).
{ assert(Hdl : ALL_DISTINCT lns = true).
{ unfold lns. apply ALL_DISTINCT_GENLIST. intros m1 m2(_ & _ & Hm). exact Hm. }
assert(Hm : MAP(crepSem.eval s)argexps = MAP SOME args)by(apply opt_mmap_eq_some;exact Ea).
assert(Hf' : FLOOKUP(funcs ctxt)fname = SOME(loc,LENGTH lns))by(rewrite Hlns;exact Hf).
assert(HL1 : LENGTH ns = LENGTH lns)by lia.
assert(HL2 : LENGTH args = LENGTH lns)by lia.
destruct(call_preserve_state_code_locals_rel ns lns args(charge s)st2 ctxt l fname argexps(cticks(entry_fee fname)prog)loc
(conj Edn(conj Hdl(conj HL1(conj HL2
(conj S1(conj S2(conj S3(conj S4(conj S5(conj Ebill(conj Hf' (eq_trans(f_equal(fun e=>MAP e argexps) (eval_charge s))Hm)))))))))))))
as(C1 & C2 & C3).
split; [exact C1|]. split; [exact S2|]. split; [exact S3|]. split; [exact C2|exact C3]. }
assert(Hrbne : rb <> SOME crepSem.Error).
{ intros ->. cbv beta iota in H. injection H as <- _. congruence. }
assert(entered : call_entry s fname argexps prog sb).
{ exists args,ns;repeat(split; [assumption|]);reflexivity. }
destruct(proj2(execution_price prog sb callee) (child prog sb entered)rb stb tb nctxt(list_to_num_set lns)
Eb Hrbne Hrb)as(raw & q & t1 & B2 & T0 & Q1 & Q2 & Q3 & Q4 & Eq & P).
set(ck2:=raw+N.of_nat(entry_fee fname)).
assert(Bpaid:ck2<=N.of_nat(entry_fee fname)+callee)by(unfold ck2;lia).
assert(T:evaluate(compile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog),
set_clock(clock tb+ck2)tb)=(q,t1)).
{ unfold ck2;rewrite N.add_assoc;apply pay_body;exact T0. }
assert(Hq : forall j,q <> NONE -> (forall n,q <> SOME(Break n)) ->
(forall n,q <> SOME(Continue n)) -> q <> SOME TimeOut ->
evaluate(body,set_clock(clock st2 - 1 + (ck2 + j)) (set_locals env st2)) =
(q,set_clock(clock t1 + j)t1)).
{ intros j H1 H2 H3 H4.
pose proof(ev_add1 _ _ _ _ _ T H4 j)as T'.
unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T'|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
assert(Hq0 : q <> NONE -> (forall n,q <> SOME(Break n)) -> (forall n,q <> SOME(Continue n)) ->
evaluate(body,set_clock(clock st2 - 1 + ck2) (set_locals env st2)) = (q,t1)).
{ intros H1 H2 H3. unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
destruct rb as[[ | | k | k | retvs | eid | f]|];cbv beta iota in H;subst q.
- congruence.
-  
injection H as <- <-. exists(ck1 + ck2), (SOME TimeOut),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
+ destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
* cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
* rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+ split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as <- _. congruence.
- cbn in H. injection H as <- _. congruence.
-  
destruct caltyp as[[rts hdl]|].
+ cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
destruct(LENGTH retvs =? LENGTH rts)eqn:Elr;cbn[negb]in H;
[|injection H as <- _;congruence].
destruct(OPT_MMAP(FLOOKUP(crepSem.locals s))rts)as[vs0|]eqn:Ers;
[|injection H as <- _;congruence].
injection H as <- <-. apply N.eqb_eq in Elr.
destruct(lhss_rel rts _(locals st2)ctxt l(EVERY_IS_SOME_of_OPT_MMAP _ _ _ Ers)Ert S5)
as(nl' & Enl & Lnl & Hdom & Hdist).
assert(Hrv : rt_vars(vars ctxt)rts(vmax ctxt + 1) = nl')by(unfold rt_vars;rewrite Enl;reflexivity).
pose proof(Hq 1 ltac:(discriminate)ltac:(intros n;discriminate)
ltac:(intros n;discriminate)ltac:(discriminate))as T1.
set(X := set_vars nl' (MAP wlab_wloc retvs)
(set_locals(inter(locals st2)l) (set_clock(clock t1 + 1)t1))).
assert(HX : domain l SUBSET domain(locals X)).
{ intros k0 Hk0. unfold pred_set.IN in *. unfold X. loop_cbn.
rewrite domain_lookup,lookup_alist_insert_any.
destruct(ALOOKUP _ k0); [eexists;reflexivity|].
apply domain_lookup. rewrite domain_inter. split; [apply Hsub,Hk0|exact Hk0]. }
exists(ck1 + (ck2 + 1)),NONE, (dec_clock(set_locals(inter(locals X)l)X)). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
* cbv beta iota zeta. rewrite Hseq,Hrv.
rewrite(ev_Call_Some_tail loc nargs nl' l st2(ck2 + 1)_ env body _ _(Hgv' _) (Hfind _)
ltac:(lia)Hdist Hsub).
rewrite T1. cbn[nc_res].
replace(LENGTH(MAP wlab_wloc retvs) =? LENGTH nl')with true
by(symmetry;apply N.eqb_eq;rewrite Lnl, <- Elr, !LENGTH_length,length_map;reflexivity).
cbn[negb]. rewrite ev_Skip. fold X.
cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with |- context[(clock ?x =? 0)] =>
replace(clock x =? 0)with false
by(symmetry;apply N.eqb_neq;unfold X;cbn[clock set_clock set_locals set_vars];lia)end.
cbv beta iota. rewrite ev_Skip. reflexivity.
* split; [unfold X;srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; [reflexivity|]. cbn[nc_post].
apply locals_rel_cut. unfold X. loop_cbn.
apply locals_rel_upd_list; [apply locals_rel_cut;exact S5|exact Enl|exact Hdom|exact Hdist|].
rewrite <- Elr. reflexivity.
+ injection H as <- <-. exists(ck1 + ck2), (SOME(Result(MAP wlab_wloc retvs))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
* cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
* split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-  
destruct caltyp as[[rts[[eid' ph]|]]|].
+ cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
set(en := vmax ctxt + 1).
set(cpe := compile ctxt l ph).
set(L2 := inter(locals st2)l).
assert(Hlook : forall k,lookup en(locals(set_var en(Word eid)
(set_locals L2(set_clock k t1)))) = SOME(Word eid)).
{ intros k. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide(en = en)); [reflexivity|congruence]. }
destruct(bool_decide(eid = eid'))eqn:Eeq.
* apply bool_decide_spec in Eeq. subst eid'.
set(sh := crepSem.set_locals(crepSem.locals s)stb).
set(th := set_var en(Word eid) (set_locals L2 t1)).
assert(Hrh : rels sh th ctxt l).
{ split; [unfold th,sh;pose proof Q1 as Q1';srel Q1'|]. split; [exact Q2|].
split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_insert_gt_vmax. split; [apply locals_rel_cut;exact S5|unfold en;lia]. }
assert(Hlth : crepSem.eval_lt(ph,sh) (crepLang.Call(SOME(rts,SOME(eid,ph)))fname argexps,s)).
{ pose proof(crepSem.evaluate_clock _ _ _ _ Eb)as Hcb.
unfold crepSem.eval_lt. cbn[fst snd]. left. unfold sh,sb in *.
cbn[crepSem.set_locals crepSem.clock crepSem.dec_clock crepSem.set_clock]in *. lia. }
destruct(proj2(execution_price ph sh handler) (handle _ _ _ _ _ _ eq_refl entered Eb)res s1 th ctxt l H Hne Hrh)
as(ck3 & q3 & t3 & B3 & T3 & W1 & W2 & W3 & W4 & Eq3 & P3).
assert(Hev : forall E3,evaluate(Seq Tick cpe,
set_var en(Word eid) (set_locals L2(set_clock(clock t1 + (1 + ck3 + E3))t1))) =
evaluate(cpe,set_clock(clock th + (ck3 + E3))th)).
{ intros E3. rewrite ev_Seq. unfold_eval.
cbn[set_var set_locals set_clock clock].
match goal with |- context[(?x =? 0)] =>
replace(x =? 0)with false by(symmetry;apply N.eqb_neq;lia)end.
cbv beta iota.
match goal with |- evaluate(?p, ?x) = evaluate(?p, ?y) =>
replace x with y; [reflexivity|]end.
apply loop_state_ext;unfold th;loop_cbn;try reflexivity. lia. }
destruct q3 as[q3|].
-- exists(ck1 + (ck2 + (1 + ck3 + 0))), (SOME q3),t3. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
++ cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1 + ck3 + 0))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid = eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. replace(ck3 + 0)with ck3 by lia. unfold cpe. rewrite T3. reflexivity.
++ repeat(split; [assumption|]). exact P3.
-- assert(Hres : res = NONE)by(destruct res as[[]|];cbn in Eq3;congruence).
subst res. cbn[nc_post]in P3.
assert(Hnt : (NONE : option(result a)) <> SOME TimeOut)by discriminate.
pose proof(ev_add1 _ _ _ _ _ T3 Hnt 2)as T3'.
set(Y := set_locals(inter(locals t3)l)t3).
exists(ck1 + (ck2 + (1 + ck3 + 2))),NONE, (set_locals(inter(locals Y)l)Y). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
++ cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1 + ck3 + 2))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid = eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. unfold cpe. rewrite T3'.
assert(Hs3 : domain l SUBSET domain(locals t3))by apply P3.
replace(set_clock(clock t3 + 2)t3)with(set_clock(clock(set_clock(clock t3 + 1)t3) + 1)
(set_clock(clock t3 + 1)t3))
by(apply loop_state_ext;loop_cbn;try reflexivity;lia).
rewrite cut_exit by exact Hs3.
replace(set_locals(inter(locals(set_clock(clock t3 + 1)t3))l) (set_clock(clock t3 + 1)t3))
with(set_clock(clock Y + 1)Y)
by(apply loop_state_ext;unfold Y;loop_cbn;try reflexivity).
rewrite cut_exit.
2: { intros k0 Hk0. unfold pred_set.IN in *. unfold Y. loop_cbn. rewrite domain_inter.
split; [apply Hs3,Hk0|exact Hk0]. }
cbv beta iota. apply ev_Skip.
++ split; [unfold Y;srel W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|].
split; [reflexivity|]. cbn[nc_post]. unfold Y. loop_cbn.
apply locals_rel_cut,locals_rel_cut. exact P3.
* injection H as <- <-.
exists(ck1 + ck2), (SOME(Exception(Word eid))),
(call_env[] (set_var en(Word eid) (set_locals L2(set_clock(clock t1 + 0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
-- cbv beta iota zeta. replace(ck1 + ck2)with(ck1 + (ck2 + 0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid' cpe l _ eid(Hlook _)).
rewrite Eeq. cbn[negb]. reflexivity.
-- split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+ cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
injection H as <- <-.
exists(ck1 + ck2), (SOME(Exception(Word eid))),
(call_env[] (set_var(vmax ctxt + 1) (Word eid)
(set_locals(inter(locals st2)l) (set_clock(clock t1 + 0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
* cbv beta iota zeta. replace(ck1 + ck2)with(ck1 + (ck2 + 0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. unfold_eval. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide _)as[_|]; [|congruence]. reflexivity.
* split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+ injection H as <- <-. exists(ck1 + ck2), (SOME(Exception(Word eid))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
* cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
* split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-  
injection H as <- <-. exists(ck1 + ck2), (SOME(FinalFFI f)),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
+ destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
* cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
* rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+ split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as <- _. congruence.
Qed.
End Calls.
End QdWG.

Module QdgC.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import Qbi8 Qbhn Qbi9 Qbja Qbjb Qbjc.
Local Open Scope fmap_scope.
Import QcoV QdWF QdWG.
Section ExecutionGrade.
Context {a : N} {F : Type}.
Definition grader := crepLang.prog a -> crepSem.state a F -> N.
Definition call_parts(child : grader) (s : crepSem.state a F) (kind : option(list N * option(word a * crepLang.prog a)))name es :=
match OPT_MMAP(crepSem.eval s)es,FLOOKUP(crepSem.code s)name with
| Some args,Some(ns,p) =>
if crepSem.clock s =? 0 then(0,0)else
let st:=crepSem.set_locals(FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s)in
(child p st,match kind with
| Some(_,Some(eid,h)) =>
match crepSem.evaluate(p,st)with
| (Some(crepSem.Exception ex),u) => if bool_decide(ex=eid)then child h(crepSem.set_locals(crepSem.locals s)u)else 0
| _=>0 end
| _=>0 end)
| _,_ => (0,0)end.
Definition loop_grade(body more : crepSem.state a F -> N)e c(s : crepSem.state a F) :=
match crepSem.eval s e with
| Some(panSem.Word w) =>
if negb(bool_decide(w=n2w 0))then
if crepSem.clock s =? 0 then 0 else
let st:=crepSem.dec_clock s in
let '(r,u):=crepSem.evaluate(c,st)in
comparison_cost e + body st + YHf r(more u)
else comparison_cost e+2
| _ => 0 end.
Fixpoint grade_layer(lower : grader) (p : crepLang.prog a) (s : crepSem.state a F) {struct p} : N :=
match p with
| crepLang.Dec v e q => Yaji s v e(grade_layer lower q)
| crepLang.Seq q r => sequence_price q s(grade_layer lower q s) (grade_layer lower r)
| crepLang.If e q r => branch_price s e(grade_layer lower q s) (grade_layer lower r s)
| crepLang.While e q => loop_grade(grade_layer lower q) (lower p)e q s
| crepLang.Call k name es => let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YzP k hc
| _ => match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint execution_grade(fuel : nat) : grader :=
match fuel with
| Datatypes.O => grade_layer(fun _ _=>0)
| Datatypes.S n => grade_layer(execution_grade n)end.
Definition crep_steps p(s : crepSem.state a F) := execution_grade(N.to_nat(crepSem.clock s))p s.
Lemma call_grade_sound(lower : grader)s k name es :
(forall p st,crepSem.clock st<crepSem.clock s -> simulation_within p st(lower p st)) ->
let '(bc,hc):=call_parts lower s k name es in
simulation_within(crepLang.Call k name es)s(comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YzP k hc).
Proof.
intros small. destruct(call_parts lower s k name es)as[bc hc]eqn:parts.
apply reachable_call_simulation.
- intros p st(args & ns & A & L & fuel & ->).
unfold call_parts in parts;rewrite A,L in parts.
pose proof fuel as positive;apply N.eqb_neq in fuel;rewrite fuel in parts;injection parts as <- _.
apply small;cbn[crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals];lia.
- intros rts eid h p st u -> (args & ns & A & L & fuel & ->)run.
unfold call_parts in parts;rewrite A,L in parts;pose proof fuel as positive;apply N.eqb_neq in fuel.
rewrite fuel,run in parts;unfold bool_decide in parts;destruct(decide(eid=eid)); [|congruence].
injection parts as _ <-. apply small. pose proof(crepSem.evaluate_clock _ _ _ _ run).
cbn[crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals]in *;lia.
Qed.
Lemma layer_sound(lower : grader)cap :
(forall p st,crepSem.clock st<cap -> simulation_within p st(lower p st)) ->
forall p s,crepSem.clock s<=cap -> simulation_within p s(grade_layer lower p s).
Proof.
intros small p. induction p using crepProps.cprog_nested_ind;intros s lim;
try solve[apply source_block_simulation; [reflexivity|exact Logic.I]];cbn[grade_layer].
- apply declaration_simulation;intros;apply IHp;exact lim.
- apply sequence_simulation; [apply IHp1;assumption|]. intros u E;apply IHp2;
pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply branch_simulation; [apply IHp1|apply IHp2];assumption.
- apply(while_step e p(lower(crepLang.While e p)) (grade_layer lower p)).
+ intros;apply IHp;cbn[crepSem.dec_clock crepSem.clock crepSem.set_clock];lia.
+ intros guard. unfold loop_grade;rewrite guard;unfold bool_decide;destruct(decide(n2w 0=n2w 0)); [cbn;lia|congruence].
+ intros w r st guard nw fuel run;split.
* unfold loop_grade;rewrite guard. unfold bool_decide;destruct(decide(w=n2w 0)); [congruence|].
pose proof fuel as positive;apply N.eqb_neq in fuel;cbn[negb];rewrite fuel,run;lia.
* intros _;apply small;pose proof(crepSem.evaluate_clock _ _ _ _ run).
cbn[crepSem.dec_clock crepSem.clock crepSem.set_clock]in *;lia.
- pose proof(call_grade_sound lower s o f es ltac:(intros;apply small;lia))as K. destruct(call_parts lower s o f es);exact K.
Qed.
Lemma execution_grade_sound fuel p s : (N.to_nat(crepSem.clock s)<=fuel)%nat ->
simulation_within p s(execution_grade fuel p s).
Proof.
revert p s;induction fuel as[|fuel IH];intros p s limit;cbn[execution_grade].
- apply(layer_sound _ 0); [intros;lia|lia].
- apply(layer_sound _(N.of_nat(Datatypes.S fuel))); [intros;apply IH;lia|lia].
Qed.
Theorem crep_steps_sound p s : simulation_within p s(crep_steps p s).
Proof. apply execution_grade_sound;lia. Qed.
End ExecutionGrade.
End QdgC.

Module QdWH.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import Qbi8 Qbhn Qbi9 Qbja Qbjb Qbjc.
Local Open Scope fmap_scope.
Import QcoV QdgC.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Section Segments.
Context {a : N}.
Variable fee : funname -> N.
Variable rate : N.
Fixpoint seg(p:crepLang.prog a) (post:N) : N :=
match p with
| crepLang.Tick => 1+(post-rate)
| crepLang.Dec _ e q => comparison_cost e + seg q post
| crepLang.Seq q r => seg q(seg r post)
| crepLang.If e q r => comparison_cost e + N.max(seg q post) (seg r post) + 1
| crepLang.While e q => comparison_cost e + 2 + N.max rate post
| crepLang.Call k name es => comparisons es + match k with
| None=>(N.of_nat(entry_fee name)+fee name)-rate | Some(_,None)=>1+((N.of_nat(entry_fee name)+fee name)+(post-rate)-rate) | Some(_,Some(_,h))=>3+((N.of_nat(entry_fee name)+fee name)+N.max(post-rate) (seg h post)-rate)end
| crepLang.Return es => comparisons es + rate
| crepLang.Raise _ => 0
| crepLang.Break _ | crepLang.Continue _ => rate
| _ => (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles(p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => cycles q
| crepLang.Seq q r | crepLang.If _ q r => N.max(cycles q) (cycles r)
| crepLang.While e q => N.max(comparison_cost e+seg q rate-rate) (cycles q)
| crepLang.Call(Some(_,Some(_,h)))_ _ => cycles h
| _=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post
| Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate | _=>0 end.
Context {F : Type}.
Variable code0 : fmap funname(list N * crepLang.prog a).
Definition table_rate := forall name ns p,FLOOKUP code0 name=Some(ns,p) ->
seg p 0<=fee name /\ cycles p<=rate.
Definition segment_bound(g : @grader a F)cap := forall p s r u post,
crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error ->
g p s + due r post <= seg p post + rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> cycles(crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate(crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower(crepLang.Call k name es)s + due r post <= seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn[grade_layer];unfold call_parts;cbn[seg].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as <- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as <- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as <- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as <- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ injection E as <- <-;destruct k as[[vs[[eid h]|]]|];cbn[YzP due];generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s))in *.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok : br<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b : crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok)as bound.
assert(paid : lower p sb + due br 0 + rate <= fee name + rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | | n | n | vs | eid | f]|];try(injection E as <- _;congruence).
all: destruct k as[[rts[[tag h]|]]|];cbn[YzP due]in *.
all: repeat match type of E with context[if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] => destruct(OPT_MMAP f xs)eqn:? in E |- * end.
all: try solve[injection E as <- _;congruence].
all: try solve[injection E as <- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock due];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in *.
assert(Cmid : crepSem.code sh=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u post Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in *.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u post,crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower p s + due r post <= seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok;
try solve[cbn[seg grade_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];
try solve[eapply call_segment;eassumption].
all: cbn[seg grade_layer cycles]in *;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;
rewrite ?crepSem.fcl_evaluate in E.
all: try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn[due grade_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;
repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;
injection E as <- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold Yaji. destruct(crepSem.eval s e)as[w|]; [|injection E as <- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s |+ (v,w))s)in *.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as <- <-.
specialize(IHp st x t post C R cap_ok run ok). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay : o<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay)as left.
destruct o as[o|]; [destruct o;injection E as <- <-;cbn[due]in *;lia|]. cbn[due]in left.
pose proof(crepSem.evaluate_clock _ _ _ _ A).
pose proof(crepSem.evaluate_clock _ _ _ _ E).
assert(cs : crepSem.code st=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok). replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
- unfold branch_price. destruct(crepSem.eval s e)as[[w]|]; [|injection E as <- _;congruence].
destruct(negb _)eqn:T; [specialize(IHp1 _ _ _ post C ltac:(lia)cap_ok E ok)|specialize(IHp2 _ _ _ post C ltac:(lia)cap_ok E ok)];lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as <- _;congruence].
destruct(negb _)eqn:guard; [|injection E as <- <-;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock s));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [injection E as <- <-;reflexivity || (cbn[due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in *.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok : x<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
assert(entry_clock : crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st rate C ltac:(lia)ltac:(lia)body body_ok)as body_bound.
assert(paid : comparison_cost e+grade_layer lower p entry + due x rate <= rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs : crepSem.code st=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YHf due]in *;try solve[injection E as <- <-;cbn[due];lia].
all: pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok)as more;
cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;
rewrite N.mul_add_distr_l;lia.
- destruct(crepSem.clock s=?0)eqn:Z;injection E as <- <-;cbn[due crep_block_ticks].
+ generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia.
+ apply N.eqb_neq in Z. change(crepSem.clock(crepSem.dec_clock s))with(crepSem.clock s-1).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem crep_steps_bound : table_rate -> forall p(s : crepSem.state a F)r u,crepSem.code s=code0 -> cycles p<=rate ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error ->
crep_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all : forall n,segment_bound(execution_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok;cbn[execution_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok). unfold crep_steps;lia.
Qed.
End Segments.
End QdWH.

Module Qb7D.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI QcoV QdgC QdWH.
Import Qb7C.
Definition join(x y:crepLang.prog 64):=match x with crepLang.Tick=>y|_=>match y with crepLang.Tick=>x|_=>crepLang.Seq x y end end.
Fixpoint erase(p:crepLang.prog 64):crepLang.prog 64:=match p with
| crepLang.Dec n e q=>crepLang.Dec n e(erase q)
| crepLang.Seq x y=>join(erase x) (erase y)
| crepLang.If e x y=>crepLang.If e(erase x) (erase y)
| crepLang.While e q=>crepLang.While e(erase q)
| crepLang.Call(Some(v,Some(k,q)))f es=>crepLang.Call(Some(v,Some(k,erase q)))f es
| _=>p end.
End Qb7D.

Module Qce5.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbi6 Qbs7 QbVM Qb07.
Import Qb7C.
Import Qb7D Qbhn.
Import crepSem.
Local Opaque crepSem.evaluate.
Section Transport.
Context {F:Type}.
Definition stripped(s:crepSem.state 64 F)k :=
set_clock k(set_code(FMAP_MAP2(fun '(_,(ns,p))=>(ns,erase p)) (code s))s).
Definition follows(g h:@grader 64 F)p(s:crepSem.state 64 F) :=
forall r t k,crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut -> clock s<=k ->
exists l,clock t<=l /\ crepSem.evaluate(erase p,stripped s k)=(r,stripped t l) /\
h(erase p) (stripped s k)<=g p s.
Lemma YlxV(p:crepLang.prog 64):ticks_only p=true->erase p=crepLang.Tick.
Proof.
induction p;cbn[ticks_only];intro H;try discriminate;try reflexivity.
apply Bool.andb_true_iff in H as[L R]. cbn[erase];rewrite IHp1,IHp2 by assumption;reflexivity.
Qed.
Lemma YiOL g h(s:crepSem.state 64 F)p q :
follows(free_layer g) (grade_layer h)p s ->
(forall m,crepSem.evaluate(p,s)=(None,m)->follows(free_layer g) (grade_layer h)q m) ->
follows(free_layer g) (grade_layer h) (crepLang.Seq p q)s.
Proof.
intros P Q r t k Run Good Nt Le.
rewrite crepSem.evaluate_eqn in Run;cbn[crepSem.evaluate_body]in Run;rewrite crepSem.fcl_evaluate in Run.
cbn[erase grade_layer free_layer];unfold sequence_price.
destruct(crepSem.evaluate(p,s))as[a m]eqn:A.
destruct(P a m k A ltac:(intro T;rewrite T in Run;injection Run as <- _;contradiction)ltac:(intro T;rewrite T in Run;injection Run as <- _;contradiction)Le)as(j & J & B & C).
unfold join;remember(erase p)as x in B,C|-*.
assert(No:x<>crepLang.Tick ->rebate p=0).
{ intro N;unfold rebate;destruct(ticks_only p)eqn:T;[exfalso;apply N;rewrite Heqx;now apply YlxV|reflexivity]. }
destruct a as[r0|].
- injection Run as <- <-. exists j;split;[exact J|].
assert(N:x<>crepLang.Tick).
{ intros ->;rewrite crepSem.evaluate_eqn in B;cbn[crepSem.evaluate_body]in B.
destruct(_=?0);[injection B as <- _;contradiction|discriminate]. }
destruct(classic(erase q=crepLang.Tick))as[Z|NZ].
{ rewrite Z;rewrite No by exact N;destruct x;try congruence; (split;[exact B|lia]). }
replace(match x with crepLang.Tick=>erase q|_=>match erase q with crepLang.Tick=>x|_=>crepLang.Seq x(erase q)end end)with(crepLang.Seq x(erase q))by(destruct x;destruct(erase q);congruence).
split;[rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body];rewrite crepSem.fcl_evaluate,B;reflexivity|].
cbn[grade_layer];unfold sequence_price;rewrite B,No by exact N;lia.
- destruct(Q m eq_refl r t j Run Good Nt J)as(l & L & D & E).

destruct(classic(x=crepLang.Tick))as[->|N].
+ rewrite crepSem.evaluate_eqn in B;cbn[crepSem.evaluate_body]in B.
destruct(_=?0);[discriminate|]. apply(f_equal snd)in B;cbn[snd]in B.
assert(Eq:stripped s k=stripped m k).
{ change(set_clock k(dec_clock(stripped s k))=set_clock k(stripped m j)).
now rewrite B. }
destruct(Q m eq_refl r t k Run Good Nt ltac:(pose proof(crepSem.evaluate_clock _ _ _ _ A);lia))as(l' & L' & D' & E').
exists l';split;[exact L'|]. rewrite Eq;split;[exact D'|lia].
+ destruct(classic(erase q=crepLang.Tick))as[Z|NZ].
{ rewrite Z in D|-*;rewrite crepSem.evaluate_eqn in D;cbn[crepSem.evaluate_body]in D.
destruct(_=?0);[injection D as <- _;contradiction|].
assert(U:r=None)by exact(eq_sym(f_equal(@fst _ _)D));subst r.
assert(Eq:stripped m j=stripped t j).
{ change(set_clock j(dec_clock(stripped m j))=set_clock j(stripped t l)).
apply(f_equal snd)in D;cbn[snd]in D;now rewrite D. }
exists j;split;[pose proof(crepSem.evaluate_clock _ _ _ _ Run);lia|].
rewrite No by exact N;rewrite <-Eq;destruct x;try congruence; (split;[exact B|lia]). }
exists l;split;[exact L|]. replace(match x with crepLang.Tick=>erase q|_=>match erase q with crepLang.Tick=>x|_=>crepLang.Seq x(erase q)end end)with(crepLang.Seq x(erase q))by(destruct x;destruct(erase q);congruence).
split;[rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body];rewrite crepSem.fcl_evaluate,B;exact D|].
cbn[grade_layer];unfold sequence_price;rewrite B,No by exact N;lia.
Qed.
End Transport.
End Qce5.

Module QcAW.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbi6 Qce3 Qbs7 QbVM Qb07.
Import Qb7C.
Import Qb7D Qbhn.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qce5 Qbi9 Qbja Qbjb.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma YcPD(s:crepSem.state 64 F)k:eval(stripped s k)=eval s.
Proof. unfold stripped;rewrite crepProps.eval_set_clock,crepProps.eval_set_code;reflexivity. Qed.
Lemma YiOK g h(s:crepSem.state 64 F)e p q :
follows(free_layer g) (grade_layer h)p s ->
follows(free_layer g) (grade_layer h)q s ->
follows(free_layer g) (grade_layer h) (crepLang.If e p q)s.
Proof.
intros P Q r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold YbF2.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite YcPD.
destruct(eval s e)as[[w]|];[|injection Run as <- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(negb _).
- destruct(P r t k Run Good Nt Le)as(l & L & E & D);exists l;repeat split;try assumption;rewrite E,Run;lia.
- destruct(Q r t k Run Good Nt Le)as(l & L & E & D);exists l;repeat split;try assumption;rewrite E,Run;lia.
Qed.
Lemma YiOI g h(s:crepSem.state 64 F)v e p :
(forall w,eval s e=Some w -> follows(free_layer g) (grade_layer h)p(set_locals(locals s |+ (v,w))s)) ->
follows(free_layer g) (grade_layer h) (crepLang.Dec v e p)s.
Proof.
intros P r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold Yaji.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite YcPD.
destruct(eval s e)as[w|];[|injection Run as <- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
set(x:=set_locals(locals s |+ (v,w))s)in *.
destruct(crepSem.evaluate(p,x))as[a u]eqn:A.
pose proof(f_equal fst Run)as R;cbn[fst]in R;subst a.
apply(f_equal snd)in Run;cbn[snd]in Run;subst t.
destruct(P w eq_refl r u k A Good Nt Le)as(l & L & E & D).
exists l;split;[exact L|].
change(set_locals(locals(stripped s k) |+ (v,w)) (stripped s k))with(stripped x k).
fold x in E,D. rewrite E;split;[reflexivity|lia].
Qed.
End Transport.
End QcAW.

Module QcRR.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbi6 Qbs7 QbVM Qb07.
Import Qb7C.
Import Qb7D Qbhn.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qce5 Qbi9 Qbja Qbjb.
Local Open Scope fmap_scope.
Import QcAW.
Section Transport.
Context {F:Type}.
Lemma YiOM g h(s:crepSem.state 64 F)e p :
follows(free_layer g) (grade_layer h)p(dec_clock s) ->
(forall m,clock m<clock s -> follows g h(crepLang.While e p)m) ->
follows(free_layer g) (grade_layer h) (crepLang.While e p)s.
Proof.
intros P Q r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold loop_grade.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite ?crepSem.fcl_evaluate in Run|-*;rewrite YcPD.
destruct(eval s e)as[[w]|];[|injection Run as <- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(negb _);[|injection Run as <- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(clock s=?0)eqn:Z;[injection Run as <- _;contradiction|apply N.eqb_neq in Z].
change(clock(stripped s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
change(dec_clock(stripped s k))with(stripped(dec_clock s) (k-1)).
destruct(crepSem.evaluate(p,dec_clock s))as[a m]eqn:A.
assert(Ok:a<>Some crepSem.TimeOut)by(intros ->;injection Run as <- _;contradiction).
assert(Cs:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1)A ltac:(intros ->;injection Run as <- _;contradiction)Ok ltac:(lia))as(j&J&B&C);rewrite B.
pose proof(crepSem.evaluate_clock _ _ _ _ A).
destruct a as[[ | | [|i] | [|i] | | | ]|];cbn[YHf]in *;
try solve[injection Run as <- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
all:destruct(Q m ltac:(lia)r t j Run Good Nt J)as(l&L&D&E);cbn[erase]in D,E;
exists l;split;[exact L|split;[exact D|lia]].
Qed.
End Transport.
End QcRR.

Module QdWI.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbi6 Qbs7 QbVM Qb07.
Import Qb7C.
Import Qb7D Qbhn.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qce5 QcAW QcRR Qbjc Qbi9 Qbja Qbjb.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma YiOH g h(s:crepSem.state 64 F)kind name es :
(forall p m,clock m<clock s -> follows g h p m) ->
follows(free_layer g) (grade_layer h) (crepLang.Call kind name es)s.
Proof.
intros IH r t k Run Good Nt Le.
rewrite crepSem.evaluate_eqn in Run;cbn[crepSem.evaluate_body]in Run.
cbn[grade_layer free_layer];unfold call_parts.
destruct(OPT_MMAP(eval s)es)as[args|]eqn:A;[|injection Run as <- _;contradiction].
unfold lookup_code in Run.
destruct(FLOOKUP(code s)name)as[[ns p]|]eqn:L;[|injection Run as <- _;contradiction].
destruct(andb _ _)eqn:V;[|injection Run as <- _;contradiction].
destruct(match kind with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:K;[injection Run as <- _;contradiction|].
destruct(clock s=?0)eqn:Z;[injection Run as <- _;contradiction|apply N.eqb_neq in Z].
set(x:=set_locals(FEMPTY |++ ZIP(ns,args))(dec_clock s))in *.
rewrite crepSem.fcl_evaluate in Run.
destruct(crepSem.evaluate(p,x))as[a m]eqn:P.
assert(X:clock x=clock s-1)by reflexivity.
destruct(IH p x ltac:(lia)a m(k-1)P ltac:(intros ->;injection Run as <- _;contradiction)
ltac:(intros ->;injection Run as <- _;contradiction)ltac:(lia))as(j&J&B&C).
pose proof(crepSem.evaluate_clock _ _ _ _ P).
assert(L':FLOOKUP(code(stripped s k))name=Some(ns,erase p)).
{ unfold stripped;cbn[code set_clock set_code];rewrite FLOOKUP_FMAP_MAP2,L;reflexivity. }
destruct kind as[[rts[[tag q]|]]|];cbn[erase grade_layer free_layer]in *;unfold call_parts;
rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body]in *;rewrite YcPD,A;unfold lookup_code;rewrite L',V;
cbn beta iota in *;try rewrite K.
all:change(clock(stripped s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));rewrite crepSem.fcl_evaluate;
change(set_locals(FEMPTY |++ ZIP(ns,args))(dec_clock(stripped s k)))with(stripped x(k-1));rewrite B.
all:destruct a as[[ | | n | n | vs | eid | f]|];cbn[YzP]in *;try solve[injection Run as <- _;contradiction].
all:try solve[repeat match type of Run with context[if ?b then _ else _]=>destruct b end;
injection Run as <- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
all:change(locals(stripped s k))with(locals s).
all:try solve[destruct(negb(LENGTH vs =? LENGTH rts));[injection Run as <- _;contradiction|];
destruct(OPT_MMAP(FLOOKUP(locals s))rts);[injection Run as <- <-;exists j;split;[exact J|split;[reflexivity|lia]]|injection Run as <- _;contradiction]].
destruct(bool_decide(eid=tag));[|injection Run as <- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
set(z:=set_locals(locals s)m)in *.
destruct(IH q z ltac:(change(clock z)with(clock m);lia)r t j Run Good Nt J)as(l&L0&D&E).
change(set_locals(locals s)(stripped m j))with(stripped z j).
exists l;split;[exact L0|split;[exact D|lia]].
Qed.
End Transport.
End QdWI.

Module QdWJ.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbi6 Qbs7 QbVM Qb07.
Import Qb7C.
Import Qb7D Qbhn.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qce5 QcAW QcRR Qbjc Qbi9 Qbja Qbjb.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma YiOG g h(s:crepSem.state 64 F)p:atomic p ->
follows(free_layer g) (grade_layer h)p s.
Proof.
destruct p;cbn[atomic];intros At r t k E Good Nt Le;try contradiction;
cbn[erase grade_layer free_layer];rewrite crepSem.evaluate_eqn in E|-*;cbn[crepSem.evaluate_body]in E|-*;
rewrite ?YcPD;
try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;
cbn[stripped crepSem.set_clock crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];
repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;
try solve[injection E as <- <-;exists k;split;[exact Le|split;[reflexivity|apply N.le_refl]]];
try solve[injection E as <- _;contradiction].
injection E as <- <-. exists(k-1). split;[change(clock(dec_clock s))with(clock s-1);lia|].
match goal with H:(clock s=?0)=false|-_=>apply N.eqb_neq in H end.
rewrite(proj2(N.eqb_neq k 0)ltac:(lia));split;[reflexivity|apply N.le_refl].
Qed.
End Transport.
End QdWJ.

Module QdWK.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbi6 Qbs7 QbVM Qb07.
Import Qb7C.
Import Qb7D Qbhn.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qce5 QcAW QcRR Qbjc Qbi9 Qbja Qbjb.
Local Open Scope fmap_scope.
Import QdWI QdWJ.
Section Transport.
Context {F:Type}.
Lemma YfZH g h cap:
(forall p(s:crepSem.state 64 F),clock s<cap -> follows g h p s) ->
forall p(s:crepSem.state 64 F),clock s<=cap -> follows(free_layer g) (grade_layer h)p s.
Proof.
intros IH p;induction p using crepProps.cprog_nested_ind;intros s Le;
try solve[apply YiOG;exact Logic.I];try solve[apply YiOH;intros;apply IH;lia].
- apply YiOI;intros;apply IHp;exact Le.
- apply YiOL;[now apply IHp1|]. intros m E;apply IHp2;pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply YiOK;[apply IHp1|apply IHp2];assumption.
- apply YiOM.
+ apply IHp;change(clock(dec_clock s))with(clock s-1);lia.
+ intros;apply IH;lia.
Qed.
Lemma YiOJ n p(s:crepSem.state 64 F):clock s<=N.of_nat n ->
follows(free_grade n) (execution_grade n)p s.
Proof.
revert p s;induction n;intros p s L;cbn[execution_grade free_grade].
- apply(YfZH _ _ 0);[intros;lia|exact L].
- apply(YfZH _ _(N.of_nat(Datatypes.S n)));[intros;apply IHn;lia|exact L].
Qed.
Theorem YiC3 p(s:crepSem.state 64 F)r t:
crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->
exists l,clock t<=l /\ crepSem.evaluate(erase p,stripped s(clock s))=(r,stripped t l) /\
crep_steps(erase p) (stripped s(clock s))<=free_steps p s.
Proof.
intros E Good Nt;exact(YiOJ(N.to_nat(clock s))p s ltac:(lia)r t(clock s)E Good Nt(N.le_refl _)).
Qed.
End Transport.
End QdWK.

Module QcRS.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbi6 Qbs7.
Import Qa7R.
Import QdgB Qce5 QcoU QdWK.
Import QbVM Qb07 Qb7D.
Definition Ybua input mem:=crepSem.set_code(alist_to_fmap Qa7R.down)(YCJ input mem).
Definition proc64 := (funname*(list N*crepLang.prog 64))%type.
Definition Ycsa(f:crepLang.prog 64->crepLang.prog 64) (l:list proc64):=
List.map(fun '(name,(ns,p))=>(name,(ns,f p)))l.
Definition Yrq(f:crepLang.prog 64->crepLang.prog 64) (m:fmap funname(list N*crepLang.prog 64)):=
FMAP_MAP2(fun '(_,(ns,p))=>(ns,f p))m.
Lemma Yh47 f l:Yrq f(alist_to_fmap l)=alist_to_fmap(Ycsa f l).
Proof.
apply fmap_ext;intro name;unfold Yrq,Ycsa;rewrite FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map];destruct(decide(g=name));[reflexivity|exact IH].
Qed.
Lemma Ykf7:Ycsa erase(Ycsa crep_arith.simp_prog Qa7R.down)=
Ycsa crep_arith.simp_prog FrontendCrep.crep.
Proof. vm_cast_no_check(eq_refl(Ycsa crep_arith.simp_prog FrontendCrep.crep)). Qed.
Local Opaque Qa7R.down FrontendCrep.crep YCJ alist_to_fmap FMAP_MAP2.
Lemma YlpN {F} (s:crepSem.state 64 F)k c :
Yrq erase(Yrq crep_arith.simp_prog c)=Yrq crep_arith.simp_prog(crepSem.code s) ->
stripped(YHR(crepSem.set_clock k(crepSem.set_code c s)))k=
YHR(crepSem.set_clock k s).
Proof.
intros C;exact(f_equal(fun d=>crepSem.set_code d(crepSem.set_clock k s))C).
Qed.
Lemma Yjwr input mem k:
stripped(YHR(crepSem.set_clock k(Ybua input mem)))k=
YHR(crepSem.set_clock k(YCJ input mem)).
Proof.
assert(C:Yrq erase(Yrq crep_arith.simp_prog(alist_to_fmap Qa7R.down))=
Yrq crep_arith.simp_prog(crepSem.code(YCJ input mem))).
{ rewrite Ybsb,!Yh47,Ykf7;reflexivity. }
unfold Ybua. apply YlpN. exact C.
Qed.
Theorem Ygks input mem k r u :
crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(Ybua input mem))=(r,u) ->
r<>Some crepSem.Error -> r<>Some crepSem.TimeOut -> guest_entry_grade input mem k<=5*(k-crepSem.clock u).
Proof.
intros E ok Nt. set(s:=crepSem.set_clock k(Ybua input mem))in *.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YHR s)=(r,YHR u))in run.
pose proof(free_steps_bound fee5 5 _ rate5(crepLang.Call None(strlit "main") []) (YHR s)r(YHR u))as B.
assert(C:crepSem.code(YHR s)=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Qa7R.down)).
{ reflexivity. }
specialize(B C(N.le_0_l _)run ok Nt).
assert(Z:seg fee5 5(crepLang.Call(a:=64)None(strlit "main") [])0 = 0).
{ change(0+(fee5(strlit "main")-5)=0). rewrite N.add_0_l;apply N.sub_0_le;exact(proj2 QdgB.checked_table). }
rewrite Z,N.add_0_l in B. destruct(YiC3 _ _ _ _ run ok Nt)as(l&_&_&Bound).
change(crepSem.clock(YHR s))with k in Bound;unfold s in Bound;rewrite Yjwr in Bound.
exact(N.le_trans _ _ _ Bound B).
Qed.
End QcRS.

Module QdWL.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbr2 QbY0.
Import QceZ QcAO Qce2 Qbi6 Qbs7 QcoU.
Import QcRP QcRS.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import QnM.
Import QbkN QbRf Qce4.
Definition local_runs cap:=forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out ->
exists q v,crepSem.evaluate(crepLang.Call None(strlit "main") [],
crepSem.set_clock(SUC cap) (Ybua input Y1f))=(q,v) /\
q<>Some crepSem.Error /\ q<>Some crepSem.TimeOut.
Import QbkN QbRf Qce4.
Lemma charged_inputs cap :covered_clock cap -> local_runs cap -> YeHB(6*SUC cap).
Proof.
intros P R input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct(R input gas out events src ok)as(q&v&E&O&Nt).
pose proof(Ygks _ _ _ _ _ E O Nt)as grade.
destruct(loop_run_at_clock input Y1f target_mem out events cap base Yb1G T price src)
as(extra & r & u & bound & run & outcome & trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in *;lia|auto].
Qed.


Import Challenge NatE SubmissionModel.
Import BaselineCertificate.
Import Q0M QbmH.
Import GasLimit.
Import Submission.
Import QnM.
End QdWL.

Module QcAX.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.

Import QOO.
Local Opaque evaluate.
Definition Yezx(x:varname):exp 64:=Op asm.Add[Var Local x;panLang.Const(n2w 1)].
Definition is_inc(x:varname)(e:exp 64):bool:=match e with
|Op asm.Add[Var Local y;panLang.Const k]=>bool_decide(x=y) && bool_decide(k=n2w 1)
|_=>false end.
Lemma Yji9 x e:is_inc x e=true ->e=Yezx x.
Proof.
unfold is_inc;destruct e;try discriminate;
repeat match goal with |-context[match ?v with _=>_ end]=>destruct v;try discriminate end;
rewrite Bool.andb_true_iff;intros[A B];apply bool_decide_spec in A,B;unfold Yezx;congruence.
Qed.
Fixpoint walk(x:varname)(p:prog 64)(i:bool):option bool:=
match p with
|Dec y _ _ q=>if bool_decide(x=y)then None else walk x q i
|Assign Local y e=>if bool_decide(x=y)then
if i then None else if is_inc x e then Some true else None
else Some i
|Seq l r=>match walk x l i with Some h=>walk x r h|None=>None end
|_=>None end.
Section Offset.
Variable offset:N.
Hypothesis small:offset=0 \/ offset=1 \/ offset=2 \/ offset=3 \/ offset=4.
Definition at_bit {F} x i(st0:state 64 F):=FLOOKUP(locals st0)x=Some(Val(Word(n2w(if i:bool then offset+1 else offset)))).
Lemma advance {F} x p(st0 t:state 64 F)i j:walk x p i=Some j ->
at_bit x i st0 ->evaluate(p,st0)=(None,t)->at_bit x j t.
Proof.
revert st0 t i j;induction p;intros st0 t i j W A E;cbn[walk]in W;try discriminate W;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(bool_decide(x=m))eqn:D;[discriminate|assert(x<>m)by(intro H;rewrite(proj2(bool_decide_spec _)H)in D;discriminate)].
destruct(eval st0 e)as[v|];[destruct(bool_decide(s=shape_of v))|];try discriminate E.
destruct(evaluate(p,_))as[r u]eqn:R. injection E as B <-;subst r.
assert(C:at_bit x i(set_locals(locals st0|+(m,v))st0)).
{ unfold at_bit;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact A]. }
specialize(IHp _ _ _ _ W C R).
unfold at_bit;cbn[set_locals locals];destruct(FLOOKUP(locals st0)m);cbn[res_var];rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;exact IHp.
- destruct v;try discriminate W.
destruct(bool_decide(x=m))eqn:D.
+ apply bool_decide_spec in D;subst m;destruct i;try discriminate W.
destruct(is_inc x e)eqn:L;[apply Yji9 in L;subst e|discriminate W].
injection W as <-. unfold at_bit in A. cbn[Yezx eval extra.OPT_MMAP]in E;rewrite A in E.
assert(Step:((if is_valid_value st0 Local x(Val(Word(n2w(offset+1))))then(None,set_kvar Local x(Val(Word(n2w(offset+1))))st0)else(Some(@panSem.Error 64),st0))=(None,t)))by(destruct small as[H0|[H0|[H0|[H0|H0]]]];rewrite H0 in E |- *;exact E).
clear E;rename Step into E.
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-.
unfold at_bit;cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ assert(x<>m)by(intro H;rewrite(proj2(bool_decide_spec _)H)in D;discriminate);injection W as <-.
destruct(eval st0 e);[destruct(is_valid_value _ _ _ _)|];try discriminate E.
injection E as <-;unfold at_bit;cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact A].
- destruct(walk x p1 i)eqn:B;[|discriminate W].
destruct(evaluate(p1,st0))as[[r|]u]eqn:R;[discriminate E|].
exact(IHp2 _ _ _ _ W(IHp1 _ _ _ _ B A R)E).
Qed.


End Offset.
End QcAX.

Module QbIG.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
 
Import Qa7R QbgK.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YI p end.
Fixpoint straight(p:prog 64):bool:=match p with
|panLang.Break=>false
|Seq x y|If _ x y=>straight x && straight y
|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q
|Call(Some(_,Some(_,(_,h))))_ _=>straight h
|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with
|Assign _ _ _=>true|Seq x y=>plain x && plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with
|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with
|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>
bool_decide(x=y) && bool_decide(w=n2w 0) && bool_decide(v=n2w 24)
|_,_=>false end.
Import QcAX.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with
|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0
|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=
let own:=Z.of_N(bare p)in
match p with
|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in
(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),
own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r))
|If _ x y=>let l:=flows b allow x in let r:=flows b allow y in
(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r))
|Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z)
|While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in
(g,if straight q then own else g,own+snd z-b)
|Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in
match k with
|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h))
|Some(_,None)=>(g,d,10000)
|None=>(g,10000,d)end
|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in
(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z)
|Tick=>(own-b,own-b,10000)
|panLang.Return _=>(own,10000,own)
|panLang.Raise _ _=>(own,10000,10000)
|_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with
|panLang.Continue=>false
|Seq x y|If _ x y=>safe b allow x && safe b allow y
|Dec _ _ _ q=>safe b allow q
|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q
|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h
|DecCall _ _ _ _ q=>safe b allow q
|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(_, (p,_))):=fn in safe b allow p && ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).


Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QbgK.guest_allow f,QbgK.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 9 14.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 9 a5.

Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt :
List.forallb(ok b allow)fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->
safe b allow p=true /\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];rewrite Bool.andb_true_iff,!Z.leb_le in B;auto.
Qed.
Section Tables.
Variable fs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt : FLOOKUP env name=Some(args,(p,rt)) ->
valid p=true /\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof. exact(checked_lookup fs 9 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt :
code s=env -> lookup_code(code s)name vs=Some(p,(ls,rt)) ->
valid p=true /\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End QbIG.

Module QbVN.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbgK.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa7R QbIG QdG.
Local Open Scope fmap_scope.
Definition Yaks:=FUPDATE_LIST FEMPTY(functions sourceDeclarations).
Definition altered(x:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(args,(p,sh))):=x in(args,(prefix(levy f)(mark(reserve f)p),sh)).
Lemma YhBW:FMAP_MAP2 altered Yaks=shadow_table.
Proof.
unfold Yaks,shadow_table;rewrite FMAP_MAP2_FUPDATE_LIST,FMAP_MAP2_FEMPTY.
f_equal.
Qed.
Fixpoint front(p:prog 64):N:=match p with
|Seq x y=>front x+N.of_nat(settle x)+front y
|If _ x y=>N.max(front x)(front y)
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>front q
|_=>0 end.
Fixpoint plain(p:prog 64):bool:=match p with
|Tick=>false
|Seq x y|If _ x y=>plain x && plain y
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>plain q
|While _ q=>plain q && (front q<=?128)
|_=>true end.
Lemma Ylvf:List.forallb(fun f=>plain(fst(snd(snd f))) && (front(fst(snd(snd f)))<=?128))(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque sourceDeclarations shadow_table.
Lemma YglD name(vs:list(v 64))p ls sh:
lookup_code Yaks name vs=Some(p,(ls,sh)) ->
(plain p=true /\ front p<=128) /\ lookup_code shadow_table name vs=Some(prefix(levy name)(mark(reserve name)p),(ls,sh)).
Proof.
unfold lookup_code;rewrite <-YhBW,FLOOKUP_FMAP_MAP2.
destruct(FLOOKUP Yaks name)as[[args[q r]]|]eqn:L;[|discriminate].
cbn[altered OPTION_MAP];destruct(andb _ _)eqn:D;[|discriminate].
intros[= <- <- <-];split;[|reflexivity].
unfold Yaks in L;rewrite FLOOKUP_FUPDATE_LIST in L.
destruct(ALOOKUP _ _)as[v0|]eqn:A;[|discriminate].
injection L as ->;apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof Ylvf as H;rewrite List.forallb_forall in H;specialize(H _ A);rewrite Bool.andb_true_iff,N.leb_le in H;exact H.
Qed.
Local Opaque Yaks shadow_table.
Section Map.
Context {F:Type}.
Lemma Yljc ds(s t:state 64 F)c:
evaluate_decls s ds=Some t ->
evaluate_decls(set_code c s)(List.map stamp ds)=Some(set_code(FUPDATE_LIST c(functions(List.map stamp ds)))t).
Proof.
revert s c;induction ds as[|d ds IH];intros s c E.
- injection E as <-;reflexivity.
- destruct d;cbn[stamp List.map evaluate_decls functions]in E|-*;
try rewrite eval_set_code;try exact(IH s c E).
all:try change(set_locals FEMPTY(set_code c s))with(set_code c(set_locals FEMPTY s));rewrite ?eval_set_code.
all:cbn[structs eshapes globals set_code]in *;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E.
all:try solve[match type of E with evaluate_decls ?u _=_=>exact(IH u c E)end].
cbn[name params body fun_decl_return];rewrite Heqb.
match type of E with evaluate_decls ?u _=_=>exact(IH u(c |+ (name f,(params f,(prefix(levy(name f))(mark(reserve(name f))(body f)),fun_decl_return f))))E)end.
Qed.
End Map.
End QbVN.

Module Qb08.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbgK.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa7R QbIG QdG.
Local Open Scope fmap_scope.
Import QbVN.
Local Opaque Yaks shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Definition painted(s:state 64 F)k:=set_clock k(set_code shadow_table s).
Definition advances n p(s:state 64 F):=forall r t k pad,plain p=true -> code s=Yaks ->
evaluate(p,s)=(r,t) ->r<>Some panSem.Error ->r<>Some panSem.TimeOut ->400*clock s+pad+front p<=k ->
exists l,400*clock t+pad<=l /\ evaluate(mark n p,painted s k)=(r,painted t l) /\
source_work bare(mark n p)(painted s k)=source_work YI p s.
Lemma YaXO(s:state 64 F)k:eval(painted s k)=eval s.
Proof. unfold painted;rewrite eval_set_clock,eval_set_code;reflexivity. Qed.
Lemma YbUc n p:plain p=true ->bare(mark n p)=YI p.
Proof.
intros P;unfold bare;destruct p;try reflexivity;try discriminate P.
- destruct p1;try reflexivity;try discriminate P;destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
- destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
Qed.
Lemma Ycu3 n p(s:state 64 F)k:
N.of_nat n<=k ->
evaluate(prefix n p,painted s k)=evaluate(p,painted s(k-N.of_nat n)) /\
source_work bare(prefix n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
revert k;induction n;intros k L;[rewrite N.sub_0_r;split;reflexivity|].
cbn[prefix].
assert(T:evaluate(Tick,painted s k)=(None,painted s(k-1))).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));reflexivity. }
destruct(IHn(k-1)ltac:(lia))as[A B];replace(k-N.of_nat(Datatypes.S n))with(k-1-N.of_nat n)by lia.
split.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,T;exact A.
- rewrite Ybn;cbn[work_layer];rewrite T,<-Ybn,B.
change(Ylp 0(Yto(Some 0)(source_work bare p(painted s(k-1-N.of_nat n))))=source_work bare p(painted s(k-1-N.of_nat n))).
destruct(source_work bare p _);reflexivity.
Qed.
End Marked.
End Qb08.

Module QdWM.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbgK.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa7R QbIG QdG.
Local Open Scope fmap_scope.
Import QbVN Qb08.
Local Opaque Yaks shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma Yiof p(s:state 64 F)k a m j:
evaluate(p,painted s k)=(a,painted m j) ->
a<>Some panSem.Error -> a<>Some panSem.TimeOut ->
exists h,j<=h /\ evaluate(delay p,painted s(k+1))=(a,painted m h) /\
source_work bare(delay p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N;induction p;try solve[
match type of E with evaluate(?q,_)=_=>destruct(Ycu3 1%nat q s(k+1)ltac:(cbn;lia))as[A W]end;
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;exists j;split;[lia|rewrite E in A;exact(conj A W)]].
- exists(j+1);split;[lia|split].
+ exact(evaluate_add_clock_eq _ _ _ _ 1(conj E N)).
+ rewrite !Ybn;reflexivity.
- cbn[delay];rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*.
rewrite !Ybn;cbn[work_layer];rewrite(YaXO s k)in E;rewrite(YaXO s(k+1)),(YaXO s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
+ destruct(IHp1 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite <-!Ybn,W;reflexivity]].
+ destruct(IHp2 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite <-!Ybn,W;reflexivity]].
Qed.
Lemma late_run p(s:state 64 F)k a m j:
evaluate(p,painted s k)=(a,painted m j) ->
a<>Some panSem.Error -> a<>Some panSem.TimeOut ->
exists h,j<=h /\ evaluate(YdCV p,painted s(k+1))=(a,painted m h) /\
source_work bare(YdCV p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N.
assert(D:evaluate(Seq Tick p,painted s(k+1))=(a,painted m j) /\
source_work bare(Seq Tick p)(painted s(k+1))=source_work bare p(painted s k)).
{ destruct(Ycu3 1%nat p s(k+1)ltac:(cbn;lia))as[A W].
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;rewrite E in A;exact(conj A W). }
destruct p;try solve[exists j;split;[lia|exact D]].
destruct p1;try solve[exists j;split;[lia|exact D]].
destruct p1_1;try solve[exists j;split;[lia|exact D]].
destruct p1_2;try solve[exists j;split;[lia|exact D]].
clear D;cbn[YdCV].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !Ybn;cbn[work_layer].
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s k))in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s(k+1))),(evaluate_eqn(If e(Return e0)Skip) (painted s k));cbn[evaluate_body].
rewrite(YaXO s k)in E;rewrite(YaXO s(k+1)),(YaXO s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
- destruct(evaluate(Return e0,painted s k))as[[v|]u]eqn:R.
+ injection E as <- ->.
exists(j+1);split;[lia|].
change(evaluate(Return e0,painted s(k+1)))with(evaluate(Return e0,set_clock(clock(painted s k)+1)(painted s k))).
rewrite(evaluate_add_clock_eq _ _ _ _ 1(conj R N));split;reflexivity.
+ rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
- rewrite(evaluate_eqn Skip(painted s k))in E|-*;rewrite(evaluate_eqn Skip(painted s(k+1)));cbn[evaluate_body]in E|-*.
assert(T:evaluate(Tick,painted s(k+1))=(None,painted s k)).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s(k+1)))with(k+1);rewrite(proj2(N.eqb_neq(k+1)0)ltac:(lia));change((@None(result 64),painted s(k+1-1))=(None,painted s k));replace(k+1-1)with k by lia;reflexivity. }
exists j;split;[lia|split].
+ rewrite evaluate_eqn;cbn[evaluate_body];now rewrite fix_clock_evaluate,T.
+ rewrite T;destruct(work_layer bare(source_work bare)p2(painted s k));reflexivity.
Qed.
Lemma YjBp n p(s:state 64 F)k a m j:
evaluate(p,painted s k)=(a,painted m j) ->
a<>Some panSem.Error -> a<>Some panSem.TimeOut ->
exists h,j<=h /\ evaluate(late_many n p,painted s(k+N.of_nat n))=(a,painted m h) /\
source_work bare(late_many n p)(painted s(k+N.of_nat n))=source_work bare p(painted s k).
Proof.
intros E G N;induction n.
- change(N.of_nat O)with 0;rewrite N.add_0_r;exists j;split;[lia|exact(conj E eq_refl)].
- destruct IHn as[h[J[A W]]].
destruct(late_run _ _ _ _ _ _ A G N)as[u[U[B V]]].
replace(k+N.of_nat(Datatypes.S n))with(k+N.of_nat n+1)by lia.
exists u;split;[lia|split;[exact B|exact(eq_trans V W)]].
Qed.
Lemma Ylgs n p(s:state 64 F)k a m j:
N.of_nat n<=k -> evaluate(p,painted s(k-N.of_nat n))=(a,painted m j) ->
a<>Some panSem.Error -> a<>Some panSem.TimeOut ->
exists h,j<=h /\ evaluate(sparse n p,painted s k)=(a,painted m h) /\
source_work bare(sparse n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
intros K E G N;destruct n as[|n].
- change(N.of_nat O)with 0 in *;rewrite N.sub_0_r in *;exists j;split;[lia|exact(conj E eq_refl)].
- unfold sparse;destruct(short_go p).
+ destruct(Ycu3 n(delay p)s k ltac:(lia))as[A W];rewrite A,W.
replace(k-N.of_nat n)with(k-N.of_nat(Datatypes.S n)+1)by lia;exact(Yiof _ _ _ _ _ _ E G N).
+ pose proof(YjBp(Datatypes.S n)_ _ _ _ _ _ E G N)as X.
replace(k-N.of_nat(Datatypes.S n)+N.of_nat(Datatypes.S n))with k in X by lia;exact X.
Qed.
End Marked.
End QdWM.

Module QdgD.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbgK.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa7R QbIG QdG.
Local Open Scope fmap_scope.
Import QdWM QbVN Qb08.
Local Opaque Yaks shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma YgTI f:(reserve f<=5)%nat.
Proof. unfold reserve;repeat match goal with |-context[if ?b then _ else _]=>destruct b;[lia|]end;lia. Qed.
Lemma while_run n e p(s:state 64 F):
(n<=5)%nat ->
advances n p(dec_clock s) ->
(forall m:state 64 F,clock m<clock s -> advances n(While e p)m) ->
advances n(While e p)s.
Proof.
intros N P Q r t k pad Plain C E Good Nt L;pose proof Plain as Orig;cbn[plain]in Plain;apply Bool.andb_true_iff in Plain as[Plain Front];apply N.leb_le in Front;cbn[front]in L;pose proof(YbUc n(While e p)Orig)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !Ybn;cbn[work_layer];unfold Yal;rewrite H,YaXO.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as <- _;contradiction].
destruct(negb _);[|injection E as <- <-;exists k;split;[lia|split;reflexivity]].
destruct(clock s=?0)eqn:Z;[injection E as <- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));cbn[negb andb].
change(dec_clock(painted s k))with(painted(dec_clock s)(k-1)).
assert(I:N.of_nat(toll n p)<=5)by(unfold toll;repeat match goal with |-context[if ?b then _ else _]=>destruct b end;lia).
rewrite <-!Ybn.
destruct(evaluate(p,dec_clock s))as[a m]eqn:B.
assert(D:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1-N.of_nat(toll n p))pad Plain C B ltac:(intros ->;injection E as <- _;contradiction)
ltac:(intros ->;injection E as <- _;contradiction)ltac:(lia))as(j&J&R&T).
destruct(Ylgs(toll n p)(mark n p)(dec_clock s)(k-1)a m j ltac:(lia)R ltac:(intros ->;injection E as <- _;contradiction)ltac:(intros ->;injection E as <- _;contradiction))as(u&U&Ru&Wu).
rewrite Ru,Wu,T;clear R T;assert(Ju:400*clock m+pad<=u)by lia;clear J U;rename Ju into J;clear j;rename u into j;pose proof(evaluate_clock _ _ _ _ B).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ B)C)as CM.
destruct a as[[]|];cbn[YmW];try solve[injection E as <- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(Q m ltac:(lia)r t j pad Orig CM E Good Nt ltac:(cbn[front];lia))as(l&V&Y&U);cbn[mark]in Y,U;
exists l;split;[exact V|split;[exact Y|now rewrite U]].
Qed.
End Marked.
End QdgD.

Module QdWN.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbgK.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa7R QbIG QdG.
Local Open Scope fmap_scope.
Import QbVN Qb08.
Local Opaque Yaks shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Definition simple(p:prog 64):Prop:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>False
|_=>True end.
Lemma Ylcw n p(s:state 64 F):simple p -> advances n p s.
Proof.
intros A r t k pad P C E Good Nt L;exists k;assert(Mon:=evaluate_clock _ _ _ _ E);pose proof(YbUc n p P)as H.
destruct p;try contradiction;try discriminate P;
cbn[mark]in H|-*;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;
rewrite ?YaXO;try unfold sh_mem_load,sh_mem_store in E|-*;
unfold painted;rewrite ?is_valid_value_set_clock,?is_valid_value_set_code,?lookup_kvar_set_clock,?lookup_kvar_set_code;
cbn[painted set_clock set_code locals memory memaddrs sh_memaddrs be ffi clock globals eshapes structs];
repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;
injection E as <- <-.
all:try match goal with v:varkind|-_=>destruct v end.
all:split;[cbn[clock]in Mon|-*;lia|split;[reflexivity|rewrite !Ybn;cbn[work_layer];rewrite H;reflexivity]].
Qed.
End Marked.
End QdWN.

Module QdWO.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbgK.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa7R QbIG QdG.
Local Open Scope fmap_scope.
Import QbVN Qb08.
Local Opaque Yaks shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma seq_run n p q(s:state 64 F):
advances n p s ->(forall m,evaluate(p,s)=(None,m)->advances n q m) ->advances n(Seq p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(YbUc n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !Ybn;cbn[work_layer];rewrite H.
destruct(evaluate(p,s))as[a m]eqn:A.
destruct(P a m k(pad+N.of_nat(settle p)+front q)U C A ltac:(intros ->;injection E as <- _;contradiction)ltac:(intros ->;injection E as <- _;contradiction)ltac:(lia))as(j&J&B&D).
rewrite B;destruct a as[r0|].
- injection E as <- <-;exists j;split;[lia|split;[reflexivity|now rewrite <-!Ybn,D]].
- destruct(Ycu3(settle p) (mark n q)m j ltac:(lia))as[PE PW].
destruct(Q m eq_refl r t(j-N.of_nat(settle p))pad V(eq_trans(evaluate_code_invariant _ _ _ _ A)C)E Good Nt ltac:(lia))as(l&T&R&W).
rewrite PE;exists l;split;[exact T|split;[exact R|now rewrite <-!Ybn,PW,D,W]].
Qed.
Lemma if_run n e p q(s:state 64 F):advances n p s ->advances n q s ->advances n(If e p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(YbUc n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ybn;cbn[work_layer];rewrite H,YaXO.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as <- _;contradiction].
destruct(negb _).
- destruct(P r t k pad U C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite <-!Ybn,W]].
- destruct(Q r t k pad V C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite <-!Ybn,W]].
Qed.
Lemma dec_run n x sh e p(s:state 64 F):
(forall v,advances n p(set_locals(locals s |+ (x,v))s)) -> advances n(Dec x sh e p)s.
Proof.
intros P r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(YbUc n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ybn;cbn[work_layer];rewrite H,YaXO.
destruct(eval s e)as[v|];[|injection E as <- _;contradiction].
destruct(bool_decide _);[|injection E as <- _;contradiction].
set(z:=set_locals(locals s |+ (x,v))s)in *.
destruct(evaluate(p,z))as[a m]eqn:A;injection E as <- <-.
destruct(P v a m k pad Plain C A Good Nt L)as(l&T&R&W);fold z in R,W.
change(set_locals(locals(painted s k) |+ (x,v))(painted s k))with(painted z k).
rewrite R;exists l;split;[exact T|split;[reflexivity|now rewrite <-!Ybn,W]].
Qed.
End Marked.
End QdWO.

Module QdWP.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbgK.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa7R QbIG QdG.
Local Open Scope fmap_scope.
Import QbVN Qb08 QdgD.
Local Opaque Yaks shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Definition prior(s:state 64 F):=forall n p(m:state 64 F),(n<=5)%nat->clock m<clock s->advances n p m.
Lemma Yil2 n x shape0 f es q(s:state 64 F):prior s->(n<=5)%nat->advances n(DecCall x shape0 f es q)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(YbUc n _ Plain)as H;cbn[mark]in H|-*.

rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ybn;cbn[work_layer];unfold Yi4;rewrite H,YaXO.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;contradiction].
destruct(lookup_code Yaks f vs)as[[b[ls sh]]|]eqn:B;[|injection E as <- _;contradiction].
destruct(YglD _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as <- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in *.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=240)by(unfold levy;repeat match goal with |-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(Ycu3(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(YgTI f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front q)Pl C Body
ltac:(intros ->;injection E as <- _;contradiction)ltac:(intros ->;injection E as <- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as <- _;contradiction|injection E as <- <-;exists j;split;[exact J0|split;reflexivity]].
destruct(andb _ _)eqn:D;[|injection E as <- _;contradiction].
set(y:=set_var x v(set_locals(locals s)m))in *.
destruct(evaluate(q,y))as[a u]eqn:Y;injection E as <- <-.
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)a u j pad Plain CM Y Good Nt ltac:(change(clock y)with(clock m);lia))as(l&V&U&G).
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j).
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
Definition mkind n(o:option(option(varkind*varname)*option(panLang.eid*(varname*prog 64)))):=
match o with Some(dst,Some(tag,(x,h)))=>Some(dst,Some(tag,(x,mark n h)))|_=>o end.
Lemma YhTF n kind f es(s:state 64 F):prior s->(n<=5)%nat->advances n(Call kind f es)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;pose proof(YbUc n _ Plain)as H.
assert(Ak:mark n(Call kind f es)=Call(mkind n kind)f es)by(destruct kind as[[dst[[tag[x h]]|]]|];reflexivity).
rewrite Ak in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ybn;cbn[work_layer];unfold Yi4;rewrite H,YaXO.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;contradiction].
destruct(lookup_code Yaks f vs)as[[b[ls sh]]|]eqn:B;[|injection E as <- _;contradiction].
destruct(YglD _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as <- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in *.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=240)by(unfold levy;repeat match goal with |-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(Ycu3(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(YgTI f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front(Call kind f es))Pl C Body
ltac:(intros ->;injection E as <- _;contradiction)ltac:(intros ->;injection E as <- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as <- _;contradiction|injection E as <- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct kind as[[dst[[tag[x q]]|]]|];cbn[mkind]in *;try solve[injection E as <- <-;exists j;split;[exact J0|split;reflexivity]].
all:try match goal with |-context[negb ?b]=>destruct(negb b);[injection E as <- _;contradiction|]end.
all:try destruct dst as[[rk rt]|];try solve[injection E as <- <-;exists j;split;[exact J0|split;reflexivity]].
all:assert(Val:forall a b,is_valid_value(painted s k)a b=is_valid_value s a b)
by(intros;unfold painted;rewrite is_valid_value_set_clock,is_valid_value_set_code;reflexivity).
all:rewrite !Val.
all:try solve[destruct(is_valid_value s rk rt v);[injection E as <- <-;exists j;destruct rk;split;try exact J0;split;reflexivity|injection E as <- _;contradiction]].
all:change(eshapes(painted s k))with(eshapes s);destruct(bool_decide(m0=tag));[|injection E as <- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct(FLOOKUP(eshapes s)m0);[|injection E as <- _;contradiction].
all:destruct(andb _ _);[|injection E as <- _;contradiction].
all:set(y:=set_var x v(set_locals(locals s)m))in *;
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)r t j pad Plain CM E Good Nt ltac:(change(clock y)with(clock m);cbn[front]in J;lia))as(l&V&U&G);
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j);
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
End Marked.
End QdWP.

Module QdgE.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbgK.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa7R QbIG QdG.
Local Open Scope fmap_scope.
Import QbVN Qb08 QdgD QdWN QdWO QdWP.
Local Opaque Yaks shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Theorem YjC7 n p(s:state 64 F):(n<=5)%nat->advances n p s.
Proof.
assert(B:forall cap n p(s:state 64 F),clock s<N.of_nat cap ->(n<=5)%nat ->advances n p s).
{ induction cap as[|cap IH];[intros;lia|].
intros i q;induction q;intros x L N;
try solve[apply Ylcw;exact Logic.I].
all:assert(Sm:prior x)by(intros j b u NJ Lx;apply IH;lia).
- apply dec_run;intros;apply IHq;[exact L|exact N].
- apply seq_run;[apply IHq1;assumption|]. intros m E;apply IHq2;[pose proof(evaluate_clock _ _ _ _ E);lia|exact N].
- apply if_run;[apply IHq1|apply IHq2];assumption.
- apply while_run;[exact N|apply IHq;[change(clock(dec_clock x))with(clock x-1);lia|exact N]|].
intros;apply Sm;assumption.
- apply YhTF;assumption.
- apply Yil2;assumption. }
exact(B(Datatypes.S(N.to_nat(clock s)))n p s ltac:(lia)).
Qed.
End Marked.
End QdgE.

Module QdgF.
 
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qb1e Qb1f QG QfX Qaj.
Local Opaque structured simplified guestAst sourceDeclarations.

Import QbkL Qa7R.

Import panProps.
Lemma nonfailure(s:panSem.state 64 HostMemory)k r t out :
evaluate(entry_call,set_clock k s)=(r,t) -> YWV r out ->
semantics s(strlit "main") <> Fail.
Proof.
intros E O. assert(Nt:r<>Some panSem.TimeOut)by(intros ->;exact O).
unfold semantics;cbv zeta;destruct(classical_dec _)as[[j Bad]|Ok].
- change(Call None(strlit "main") [])with entry_call in Bad.
destruct(evaluate(entry_call,set_clock j s))as[a u]eqn:A.
assert(Na:a<>Some panSem.TimeOut)by(intros ->;exact Bad).
pose proof(evaluate_add_clock_eq _ _ _ _ j(conj E Nt))as Ej.
pose proof(evaluate_add_clock_eq _ _ _ _ k(conj A Na))as Ak.
change(set_clock(clock(set_clock k s)+j)(set_clock k s))with(set_clock(k+j)s)in Ej.
change(set_clock(clock(set_clock j s)+k)(set_clock j s))with(set_clock(j+k)s)in Ak.
rewrite N.add_comm,Ak in Ej;injection Ej as <- _.
destruct a as[[]|];exact(False_rect _ ltac:(first[exact Bad|exact O])).
- destruct(some _)as[b|]eqn:Chosen;[|discriminate].
apply targetProps.some_SOME in Chosen. destruct Chosen as(?&?&?&?&_&_&->);discriminate.
Qed.
Lemma YfSq:decs_stcnames[]early=Some[].
Proof. vm_compute;reflexivity. Qed.
Lemma YfSw:ALL_DISTINCT(MAP FST(functions early)).
Proof.
replace(MAP FST(functions early))with(MAP FST(functions structured));[exact YfbT|].
vm_cast_no_check(eq_refl(MAP FST(functions structured))).
Qed.
Lemma early_size:SUM(MAP size_of_shape(dec_shapes early))=globalsWords.
Proof. vm_compute;reflexivity. Qed.
End QdgF.

Module QcRT.
 
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qb1e Qb1f QG QfX Qaj.
Local Opaque structured simplified guestAst sourceDeclarations.

Import QbkL Qa7R.

Import panProps.
Import QdgF.
Theorem YiyX input s0 k r t :
evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0 ->
evaluate(entry_call,set_clock k s0)=(r,t) -> r<>Some panSem.Error ->
exists c0 ct,evaluate_decls(set_structs[] (sourceInitialState input))early=Some c0 /\
evaluate(entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t /\ ffi ct=ffi t.
Proof.
intros D E good. unfold early.
set(initial := set_structs[] (sourceInitialState input))in *.
assert(start_rel : pan_simpProof.state_rel initial initial(code initial)).
{ split; [unfold initial;reflexivity|]. split; [auto|].
intros f ps p sh lookup. change(FLOOKUP FEMPTY f=Some(ps,(p,sh)))in lookup;discriminate lookup. }
destruct(pan_simpProof.state_rel_evaluate_decls_aux shadow initial initial s0 start_rel D)as[c0[decls rel]].
destruct rel as[R[_ translated]]. exists c0,(set_code(code c0)t). split; [exact decls|].
split; [|split;reflexivity].
replace(set_clock k c0)with(set_code(code c0) (set_clock k s0))by(rewrite R at 2;destruct s0;reflexivity).
exact(pan_simpProof.compile_correct_aux entry_call(set_clock k s0)r t(code c0)E good translated).
Qed.


Definition Ye7u input out events cap:=exists s0 res t,
evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0 /\
evaluate(entry_call,set_clock cap s0)=(res,t) /\ YWV res out /\ events=io_events(ffi t).
Lemma YiyZ:early=pan_structs.compile_top early.
Proof. vm_cast_no_check(eq_refl early). Qed.
Theorem Yjwp input mem ls k :
(forall addr,ordinaryDomain addr -> sourceMemory addr = mem addr) ->
semantics_decls(sourceInitialState input) (strlit "main")early<>Fail ->
YaPK k(sourceInitialState input) (strlit "main")early =
YaPK(SUC k) (Yb3k input mem ls) (strlit "main")later.
Proof.
intros memory_ok src. unfold later.
pose proof(source_globals_allocatable input)as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc;cbn[THE]in alloc. rewrite source_globals_size in alloc.
destruct alloc as(_ & disjoint & outside & fits).
apply(Yf3R k _ _ _ _(bytes_in_word*n2w globalsWords)%w
(addresses(top_addr(sourceInitialState input))globalsWords)mem ls).
split; [exact YfSw|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute;reflexivity|]. split; [vm_compute;intuition congruence|].
split; [now rewrite early_size|]. split; [now rewrite early_size|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite early_size,N.mul_comm;exact fits|]. split.
- rewrite YiyZ;apply pan_structsProof.compile_top_no_names.
- exact src.
Qed.
Theorem Yjwq input mem ls out events cap :
(forall addr,ordinaryDomain addr -> sourceMemory addr = mem addr) ->
Ye7u input out events cap ->
exists ctx s r t,
decs_stcnames[]later=Some ctx /\
evaluate_decls(set_structs ctx(Yb3k input mem ls))later=Some s /\
evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YWV r out /\ events=io_events(ffi t).
Proof.
intros M(s0&r&t&D0&E0&O&obs0).
destruct(YiyX input s0 cap r t D0 E0 ltac:(intros ->;exact O))as(c0&ct&D&E&Clk&Obs).
assert(obs:events=io_events(ffi ct))by now rewrite Obs.
assert(Nf:semantics_decls(sourceInitialState input)(strlit "main")early<>Fail).
{ unfold semantics_decls;rewrite YfSq,D. exact(nonfailure _ _ _ _ _ E O). }
pose proof(Yjwp input mem ls cap M Nf)as walk.
assert(priced : YaPK cap(sourceInitialState input) (strlit "main")early = Some(r,events)).
{ unfold YaPK;rewrite YfSq,D. unfold Yan8;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(YfWV _ _ _ _ _ _ priced)as(ctx & s & u & C & A & R & same).
exists ctx,s,r,u;repeat split;try assumption;symmetry;exact same.
Qed.
End QcRT.

Module QcRU.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Import QcAX QbIG.
Import QOO.
Local Opaque evaluate.
Lemma loop_consumes_break {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)%N eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;
pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma no_brk {F} p:straight p=true ->
forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Break,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[straight];intros C st u E;try discriminate C.
all:try exact(loop_consumes_break _ _ _ _ E).
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
| context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as -> _;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as[[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->
forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;
try solve[exact(YaSI _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
| context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as -> _;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as[[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.

Local Open Scope Z_scope.
Definition second {F} (e:exp 64)(q:prog 64)(st:state 64 F):Z:=match e with
|Cmp _(Var Local x)_=>if(bool_decide(e=guard x) && doubles x q)then
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 0))))then 3*award 9 q else
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 1))))then 2*award 9 q else
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 2))))then award 9 q else 0
else 0
|_=>0 end.
Lemma second_nonnegative {F} e q(st:state 64 F):0<=second e q st.
Proof.
unfold second,award;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Fixpoint bonus {F} (p:prog 64)(st:state 64 F):Z:=match p with
|Seq x _=>bonus x st
|While e q=>match eval st e with Some(Val(Word w))=>if negb(bool_decide(w=n2w 0))then award 9 q+second e q st else 0|_=>0 end
|_=>0 end.
Lemma positive {F} p(st:state 64 F):0<=bonus p st.
Proof.
induction p;cbn[bonus];try lia;pose proof(second_nonnegative e p st);unfold award in *;
repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Lemma hit_guard x e g: hits x e g=true ->e=panLang.Const(n2w 0) /\ g=guard x.
Proof.
unfold hits;destruct e;try discriminate;destruct g;try discriminate;
repeat match goal with |-context[match ?v with _=>_ end]=>destruct v;try discriminate end;
rewrite !Bool.andb_true_iff;intros[[A B]C];apply bool_decide_spec in A,B,C;unfold guard;split;congruence.
Qed.
Lemma after_zero {F} x e p(st:state 64 F)v:eval st e=Some v ->
credit 9 x e p<=bonus p(set_locals(locals st |+ (x,v))st).
Proof.
intro E;destruct p;try exact(positive _ _).
destruct p1;try exact(positive _ _).
unfold credit;destruct(hits _ _ _)eqn:B;[|exact(positive _ _)].
apply hit_guard in B as[-> ->].
cbn[eval]in E;injection E as <-.
cbn[bonus guard eval locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
change(award 9 p1 + (if doubles x p1 then 3*award 9 p1 else 0) <= award 9 p1 + second(guard x)p1(set_locals(locals st |+ (x,Val(Word(n2w 0))))st)).
cbn[second guard locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
unfold guard;repeat match goal with |-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end;destruct(doubles x p1);apply Z.le_refl.
Qed.
Lemma plain_cost p:plain p=true ->snd(fst(flows 9 a5 p))=base p.
Proof.
induction p;cbn[plain];intro H;try discriminate;cbn[flows base fst snd].
- rewrite IHp by assumption. assert(credit 9 m e p=0)by(destruct p;try reflexivity;destruct p1;try reflexivity;discriminate).
lia.
- lia.
- apply Bool.andb_true_iff in H as[A B];rewrite IHp1,IHp2 by assumption;lia.
Qed.
Lemma plain_result {F} p(st u:state 64 F)r:plain p=true ->
evaluate(p,st)=(r,u) ->r=None \/ r=Some panSem.Error.
Proof.
revert st u r;induction p;intros st u z H E;try discriminate H;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try(injection E as <- _;auto).
destruct(evaluate(p,_))as[r t]eqn:R;injection E as <- _;eapply IHp;eassumption.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as <- _;auto.
- apply Bool.andb_true_iff in H as[A B].
destruct(evaluate(p1,st))as[[w|]t]eqn:R;[injection E as <- _;eapply IHp1|eapply IHp2];eassumption.
Qed.

Lemma second_paid {F} e p(st t:state 64 F):evaluate(p,dec_clock st)=(None,t) ->
second e p st<=bonus(While e p)t.
Proof.
intro E;unfold second.
destruct e;try apply positive;destruct e1;try apply positive;destruct v;try apply positive.
destruct(_ && _)%bool eqn:B;[|apply positive].
apply Bool.andb_true_iff in B as[D W];apply bool_decide_spec in D.
pose proof W as W0;unfold doubles in W.
destruct(walk m p false)as[[]|]eqn:J;try discriminate W.
rewrite D.
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 0)))))eqn:A0.
{ apply bool_decide_spec in A0.
pose proof(advance 0%N ltac:(auto)_ _(dec_clock st)t _ _ J A0 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(3*award 9 p<=award 9 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with |-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 9 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with |-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 1)))))eqn:A1.
{ apply bool_decide_spec in A1.
pose proof(advance 1%N ltac:(auto)_ _(dec_clock st)t _ _ J A1 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(2*award 9 p<=award 9 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with |-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 9 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with |-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 2)))))eqn:A2.
{ apply bool_decide_spec in A2.
pose proof(advance 2%N ltac:(auto)_ _(dec_clock st)t _ _ J A2 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(award 9 p<=award 9 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with |-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 9 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with |-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
- apply positive.
Qed.
Lemma second_zero {F} e p(st:state 64 F):award 9 p=0 ->second e p st=0.
Proof. unfold second;intro A;rewrite A;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;lia. Qed.
End QcRU.

Module QcoW.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Import QbIG.
Import QOO.
Local Opaque evaluate.
Import QcRU.
Section Simulation.
Variable defs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=
fst out<>Some panSem.TimeOut ->fst out<>Some panSem.Error ->
let balance:=(Z.of_N k+9*Z.of_N(clock(snd out))-9*Z.of_N(clock st)-bonus p st)%Z in
(fst(fst(flows 9 a5 p))<=balance)%Z /\
(fst out=None -> (snd(fst(flows 9 a5 p))<=balance)%Z) /\
(forall v,fst out=Some(panSem.Return v) -> (snd(flows 9 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p := forall st k,valid p=true -> code st=env defs ->
f p st=Some k -> paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:
is_t p=true -> evaluate(p,st)=(Some r,u) -> r=panSem.TimeOut \/ r=panSem.Error.
Proof. intros T E;destruct p;try discriminate T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;first[left;congruence|right;congruence]. Qed.
Ltac cash:=
repeat multimatch goal with H:paid ?p ?s _ _ |- _ =>
match goal with _: (0<=bonus p s)%Z |- _=>fail 1|_=>pose proof(positive p s)end end;
unfold paid in *;cbn[bonus fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in *;
let Nt:=fresh in let Ne:=fresh in intros Nt Ne;try solve[exfalso;apply Nt;reflexivity|exfalso;apply Ne;reflexivity];
repeat match goal with H:?r<>Some panSem.TimeOut -> _ |- _ =>specialize(H ltac:(congruence)ltac:(congruence))end;
repeat match goal with H:_ /\ _|-_=>destruct H end;
try match goal with |-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T;
[try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>destruct(tick_exit _ _ _ _ T H);congruence end]|]end;
try match goal with B:straight _=_|-_=>rewrite B in * end;
(split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);
repeat match goal with H:forall v,?r=Some(panSem.Return v) -> _ |- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H]end;
repeat match goal with H:?r=None -> _ |- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with |-context[if straight ?q then _ else _]=>destruct(straight q)end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower : (forall p,priced_run lower p) ->
forall p,priced_run(work_layer charge lower)p.
Proof.
intros low p;induction p;intros st k V M W;
lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q)as AB end.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_ =>
pose proof(YCX q 0 eq_refl st)end;
cbn[work_layer]in W;injection W as <-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;
cbn[work_layer]in W.
- destruct(eval st e)as[v|]eqn:Ex; [destruct(bool_decide _)|];try(try injection W as <-;cash).
destruct(work_layer charge lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(after_zero m _ p _ _ Ex)as Bonus;pose proof(IHp(set_locals(locals st |+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as <-.
cash.
- destruct(work_layer charge lower p1 st)as[n|]eqn:A;
destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;
pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in *.
+ injection W as <-;cash.
+ destruct(work_layer charge lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as <-;cash.
- destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as <-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>
destruct(work_layer charge lower q t)eqn:A; [|discriminate W];
match goal with IH : priced_run _ q |- _ => pose proof(IH _ _ ltac:(assumption)M A)end end;
injection W as <-;cash.
- apply Z.leb_le in V1. unfold Yal in W;unfold paid;cbn[bonus]. destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as <-;cash).
destruct(negb(bool_decide _)); [|try injection W as <-;cash].
destruct(clock st =? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as <-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer charge lower p(dec_clock st))as[n|]eqn:A;
destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
assert(Active:award 9 p=0%Z \/ (r=None /\ (award 9 p<=snd(fst(flows 9 a5 p))-9)%Z) \/ r=Some panSem.Error).
{ unfold award;destruct(plain p)eqn:H;[|auto].
rewrite(plain_cost _ H);destruct(plain_result _ _ _ _ H E)as[-> | ->];auto.
destruct(Z_le_gt_dec(base p)9);[left;lia|right;left;split;[reflexivity|lia]]. }
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br(dec_clock st)t)as NB|].
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[YmW]in W;
try solve[injection W as <-;assert(award 9 p=0%Z)by(intuition congruence);pose proof(second_zero e p st ltac:(assumption));cash];
try solve[injection W as <-;cash].
all: destruct Active as[Haward|[[_ Haward]|Bad]];try discriminate Bad.
all: first[pose proof(second_zero e p st Haward)|pose proof(second_paid e p st t E)].
all: destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];
pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as <-;cash.
- rename V into V2. unfold Yi4 in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as <-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as <-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(clock st =? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as <-;destruct o as[[dest[[tag[var h]]|]]|];cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in *.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;
try solve[injection W as <-;cash].
all: repeat match goal with
| |- context[if ?test then _ else _] => destruct test
| dest : option(varkind * _) |- _ => destruct dest as[[? ?]|]
| |- context[FLOOKUP ?m ?v] => destruct(FLOOKUP m v)
end;try match goal with |- context[set_kvar ?vk _ _ _] => destruct vk end;
try solve[injection W as <-;cash].
all: match goal with |- context[evaluate(?h,?u)] =>
destruct(lower h u)as[more|]eqn:B; [|discriminate W];
pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;
injection W as <-;cash.
- rename V into V2. unfold Yi4 in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as <-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as <-;cash].
destruct(clock st =? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as <-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in *.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;
try solve[injection W as <-;cash].
destruct(andb _ _); [|injection W as <-;cash].
match type of W with context[lower ?q ?u] =>
destruct(lower q u)as[more|]eqn:B; [|discriminate W];
pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as <-;cash.
- injection W as <-;destruct(clock st =? 0);cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k :
valid p=true -> code s=env defs -> source_work charge p s=Some k ->
paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(YbV charge d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End QcoW.

Module QdWQ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbIG Qa7R.
Lemma allowance_ok: List.forallb(ok 9 a5)(functions shadow)=true /\ fst(a5(strlit "main"))= (-1)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Import SourceDeclarations.
Lemma unmarked_ok:List.forallb(ok 9 a5)(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
End QdWQ.

Module QcoX.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qb7Y Qcft Qtt QaH Qay QG Qaj QN Q0M Qcfw QnM.
Open Scope N_scope.
Import ZArith.
Import Qbr2 QjV QmQ QcK4 QbgK QcK5.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import QbPw Qa7R QbVN Qb08 QdgE QcRT.
Import QbIG QcoW QdWQ.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 9 a5 entry_call))=(-9)%Z.
Proof. unfold entry_call;cbn[flows fst snd];rewrite(proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks(n:N):=(n+15)/9.
Lemma dominates p:bare p<=YI p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:
Ybf8 input out budget -> Yadb input out(budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(YaQ YI entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
rewrite guest_ast_structs_empty in D;injection D as <-.
rewrite <-source_declarations_evaluation in I.
assert(M:panSem.code(set_clock k s0)=Yaks)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(QcoW.priced_work_clock _ unmarked_ok YI dominates entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold QcoW.paid in Paid;destruct(Paid ltac:(cbn[fst];intros ->;exact O)ltac:(cbn[fst];intros ->;exact O))as[P _];rewrite marked_floor in P.
cbn[QcRU.bonus entry_call snd clock set_clock]in P;unfold budget_ticks;lia.
Qed.
Theorem YlaK input out events budget:
sourceBehaviour input=Terminate out events ->
Ybf8 input out budget -> Ye7u input out events(budget_ticks budget).
Proof.
intros src bounded;destruct(YfYH _ _ _ src)as(c&s&k&r&t&S&D&_&E&O&Obs).
destruct(YaQ YI entry_call(panSem.set_clock k s))as[n W].
pose proof(bounded _ _ _ _ _ _ S D E O W)as Price.
rewrite guest_ast_structs_empty in S;injection S as <-.
rewrite <-source_declarations_evaluation in D.
assert(M:panSem.code(panSem.set_clock k s)=Yaks)by exact(evaluate_decls_functions _ _ s D).
assert(ok:r<>Some panSem.TimeOut)by(intros ->;exact O).
destruct(YjC7 0%nat entry_call(panSem.set_clock k s)ltac:(lia)r t(400*k)0 eq_refl M E ltac:(intros ->;exact O)ok ltac:(change(400*k+0+0<=400*k);lia))as(l&_&R&G).
rewrite W in G.
set(u:=panSem.set_code shadow_table s).
change(panSem.evaluate(entry_call,panSem.set_clock(400*k)u)=(r,painted t l))in R.
change(source_work bare entry_call(panSem.set_clock(400*k)u)=Some n)in G.
pose proof(QcoW.priced_work_clock _(proj1 allowance_ok)bare(fun _=>N.le_refl _)entry_call(panSem.set_clock(400*k)u)n eq_refl eq_refl G)as Paid.
rewrite R in Paid;unfold QcoW.paid in Paid;specialize(Paid ok ltac:(cbn[fst];intros ->;exact O));destruct Paid as[P _];rewrite marked_floor in P.
set(b:=budget_ticks budget).
assert(B:400*k<=b+l)by(cbn[QcRU.bonus entry_call snd painted panSem.clock panSem.set_code panSem.set_clock]in P;unfold b,budget_ticks;lia).
set(used:=400*k-l).
assert(Min:panSem.evaluate(entry_call,panSem.set_clock used u)=(r,panSem.set_clock 0(painted t l))).
{ change(panSem.set_clock used u)with(panSem.set_clock(panSem.clock(panSem.set_clock(400*k)u)-panSem.clock(painted t l))(panSem.set_clock(400*k)u)).
apply evaluate_clock_sub;split;[rewrite R;reflexivity|exact ok]. }
pose proof(evaluate_add_clock_eq _ _ _ _(b-used)(conj Min ok))as Raised.
cbn[panSem.clock panSem.set_clock]in Raised;replace(used+(b-used))with b in Raised by(unfold used;lia).
exists u,r,(painted t(b-used));split;[|split;[exact Raised|split;[exact O|exact Obs]]].
unfold u,shadow_table;exact(Yljc _ _ _ FEMPTY D).
Qed.
End QcoX.

Module QdWR.
 
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qb1e Qb1f QG QfX Qaj.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import QbkL.
Import QaMa Qbr2.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Import Qa7R QdgF QcRT QcRS.
Lemma Yiyb:Qa7R.down=pan_to_crep.compile_to_crep later.
Proof. vm_cast_no_check(eq_refl Qa7R.down). Qed.
Lemma Yjws:size_of_eids later<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Qa7R.down early.
Theorem Yjwj input mem out events cap :
(forall addr,ordinaryDomain addr -> sourceMemory addr=mem addr) ->
Ye7u input out events cap ->
exists res u,crepSem.evaluate(crepLang.Call None(strlit "main") [],
crepSem.set_clock(SUC cap) (Ybua input mem))=(res,u) /\
Ydqc res out /\ events=io_events(crepSem.ffi u).
Proof.
intros M price. destruct(Yjwq input mem FEMPTY out events cap M price)
as(ctx & st & r & final & C & D & E & O & obs).
destruct(YfLB(SUC cap) (Yb3k input mem FEMPTY)
(Ybua input mem)later(strlit "main")ctx st r final out)
as(res & u & run & out_ok & clocks & fs).
- unfold state_rel;repeat split;reflexivity.
- apply pan_globalsProof.ALL_DISTINCT_compile_top,YfSw.
- reflexivity.
- unfold Ybua;cbn[code set_code];rewrite Yiyb;reflexivity.
- reflexivity.
- reflexivity.
- apply pan_globalsProof.compile_top_localised.
- apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact Yjws.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u;split; [exact run|]. split; [exact out_ok|now rewrite <-fs].
Qed.
End QdWR.

Module QbvA.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qut QqF QbP.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH QzL QzC Qd3 QY.
Import QpJ QFk QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Local Opaque root_lookup.

Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Local Opaque root_lookup.

Import alignment.
Import Qa0K Qiu.
Definition blocks {F} (s:state 64 F):=(lift(YwO(globals s))+7)/8.
Lemma Ydj5 {F} (s t:state 64 F):below_heap s t->blocks t<=blocks s.
Proof. intro L;unfold blocks;apply N.div_le_mono;[lia|];apply N.add_le_mono_r,YbJi,L. Qed.
Lemma YhAu {F} n pc ls rt(s t:state 64 F)v:code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->0<w2n n->blocks t<blocks s.
Proof.
intros C L E Pos;pose proof(alloc_room _ _ _ _ _ _ _ C L E)as Lt.
unfold room in Lt.
unfold lookup_code in L;rewrite Yet in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(YdK _ _ n v)in E;[|exact C|reflexivity];destruct E as(p & Old & Room & Cap & _ & _ & Writes).
assert(A:=Ymq p n);apply aligned_w2n in A;change(w2n(Yaa p n)mod 8=0)in A.
assert(B:lift(YwO(globals t))mod 8=0).
{ unfold lift,YwO;rewrite Writes,FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yaa p n))(w2n Yy));[|lia].
destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n(Yaa p n)));[lia|].
pose proof(N.div_mod(w2n(Yaa p n))8 ltac:(lia)).
change(w2n Yy)with 2952790016 in *.
apply N.mod_divide;[lia|exists(369098752-w2n(Yaa p n)/8);lia]. }
unfold blocks;set(a:=lift(YwO(globals t)))in *;set(b:=lift(YwO(globals s)))in *.
pose proof(N.div_mod a 8 ltac:(lia));pose proof(N.div_mod(a+7)8 ltac:(lia));pose proof(N.div_mod(b+7)8 ltac:(lia)).
pose proof(N.mod_lt(b+7)8 ltac:(lia));lia.
Qed.
Lemma Yfwp {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->
evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->0<w2n n->blocks t<blocks s.
Proof.
intros Chk M Ev E Pos;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body & ls & rt & rv & z & y & (vs & Args & L & Ck) & B & Q & G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as <-;rewrite(proj1 M)in L.
pose proof(YhAu _ _ _ _(dec_clock s)z rv(proj1 M)L B Pos)as Drop;change(blocks(dec_clock s))with(blocks s)in Drop.
assert(Mz:mapped z)by exact(YP _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
refine(N.le_lt_trans _ _ _ _ Drop);apply Ydj5;unfold below_heap;rewrite G;exact Le.
Qed.
End QbvA.

Module QbFf.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
 
Import QHX Qa0K QbvA.
Definition ridge:=While(fst YbaD)YkH.
Definition Ye2j(p:prog 64):=match p with While _(DecCall _ _ f _ _)=>bool_decide(f=strlit "rlp_encode_word")|_=>false end.
Theorem YgXA {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start ridge u ->Y7 u.
Proof.
intros M B U P Time Site.
refine(YkX Ye2j start u ridge lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QbFf.

Module QdWS.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qut QqF QbP.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH QzL QzC Qd3 QY.
Import QpJ QFk QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Local Opaque root_lookup.

Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Local Opaque root_lookup.

Import alignment.
Import Qa0K Qiu.
Import QbvA.
Lemma YjMv {F} (len:N)(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w len) ->1<=len<=9 ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->
blocks t<blocks s.
Proof.
intros M K Len E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yh guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as <- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as <- <-.
unfold key_long in E;cbn[Yh guestFn_mpt_nibble_key body]in E.
refine(Yfwp _ _ _ _ s t v(n2w(2*len))_ M _ E _);[vm_compute;reflexivity| |rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;rewrite <-word_mul_n2w;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YP _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+ injection A as <- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+ pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
* injection E as -> <-.
assert(Lt:blocks u<blocks u1).
{ refine(Yfwp _ _ _ _ u1 u v(n2w 64)_ M1 _ A _);vm_compute;reflexivity. }
exact(N.lt_le_trans _ _ _ Lt(Ydj5 s u1 Le)).
* exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st & y & Q).
destruct(Ypm _ _ _ _ Q)as(z & _ & R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.
Lemma Yjaz {F}(s:state 64 F)a b e c d(len:N):mapped s ->eval s e=Some(ValWord(n2w len))->1<=len<=9 ->
forall body ls rt v z,QJ.entry_call s(strlit "mpt_set")[a;b;e;c;d]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->blocks z<blocks s.
Proof.
intros M Arg Len body ls rt v z(vs & Args & L & Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as <- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args;rewrite Arg in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];
destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as <-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w len)))by reflexivity.
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2 & l2 & rt2 & rv & u & y & (vs2 & Args2 & L2 & Ck2) & B2 & Q & G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as <- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as <-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:blocks u<blocks e2)by(refine(YjMv len e2 u rv Me _ Len B2);reflexivity);change(blocks e2)with(blocks s)in Lt end.
assert(Mu:mapped u)by exact(YP _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;refine(N.le_lt_trans _ _ _ _ Lt);apply Ydj5;unfold below_heap;rewrite G;exact Le.
Qed.
End QdWS.

Module QdWT.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qut QqF QbP.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH QzL QzC Qd3 QY.
Import QpJ QFk QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Local Opaque root_lookup.

Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Local Opaque root_lookup.

Import alignment.
Import Qa0K Qiu.

Import Qi2 QoY QE5.
Lemma YjmZ {F}(s t:state 64 F)vs pc ls sh v:
mapped s->lookup_code Yi(strlit "rlp_encode_word")vs=Some(pc,(ls,sh))->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t)->
exists n:N,v=ValWord(n2w n) /\ 1<=n<=9.
Proof.
intros M L E;unfold lookup_code in L;destruct(FLOOKUP Yi _)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as <- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
set(x:=set_locals _(dec_clock s))in E.
assert(W:YLW x {|wm:=memory x;wg:=fun a=>FLOOKUP(globals x)a|})by(split;auto).
destruct(YaQ YI b x)as[k K].
assert(A:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
destruct(YbYn F ps b ret D x _ vs(fun _=>True) (fun u _ _=>YGV 1 9 u)
M W eq_refl A(conj(fun _ _=>I)(fun _ _ _ _ P=>proj2 P))_ _ _ E ltac:(discriminate)K)as[w[_ V]].
destruct v as[[a]| |];try contradiction;exists(w2n a);rewrite n2w_w2n;split;[reflexivity|exact V].
Qed.
End QdWT.

Module QcoY.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qut QqF QbP.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH QzL QzC Qd3 QY.
Import QpJ QFk QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Local Opaque root_lookup.

Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Local Opaque root_lookup.

Import alignment.
Import Qa0K Qiu.
Import QbvA.
Import QdWS QdWT QHX QaC QaY.
Lemma call_none {F} f args(s t:state 64 F):evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->
exists b ls rt v z,QJ.entry_call s f args b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_locals(locals s)z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as <-.
exists b,ls,rt,v,z;split;[exists vs;auto|split;[exact Bb|reflexivity]].
Qed.

Lemma YezP {F}(s t:state 64 F):mapped s->evaluate(YkH,s)=(None,t)->blocks t<blocks s.
Proof.
intros M E;destruct(Yhj _ _ _ _ _ s t E)as(vs & p & ls & sh & val & z & u & Args & Look & Run & Tail & ->).
destruct(Ya3 _ _ _ _ Tail)as(v & Call & Last).
rewrite(proj1 M)in Look.
destruct(YjmZ s z vs p ls sh val M Look Run)as[n[-> Len]].
assert(B:blocks z<=blocks s).
{ apply Ydj5;unfold below_heap.
unfold lookup_code in Look.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Yh guestFn_rlp_encode_word,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look as <- <- <-|discriminate Look].
match type of Run with evaluate(_,?st)=_=>refine(body_fits(YwO(globals s))_ st z _ _ _ _ M(N.le_refl _)Run)end;vm_compute;reflexivity. }
set(mid:=set_var(strlit "klen") (ValWord(n2w n)) (set_locals(locals s)z))in *.
assert(Map:mapped mid)by exact(YP _ _ _ _ Run M).
destruct(call_none _ _ mid v Call)as(pc&ls1&rt&rv&out&Enter&Back&->).
assert(K:eval mid(Var Local(strlit "klen"))=Some(ValWord(n2w n))).
{ unfold mid;cbn[eval set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "klen"=strlit "klen"));congruence. }
pose proof(Yjaz mid _ _ _ _ _ n Map K Len _ _ _ _ _ Enter Back)as Drop.
rewrite evaluate_eqn in Last;cbn[evaluate_body]in Last.
repeat match type of Last with context[match ?x with _=>_ end]=>destruct x eqn:?|context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate Last;injection Last as <-.
exact(N.lt_le_trans _ _ _ Drop B).
Qed.
End QcoY.

Module QcAY.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QHX Qa0K QbvA QbFf QcoY QeS Qb3 Qaa QJ Qae.
Theorem ridge_budget {F} root(start:state 64 F)b:(forall s,reached root start ridge s->blocks s<=31457280)->Ycj root start YkH b ->
let g:=fst YbaD in let c:=YI(While g YkH)in
Ycj root start(While g YkH) (c+(c+b)*31457281).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+blocks st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(YnI YI g YkH(fun st k=>mapped st /\ reached root start(While g YkH)st /\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start YkH(dec_clock st))by
(eapply reached_child;[exact At|eapply while_body_run;eassumption || lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YFQ YkH eq_refl _ _ B).

- exists(rank u);split;[|split;[exact(YP _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YezP(dec_clock st)u Map B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;pose proof(Limit s Reached);lia.
Qed.
Lemma YhMj {F}(s:state 64 F):Y7 s -> blocks s<=31457280.
Proof.
intros(h&fp&sp&(Ph&_)&(Low&High&_)).
unfold blocks,lift,YwO;rewrite Ph;cbn[ValWord].
rewrite(proj2(N.leb_le(w2n h)(w2n Yy))High).
destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n h));[lia|].
change(sourceBase<=w2n h)in Low.
change(sourceBase)with 2701131776 in Low;change(w2n Yy)with 2952790016.
apply N.lt_succ_r,N.div_lt_upper_bound;lia.
Qed.
End QcAY.

Module QcRV.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qb8e QCs.
Import QLa QcAY QbFf QbvA.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YI(While g body)+row)*31457281).
Definition ridge_work(update digest:N):=125829251+31457281*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Yaep update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra Ylp Yto YCC option_map].
f_equal;repeat match goal with |-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;
unfold ridge_work;lia.
Qed.

Lemma ridge_loop {F} root(start:state 64 F)b:
(forall s,reached root start ridge s->blocks s<=31457280)->Ycj root start YkH b ->
reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as <-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque YkH Yaep ridge_extra YbRV guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest:
(forall s,reached root start ridge s->blocks s<=31457280)->
Ycj root start(Yh guestFn_mpt_set)update ->
Ycj root start(Yh guestFn_mpt_root)digest ->
Ycj root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(YdXK _ _ _ _ U R)as Env.
apply(Y6m root start(ridge_extra(340+update))(Yaep update digest)Env);
[apply ridge_loop;[exact Lim|];exact(YSo root start _ _ Env YkH _(YVN _) (YdXL update digest))|exact(ridge_reflects update digest)].
Qed.
End QcRV.

Module QcRW.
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
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz QQ1 Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
 
Import Qau QdC QcB QhM QbvA QcAY QcRV QbFf.
Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price.
Lemma trie_price_checked:ridge_work set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite <-trie_price_checked;
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh) (YaI _ _ sharp_set sharp_root))).
intros input ctxt s0 k((D&Facts)&U&R).
refine(ridge_trie_budget _ _ _ _ _ U R).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(Un & P).
intros st At;exact(YhMj _(YgXA _ _ 0 M B Un P(N.le_0_l _)At)). Qed.

Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(Yh guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Definition header_layers:=(strlit "compute_requests_hash",Qbvy.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=Eval vm_compute in match Yl0(over header_layers)2(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:Yl0(over header_layers)2(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP Yi(strlit "build_mpt_indexed")=Some(trie_params,(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(Ydo1 _ _ _ _ payload_checked).
refine(YMY _ _ _ _ _ _ _ QaUU.requests_decl(Yb9 _ _ _ Yh1)).
2:{ intros input ctxt s0 k _;apply Yfu;exact(Qbvy.requests_hash_work _). }
refine(YMY _ _ _ _ _ _ _ requests_known(Yb9 _ _ _ Yh1)).
2:{ intros input ctxt s0 k _;apply Yfu;exact(YaAa _ _ _ _(Ya1k _)requests_checked). }
refine(YMY _ _ _ _ _ _ _ YcFC(Yb9 _ _ _ Yh1)).
2:{ intros input ctxt s0 k _;apply Yfu;exact(YcFz _). }
exact(YMY _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
End QcRW.

Module Qce6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy Qbhz QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import Qbhx QbhB QaWC QbcU QaK4 QG.
Import Qb3.
Import QAi QM9 Qhw Qb6 QcdU QbN QdG QaH.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Import QbEJ.
Theorem Yjr6 {F} bound(s:state 64 F)al bl:mapped s ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->w2n al<=bound ->
Qdx.YbV s(Yh guestFn_common_prefix_length) (Yc2j bound).
Proof.
intros M Al Bl Small;rewrite YeSm.
assert(Bound:Qdx.YbV s
(DecCall(strlit "n")One(strlit "min") [Var Local(strlit "al");Var Local(strlit "bl")]
(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While YaJq Yabe) (panLang.Return(Var Local(strlit "n"))))))
(YI(Yh guestFn_common_prefix_length)
+(9+((1+operand_steps(panLang.Const(n2w 0:word 64)))+(1+((4+(4+prefix_round)*bound)+(1+operand_steps(Var Local(strlit "n"):exp 64)))))))).
{ apply(Yfwq(strlit "n")One(strlit "min")_ _ _ _ s[ValWord al;ValWord bl]);[cbn[extra.OPT_MMAP eval];rewrite Al,Bl;reflexivity|].
intros p ls rt Look;unfold lookup_code in Look;rewrite(proj1 M),YdMU in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
split.
- intros r t k E NT W;exact(Ye7(F:=F)(fun _=>None)ltac:(intros f ps p sh n _ Q;discriminate Q)_ _ YgpD _ r t k(M:mapped(set_locals _(dec_clock s)))E NT W).
- intros v u Run;lazymatch type of Run with evaluate(_,?en)=_=>
assert(En:Ya en(strlit "a")al /\Ya en(strlit "b")bl)
by(split;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)end.
pose proof(eq_trans(eq_sym Run)(YdGW _ al bl(proj1 En)(proj2 En)))as Same;injection Same as -> ->.
apply Ybcv;intros z[= <-]_.
apply Yze.
+ apply(prefix_scan_work bound _(YVb true al bl)).
* exact M.
* unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
* unfold YVb;destruct(N.ltb_spec(w2n al)(w2n bl));lia.
+ intros w _ r t k _ _ W;rewrite Ybn in W;cbn[work_layer]in W;injection W as <-;vm_compute;discriminate. }
intros r t k E NT W;refine(N.le_trans _ _ _(Bound r t k E NT W)_);unfold Yc2j.
assert(A1:YI(Yh guestFn_common_prefix_length)<=10)by(vm_compute;discriminate).
assert(A2:operand_steps(panLang.Const(n2w 0:word 64))<=3)by(vm_compute;discriminate).
assert(A3:operand_steps(Var Local(strlit "n"):exp 64)<=3)by(vm_compute;discriminate).
set(x:=(4+prefix_round)*bound);lia.
Qed.
End Qce6.

Module Qce7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import QaWC QbcU QaK4 QG.
Import Qb3.
Import QbN QbCe QbhB Qbhz QaTC Qbhx QaSj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdG QbEJ Qce6 QbQC Qdn Qb6.
Local Opaque source_work.

Section Charge.
Context {F:Type}.
Definition bill(s:state 64 F)p:=match source_work YI p s with Some n=>n|None=>0 end.
Lemma billed s p:source_work YI p s=Some(bill s p).
Proof. unfold bill;destruct(YaQ YI p s)as[k ->];reflexivity. Qed.
Lemma YbCR s a b t:evaluate(a,s)=(None,t)->bill s(Seq a b)=1+(bill s a+bill t b).
Proof.
intro E;pose proof(billed s(Seq a b))as W;rewrite Ybn in W;cbn[work_layer]in W;rewrite E,<-!Ybn,(billed s a),(billed t b)in W;now injection W.
Qed.
Lemma YaTt s x sh e p v:eval s e=Some v ->
bill s(Dec x sh e p)<=YI(Dec x sh e p)+bill(set_var x v s)p.
Proof.
intro E;pose proof(billed s(Dec x sh e p))as W;rewrite Ybn in W;cbn[work_layer]in W;rewrite E,<-Ybn,billed in W.
unfold set_var,set_locals in *;destruct(bool_decide _)in W;injection W as <-;lia.
Qed.
Lemma YbUC s e a b w:eval s e=Some(ValWord w) ->
bill s(If e a b)=YI(If e a b)+bill s(if negb(bool_decide(w=n2w 0))then a else b).
Proof.
intro E;pose proof(billed s(If e a b))as W;rewrite Ybn in W;cbn[work_layer]in W;rewrite E in W.
cbn[ValWord]in W;destruct(negb(bool_decide(w=n2w 0)))in W|-*;rewrite <-Ybn,billed in W;injection W as <-;reflexivity.
Qed.
Lemma YhJK s k sh f args q vs pc ls rt v z:
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
bill s(DecCall k sh f args q)<=YI(DecCall k sh f args q)+
(bill(set_locals ls(dec_clock s))pc+bill(set_var k v(set_locals(locals s)z))q).
Proof.
intros A L R;pose proof(billed s(DecCall k sh f args q))as W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W;rewrite A,L in W.
destruct(clock s=?0)in W;[injection W as <-;lia|].
rewrite R,!billed in W;destruct(andb _ _)in W;injection W as <-;lia.
Qed.
Lemma YjM7(root:prog 64)(start:state 64 F):forall p,reached_loops root start(fun _ _=>None)p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[apply IH|split;apply IH|intros ? Bad;discriminate Bad].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
Qed.
Lemma YbUB s p t n:mapped s ->evaluate(p,s)=(None,t) ->
normal_quote_using(fun _ _=>None)(YaZ Y9t)p=Some n ->bill s p<=n.
Proof.
intros M E Q;refine(Y6m p s(fun _ _=>None)_(YcEf p s)p n _ Q s None t _(reached_root _ _)M E ltac:(discriminate)(billed _ _)).
apply YjM7.
Qed.
End Charge.
End Qce7.

Module QdgG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import QaWC QbcU QaK4 QG.
Import Qb3.
Import QbN QbCe QbhB Qbhz QaTC Qbhx QaSj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdG QbEJ Qce6 QbQC Qb6.
Local Opaque source_work.
Import Qce7.
Lemma Ykei {F}(s u:state 64 F)pc ls rt val seg key level klen:
mapped s ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")(n2w 0) ->
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")klen ->
QJ.entry_call s(strlit "common_prefix_length")YaBV pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
bill(set_locals ls(dec_clock s))pc<=40.
Proof.
intros M Seg Sl Key Level Len(vs & Args & L & Clock)Run.
unfold YaBV in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Sl,Key,Level,Len in Args.
change(Some[ValWord seg;ValWord(n2w 0);ValWord(key+(level+n2w 0))%w;ValWord(klen-level)%w]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),prefix_decl in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
refine(Yjr6 0 en(n2w 0)(klen-level)%w M _ _(N.le_refl _)_ _ _ Run ltac:(discriminate)(billed _ _)).
all:unfold en,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Ygq1 {F}(s t:state 64 F)level:
mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->
evaluate(Yanv,s)=(None,t) ->Y33 t \/(empty_step s t /\ bill s Yanv<=118).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
destruct(classical_dec(YdMG s))as[Pos|Zero];[left;exact(Yesu s t Code Pos E(or_introl Off))|].
destruct(YdH _ _ _ _ _ _ E)as(x & u & Read & B & ->).
destruct(Yd0A s 32 x Read)as(node & seg & Node & Seg & ->).
set(a:=set_var(strlit "seg")(ValWord seg)s)in *.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(YdH _ _ _ _ _ _ B)as(y & v & Read2 & Call & ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Len;pose proof(Yyq a node 40 sl y Na Len Read2)as Vy;subst y.
assert(Z:sl=n2w 0).
{ destruct(classical_dec(sl=n2w 0))as[Yes|No];[exact Yes|exfalso;apply Zero;intros node' len N' M'].
unfold Ya in N',Node;rewrite Node in N';injection N' as <-;rewrite Len in M';injection M' as <-.
destruct(N.eq_dec(w2n sl)0)as[W|W];[|lia];exfalso;apply No;rewrite <-(n2w_w2n sl),W;reflexivity. }
subst sl;set(b:=set_var(strlit "sl")(ValWord(n2w 0))a)in *.
pose proof(YIA _ _ _ _ _ b v Call)as Clock.
destruct(Yhj _ _ _ _ _ _ _ Call)as(vs & pc & ls & rt & val & z & done0 & Args & Look & Run & Tail & ->).
assert(S:Ya b(strlit "seg")seg)by(unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya b(strlit "sl")(n2w 0))by apply YaS.
destruct(Ydqk b vs seg _ S L Args)as(key & lv & klen & K & Lv & Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")YaBV pc ls rt).
{ exists vs;auto. }
destruct(YbIx b z pc ls rt val seg _ key lv klen Code S L K Lv Kl Site Run)as(w & -> & Small & _).
assert(W:w=n2w 0).
{ change(w2n(n2w 0:word 64))with 0 in Small;rewrite <-(n2w_w2n w);f_equal;lia. }
subst w;set(after:=set_var(strlit "pl")(ValWord(n2w 0))(set_locals(locals b)z))in *.
assert(Has:Ya after(strlit "pl")(n2w 0) /\Ya after(strlit "sl")(n2w 0) /\Ya after(strlit "level")level /\Ya after(strlit "node")node).
{ unfold after,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as(Pl & Sl & Current & Nd).
pose proof(YbcM after _ _ _ _ Pl Sl)as Guard.
rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Guard.
rewrite(Yrz _ _ _ _ Guard)in Tail.
destruct(YgnL after done0 node level Nd Current Pl Tail)as[Nl Ns].
right;split.
2:{ pose proof(Ykei b z pc ls rt _ seg key lv klen M S L K Lv Kl Site Run)as Price.
eapply N.le_trans;[eapply YaTt;exact Read|].
apply N.le_trans with(6+112);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YaTt;exact Read2|].
apply N.le_trans with(6+106);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YhJK;[exact Args|exact Look|exact Run]|].
eapply N.le_trans with(25+(40+41));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[exact Price|]]|exact(N.le_refl _)].
rewrite(YbUC _ _ _ _ _ Guard).

eapply N.le_trans with(10+31);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
assert(Ma:mapped after)by exact(YP _(set_locals ls(dec_clock b))_ _ Run M).
eapply N.le_trans;[eapply YbUB;[exact Ma|exact Tail|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node,level;split;[exact Node|split;[exact Level|]].
split;repeat(eapply YcI;[discriminate|]);assumption.
Qed.
End QdgG.

Module QdgH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import QaWC QbcU QaK4 QG.
Import Qb3.
Import QbN QbCe QbhB Qbhz QaTC Qbhx QaSj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdG QbEJ Qce6 QbQC Qb6.
Local Opaque source_work.
Import Qce7 QdgG.
Theorem YjK3 {F}(s t:state 64 F)level:
mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->
evaluate(Ysp,s)=(None,t) ->Y33 t \/(empty_step s t /\ bill s Ysp<=208).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in *;rewrite(Ybl(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in Ysp in change(evaluate(p,s)=(None,t))in E.
destruct(Ydm7 s t E)as(node & N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yrz _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(Yn1 _ _ _ _ Guard)in E;destruct(YdH _ _ _ _ _ _ E)as(val & fin & Read & Run & ->).
set(entry:=set_var(strlit "k")val s)in *;destruct(Ypm _ _ _ _ Run)as(u & Check & Tail).
pose proof(YMq _ _ entry u Code Check)as ->;destruct(Ypm _ _ _ _ Tail)as(z & Inval & Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Yagg entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Mz:mapped z)by exact(YP _ entry _ _ Inval M).
lazymatch type of Choose with evaluate(?q,_)=_=>set(actions:=q)in * end.
assert(Step:Y33 fin \/(empty_step z fin /\ bill z actions<=134)).
{ pose proof Choose as Split1;unfold actions in Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]eqn:G1 in Split1;try discriminate Split1;destruct(negb _)eqn:B1 in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]eqn:G2 in Split2;try discriminate Split2;destruct(negb _)eqn:B2 in Split2.
+ destruct(Ygq1 z fin level Mz Lz Oz Split2)as[P|[F0 Cost]];[left;exact P|right;split;[exact F0|]].
unfold actions;rewrite(YbUC _ _ _ _ _ G1),B1,(YbUC _ _ _ _ _ G2),B2.
eapply N.le_trans with(8+(8+118));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[vm_compute;discriminate|exact Cost]]|exact(N.le_refl _)].
+ left;exact(YdkG z fin Split2(or_introl Oz)). }
destruct Step as[P|[(n & l & Nz & Lv & Nl & Ns)Price]].
+ left;exact(YbR5(strlit "k")s fin eq_refl P).
+ right;split.
2:{ let p:=eval hnf in Ysp in change(bill s p<=208).
rewrite(YbUC _ _ _ _ _ Guard).
eapply N.le_trans with(8+200);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YaTt;exact Read|].
eapply N.le_trans with(8+(1+191));[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
fold entry;rewrite(YbCR _ _ _ _ Check),(YbCR _ _ _ _ Inval).
apply N.add_le_mono_l.
eapply N.le_trans with(23+(1+(33+134)));[apply N.add_le_mono;[|apply N.add_le_mono_l,N.add_le_mono;[|exact Price]]|exact(N.le_refl _)].
- eapply N.le_trans;[eapply YbUB;[exact M|exact Check|vm_compute;reflexivity]|vm_compute;discriminate].
- eapply N.le_trans;[eapply YbUB;[exact M|exact Inval|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply YcI;[discriminate|assumption])]].
Qed.
End QdgH.

Module QdWU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import QaWC QbcU QaK4 QG.
Import Qb3.
Import QbN QbCe QbhB Qbhz QaTC Qbhx QaSj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdG QbEJ Qce6 QbQC Qb6.
Local Opaque source_work.
Import Qce7 QdgH.
Theorem YjK7 {F}(s t:state 64 F)level:
mapped s ->Ya s(strlit "level")level ->
evaluate(Yeq,s)=(None,t) ->~inactive(strlit "go")t ->
(Ys2 t "level"<Ys2 s "level" \/
(bill s Yeq<=268 /\ exists node,Ya s(strlit "node")node /\Ya t(strlit "level")level /\Ya t(strlit "slot")(node+n2w 48)%w)) /\
(forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros M Level Run On;pose proof(proj1 M)as Code.
destruct(YdH _ _ _ _ _ _ Run)as(x1 & u1 & R1 & Run1 & ->).
destruct(YdH _ _ _ _ _ _ Run1)as(x2 & u2 & R2 & Run2 & ->).
destruct(YdH _ _ _ _ _ _ Run2)as(x3 & u3 & R3 & Run3 & ->).
destruct(YdH _ _ _ _ _ _ Run3)as(x4 & u4 & R4 & Run4 & ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Ypm _ _ _ _ Run4)as(v & Reset & Rest).
destruct(Ypm _ _ _ _ Rest)as(z & Choose & Last).
pose proof Reset as Reset0;destruct(YcU _ _ _ _ Reset)as(zero & [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in *.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->
FLOOKUP(locals(YcP s(YcP(set_var(strlit "r")x1 s)(YcP(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcP(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !YanL by(intros <-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaS).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in *;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(YjK3 mid z level M Lm Om Choose)as Step.
change(evaluate(YXN,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(Ypm _ _ _ _ Tail)as(w & Parent & Rotate).
split.
- destruct Step as[Fall|[(node & lv & Nm & Lv & Nl & Ns)Price]].
+ destruct(Yd1F z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Ys2 z "level"=Ys2 s "level").
{ apply remaining_frame;[rewrite(Ybl(strlit "klen")Ysp eq_refl mid z None Choose I)|rewrite(Ybl(strlit "level")Ysp eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite <-Sz;exact Less.
+ right;split.
{ eapply N.le_trans;[eapply YaTt;exact R1|].
eapply N.le_trans with(2+266);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YaTt;exact R2|].
eapply N.le_trans with(2+264);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YaTt;exact R3|].
eapply N.le_trans with(2+262);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YaTt;exact R4|].
eapply N.le_trans with(2+260);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
fold entry;rewrite(YbCR _ _ _ _ Reset0);fold mid;rewrite(YbCR _ _ _ _ Choose).
eapply N.le_trans with(1+(2+(1+(208+48))));[|exact(N.le_refl _)].
apply N.add_le_mono_l,N.add_le_mono.
- unfold bill;rewrite Ybn;exact(N.le_refl _).
- apply N.add_le_mono_l,N.add_le_mono;[exact Price|].
assert(Mz:mapped z)by exact(YP _ mid _ _ Choose M).
eapply N.le_trans;[eapply YbUB;[exact Mz|exact Last|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node.
assert(Lv':lv=level)by(unfold Ya in *;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in *;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
assert(Nw:Ya w(strlit "next_level")level /\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybl(strlit "next_level")Y2x eq_refl z w None Parent I),(Ybl(strlit "next_slot")Y2x eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(Ypm _ _ _ _ Rotate)as(a & A & Ra);destruct(Ypm _ _ _ _ Ra)as(b & B & C).
destruct(YcU _ _ _ _ A)as(va & Va & ->);destruct(YcU _ _ _ _ B)as(vb & Vb & ->);destruct(YcU _ _ _ _ C)as(vc & Vc & ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as <-;injection Vc as <-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybl(strlit "result")Y8Z eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybl(strlit "slot")Ysp eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybl(strlit "result")Ysp eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite <-Rz;unfold Y2x in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Yn1 _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybl(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End QdWU.

Module QdWV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy Qbhz QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import Qbhx QbhB QaWC QbcU QaK4 QG.
Import Qb3.
Import QdG QbvR Qa5 QaH Qay.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QcdV.
 
Section Unroll.
Context {F:Type} (g:exp 64) (b:prog 64) (Inv:state 64 F->Prop) (last cheap:N).
Variable reserve:state 64 F->N.
Let loop:=While g b.
Let guard:=YI loop.
Hypothesis step:forall s res u,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->YmW res=true ->Inv u \/Yal g u=false.
Hypothesis price_last:forall s res u k,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->res<>Some TimeOut ->
source_work YI b(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s res u k,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->YmW res=true ->Inv u ->
source_work YI b(dec_clock s)=Some k ->k+reserve u<=cheap+reserve s.
Theorem YkJY: forall s r t k,Inv s ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YI loop s=Some k ->
exists m f,f 0%nat=s /\rounds g b Inv f m r t /\k<=guard+(guard+last)+N.of_nat m*(guard+cheap)+reserve s.
Proof.
intro s;remember(clock s)as fuel eqn:C;revert s C.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> r t k V E NT W.
assert(Stop:k<=guard+(guard+last) ->exists m f,f 0%nat=s /\rounds g b Inv f m r t /\k<=guard+(guard+last)+N.of_nat m*(guard+cheap)+reserve s).
{ intro B;exists 0%nat,(fun _=>s);split;[reflexivity|split;[split;[intros i _;auto|intros i Bad;lia]|change(N.of_nat 0)with 0;rewrite N.mul_0_l,N.add_0_r;lia]]. }
pose proof E as Whole;pose proof W as Total.
rewrite Ybn in W;cbn[loop work_layer]in W;unfold Yal in W.
unfold loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[apply Stop;injection W as <-;unfold guard,loop;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,E;[apply Stop;injection W as <-;unfold guard,loop;lia|].
destruct(clock s=?0)eqn:Z;[apply Stop;injection W as <-;unfold guard,loop;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W. destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI b(dec_clock s))as[j J].
pose proof(price_last s res u j V ltac:(lia)B nt J)as Cap.
rewrite <-Ybn,J in W.
destruct(YmW res)eqn:R;[|apply Stop;injection W as <-;unfold guard,loop;lia].
assert(tail:evaluate(loop,u)=(r,t))by(destruct res as[res|];[destruct res|];try discriminate R;exact E).
destruct(YaQ YI loop u)as[a A];unfold loop in A;rewrite A in W;injection W as <-.
destruct(step s res u V ltac:(lia)B R)as[U|Off].
- pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less.
destruct(IH(clock u)ltac:(lia)u eq_refl r t a U tail NT A)as(m & f & Zero & (All & Next) & Cost).
pose proof(price_next s res u j V ltac:(lia)B R U J)as Small.
exists(S m),(fun i=>match i with O=>s|S i=>f i end);split;[reflexivity|split;[split|]].
+ intros[|i]Hi;[auto|apply All;lia].
+ intros[|i]Hi;[split;[lia|exists res;rewrite Zero;auto]|apply Next;lia].
+ rewrite Nat2N.inj_succ;unfold guard,loop in *;nia.
- rewrite Ybn in A;cbn[work_layer]in A;rewrite Off in A;injection A as <-.
apply Stop;unfold guard,loop;lia.
Qed.
End Unroll.
End QdWV.

Module QcRX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import QaWC QbcU QaK4 QG.
Import Qb3.
Import QbCe QbhB Qbhz QaTC Qbhx QaSj.
Import Qcy5 QbQC QcdV.
Import SourceSemantics.
Import QbN Qiz Qg1 QaSW.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qb0q.
Definition YcEl:= (node_cells+6)/3+1.
Definition YboR:=List.map Ydmj(List.seq 0(N.to_nat(node_cells+6))).
Lemma YhYe:(List.length YboR<3*N.to_nat YcEl)%nat.
Proof.
unfold YboR;rewrite List.length_map,List.length_seq.
unfold YcEl;lia.
Qed.

Lemma YjNt w:ordinaryDomain w ->
List.In w YboR /\List.In(w+n2w 24)%w YboR /\List.In(w+n2w 48)%w YboR.
Proof.
intro H;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<node_cells)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
assert(In:forall j,j<node_cells+6 ->List.In(n2w 2701131776+n2w j*n2w 8)%w YboR).
{ intros j Hj;unfold YboR;apply List.in_map_iff;exists(N.to_nat j);split.
- unfold Ydmj;rewrite N2Nat.id;reflexivity.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite <-N2Nat.inj_compare;exact Hj]. }
subst w;split;[apply In;lia|].
split.
{ specialize(In(i+3)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+24=2701131776+(i+3)*8)by lia;rewrite C;exact In. }
specialize(In(i+6)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+48=2701131776+(i+6)*8)by lia.
rewrite C. exact In.
Qed.
Lemma YjPq w:ordinaryDomain w ->w<>n2w 2.
Proof. intros H E;destruct(YBS w H)as[L _];change(2701131776<=w2n w)in L;rewrite E in L;change(2701131776<=2)in L;lia. Qed.
Global Opaque YboR.
End QcRX.

Module QdWW.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Lemma YeoY {A}(l r:list A):NoDup l ->NoDup r ->
(forall x,In x l ->~In x r) -> NoDup(l++r).
Proof.
intros D E;induction D as[|a l F D IH];intro Apart;[exact E|].
constructor.
- rewrite in_app_iff;intros[Bad|Bad];[contradiction|exact(Apart a(or_introl eq_refl)Bad)].
- apply IH;intros x H;apply Apart;right;exact H.
Qed.
Lemma two_cells {A} (cells:list A) (x:nat->A) (child:A->A)a c:
length cells<2*(c+1) ->
(forall i,i<=c ->In(x(a+i))cells /\ In(child(x(a+i)))cells) ->
(forall i j,i<=c ->j<=c ->x(a+i)<>child(x(a+j))) ->
(forall y z,child y=child z ->y=z) ->
exists i j,i<j<=c /\x(a+i)=x(a+j).
Proof.
intros Size Live Apart Inj;apply NNPP;intro No.
set(nodes:=map(fun i=>x(a+i))(seq 0(S c))).
assert(D:NoDup nodes).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(R:forall y,In y nodes ->exists i,i<=c /\ y=x(a+i)).
{ intros y H;apply in_map_iff in H as(i & <- & H);apply in_seq in H;exists i;split;[lia|reflexivity]. }
assert(E:NoDup(nodes++map child nodes)).
{ apply YeoY;[exact D|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Inj u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z & <- & B).
destruct(R _ G)as(i & Hi & Eq);destruct(R _ B)as(j & Hj & ->).
apply(Apart i j Hi Hj);symmetry;exact Eq. }
assert(I:incl(nodes++map child nodes)cells).
{ intros y H;apply in_app_iff in H as[H|H].
- destruct(R _ H)as(i & Hi & ->);exact(proj1(Live i Hi)).
- apply in_map_iff in H as(z & <- & H);destruct(R _ H)as(i & Hi & ->);exact(proj2(Live i Hi)). }
pose proof(NoDup_incl_length E I)as L;unfold nodes in L;rewrite length_app,!length_map,length_seq in L;lia.
Qed.
End QdWW.

Module QdWX.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Import QdWW.
Lemma three_cells {A} (cells:list A) (x:nat->A) (mid child:A->A)a c:
length cells<3*(c+1) ->
(forall i,i<=c ->In(x(a+i))cells /\ In(mid(x(a+i)))cells /\ In(child(x(a+i)))cells) ->
(forall i j,i<=c ->j<=c ->x(a+i)<>child(x(a+j))) ->
(forall i j,i<=c ->j<=c ->x(a+i)<>mid(x(a+j))) ->
(forall y z,mid y=mid z ->y=z) ->
(forall y,mid(mid y)=child y) ->
(forall y z,child y=child z ->y=z) ->
exists i j,i<j<=c /\x(a+i)=x(a+j).
Proof.
intros Size Live Apart Gap Mono Twice Inj;apply NNPP;intro No.
set(nodes:=map(fun i=>x(a+i))(seq 0(S c))).
assert(D:NoDup nodes).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(R:forall y,In y nodes ->exists i,i<=c /\ y=x(a+i)).
{ intros y H;apply in_map_iff in H as(i & <- & H);apply in_seq in H;exists i;split;[lia|reflexivity]. }
assert(E:NoDup(nodes++map child nodes)).
{ apply YeoY;[exact D|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Inj u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z & <- & B).
destruct(R _ G)as(i & Hi & Eq);destruct(R _ B)as(j & Hj & ->).
apply(Apart i j Hi Hj);symmetry;exact Eq. }
assert(T:NoDup((nodes++map child nodes)++map mid nodes)).
{ apply YeoY;[exact E|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Mono u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z & <- & B).
destruct(R _ B)as(j & Hj & ->).
apply in_app_iff in G as[G|G].
- destruct(R _ G)as(i & Hi & Eq);exact(Gap i j Hi Hj(eq_sym Eq)).
- apply in_map_iff in G as(z & Eq & G);destruct(R _ G)as(i & Hi & ->).
rewrite <-Twice in Eq;apply Mono in Eq;exact(Gap j i Hj Hi(eq_sym Eq)). }
assert(I:incl((nodes++map child nodes)++map mid nodes)cells).
{ intros y H;apply in_app_iff in H as[H|H];[apply in_app_iff in H as[H|H]|].
- destruct(R _ H)as(i & Hi & ->);exact(proj1(Live i Hi)).
- apply in_map_iff in H as(z & <- & H);destruct(R _ H)as(i & Hi & ->);exact(proj2(proj2(Live i Hi))).
- apply in_map_iff in H as(z & <- & H);destruct(R _ H)as(i & Hi & ->);exact(proj1(proj2(Live i Hi))). }
pose proof(NoDup_incl_length T I)as L;unfold nodes in L;rewrite !length_app,!length_map,length_seq in L;lia.
Qed.
End QdWX.

Module QdWY.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Import QdWX.
Section Walk.
Context {W V:Type} (zero:V) (word:W->V) (mid child:W->W) (cell:W->W->Prop).
Variables(x sl:nat->W) (mem:nat->W->V) (nodes:list W).
Variables(a n cmax:nat) (tag:V).
Hypothesis word_inj:forall u v,word u=word v ->u=v.
 
Hypothesis in_nodes:forall i,i<=cmax ->In(x(a+i))nodes /\ In(mid(x(a+i)))nodes /\ In(child(x(a+i)))nodes.
Hypothesis small:length nodes<3*cmax.
Hypothesis mono:forall y z,mid y=mid z ->y=z.
Hypothesis twice:forall y,mid(mid y)=child y.
Hypothesis cache:forall y,cell y(mid y).
Hypothesis child_inj:forall y z,child y=child z ->y=z.
Hypothesis tags:forall i,i<=cmax ->mem(a+i)(x(a+i))=tag.
Hypothesis nz:tag<>zero.
Hypothesis other:forall i,i<=n ->word(x(a+i))<>tag.
Hypothesis nonzero:forall i,i<=n ->word(x(a+i))<>zero.
Hypothesis next_cell:forall i,i<n ->sl(a+S i)=child(x(a+i)).
Hypothesis next_node:forall i,i<n ->mem(a+S i)(sl(a+S i))=word(x(a+S i)).
Hypothesis cleared:forall i c,i<n ->cell(x(a+i))c ->c<>sl(a+i) ->mem(a+S i)c=zero.
Hypothesis kept:forall i c,i<n ->~(cell(x(a+i))c /\c<>sl(a+i)) ->mem(a+S i)c=mem(a+i)c.

Lemma falls i d c:i+d<=n ->mem(a+(i+d))c=mem(a+i)c \/mem(a+(i+d))c=zero.
Proof.
induction d as[|d IH];intro Le;[left;now rewrite Nat.add_0_r|].
replace(i+S d)with(S(i+d))by lia.
destruct(classic(cell(x(a+(i+d)))c /\c<>sl(a+(i+d))))as[[C D]|Out].
- right;exact(cleared(i+d)c ltac:(lia)C D).
- rewrite(kept(i+d)c ltac:(lia)Out);exact(IH ltac:(lia)).
Qed.

Lemma second_lap i p t:x(a+i)=x(a+(i+p)) ->i+p+t<=n ->x(a+(i+t))=x(a+(i+p+t)).
Proof.
intros Same;induction t as[|t IH];intro Le;[now rewrite !Nat.add_0_r|].
specialize(IH ltac:(lia)).
replace(i+S t)with(S(i+t))by lia;replace(i+p+S t)with(S(i+p+t))by lia.
pose proof(next_node(i+t)ltac:(lia))as First;pose proof(next_node(i+p+t)ltac:(lia))as Second.
rewrite(next_cell(i+t)ltac:(lia))in First;rewrite(next_cell(i+p+t)ltac:(lia)),<-IH in Second.
destruct(falls(S(i+t))p(child(x(a+(i+t))))ltac:(lia))as[Keep|Zero];
replace(S(i+t)+p)with(S(i+p+t))in * by lia.
- apply word_inj;congruence.
- exfalso;apply(nonzero(S(i+p+t))ltac:(lia));congruence.
Qed.

Theorem YlvM:2*cmax+2<=n ->
exists i p,0<p /\i+p<=n /\x(a+i)=x(a+(i+p)) /\sl(a+i)=sl(a+(i+p)) /\(forall c,mem(a+i)c=mem(a+(i+p))c) /\1<=i.
Proof.
intro Long.
assert(Apart:forall i j,i<=cmax ->j<=cmax ->x(a+i)<>child(x(a+j))).
{ intros i j I J Eq;pose proof(tags i I)as T;rewrite Eq in T.
pose proof(next_node j ltac:(lia))as Ptr;rewrite next_cell in Ptr by lia.
pose proof(other(S j)ltac:(lia))as Diff;pose proof(nonzero(S j)ltac:(lia))as Live.
destruct(falls 0 i(child(x(a+j)))ltac:(lia))as[A|A];
destruct(falls 0(S j) (child(x(a+j)))ltac:(lia))as[B|B];cbn in A,B;congruence. }
 
assert(Repeat:exists i j,i<j<=cmax /\ x(a+i)=x(a+j)).
{ apply NNPP;intro No.
assert(Gap:forall i j,S i<=cmax -> S j<=cmax ->
x(a+S i)<>mid(x(a+S j))).
{ intros i j I J Eq.
destruct(Nat.lt_ge_cases(S j) (S i))as[L|L].
- assert(Away:x(a+S i)<>sl(a+S j)).
{ rewrite next_cell by lia;exact(Apart(S i)j I ltac:(lia)). }
assert(C:cell(x(a+S j))(x(a+S i)))by(rewrite Eq;apply cache).
pose proof(cleared(S j)_ ltac:(lia)C Away)as Z.
pose proof(tags(S i)I)as T.
destruct(falls(S(S j)) (S i-S(S j)) (x(a+S i))ltac:(lia))as[H|H];
replace(S(S j)+(S i-S(S j)))with(S i)in H by lia;congruence.
- assert(C:cell(x(a+S i))(child(x(a+S j))))by(rewrite Eq,<-twice;apply cache).
assert(Away:child(x(a+S j))<>sl(a+S i)).
{ rewrite next_cell by lia;intro E;apply child_inj in E;apply No;exists i,(S j);split;[lia|symmetry;exact E]. }
pose proof(cleared(S i)_ ltac:(lia)C Away)as Z.
pose proof(next_node(S j)ltac:(lia))as T;rewrite next_cell in T by lia.
pose proof(nonzero(S(S j))ltac:(lia))as Nz.
destruct(falls(S(S i)) (j-i) (child(x(a+S j)))ltac:(lia))as[H|H];
replace(S(S i)+(j-i))with(S(S j))in H by lia;congruence. }
destruct(three_cells nodes(fun i=>x(a+S i))mid child 0(cmax-1)
ltac:(lia)ltac:(intros i Hi;cbn[Nat.add];apply in_nodes;lia)
ltac:(intros i j I J;cbn[Nat.add];apply Apart;lia)
ltac:(intros i j I J;cbn[Nat.add];apply Gap;lia)
mono twice child_inj)as(i & j & L & E).
apply No;exists(S i),(S j);split;[lia|exact E]. }
destruct Repeat as(i & j & Ord & Same).
set(p:=j-i);replace j with(i+p)in * by lia.
assert(P:0<p)by lia.
 
assert(Cells:forall t,i+p+S t<=n ->sl(a+(i+S t))=sl(a+(i+p+S t))).
{ intros t Le;replace(i+S t)with(S(i+t))by lia;replace(i+p+S t)with(S(i+p+t))by lia.
rewrite !next_cell by lia;f_equal;exact(second_lap i p t Same ltac:(lia)). }
 
assert(Quiet:forall t c,t<=p ->mem(a+(i+p+1+t))c=mem(a+(i+p+1))c).
{ induction t as[|t IH];intros c Le;[now rewrite Nat.add_0_r|].
rewrite <-(IH c ltac:(lia));replace(i+p+1+S t)with(S(i+p+1+t))by lia.
destruct(classic(cell(x(a+(i+p+1+t)))c /\c<>sl(a+(i+p+1+t))))as[[C D]|Out];[|exact(kept(i+p+1+t)c ltac:(lia)Out)].
rewrite(cleared(i+p+1+t)c ltac:(lia)C D).
pose proof(second_lap i p(S t)Same ltac:(lia))as Node;pose proof(Cells t ltac:(lia))as Cell.
replace(i+p+1+t)with(i+p+S t)in * by lia.
rewrite <-Node in C;rewrite <-Cell in D.
pose proof(cleared(i+S t)c ltac:(lia)C D)as Z.
destruct(falls(S(i+S t))(p-1)c ltac:(lia))as[K|K];
replace(S(i+S t)+(p-1))with(i+p+S t)in K by lia;congruence. }
exists(i+p+1),p.
assert(Later:x(a+(i+p+1))=x(a+(i+p+1+p))).
{ pose proof(second_lap i p 1 Same ltac:(lia))as One.
pose proof(second_lap i p(1+p)Same ltac:(lia))as Two.
replace(i+(1+p))with(i+p+1)in Two by lia;replace(i+p+(1+p))with(i+p+1+p)in Two by lia;exact Two. }
split;[exact P|split;[lia|split;[exact Later|split;[|split;[|lia]]]]].
- pose proof(Cells p ltac:(lia))as K;replace(i+S p)with(i+p+1)in K by lia;replace(i+p+S p)with(i+p+1+p)in K by lia;exact K.
- intro c;symmetry;exact(Quiet p c(Nat.le_refl p)).
Qed.
End Walk.
End QdWY.

Module QdWZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import QaWC QbcU QaK4 QG.
Import Qb3.
Import QbN QbCe QbhB Qbhz QaTC Qbhx QaSj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdG QbEJ Qce6 QbQC Qb6.
Local Opaque source_work.
Import Qce7 QdgG.

Theorem YjK4 {F}(s t:state 64 F)level:
mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->
evaluate(Ysp,s)=(None,t) ->Y33 t \/(empty_step s t /\ bill s Ysp<=208 /\ forall a,Ya s(strlit "node")a -> memory s a=panSem.Word(n2w 2)).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in *;rewrite(Ybl(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in Ysp in change(evaluate(p,s)=(None,t))in E.
destruct(Ydm7 s t E)as(node & N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yrz _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(Yn1 _ _ _ _ Guard)in E;destruct(YdH _ _ _ _ _ _ E)as(val & fin & Read & Run & ->).
set(entry:=set_var(strlit "k")val s)in *;destruct(Ypm _ _ _ _ Run)as(u & Check & Tail).
pose proof(YMq _ _ entry u Code Check)as ->;destruct(Ypm _ _ _ _ Tail)as(z & Inval & Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Yagg entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Mz:mapped z)by exact(YP _ entry _ _ Inval M).
lazymatch type of Choose with evaluate(?q,_)=_=>set(actions:=q)in * end.
assert(Step:Y33 fin \/(empty_step z fin /\ bill z actions<=134 /\ memory s node=panSem.Word(n2w 2))).
{ pose proof Choose as Split1;unfold actions in Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]eqn:G1 in Split1;try discriminate Split1;destruct(negb _)eqn:B1 in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]eqn:G2 in Split2;try discriminate Split2;destruct(negb _)eqn:B2 in Split2.
+ destruct(Ygq1 z fin level Mz Lz Oz Split2)as[P|[F0 Cost]];[left;exact P|right;split;[exact F0|]].
split.
2:{ pose proof(QyI.Yb2S s _ _ _ _ N Read)as V.
change(val=Val(memory s(node+(n2w 0+n2w 0))%w))in V.
assert(E0:(node+(n2w 0+n2w 0))%w=node)by(rewrite <-(n2w_w2n node),!word_add_n2w,N.add_0_r;reflexivity).
rewrite E0 in V.
destruct(memory s node)as[tag]eqn:Kind;subst val.
- assert(Key:Ya z(strlit "k")tag).
{ unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(Qro.eq_guard z _ _ _ _ Key G2)as Eq.
destruct(bool_decide _)eqn:B in Eq;[apply bool_decide_spec in B;subst tag;reflexivity|subst w2;vm_compute in B2;discriminate].
}
unfold actions;rewrite(YbUC _ _ _ _ _ G1),B1,(YbUC _ _ _ _ _ G2),B2.
eapply N.le_trans with(8+(8+118));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[vm_compute;discriminate|exact Cost]]|exact(N.le_refl _)].
+ left;exact(YdkG z fin Split2(or_introl Oz)). }
destruct Step as[P|[(n & l & Nz & Lv & Nl & Ns) [Price Kind]]].
+ left;exact(YbR5(strlit "k")s fin eq_refl P).
+ right;split.
2:{ split;[|intros a Ha;change(Ya s(strlit "node")node)in N;unfold Ya in Ha,N;rewrite N in Ha;injection Ha as <-;exact Kind]. let p:=eval hnf in Ysp in change(bill s p<=208).
rewrite(YbUC _ _ _ _ _ Guard).
eapply N.le_trans with(8+200);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YaTt;exact Read|].
eapply N.le_trans with(8+(1+191));[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
fold entry;rewrite(YbCR _ _ _ _ Check),(YbCR _ _ _ _ Inval).
apply N.add_le_mono_l.
eapply N.le_trans with(23+(1+(33+134)));[apply N.add_le_mono;[|apply N.add_le_mono_l,N.add_le_mono;[|exact Price]]|exact(N.le_refl _)].
- eapply N.le_trans;[eapply YbUB;[exact M|exact Check|vm_compute;reflexivity]|vm_compute;discriminate].
- eapply N.le_trans;[eapply YbUB;[exact M|exact Inval|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply YcI;[discriminate|assumption])]].
Qed.
End QdWZ.

Module QdW0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import QaWC QbcU QaK4 QG.
Import Qb3.
Import QbN QbCe QbhB Qbhz QaTC Qbhx QaSj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdG QbEJ Qce6 QbQC Qb6.
Local Opaque source_work.
Import Qce7 QdgH.
Import QdWZ.
Theorem YjK8 {F}(s t:state 64 F)level:
mapped s ->Ya s(strlit "level")level ->
evaluate(Yeq,s)=(None,t) ->~inactive(strlit "go")t ->
(Ys2 t "level"<Ys2 s "level" \/
(bill s Yeq<=268 /\ exists node,Ya s(strlit "node")node /\memory s node=panSem.Word(n2w 2) /\Ya t(strlit "level")level /\Ya t(strlit "slot")(node+n2w 48)%w)) /\
(forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros M Level Run On;pose proof(proj1 M)as Code.
destruct(YdH _ _ _ _ _ _ Run)as(x1 & u1 & R1 & Run1 & ->).
destruct(YdH _ _ _ _ _ _ Run1)as(x2 & u2 & R2 & Run2 & ->).
destruct(YdH _ _ _ _ _ _ Run2)as(x3 & u3 & R3 & Run3 & ->).
destruct(YdH _ _ _ _ _ _ Run3)as(x4 & u4 & R4 & Run4 & ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Ypm _ _ _ _ Run4)as(v & Reset & Rest).
destruct(Ypm _ _ _ _ Rest)as(z & Choose & Last).
pose proof Reset as Reset0;destruct(YcU _ _ _ _ Reset)as(zero & [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in *.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->
FLOOKUP(locals(YcP s(YcP(set_var(strlit "r")x1 s)(YcP(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcP(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !YanL by(intros <-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaS).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in *;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(YjK4 mid z level M Lm Om Choose)as Step.
change(evaluate(YXN,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(Ypm _ _ _ _ Tail)as(w & Parent & Rotate).
split.
- destruct Step as[Fall|[(node & lv & Nm & Lv & Nl & Ns) [Price Kind]]].
+ destruct(Yd1F z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Ys2 z "level"=Ys2 s "level").
{ apply remaining_frame;[rewrite(Ybl(strlit "klen")Ysp eq_refl mid z None Choose I)|rewrite(Ybl(strlit "level")Ysp eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite <-Sz;exact Less.
+ right;split.
{ eapply N.le_trans;[eapply YaTt;exact R1|].
eapply N.le_trans with(2+266);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YaTt;exact R2|].
eapply N.le_trans with(2+264);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YaTt;exact R3|].
eapply N.le_trans with(2+262);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply YaTt;exact R4|].
eapply N.le_trans with(2+260);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
fold entry;rewrite(YbCR _ _ _ _ Reset0);fold mid;rewrite(YbCR _ _ _ _ Choose).
eapply N.le_trans with(1+(2+(1+(208+48))));[|exact(N.le_refl _)].
apply N.add_le_mono_l,N.add_le_mono.
- unfold bill;rewrite Ybn;exact(N.le_refl _).
- apply N.add_le_mono_l,N.add_le_mono;[exact Price|].
assert(Mz:mapped z)by exact(YP _ mid _ _ Choose M).
eapply N.le_trans;[eapply YbUB;[exact Mz|exact Last|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node.
assert(Lv':lv=level)by(unfold Ya in *;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in *;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
split;[exact(Kind node Nm)|].
assert(Nw:Ya w(strlit "next_level")level /\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybl(strlit "next_level")Y2x eq_refl z w None Parent I),(Ybl(strlit "next_slot")Y2x eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(Ypm _ _ _ _ Rotate)as(a & A & Ra);destruct(Ypm _ _ _ _ Ra)as(b & B & C).
destruct(YcU _ _ _ _ A)as(va & Va & ->);destruct(YcU _ _ _ _ B)as(vb & Vb & ->);destruct(YcU _ _ _ _ C)as(vc & Vc & ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as <-;injection Vc as <-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybl(strlit "result")Y8Z eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybl(strlit "slot")Ysp eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybl(strlit "result")Ysp eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite <-Rz;unfold Y2x in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Yn1 _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybl(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End QdW0.

Module QdW1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import QaWC QbcU QaK4 QG.
Import Qb3.
Import QbCe QbhB Qbhz QaTC Qbhx QaSj.
Import Qcy5 QbQC QcdV.
Import SourceSemantics.
Import QbN Qiz Qg1 QaSW.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qb0q QdWY QcRX QdW0.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top:N).
Local Abbreviation walking:=(Qb0q.walking entry extra).
Theorem YlDl f m r t:rounds Yff Yeq walking f m r t ->r<>Some TimeOut ->
Ys2(f 0%nat)"level"<=top ->N.of_nat m<=(top+1)*(2*YcEl+3).
Proof.
intros Rounds NT Top.
assert(Facts:forall i,(i<m)%nat ->Yaed entry(f i) /\evaluate(Yeq,dec_clock(f i))=(None,f(S i)) /\Yaed entry(f(S i))).
{ intros i Hi;destruct Rounds as[All Next];destruct(Next i Hi)as(_ & res & Run & Rep).
rewrite(YczZ _ _ _ Run Rep)in Run.
split;[exact(proj1(proj1(All i ltac:(lia))))|split;[exact Run|exact(proj1(proj1(All(S i)ltac:(lia))))]]. }
set(cells:=N.to_nat YcEl).
set(level:=fun i=>N.to_nat(Ys2(f i)"level")).
assert(Keep:forall i,(i<m)%nat ->Ys2(f(S i))"level"<Ys2(f i)"level" \/
(Ys2(f(S i))"level"=Ys2(f i)"level" /\FLOOKUP(locals(f(S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level") /\
exists node,Ya(f i)(strlit "node")node /\Ya(f(S i))(strlit "slot")(node+n2w 48)%w)).
{ intros i Hi;destruct(Facts i Hi)as(R & E & R').
destruct(round_facts entry _ _ R E R')as(node & slot & lv & node' & slot' & N & S & L & N' & S' & _ & _ & _ & _ & _ & [Fall|[Lv Sl]]);[left;exact Fall|right].
assert(Eq:FLOOKUP(locals(f(Datatypes.S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level"))by(unfold Ya in *;congruence).
split;[apply remaining_frame;[exact(Ybl(strlit "klen")Yeq eq_refl _ _ _ E I)|exact Eq]|split;[exact Eq|]].
exists node;split;[exact N|subst slot';exact S']. }
assert(Bound:(m<=(N.to_nat top+1)*(2*cells+3))%nat).
{ apply(Ygh2 level(2*cells+3) (N.to_nat top)0 m).
- intros i Hi;cbn[Nat.add];unfold level;destruct(Keep i Hi)as[Less|(Same & _)];lia.
- unfold level;lia.
- intros b _ Hb;cbn[Nat.add]in Hb.
destruct(Nat.lt_ge_cases(level(b+(2*cells+3))%nat)(level b))as[Good|Bad];[exact Good|exfalso].
assert(Mono:forall i d,(i+d<=m)%nat ->(level(i+d)%nat<=level i)%nat).
{ intros i d;induction d as[|d IH];intro H;[rewrite Nat.add_0_r;reflexivity|].
specialize(IH ltac:(lia));replace(i+Datatypes.S d)%nat with(Datatypes.S(i+d))by lia.
unfold level in *;destruct(Keep(i+d)%nat ltac:(lia))as[Less|(Same & _)];lia. }
assert(Flat:forall i,(i<2*cells+3)%nat ->Ys2(f(Datatypes.S(b+i)))"level"=Ys2(f(b+i)%nat)"level").
{ intros i Hi;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(Same & _)];[exfalso|exact Same].
pose proof(Mono b i ltac:(lia))as A;pose proof(Mono(Datatypes.S(b+i))(2*cells+3-Datatypes.S i)%nat ltac:(lia))as B.
replace(Datatypes.S(b+i)+(2*cells+3-Datatypes.S i))%nat with(b+(2*cells+3))%nat in B by lia.
unfold level in *;lia. }
assert(Zero:forall i,(i<2*cells+3)%nat ->FLOOKUP(locals(f(Datatypes.S(b+i))))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\
exists node,Ya(f(b+i)%nat)(strlit "node")node /\Ya(f(Datatypes.S(b+i)))(strlit "slot")(node+n2w 48)%w).
{ intros i Hi;pose proof(Flat i Hi)as Eq;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(_ & Rest)];[lia|exact Rest]. }
set(x:=fun i=>YaqJ(f i)"node");set(sl:=fun i=>YaqJ(f i)"slot").
assert(Dom:forall i,(i<2*cells+3)%nat ->ordinaryDomain(x(b+i)%nat)).
{ intros i Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R & E & R').
destruct(round_facts entry _ _ R E R')as(node & slot & lv & node' & slot' & N & _ & _ & _ & _ & D & _).
unfold x;rewrite(YZg _ _ _ N);exact D. }
assert(Cell:forall i,(i<2*cells+3)%nat ->sl(Datatypes.S(b+i))=(x(b+i)%nat+n2w 48)%w).
{ intros i Hi;destruct(Zero i Hi)as(_ & node & N & S);unfold x,sl;rewrite(YZg _ _ _ N),(YZg _ _ _ S);reflexivity. }
assert(Mem:forall i c,(i<2*cells+3)%nat ->memory(f(Datatypes.S(b+i)))c=
if bool_decide(YbjI(sl(b+i)%nat)(x(b+i)%nat)c)then panSem.Word(n2w 0)else memory(f(b+i)%nat)c).
{ intros i c Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R & E & R').
destruct(round_facts entry _ _ R E R')as(node & slot & lv & node' & slot' & N & S & _ & _ & _ & _ & Data & _).
unfold x,sl;rewrite(YZg _ _ _ N),(YZg _ _ _ S);exact(Data c). }
destruct(YlvM(panSem.Word(n2w 0:word 64)) (fun w:word 64=>panSem.Word w) (fun w:word 64=>(w+n2w 24)%w) (fun w:word 64=>(w+n2w 48)%w)Yaqm x sl(fun i=>memory(f i))YboR b(2*cells+2)cells(panSem.Word(n2w 2)))
as(i & p & P & Le & Xs & Sls & Mems & One).
+ intros u v Eq;injection Eq;auto.
+ intros i Hi;apply YjNt,Dom;lia.
+ exact YhYe.
+ intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+ intro u;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
+ intro u;right;right;reflexivity.
+ intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+ intros i Hi.
destruct(Facts(b+i)%nat ltac:(lia))as(R & E & R').
destruct R as[(Map & Link & Slots & Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level0 & Lv).
assert(On:~inactive(strlit "go")(f(Datatypes.S(b+i)))).
{ destruct R' as(_ & Go);unfold inactive,Ya in *;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate. }
destruct(YjK8(dec_clock(f(b+i)%nat))_ level0 Map Lv E On)as[[Step|[Low(node & Nm & Tag & _)]]_].
* change(Ys2(f(Datatypes.S(b+i)))"level"<Ys2(f(b+i)%nat)"level")in Step;rewrite(Flat i ltac:(lia))in Step;lia.
* change(Ya(f(b+i)%nat)(strlit "node")node)in Nm;unfold x;rewrite(YZg _ _ _ Nm);exact Tag.
+ intro Ztag;injection Ztag as Zt;change(2=0)in Zt;discriminate.
+ intros i Hi Nil;exact(YjPq _(Dom i ltac:(lia)) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+ intros i Hi Nil;exact(proj1(Ybea _(Dom i ltac:(lia))) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+ intros i Hi;rewrite Nat.add_succ_r;exact(Cell i ltac:(lia)).
+ intros i Hi;rewrite Nat.add_succ_r;destruct(Facts(b+i)%nat ltac:(lia))as(R & E & R').
destruct(round_facts entry _ _ R E R')as(node & slot & lv & node' & slot' & N & S & _ & N' & S' & _ & _ & Link & _).
pose proof(Cell i ltac:(lia))as C;pose proof(Ybea _(Dom i ltac:(lia)))as(_ & Nz & _).
pose proof(Ybea _(Dom(Datatypes.S i)ltac:(lia)))as(Nx & _);rewrite Nat.add_succ_r in Nx.
unfold x,sl in *;rewrite(YZg _ _ _ N')in *;rewrite(YZg _ _ _ S')in *;apply Link;[rewrite C;exact Nz|exact Nx].
+ intros i c Hi C D;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)),(proj2(bool_decide_spec _));[reflexivity|split;[exact C|tauto]].
+ intros i c Hi No;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)).
destruct(bool_decide _)eqn:Rep;[|reflexivity];apply bool_decide_spec in Rep as[C D];exfalso;apply No;split;[exact C|].
intros ->;apply D;split;[|reflexivity];intro Z;rewrite Z in C;exact(proj2(proj2(Ybea _(Dom i ltac:(lia))))C).
+ fold cells;lia.
+ assert(Later:forall q,(i+q<=2*cells+2)%nat ->
FLOOKUP(locals(f(b+(i+q))%nat))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\
FLOOKUP(locals(f(b+(i+q))%nat))(strlit "result")=FLOOKUP(locals(f(b+i)%nat))(strlit "result") /\
YaBU(f(b+(i+q))%nat)=YaBU(f(b+i)%nat)).
{ induction q as[|q IH];intro Hq;[rewrite Nat.add_0_r;auto|].
destruct(IH ltac:(lia))as(A & B & C);replace(b+(i+Datatypes.S q))%nat with(Datatypes.S(b+(i+q)))by lia.
destruct(Zero(i+q)%nat ltac:(lia))as[Lv _];destruct(Facts(b+(i+q))%nat ltac:(lia))as(R & E & R').
destruct(round_facts entry _ _ R E R')as(node & slot & lv & node' & slot' & N & S & _ & _ & _ & _ & _ & _ & Amb & Res & _).
split;[congruence|split;[|congruence]].
rewrite Res;[exact B|].
pose proof(Cell(i+q-1)%nat ltac:(lia))as Sl;replace(Datatypes.S(b+(i+q-1)))%nat with(b+(i+q))%nat in Sl by lia.
unfold sl in Sl;rewrite(YZg _ _ _ S)in Sl;rewrite Sl.
exact(proj1(proj2(Ybea _(Dom(i+q-1)%nat ltac:(lia))))). }
destruct(Later p ltac:(lia))as(Lv & Res & Amb).
pose proof(proj1(Facts(b+i)%nat ltac:(lia)))as R1;pose proof(proj1(Facts(b+(i+p))%nat ltac:(lia)))as R2.
refine(YgYY Yff Yeq walking f m r t(b+i)p Rounds NT P ltac:(lia)_).
replace(b+i+p)%nat with(b+(i+p))%nat by lia.
apply(YeXQ entry _ _ R1 R2).
* apply YfTr;intros k K;cbn[YcpL List.map List.In]in K.
destruct R1 as[(_ & _ & W1 & _)_];destruct R2 as[(_ & _ & W2 & _)_].
destruct K as[<-|[<-|[<-|[<-|[]]]]];[| |symmetry;exact Lv|symmetry;exact Res].
-- destruct(W1(strlit "node")ltac:(cbn;tauto))as(u & U);destruct(W2(strlit "node")ltac:(cbn;tauto))as(v & V).
unfold x in Xs;rewrite(YZg _ _ _ U),(YZg _ _ _ V)in Xs;unfold Ya in U,V;rewrite U,V,Xs;reflexivity.
-- destruct(W1(strlit "slot")ltac:(cbn;tauto))as(u & U);destruct(W2(strlit "slot")ltac:(cbn;tauto))as(v & V).
unfold sl in Sls;rewrite(YZg _ _ _ U),(YZg _ _ _ V)in Sls;unfold Ya in U,V;rewrite U,V,Sls;reflexivity.
* unfold Ybgb;f_equal;[apply functional_extensionality;exact Mems|symmetry;exact Amb]. }
unfold cells in Bound;lia.
Qed.

End Count.
End QdW1.

Module QdgI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import QaWC QbcU QaK4 QG.
Import Qb3.
Import QbCe QbhB Qbhz QaTC Qbhx QaSj.
Import Qcy5 QbQC QcdV.
Import SourceSemantics.
Import QbN Qiz Qg1 QaSW.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Import Qb0q Qce7 QdWU QdWV.
Import QcRX QdW1.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While Yff Yeq.
Local Abbreviation walking:=(Qb0q.walking entry extra).
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Yeq,dec_clock s)=(None,u) ->Yaed entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Yeq,dec_clock s)=(res,u) ->res<>Some TimeOut ->
source_work YI Yeq(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Yeq,dec_clock s)=(None,u) ->walking u ->
source_work YI Yeq(dec_clock s)=Some k ->k<=cheap.

Theorem priced_descent s r t k:walking s ->Ys2 s "level"<=top ->
evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YI loop s=Some k ->
k<=4+(4+last)+(top+1)*(2*YcEl+3)*(4+268)+top*cheap.
Proof.
intros V Top E NT W.
destruct(YkJY Yff Yeq walking last 268(fun z=>Ys2 z "level"*cheap))with(s:=s)(r:=r)(t:=t)(k:=k)as(m & f & Zero & Rounds & Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(YczZ _ _ _ Run Rep);subst res.
destruct(YgZS entry a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(YczZ _ _ _ Run Rep);subst res;pose proof(price_next a u j A Pos Run U J)as Full.
destruct(proj1 A)as[(Map & Link & Slots & Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level & Lv).
assert(On:~inactive(strlit "go")u).
{ destruct(proj1 U)as(_ & Go);unfold inactive,Ya in *;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(YjK7(dec_clock a)u level Map Lv Run On)as[[Step|[Low(node & _ & Future & _)]]_].
+ change(Ys2 u "level"<Ys2 a "level")in Step;nia.
+ rewrite(billed _ _)in J;injection J as <-.
assert(Eq:Ys2 u "level"=Ys2 a "level").
{ apply remaining_frame;[exact(Ybl(strlit "klen")Yeq eq_refl _ _ _ Run I)|].
unfold Ya in *;rewrite Future,Lv;reflexivity. }
rewrite Eq;lia.
- rewrite <-Zero in Top,Cost;pose proof(YlDl entry extra top f m r t Rounds NT Top)as M.
change(YI(While Yff Yeq))with 4 in Cost;nia.
Qed.
End Count.
End QdgI.

Module QdW2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy Qbhz QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import Qbhx QbhB QaWC QbcU QaK4 QG.
Import Qb3.
Import Qb0q QbEJ Qb6w QcdU Qcqh QbvT.
Import QAi QM9 Qhw Qb6 QbN QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yeq.
 
Import QdgI.
Import QcRX.
Definition capped_loop:=4+(4+YaO2)+(64+1)*(2*YcEl+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):Yaed s u ->exists w,eval u Yff=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_ & G);exists(n2w 1);unfold Ya in G;cbn[Yff Yyv eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Theorem capped_loop_work s:reached root start(While Yff Yeq)s ->mapped s ->Yaed s s ->
Qdx.YbV s(While Yff Yeq)capped_loop.
Proof.
intros At M Run r t k E NT W.
set(extra:=fun u=>reached root start(While Yff Yeq)u /\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Yeq(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R & A & Mu)Pos;destruct(running_guard s u R)as(w & G & Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run Yff Yeq u w G Nz ltac:(lia))). }
refine(QdgI.priced_descent s extra 64 YaO2 next_row _ _ _ s r t k _ _ E NT W).
- intros a u(R & A & Ma)Pos Rn U;destruct(running_guard s a R)as(w & G & Nz);split.
+ exact(reached_child _ _ _ _ _ _ A(while_next_run Yff Yeq a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+ exact(YP _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra & Ma);exact(YdCM start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U & _)J;destruct(Row a A Pos)as(Ra & Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_ & G);unfold inactive,Ya,go_key in *;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact At|exact M]].
- destruct(YdO4 start s M0 B0 At)as[Off|Rest].
+ exfalso;destruct Run as(_ & G);unfold inactive,Ya in *;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+ destruct(Ye7P start s(proj1 M0)At)as(len & L & Small).
unfold YMk at 1 in Rest;unfold Yuf in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s ->
(forall v,eval s e=Some v ->reached root start q(set_var key v s) ->Qdx.YbV(set_var key v s)q n) ->
Qdx.YbV s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply Ybcv;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While Yff Yeq)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->
Qdx.YbV s(While Yff Yeq) (8+YaO2).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YI(While Yff Yeq)+(YI(While Yff Yeq)+YaO2)*1).
{ eapply(YnI YI Yff Yeq(fun st j=>st=s /\j=1)YaO2);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(YdCM start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run Yff Yeq s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(Yc7k _ _ Rn)|exact(Bad(Ye3v(dec_clock s)u Rn))]. }
change(YI(While Yff Yeq))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0))
(Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While Yff Yeq) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget:Ycj root start(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros s r t k At M;revert r t k;change(Qdx.YbV s(Yh guestFn__mpt_insert_node)capped_insertion).
destruct(YdPc start s(proj1 M0)At)as(len & K & Level & Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as <-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as <-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as <-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in * end.
assert(Loop:reached root start(While Yff Yeq)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaA5(While Yff Yeq) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Loop M _).
assert(Scalars:YbBk YaiZ entry).
{ intros key In;cbn[YaiZ List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];
unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Yajg entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n & N);apply Bad;exists n;unfold Ya in *;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).


Print insertion_literal.
End QdW2.

Module Qb7E.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Qg1 Qfb QaJ.
Import QaH Qil QaUk Qa6x Qj1 QbkX.
Import Qbto QboI Qhw QM9 Qdx QdG.
Import Qa9g Qa3R.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Import Qag7.
Import QboJ QaSk QEP Qab.
Import QbmL QbvT.
Import Qgi Qgl Qqf QmQ.
Import Qa7G QbLR QbQD QJ9 QaUV QbQE QlP QbyU QLl Qnj QqD Qau Qaj QhM.
Open Scope N_scope.
Import QLz QddB.
Theorem deletion_covered:Yjj(Yh guestFn__mpt_delete_node_body)deletion_literal.
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh YdoX)));intros input ctxt s0 k(D & (M & _) & Descent);unfold start_setup in D.
set(start:=set_clock k s0)in *.
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
change deletion_literal with small_deletion;exact(Yg8y start M B Descent).
Qed.
Local Transparent over walk_row YaKK.
Import QdW2.
Theorem insert_covered:Yjj(Yh guestFn__mpt_insert_node)insertion_literal.
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1 Ydh));intros input ctxt s0 k(D & M & _);unfold start_setup in D.
pose proof(Yad _ _ _ D)as B;change(base_addr(set_clock k s0)=n2w 2701131776)in B.
exact(capped_insert_budget(set_clock k s0)M B).
Qed.
Definition trie_layers:list(mlstring*N):=[(strlit "_mpt_insert_node",insertion_literal);(strlit "_mpt_delete_node_body",deletion_literal);(strlit "_node_rlp_fill",fill_price)].
Definition set_price:N:=Eval vm_compute in match Yl0(over([(strlit "node_hash",123867879361636006959);(strlit "node_rlp",123867876038894569060);(strlit "_mpt_delete_node",deletion_literal+33)]++trie_layers))2(Yh guestFn_mpt_set)with Some k=>k|None=>0 end.
Print set_price.
Print deletion_literal.
Definition root_price:N:=123867887013455658261.
Definition trie_tops:list(mlstring*N):=[(strlit "mpt_root",123867887013455658261);(strlit "mpt_set",set_price);(strlit "node_hash",123867879361636006959);(strlit "node_rlp",123867876038894569060);(strlit "_mpt_delete_node",deletion_literal+33)].
Lemma tops_checked:layered trie_tops trie_layers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tops_named:over(trie_tops++trie_layers)(strlit "mpt_set")=Some set_price /\over(trie_tops++trie_layers)(strlit "mpt_root")=Some root_price.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque over.
Lemma layers_covered:Y0V trie_layers.
Proof.
refine(YMY _ _ _ _ _ _ _ YckB insert_covered).
refine(YMY _ _ _ _ _ _ _ YcNu deletion_covered).
exact(YMY _ _ _ _ _ _ YcMK YbXj fill_covered).
Qed.
Theorem trie_env_covered:Y0V(trie_tops++trie_layers).
Proof. exact(YbJb _ layers_covered _ tops_checked). Qed.
Theorem sharp_set:Yjj Ybhr set_price.
Proof. refine(Yb9 _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ YaGw(proj1 tops_named)). Qed.
Theorem sharp_root:Yjj YbKp root_price.
Proof. refine(Yb9 _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ YcNC(proj2 tops_named)). Qed.
End Qb7E.

Module QdW3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgu QbNd QbNe Qad Qae Qam QaC QaP.
Import Qdf Qabq QaJ QaY.
Lemma YkVY {F}(s t:state 64 F)hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(YaEZ,s)=(None,t) ->
exists top,Yo t top /\ w2n hp+64<=w2n top /\ w2n top<=w2n Yy.
Proof.
intros M H Cap E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & u & Args & Look & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_ =>
destruct(YgXm en z hp val M H Cap Call)as(size & B & -> & Room & Limit & G & W)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(Ya3 _ _ _ _ Body)as(x & A & Rest).
destruct(Ya3 _ _ _ _ Rest)as(y & B' & Adv).
destruct(Ybi _ _ _ _ A)as(_ & Gx).
destruct(Ybi _ _ _ _ B')as(_ & Gy).
exists(Yaa hp(n2w 64));split;[|auto].
assert(Gu:globals u=globals y).
{ rewrite evaluate_eqn in Adv;cbn[evaluate_body]in Adv.
repeat lazymatch type of Adv with context[match ?e with _=>_ end]=>destruct e eqn:?;try discriminate Adv end;injection Adv as <-;reflexivity. }
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 64)))).
rewrite Gu,Gy,Gx;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 64)))).
rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QdW3.

Module QdgJ.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgu QbNd QbNe Qad Qae Qam QaC QaP.
Import Qdf Qabq QaJ QaY.
Import QdW3 QaNP Qb3 QaH Qay Qb6 Qbmq.
Definition wd_env f:=if bool_decide(f=strlit "encode_withdrawal_rlp")then Some Qbmq.withdrawal_cost else None.
Definition row_fee:=Eval vm_compute in match YdL wd_env YaEZ with Some n=>n|None=>0 end.
Lemma YkVQ F:@Ycm F YI YaEZ row_fee.
Proof.
refine(Ye7 wd_env _ _ _ _).
- intros f args p sh n D;unfold wd_env;destruct(bool_decide _)eqn:B;[|intros Bad;discriminate Bad].
apply bool_decide_spec in B;subst f;intros[= <-];rewrite YcFC in D;injection D as _ <- _;exact(YcFz F).
- vm_compute;reflexivity.
Qed.
Definition wd_extra:=(YI YaeR+row_fee)*(1+251658240/64).
Theorem wd_loop_price {F}(s t:state 64 F)hp r k:
mapped s ->Yo s hp ->2701131776<=w2n hp ->w2n hp<=2952790016 ->
evaluate(YaeR,s)=(r,t) ->r<>Some TimeOut ->
source_work YI YaeR s=Some k ->k<=YI YaeR+wd_extra.
Proof.
intros M H Low Cap E Nt W.
set(rank:=fun w:word 64=>1+(2952790016-w2n w)/64).
set(inv:=fun(p:state 64 F)n=>mapped p /\ exists h,Yo p h /\ w2n h<=2952790016 /\ n=rank h).
eapply N.le_trans.
- refine(YnI YI(Yakz "nwd")YaEZ inv row_fee _(rank hp)s r t(conj M(ex_intro _ hp(conj H(conj Cap eq_refl))))E Nt k W).
intros p n v out mid(Map & h & Ph & Lim & ->)Guard Nz Cl Body GoodBody;split.
+ exact(fun j=>YkVQ F(dec_clock p)out mid j Map Body GoodBody).
+ pose proof(YfQ YaEZ eq_refl _ _ _ Body)as Exit.
destruct out as[o|];[destruct o;try contradiction;unfold rank;lia|].
destruct(YkVY(dec_clock p)mid h Map Ph Lim Body)as(top & Pt & More & Cap').
exists(rank top);split.
* change(w2n top<=2952790016)in Cap';unfold rank;lia.
* exact(conj(YP _ _ _ _ Body Map) (ex_intro _ top(conj Pt(conj Cap' eq_refl)))).
- unfold wd_extra;apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
Print row_fee.
End QdgJ.

Module QdgK.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaNP Qgu.
Definition YlLA(p:prog 64):=match p with While _(DecCall _ _ f _ _)=>bool_decide(f=strlit "encode_withdrawal_rlp")|_=>false end.
Theorem YhoN {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start YaeR u ->Y7 u.
Proof.
intros M B U P Time Site.
refine(YkX YlLA start u YaeR lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdgK.

Module QdW4.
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
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz QQ1 Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
 
Import Qau QdC QcB QhM QbvA QcAY QcRV QbFf.
Import QcRW QdgJ QdgK QaNP.
Definition Yd4Z(_:exp 64) (_:prog 64):=Some wd_extra.
Definition payload_price:=Eval vm_compute in match normal_quote_using Yd4Z(over header_layers) (Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using Yd4Z(over header_layers) (Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_env:Y0V header_layers.
Proof.
refine(YMY _ _ _ _ _ _ _ QaUU.requests_decl(Yb9 _ _ _ Yh1)).
2:{ intros input ctxt s0 k _;apply Yfu;exact(Qbvy.requests_hash_work _). }
refine(YMY _ _ _ _ _ _ _ requests_known(Yb9 _ _ _ Yh1)).
2:{ intros input ctxt s0 k _;apply Yfu;exact(YaAa _ _ _ _(Ya1k _)requests_checked). }
refine(YMY _ _ _ _ _ _ _ YcFC(Yb9 _ _ _ Yh1)).
2:{ intros input ctxt s0 k _;apply Yfu;exact(YcFz _). }
exact(YMY _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.



Theorem wd_header_phase:phase_ok Header payload_price.
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh)payload_env)).
intros input ctxt s0 k((D&Facts)&Env).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(Un & P).
refine(Y6m _ _ _ _ Env _ _ _ payload_checked).
unfold Yh;cbn[guestFn_payload_header body reached_loops].
repeat split;intros extra Q;injection Q as <-.
intros st r t j At Map E Nt W.
destruct(YhoN _ st 0 M B Un P(N.le_0_l _)At)as(hp & fp & sp & (H & _) & Low & Cap & _).
exact(wd_loop_price st t hp r j Map H Low Cap E Nt W).
Qed.


Print payload_price.
End QdW4.

Module QcoZ.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qbbq Qa0G QCR QDC QaYj Qbye.
Import Qlu QVs QaM QaFO Qbu Qbfv.
Import QJ9 Qbvy QQE Qnj Qqg Qbd1.
Definition request_map:=sharp_table |+ (strlit "sha256",sha_price).
Definition five:renv:=[(strlit "n",(0,5))].
Definition req_body:=Yh guestFn_compute_requests_hash.
Definition req_cost:=Qbd1.all_price trial_text(request_map,[])100 req_body five.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@Ydk F(YaZ request_map).
Proof.
apply YNr;[exact(YcBm F)|].
intros ps p sh D;cbn[fst snd]in D|-*;rewrite Qbvy.sha_decl in D;injection D as _ <- _;exact(sha_work F).
Qed.
Theorem YiNE {F}(s:state 64 F):mapped s ->knows s five ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite <-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F request_map[] (request_map_sound F) (List.Forall_nil _))
(Qbd1.all_loops_ok F trial_text 100 request_map[] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _))M K H r t k E Nt W)).
Qed.
End QcoZ.

Module Qco0.
Import alist.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qdl Qbc Qaf.
Import QcG Qct Qpw Qcu QpR QcA QbO Qd8 QcI ProtectedGlobal QaN Qdg Qlb QfC QarF.
Import QCv QRH QMN Qjr Qah QbY Qan QPQ Qiw QaL.

Import Qzn QaCf Qbkh Qaww QazQ.


Import QTt QOq Qbz Qbi Qax.

Import Qbki Qkg.
Import Qgo Qbty QcoZ Qb10.
Definition hash_entry(p:prog 64):=match p with
|DecCall _ _ f _(DecCall k _ _ _ _)=>bool_decide(f=strlit "heap_mark") && bool_decide(k=strlit "cat")
|_=>false end.
Definition outside_hash f:=Yane f && negb(bool_decide(f=strlit "compute_requests_hash" \/ f=strlit "execute_block")).
Definition YeZ0(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")
|_=>false end.
Example hash_marked:hash_entry req_body=true.
Proof. reflexivity. Qed.
Lemma no_hash:forallb(YaE hash_entry outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcyV:prog 64:=Eval vm_compute in
match enclosing_on_spine YeZ0 hash_entry outside_hash(Yh guestFn_payload_header)with
|Some q=>q|None=>Skip end.
Lemma YkIj:
enclosing_on_spine YeZ0 hash_entry outside_hash(Yh guestFn_payload_header)=Some YcyV.
Proof. vm_compute;reflexivity. Qed.
Definition req_args:list(exp 64):=match YcyV with DecCall _ _ _ a _=>a|_=>[]end.
Lemma YkIl:YcyV=DecCall(strlit "reqs")(Comb[One;One])(strlit "encode_execution_requests")req_args after_request_encoding.
Proof. reflexivity. Qed.
End Qco0.

Module QdW5.
Import alist.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qdl Qbc Qaf.
Import QcG Qct Qpw Qcu QpR QcA QbO Qd8 QcI ProtectedGlobal QaN Qdg Qlb QfC QarF.
Import QCv QRH QMN Qjr Qah QbY Qan QPQ Qiw QaL.

Import Qzn QaCf Qbkh Qaww QazQ.


Import QTt QOq Qbz Qbi Qax.

Import Qbki Qkg.
Import Qgo Qbty QcoZ Qb10.
Import Qco0 Qnj QbWJ.
Definition Yi0M:=match req_body with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma YjML {F}(s en:state 64 F):
code s=Yi ->reached req_body s req_body en ->s=en.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Rest)];[exact Eq|].
exfalso;pose proof(Ye5 _ _ _ _ C Edge)as Cu.
assert(Ex:excludes_site hash_entry outside_hash q=true).
{ change(child_run(DecCall(strlit "mark")One(strlit "heap_mark")[]Yi0M)s q u)in Edge.
inversion Edge;subst.
- eapply(Yeh _ _ no_hash);[exact C|eassumption|reflexivity].
- vm_compute;reflexivity. }
pose proof(YaT _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
Definition after_hash:=match after_request_encoding with Seq _ q=>q|_=>Skip end.
Lemma hash_seq:after_request_encoding=Seq(Call(Some(None,None))(strlit "compute_requests_hash")header_request_args)after_hash.
Proof. reflexivity. Qed.
Lemma Yi0G {F}(s en:state 64 F):
code s=Yi ->reached after_request_encoding s req_body en ->
exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt /\ en=set_locals ls(dec_clock s).
Proof.
intros C At;rewrite hash_seq in At.
destruct(Ya5 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(Ye5 _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Eq&_)|(p&v&Step&Tail)];[discriminate Eq|].
pose proof(Ye5 _ _ _ _ Cu Step)as Cv.
inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & A & L & _)end.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
eexists _,_;split;[eassumption|symmetry;apply YjML;assumption].
- pose proof(YaT _ _ no_hash after_hash _ _ _ Cu ltac:(vm_compute;reflexivity)Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
End QdW5.

Module QdW6.
Import alist.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qdl Qbc Qaf.
Import QcG Qct Qpw Qcu QpR QcA QbO Qd8 QcI ProtectedGlobal QaN Qdg Qlb QfC QarF.
Import QCv QRH QMN Qjr Qah QbY Qan QPQ Qiw QaL.

Import Qzn QaCf Qbkh Qaww QazQ.


Import QTt QOq Qbz Qbi Qax.

Import Qbki Qkg.
Import Qgo Qbty QcoZ Qb10.
Import Qco0 Qnj QbWJ.
Lemma Yi0d {F}(s:state 64 F)hp n ls rt:
code s=Yi ->n<=5 ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord hp;ValWord(n2w n)]) ->
QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt ->
knows(set_locals ls(dec_clock s))five.
Proof.
intros C Bound Req(vs&Args&Look&_).
change(OPT_MMAP(eval s)[RField 0(Var Local(strlit "reqs"));RField 1(Var Local(strlit "reqs"));Var Local(strlit "rh")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Req in Args.
destruct(FLOOKUP(locals s)(strlit "rh"))eqn:Rh;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
intros x a u;cbn[five rassoc];destruct(Qi2.YfA x(strlit "n"))as[->|D];[|discriminate].
intros[= <-]L;change(Some(ValWord(n2w n):panSem.v 64)=Some u)in L;injection L as <-.
change(0<=w2n(n2w n:word 64) /\ w2n(n2w n:word 64)<=5);rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
End QdW6.

Module QdgL.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaNP Qgu.
Import Qco0.
Theorem YkIi {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start YcyV u ->Y7 u.
Proof.
intros M B U P Time Site.
refine(YkX YeZ0 start u YcyV lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdgL.

Module QdW7.
Import alist.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QxU Qde Qdv.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qdl Qbc Qaf.
Import QcG Qct Qpw Qcu QpR QcA QbO Qd8 QcI ProtectedGlobal QaN Qdg Qlb QfC QarF.
Import QCv QRH QMN Qjr Qah QbY Qan QPQ Qiw QaL.

Import Qzn QaCf Qbkh Qaww QazQ.


Import QTt QOq Qbz Qbi Qax.

Import Qbki Qkg.
Import Qgo Qbty QcoZ Qb10.
Import Qco0 Qnj QbWJ.
Import QdW5 QdW6 QdgL Qab.
Lemma YlcO {F}(s en:state 64 F)hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
reached YcyV s req_body en -> knows en five.
Proof.
intros M H Cap At;pose proof(proj1 M)as C;rewrite YkIl in At.
destruct(Ya5 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(Ye5 _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- assert(Ex:excludes_site hash_entry outside_hash q=true).
{ eapply(Yeh _ _ no_hash);[exact C|eassumption|reflexivity]. }
pose proof(YaT _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & A & L & _)end.
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
match goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?t) |- _ =>
destruct(YdwC st t hp v M H Cap E)as(n & top & Bound & -> & _)end.
destruct(Yi0G _ _ Cu Rest)as(ls' & rt' & Call & ->).
eapply Yi0d;[exact Cu|exact Bound| |exact Call].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdW7.

Module QdW8.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QHX Qa0K QbvA QbFf QcoY QeS Qb3 Qaa QJ Qae.
Import Qgi Qgl QO1 Qji QzD QTe QaTI QaMN Qb8Z QcVJ.
Theorem Yjvn:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall s,reached QG.entry_call start ridge s->Ybt6 start s).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1 YaIa)).
intros input ctxt s0 k(D & Funds & Output & Next & Steps & Writers & Arrays & Withdrawals & Layout).
unfold start_setup in D;set(start:=set_clock k s0)in *.

assert(Roots:YaEJ start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n & Pot & _);exists n;exact Pot).
pose proof(YaZZ input ctxt s0 k D Roots Next)as Records.
destruct(Ya1C input ctxt s0 k D Output Layout Records)as(Sites & Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Yajx start).
{ apply(Ya31 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
exact(YgLL input ctxt s0 k D(YfOP input ctxt s0 k D Sites Entries)).
Qed.
End QdW8.

Module QdW9.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QHX Qa0K QbvA QbFf QcoY QeS Qb3 Qaa QJ Qae.
Import Qg1 Qd3 Qdz Qb8Z QL0 QaUs Qaw.
Definition left {F}(s:state 64 F):=YaNl s(strlit "n")-YaNl s(strlit "i").
Definition balance {F}(s:state 64 F):=N.min 10485760(N.min(blocks s) (left s)).
Lemma YkVV {F} (start s u:state 64 F)v:
mapped s ->Y7 s ->Ybt6 start s ->
eval s(fst YbaD)=Some(ValWord v)->v<>n2w 0 ->
evaluate(YkH,dec_clock s)=(None,u)->balance u<balance s.
Proof.
intros M A(h & arr & n & H & Tree & Arr & Nn & Small & Space & _)G Nz B.
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i & upper & I & U & Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as <-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
destruct(YffG(dec_clock s)u M B)as(w & Ad & Inside).
unfold Ya0Z in Ad;rewrite(Yud(dec_clock s)_ _ _ _ 16 Arr I)in Ad;injection Ad as <-.
destruct A as(hp & fp & sp & (Ph & _) & _ & High & _).
destruct Tree as(p & root & live & kinds & (out & dst & sec & Hp & _ & _ & Room & _) & _).
rewrite Ph in Hp;injection Hp as <-.
change(w2n hp<=2952790016)in High.
assert(Addr:2701131776<=w2n arr+w2n i*16).
{ destruct Inside as(L & _);change(2701131776<=w2n(Ygh arr i 16))in L.
unfold Ygh in L;rewrite <-(n2w_w2n arr),<-(n2w_w2n i),word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in L by(change(dimword 64)with 18446744073709551616;lia);exact L. }
assert(Width:blocks s=(2952790016-w2n hp+7)/8).
{ unfold blocks,lift,YwO;rewrite Ph;cbn[ValWord];change(w2n Yy)with 2952790016.
rewrite(proj2(N.leb_le _ _)High);destruct(N.ltb_spec 2952790016(2952790016-w2n hp));[lia|rewrite N.add_0_r;reflexivity]. }
pose proof(YhS(strlit "n")YkH 0 eq_refl(dec_clock s)_ Nn)as Fixed.
pose proof(YhS(strlit "i")YkH 1 eq_refl(dec_clock s)i I)as Step.
rewrite B,(proj1 WORD_ADD_0)in Fixed;rewrite B in Step.
assert(L:left s=n-w2n i /\ left u=n-(w2n i+1)).
{ unfold left;rewrite(Ya47 _ _ _ Nn),(Ya47 _ _ _ I),(Ya47 _ _ _ Fixed),(Ya47 _ _ _ Step).
replace(i+n2w 1)%w with(n2w(w2n i+1):word 64)by(rewrite <-word_add_n2w,n2w_w2n;reflexivity);repeat rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);split;reflexivity. }
pose proof(YezP(dec_clock s)u M B)as Drop;change(blocks u<blocks s)in Drop.
unfold balance;lia.
Qed.
End QdW9.

Module QdXa.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QHX Qa0K QbvA QbFf QcoY QeS Qb3 Qaa QJ Qae.
Import QdW9 Qb8Z Qaw.
Theorem ridge_budget {F} root(start:state 64 F)b:(forall s,reached root start ridge s->Y7 s /\Ybt6 start s)->Ycj root start YkH b ->
let g:=fst YbaD in let c:=YI(While g YkH)in
Ycj root start(While g YkH) (c+(c+b)*(1+10485760)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(YnI YI g YkH(fun st k=>mapped st /\ reached root start(While g YkH)st /\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start YkH(dec_clock st))by
(eapply reached_child;[exact At|eapply while_body_run;eassumption || lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YFQ YkH eq_refl _ _ B).

- exists(rank u);split;[|split;[exact(YP _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;destruct(Limit st At)as[Arena Live];exact(YkVV start st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,balance;lia.
Qed.
End QdXa.

Module QdXb.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qb8e QCs.
Import QLa QdXa Qb8Z Qaw QbFf QbvA.
Section VariableRoom.
Let limit:N:=10485760.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YI(While g body)+row)*(1+limit)).
Definition ridge_work(update digest:N):=(127+4*(1+limit))+(1+limit)*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Yaep update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra Ylp Yto YCC option_map].
f_equal;repeat match goal with |-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;
unfold ridge_work;nia.
Qed.

Lemma ridge_loop {F} root(start:state 64 F)b:
(forall s,reached root start ridge s->Y7 s /\Ybt6 start s)->Ycj root start YkH b ->
reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as <-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque YkH Yaep ridge_extra YbRV guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest:
(forall s,reached root start ridge s->Y7 s /\Ybt6 start s)->
Ycj root start(Yh guestFn_mpt_set)update ->
Ycj root start(Yh guestFn_mpt_root)digest ->
Ycj root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(YdXK _ _ _ _ U R)as Env.
apply(Y6m root start(ridge_extra(340+update))(Yaep update digest)Env);
[apply ridge_loop;[exact Lim|];exact(YSo root start _ _ Env YkH _(YVN _) (YdXL update digest))|exact(ridge_reflects update digest)].
Qed.


End VariableRoom.
End QdXb.

Module QdgM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Import QaH Qa1J QZ.

Definition row_loop:=While(fst YFf)(snd YFf).
Definition counted_database_work n:=YI row_loop+(YI row_loop+Qb06.row_price)*N.min n(Yj2 16).
Theorem counted_database_rows {F}(s t:state 64 F)total r k:
mapped s ->Ya s(strlit "n")total ->evaluate(row_loop,s)=(r,t) ->r<>Some panSem.TimeOut ->
source_work YI row_loop s=Some k ->k<=counted_database_work(w2n total).
Proof.
intros M Len E Nt W.
set(rank:=fun st:state 64 F=>w2n total-Yuf w2n st(strlit "i")).
assert(P:k<=YI row_loop+(YI row_loop+Qb06.row_price)*rank s).
{ refine(YnI YI _ _(fun st j=>mapped st /\Ya st(strlit "n")total /\j=rank st)Qb06.row_price
_ _ s r t(conj M(conj Len eq_refl))E Nt k W).
intros st j v res u(Map & Size & ->)Test NZ Fuel Run Ok;split;[intros h;apply(Qb06.row_work F(dec_clock st)res u h Map Run Ok)|].
destruct(lower_true st(strlit "i")(Var Local(strlit "n"))v Test NZ)as(i & top & Ix & Top & Lt).
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord top))in Top;rewrite Size in Top;injection Top as <-.
pose proof(YhS(strlit "n")(snd YFf)0 eq_refl(dec_clock st)total Size)as Same.
pose proof(YhS(strlit "i")(snd YFf)1 eq_refl(dec_clock st)i Ix)as Step.
rewrite Run,(proj1 WORD_ADD_0)in Same;rewrite Run in Step.
unfold rank;rewrite(YvB _ _ _ _ Ix).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(w2n total-w2n(i+n2w 1)%w);split.
- rewrite Yq by(pose proof(w2n_lt total);lia);lia.
- split;[exact(YP _ _ _ _ Run Map)|];split;[exact Same|rewrite(YvB _ _ _ _ Step);reflexivity]. }
pose proof(Qb06.rows_work F s r t k M E Nt W)as Window.
unfold counted_database_work;destruct(N.min_spec(w2n total)(Yj2 16))as[(_ & ->)|(_ & ->)];[|exact Window].
eapply N.le_trans;[exact P|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
End QdgM.

Module Qb7F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Import QaH Qa1J QZ.
Import QdgM Qa46 Qa3P Qrp QSI Qdx QM9.
Definition db_result:=panLang.Return(Var Local(strlit "t")):prog 64.
Definition db_iter:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq row_loop db_result).
Definition db_iter_price n:=2+(1+(counted_database_work n+2)).
Definition db_count_price n:=2+(1+(Ycly+(YI YaqK+(163065+db_iter_price n)))).
Lemma counted_database_iter {F}(s:state 64 F)total:mapped s ->Ya s(strlit "n")total ->
YbV s db_iter(db_iter_price(w2n total)).
Proof.
intros M N r t k E Nt W;unfold db_iter_price;apply(Yqr(strlit "i")One(panLang.Const(n2w 0)) (Seq row_loop db_result)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
intros fin0 out0 k0;refine(Yze row_loop db_result en _ _ _ _ out0 fin0 k0).
- intros o u h;apply(counted_database_rows en u total o h M);apply Yav;[discriminate|exact N].
- intros u Pass;intros o t0 h;apply(@Ye7 F Ycky YdqB db_result 2 eq_refl u o t0 h(YP _ en _ _ Pass M)).
Qed.




Definition returning_price:=Eval vm_compute in db_count_price 1048575.
Print returning_price.
End Qb7F.

Module Qb7G.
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
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm QUx QavZ Qboz QaUU.
Import Qbft.
Import Qbfg Qaq2 Qdn Qml Qaxk Qu1 QMd Qa3P QaoU QUn QBx QJ Qpc.
Import Qbmm QGV QAi Qbhw Qbfz QbN Qbd QbbI QaP Qbe QbvP QbbJ QbbK QbcX QM9 Qrp QaOY Qa45 Qat Qfb Qdx QaTB Qa1J Qa46 Qb6 QqD.
Import QaBN QbIs QaOT.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import Qa7I.
Import QjV Qgi Qgl QmQ QrN Qqf QbEO.
Import Qbvg.


Import Qb7F.


Definition YfTn:=QJ9.sharp_table
|+ (strlit "rlp_put_u256",QaVI.YeUH)
|+ (strlit "calculate_blob_gas_price",Qbvg.blob_price).
Definition recalc:=List.map strlit["encode_header";"header_hash";"calculate_excess_blob_gas";"validate_header"].
Definition enc_table:=List.fold_left YarZ recalc YfTn.
Eval vm_compute in List.map(YaZ enc_table)recalc.
Lemma YcPg F:@Ydk F(YaZ enc_table).
Proof.
unfold enc_table;apply Ya58;unfold YfTn.
eapply YmI;[|exact Qbvg.Yfvk|exact(QbEO.sharp_blob_price F)].
refine(YmI _ _ _ _ _ _(QJ9.YcBm F)_(QaVI.YklE F)).
unfold YmF;vm_compute;reflexivity.
Qed.
End Qb7G.

Module QdXc.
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
Import Parameters.
Import Qg1 QRB Qd3.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import QbVL.

Definition Yddv:exp 64:=Op Add[Var Local(strlit "txs");Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma YlD1 {F}(s t:state 64 F)r:mapped s->evaluate(tx_row,s)=(r,t)->(r=None \/ r=Some panSem.Continue)->YaoW t Yddv<YaoW s Yddv.
Proof.
intros M E Active.
destruct(Ya4K tx_row Yddv false s t r eq_refl E Active)as(v & V).
destruct(Y5V _ _ s _(proj2 M)V)as(w & A & _ & H).
refine(YdTt s t Yddv w 16 A _ H ltac:(lia)).
unfold Yddv in *;cbn[eval extra.OPT_MMAP]in A|-*.
destruct(FLOOKUP(locals s)(strlit "txs"))as[[[p]|fs|nm fs]|]eqn:P;
destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|fs1|nm1 fs1]|]eqn:I;try discriminate A.
pose proof(YhS(strlit "txs")tx_row 0 eq_refl s p P)as P'.
pose proof(YhS(strlit "i")tx_row 1 eq_refl s i I)as I'.
rewrite E in P',I';destruct Active as[->| ->];[|contradiction].
unfold Ya in P',I';rewrite P',I'.
injection A as <-.

change(Some(ValWord((p+n2w 0)+(((i+n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((p+((i*n2w 16)+(n2w 8+n2w 0)))+n2w 16)%w)).
f_equal;unfold ValWord;f_equal;f_equal;stack_removeProof.wring.
all: try discriminate A. Show. Qed.
End QdXc.

Module QdgN.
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
Import Parameters.
Import Qg1 QRB Qd3.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import QbVL.

Lemma YbZb {F} name sh f op es tail(s t:state 64 F)ret w:
memaddrs s=ordinaryDomain->Ya s(strlit "wd")w->
evaluate(DecCall name sh f[Op op(LoadByte(Var Local(strlit "wd"))::es)]tail,s)=(Some(panSem.Return ret),t)->w2n w<heapEnd.
Proof.
intros M H;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP].
destruct(eval s(Op _ _))as[v|]eqn:V;[|discriminate].
intro E;cbn[eval extra.OPT_MMAP]in V.
destruct(eval s(LoadByte(Var Local(strlit "wd"))))as[x|]eqn:X.
- destruct(Y5V true(Var Local(strlit "wd"))s x M X)as(y&A&_&Y).
change(FLOOKUP(locals s)(strlit "wd")=Some(ValWord y))in A;unfold Ya in H;rewrite H in A;injection A as ->;exact Y.
- cbn[eval]in X;rewrite X in V;discriminate.
Qed.
Lemma YlLu:FLOOKUP Yi(strlit "withdrawal_rlp_len")=Some([(strlit "wd",One)],(Yh guestFn_withdrawal_rlp_len,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yfiv {F}(s t:state 64 F)pc ls rt w ret:
mapped s->lookup_code(code s)(strlit "withdrawal_rlp_len")[ValWord w]=Some(pc,(ls,rt))->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t)->w2n w<heapEnd.
Proof.
intros(C&M)L E;unfold lookup_code in L;rewrite C,YlLu in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
unfold Yh in E;cbn[guestFn_withdrawal_rlp_len body]in E.
eapply YbZb;[ | |exact E].
- exact M.
-
reflexivity.
Qed.
End QdgN.

Module QdXd.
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
Import Parameters.
Import Qg1 QRB Qd3.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import QbVL.

Import QdgN QaC Qbe QfI Qag.
Definition fld:=panLang.Load One(Op Add[Var Local(strlit "pl");Const(n2w 48)]) : exp 64.
Definition Yd4X:=Op Add[fld;Panop Mul[Var Local(strlit "i");Const(n2w 44)]].
Lemma YiN3 {F}(s t:state 64 F)r p:
Ya s(strlit "pl")p->mapped s->evaluate(wd_row,s)=(r,t)->(r=None \/ r=Some panSem.Continue)->eval t fld=eval s fld.
Proof.
intros P M E Active.
pose proof(Ydf _(YbP 8)wd_row ltac:(vm_compute;reflexivity)s t _(proj1 M)E)as Data.
pose proof(f_equal fst Data)as Mem;change(memory t=memory s)in Mem.
pose proof(YP _ _ _ _ E M)as Mt.
unfold fld;cbn[eval extra.OPT_MMAP];unfold mem_load;cbn[mem_load_f];rewrite Mem,(proj2 Mt),(proj2 M).
unfold Ya in P;rewrite P.
pose proof(YhS(strlit "pl")wd_row 0 eq_refl s p P)as P'.
rewrite E in P';destruct Active as[->| ->];[|contradiction].
unfold Ya in P';rewrite P',(proj1 WORD_ADD_0);reflexivity.
Qed.
End QdXd.

Module QdXe.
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
Import Parameters.
Import Qg1 QRB Qd3.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import QbVL.

Import QdgN QdXd QaC Qdf.
Lemma YlLz {F}(s:state 64 F)e v:
eval s(Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 44)]])=Some v ->
exists p i,eval s e=Some(ValWord p) /\ Ya s(strlit "i")i /\ v=ValWord(Ygh p i 44).
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e)as[[[p]|fs|nm fs]|];
destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|xs|nx xs]|]eqn:I;try discriminate.
intro H;change(Some(ValWord(p+((i*n2w 44)+n2w 0))%w)=Some v)in H;injection H as <-.
exists p,i;split;[reflexivity|split;[exact I|unfold Ygh;rewrite(proj1 WORD_ADD_0);reflexivity]].
Qed.
Lemma YlLy {F}(s:state 64 F)e p i:
eval s e=Some(ValWord p)->Ya s(strlit "i")i->
eval s(Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 44)]])=Some(ValWord(Ygh p i 44)).
Proof.
intros P I;unfold Ya in I;cbn[eval extra.OPT_MMAP];rewrite P,I.
change(Some(ValWord(p+((i*n2w 44)+n2w 0))%w)=Some(ValWord(Ygh p i 44))).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YlLw {F}(s t:state 64 F)r:mapped s->evaluate(wd_row,s)=(r,t)->(r=None \/ r=Some panSem.Continue)->YaoW t Yd4X<YaoW s Yd4X.
Proof.
intros M E Active;pose proof(YfQ wd_row eq_refl _ _ _ E)as Exit.
destruct Active as[->| ->];[|contradiction].
destruct(Yhj _ _ _ _ _ s t E)as(vs&b&ls&rt&val&z&u&Args&L&Run&_).
change(extra.OPT_MMAP(eval s)[Yd4X]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s Yd4X)as[v|]eqn:A;[injection Args as <-|discriminate].
destruct(YlLz s fld v A)as(p&i&P&I&->).
pose proof(Yfiv s z _ _ _ _ _ M L Run)as H.
refine(YdTt s t _ _ 44 A _ H ltac:(lia)).
pose proof(YhS(strlit "i")wd_row 1 eq_refl s i I)as I';rewrite E in I'.
assert(Pt:eval t fld=Some(ValWord p)).
{ assert(Pl:exists a,Ya s(strlit "pl")a).
{ unfold fld in P;cbn[eval extra.OPT_MMAP]in P;destruct(FLOOKUP(locals s)(strlit "pl"))as[[[a]|fs|nm fs]|]eqn:X;try discriminate;exists a;exact X. }
destruct Pl as(a & Pa);rewrite(YiN3 s t _ a Pa M E(or_introl eq_refl));exact P. }
pose proof(YlLy t fld _ _ Pt I')as X;rewrite Yans in X;exact X.
Qed.
End QdXe.

Module QdgO.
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
Import Parameters.
Import Qg1 QRB Qd3.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import QbVL.

Import QdXc QdXe Qdn Qb6.

Definition prices:=YaZ Qb7G.enc_table.
Definition Yg1v(_:exp 64)(_:prog 64):=Some 100000000000000.
Definition length_price:=Eval vm_compute in match normal_quote_using Yg1v prices(Yh guestFn_block_rlp_length)with Some k=>k|None=>0 end.
Print length_price.
Definition Yhk2:=Eval vm_compute in match YdL prices tx_row with Some k=>k|None=>0 end.
Definition YhoR:=Eval vm_compute in match YdL prices wd_row with Some k=>k|None=>0 end.
Print Yhk2. Print YhoR.
Lemma Yjsd F:@Ycm F YI(Yh guestFn_block_rlp_length)length_price.
Proof.
refine(YAk Yg1v prices(Qb7G.YcPg F)_ _ _ _).
- unfold Yh;cbn[guestFn_block_rlp_length body loop_obligations].
repeat split;intros extra Q;injection Q as <-;intros s r t k M E Nt W.
+ eapply N.le_trans.
* refine(Yb6X _ tx_row _ Yhk2 _ YlD1 s r t k M E Nt W).
refine(Ye7 prices(Qb7G.YcPg F)_ _ _);vm_compute;reflexivity.
* vm_compute;discriminate.
+ eapply N.le_trans.
* refine(Yb6X _ wd_row _ YhoR _ YlLw s r t k M E Nt W).
refine(Ye7 prices(Qb7G.YcPg F)_ _ _);vm_compute;reflexivity.
* vm_compute;discriminate.
- vm_compute;reflexivity.
Qed.
End QdgO.

Module Qco1.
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
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qb7E Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
 
Import Qau QdC QcB QhM QbvA QcAY QcRV QbFf.
Import QcRW QdgJ QdgK QaNP.
Import QdW4 QcoZ Qco0 QdW7 QdgL Qab QTt Qkg Qaa.
Import QdW8 QdXb.
Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price.
Lemma trie_price_checked:ridge_work set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite <-trie_price_checked;
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1(YaI _ _ Ydh Yjvn)) (YaI _ _ sharp_set sharp_root))).
intros input ctxt s0 k((D&Facts&Live)&U&R).
refine(ridge_trie_budget _ _ _ _ _ U R).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(Un & P).
intros st At;split;[exact(YgXA _ _ 0 M B Un P(N.le_0_l _)At)|exact(Live st At)]. Qed.


Definition header_layers:=(strlit "compute_requests_hash",Qbvy.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.

Lemma payload_env:Y0V header_layers.
Proof.
refine(YMY _ _ _ _ _ _ _ QaUU.requests_decl(Yb9 _ _ _ Yh1)).
2:{ intros input ctxt s0 k _;apply Yfu;exact(Qbvy.requests_hash_work _). }
refine(YMY _ _ _ _ _ _ _ requests_known(Yb9 _ _ _ Yh1)).
2:{ intros input ctxt s0 k _;apply Yfu;exact(YaAa _ _ _ _(Ya1k _)requests_checked). }
refine(YMY _ _ _ _ _ _ _ YcFC(Yb9 _ _ _ Yh1)).
2:{ intros input ctxt s0 k _;apply Yfu;exact(YcFz _). }
exact(YMY _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.






Definition YghQ:=Qb7G.enc_table |+ (strlit "block_rlp_length",QdgO.length_price).
Lemma Yjsl F:@Ydk F(YaZ YghQ).
Proof.
refine(YmI _ _ _ _ _ _(Qb7G.YcPg F)_(QdgO.Yjsd F)).
vm_compute;reflexivity.
Qed.
Definition Ydyy f:=if bool_decide(f=strlit "block_rlp_length")then YaZ YghQ f else if bool_decide(f=strlit "compute_requests_hash")then Some req_limit else over header_layers f.
Definition payload_price:=Eval vm_compute in match normal_quote_using Yd4Z Ydyy(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using Yd4Z Ydyy(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Theorem wd_header_phase:phase_ok Header payload_price.
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh)payload_env)).
intros input ctxt s0 k((D&Facts)&Env).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(Un & P).
set(body0:=Yh guestFn_payload_header).
intros start out fin cost AtH Mh.
assert(Prices:Ykr body0 start Ydyy).
{ intros f ps p sh n Decl;unfold Ydyy;destruct(bool_decide(f=strlit "block_rlp_length"))eqn:Len.
{ intros Fee;apply Yfu;exact(Yjsl _ _ _ _ _ _ Decl Fee). }
destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Test.
- apply bool_decide_spec in Test;rewrite Test in Decl;intros[= <-].
rewrite QaUU.requests_decl in Decl;injection Decl as _ <- _.
intros en r t j Path Me.
destruct(Y5q _ _ _ no_hash _ _ YkIj start en _(proj1 Mh)Path hash_marked)as(v & V & Tail).
pose proof(cut_path_reaches _ _ _ _ _ V)as Rv.
pose proof(Yn _ _ _ _ _ _ AtH Rv)as Full.
destruct(YkIi _ v 0 M B Un P(N.le_0_l _)Full)as(hp & fp & sp & (H & _) & Low & Cap & _).
exact(YiNE en Me(YlcO v en hp(path_mapped _ _ _ _ M Full)H Cap Tail)r t j).
- intros Fee st r t j At;exact(Env _ _ _ _ _ Decl Fee st r t j(Yn _ _ _ _ _ _ AtH At)). }
refine(Y6m _ _ _ _ Prices _ _ _ payload_checked start out fin cost(reached_root _ _)Mh).
unfold Yh;cbn[guestFn_payload_header body reached_loops].
repeat split;intros extra Q;injection Q as <-.
intros st r t j At Map E Nt W.
destruct(YhoN _ st 0 M B Un P(N.le_0_l _) (Yn _ _ _ _ _ _ AtH At))as(hp & fp & sp & (H & _) & Low & Cap & _).
exact(wd_loop_price st t hp r j Map H Low Cap E Nt W).
Qed.


Print payload_price.
End Qco1.

Module Qb7H.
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
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Import Qbvz Qh4 Qb0 Qb2 Qdm QmQ QaB.

Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=
if Ylj "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yjd=[(YaW,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yjd.


Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:
Ycj QG.entry_call start YaW n ->
region_quote(from_beacon n)silent block_known Yjd=Some k -> Ycj QG.entry_call start Yjd k.
Proof.
intros R Q;refine(Yabo(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yjd k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Yfu QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply Y3M;rewrite one_cut;intros q m[E|[]];injection E as <- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Theorem YgGA(start:state 64 HostMemory.HostMemory)cost:let root:=QG.entry_call in
mapped start ->Ycj root start YyD bloom_call_price ->
Yafd root start cost ->forall p n,
region_quote bloom_marks silent(known_env cost)p=Some n -> Ycj root start p n.
Proof.
intros root M Bloom Calls p0 n0 Quote.
refine(Yabo bloom_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Y9P)eqn:H.
+ intros[= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(Yfu root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YCB q)eqn:Mk;[injection Q as <-|discriminate Q].
pose proof(Yc9 YCB _ _ _ _(proj1 M)At Mk)as In;change(List.In q(YeS YCB QG.entry_call))in In;rewrite YbCX in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qb7H.

Module QdgP.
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
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Import Qbvz Qh4 Qb0 Qb2 Qdm QmQ Qb7H QbkB.

Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yh guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition item c a d(p:prog 64):=match p with
| panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YI p+(a+0))else if bool_decide(f=request_name)then Some(YI p+(d+0))else ordinary c p
| _=>ordinary c p end.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=
match fuel,p with
| O,_=>ordinary c p
| Datatypes.S j,Seq(While _ _)q=>Ylp 1(Yto(Some b)(pool c a b d j q))
| Datatypes.S j,Seq l q=>Ylp 1(Yto(item c a d l)(pool c a b d j q))
| Datatypes.S j,Dec _ _ _ q=>Ylp(YI p)(pool c a b d j q)
| _,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:Ycj QG.entry_call start YyD bloom_call_price.
Hypothesis Calls:Yafd QG.entry_call start c.
Hypothesis Sys:Ych C QG.entry_call start Ysy a.
Hypothesis Req:Ych C QG.entry_call start request_program d.
Hypothesis Tx:Ych C QG.entry_call start YeU b.
Definition enough p v:=forall n,v=Some n ->Ych C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply YFS;[exact Fl|exact(YgGA start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p(item c a d p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as[[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in R;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _ <- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Ysy,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _ <- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Lemma seq_ok l q x y:enough l x ->enough q y ->enough(Seq l q)(Ylp 1(Yto x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->enough q(pool c a b d j q)->enough(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:enough q(pool c a b d j q)->enough(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma Yka1 p:floor_ok p=true ->enough p(pool c a b d O p).
Proof. intro F;destruct p;exact(ordinary_ok _ F). Qed.
Lemma pool_loop q j:enough q(pool c a b d j q) ->enough(Seq YeU q)(pool c a b d(Datatypes.S j) (Seq YeU q)).
Proof. intro Q;refine(seq_ok YeU q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Local Opaque pool enough.
Theorem pool_ok:enough YaW(pool c a b d 15%nat YaW).
Proof.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_dec.
apply pool_loop.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply Yka1;vm_compute;reflexivity.
Qed.
End Block.
End QdgP.

Module QcRY.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QbVX QBz QhZ Qa40 Qtk QBx QMd Qb0 Qxn Qyt.
Import QjV Qgi Qgl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QmQ.
Definition combined(p:prices)block:=p Attempt+p Init+p Header+block.
Definition joint_work(p:prices)block:=N.max(p Oversized) (entry_total p(combined p block)).
Definition YdBM(p:prices)n:=covered_starts(fun _ _ s0 k=>
Yafd QG.entry_call(set_clock k s0)(Y0L p) ->
Ycj QG.entry_call(set_clock k s0)Yjd n).
Theorem joint_cover p n:YHQ p ->YdBM p n ->Ydo2(joint_work p n).
Proof.
intros H BlockReady input Gas out events E O.
destruct(N.ltb_spec 1073741808(Yyj input))as[Big|Fits].
{ apply(YcF0 input out(p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
apply(YcF0 input out(entry_total p(combined p n)));[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Try:Ycj QG.entry_call(set_clock k s0) (Yh guestFn_run_attempt) (combined p n)).
{ destruct(YbxH input)eqn:Allowed.
2:{ intros u r v w Path;pose proof(YeBv input ctxt s0 k u D Path);congruence. }
unfold YbxH in Allowed;apply andb_true_iff in Allowed as(Hdr & S);apply andb_true_iff in Hdr as(A & P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000)by(change(le64 input(YPD input+412)<=200000000)in Gas;rewrite P in Gas;exact Gas).
assert(Use:forall Q,covered_starts Q ->Q input ctxt s0 k)by(intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome)).
apply(Use _(H Attempt));[exact(Use _(H Init))|exact(Use _(H Header))|].
apply(Use _ BlockReady).
- exact(Yedt(set_clock k s0)p(Use _(H PayloadTrie)) (Use _(H SystemCall)) (Use _(H Withdrawals)) (Use _(H Requests))
(Use _(H AccessList)) (Use _(H AccessCheck)) (Use _(H StateRoot))).
}
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _
(H Merkle input Gas out events E O ctxt s0 k res t C D Run Outcome) (Yd6b _ _ _ Try))as Whole.
exact(YdtM(set_clock k s0)_ Map Whole res t j Run ltac:(intros ->;exact Outcome)Work).
Qed.
End QcRY.

Module Qco2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QaGp QbN QaK1 Qa7S QaPI QaFN Qfx QaBQ Q8D QaBv QmR Qaix QaY Qf2.
Import QaHN Qb3 Qay QaH QpK Qb6 Qdn.
Import QbIt QbET QbEU Qh4 QiJ.
Import panProps.
Import Qdgz QcRQ QdG.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n:
(forall v,eval s e=Some v ->Yga C(set_var key v s)q n) ->
Yga C s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?Ybn in W.
change(set_locals(locals s |+ (key,v))s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(YaQ YI q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q v eq_refl o z j B Nt J)as(P & G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed C o z<=YI(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.

Lemma scan_return(s:state 64 F)p e a:
Yga C s p a ->Yga C s(Seq p(panLang.Return e)) (1+(a+YI(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y);injection W as <-;split;[change(1+j+owed C(Some z)u<=1+(a+YI(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X & Y);cbn[owed resumes]in X.
injection W as <-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as <- <-;split;
try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in *;change(room(empty_locals u))with(room u)in *;change(YI(Seq p(panLang.Return e)))with 1 in *;match goal with |- _+ ?x <= ?y => change(1+(j+(YI(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.

Import QI6 Qaq2 QcoJ.
Definition witness_rate:N:=8000000000000.
Definition body_allowance C:=YI witness_scan + decoder_row + 24*C+41500000000000.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:
witness_rate<=C -> mapped s ->has_heap s ->YaL s hp fp sp -> YbK hp fp sp ->
Yga C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Ycm F YI(snd YmS)decoder_row)by exact(Ye7 _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=105000000000000 /\ 8000000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,Yga C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->
Yga C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];
eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;
eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with |- Yga _ ?st _ _ =>set(entry:=st)end.
assert(Rank:funded entry(Ynk(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold YEq;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbF(n2w 0) /\ Ya entry Yhp(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(Ynk(residual hp) []1)+slow entry))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(YD9 s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
pose proof(Ye88 entry);unfold bank,Ynk,residual,body_allowance in *;cbn[chain_work]in L;nia.
- exact(fun R=>proj2(Yip witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with |- context[YI ?p] => let x:=eval vm_compute in(YI p)in change(YI p)with x end;lia.
Qed.
End Qco2.

Module QdXf.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QdC Qau QcB.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qaa QcL Qaw Qh4 Qco2 Qgi Qgl QhM.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>
bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>
Ych C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Yb9 _ _ _(YaI _ _ Yh1 Ydh)).
intros input ctxt s0 k(D & Facts).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u Site Mu H;set(start:=set_clock k s0)in *.

assert(A:Y7 u).
{ refine(YkX scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h & fp & sp & Ptr & O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End QdXf.

Module QcRZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QaGp QbN QaK1 Qa7S QaPI QaFN Qfx QaBQ Q8D QaBv QmR Qaix QaY Qf2.
Import QaHN Qb3 Qay QaH QpK Qb6 Qdn.
Import QbIt QbET QbEU Qh4 QiJ.
Import panProps.
Import Qb0E QdG.
Import QnC Qaq2 Qco2.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaZ capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import QdXf Qgi Qgl QJ QG.
Definition from_base:N:=343849698409456.
Definition decode_base:N:=343849698409350.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base);
(strlit "_decode_witness_node",337679252378161);(strlit "_decode_witness_node_mpt",337679252378128);
(core_name,337679252378107)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>
Yfq witness_rate QG.entry_call(set_clock k s0) (Ydb funded_prices)).
Proof.
refine(Yb9 _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(Ycu9 witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Yfu;exact(capped_prices_sound _ f ps p sh m L Q).
- apply YLy.
+ intros f ps p sh m L Q;discriminate Q.
+ intros ps p sh L;rewrite core_lookup in L;injection L as _ <- _;exact B.
Qed.
End QcRZ.

Module QcR0.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QdC Qau QcB.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qaa QcL Qaw Qh4 Qco2 Qgi Qgl QhM.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QcRZ QnC QiJ QQI QJ.
Definition mpt_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition mpt_in:=Yh guestFn_mpt_from_witness.
Theorem funded_mpt C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>
forall s,reached QG.entry_call(set_clock k s0)mpt_in s -> mapped s ->Yga C s mpt_in from_base).
Proof.
intro Big;refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh funded_environment))).
intros input ctxt s0 k(D & Facts & Prices).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u Site Mu;set(start:=set_clock k s0)in *.

assert(A:Y7 u).
{ refine(YkX mpt_mark start u mpt_in 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }

destruct A as(h & fp & sp & (Ph & _) & (Low & High & _)).
assert(H:has_heap u)by(exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]).
pose proof(Prices _ _ _ _ from_base witness_decl eq_refl u Site Mu H)as Pay.
intros r t j E Nt W;destruct(Pay _ _ _ E Nt W)as(L & G).
split;[|exact G].
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yip mpt_in u t r ltac:(vm_compute;reflexivity)Mu H E R));nia.
Qed.
End QcR0.

Module QcR1.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Qg1 Qfb QaJ.
Import QaH Qil QaUk Qa6x Qj1 QbkX.
Import Qbto QboI Qhw QM9 Qdx QdG.
Import Qa9g Qa3R.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Import Qag7.
Import QboJ QaSk QEP Qab.
Import QbmL QbvT.
Import Qgi Qgl Qqf QmQ.
Import Qa7G QbLR QbQD QJ9 QaUV QbQE QlP QbyU QLl Qnj QqD Qau Qaj QhM.
Open Scope N_scope.

Import QLz.

Definition YbpI:=walk_table |+ (strlit "memcpy",QaQR.copy).
Lemma YfHq F:@Ydk F(YaZ YbpI).
Proof.
intros f ps p sh n Decl Lookup.
unfold YbpI,YaZ in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|Z].
- subst f;injection Lookup as <-;exact(QaQR.Yacq F ps p sh Decl).
- exact(Ya1k F _ _ _ _ _ Decl Lookup).
Qed.
Definition YeYl:N:=Eval vm_compute in match cell_body YbpI(Yh guestFn_node_write_ref)with Some n=>n|None=>0 end.
Print YeYl.
Definition short_table:=YbpI |+ (strlit "node_write_ref",YeYl).
Lemma YkBe:FLOOKUP Yi(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(Yh guestFn_node_write_ref,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkBd:cell_body YbpI(Yh guestFn_node_write_ref)=Some YeYl.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg62 F:@Ydk F(YaZ short_table).
Proof.
exact(YmI _ _ _ _ _ _(YfHq F)YkBe(YaAa F _ _ _(YfHq F)YkBd)).
Qed.
Definition finish_price:N:=Eval vm_compute in match cell_body short_table(Yh guestFn__node_rlp_finish)with Some n=>n|None=>0 end.
Definition walk_row:N:=Eval vm_compute in match cell_body(short_table |+ (strlit "_node_rlp_finish",finish_price))Yj0 with Some n=>n|None=>0 end.
Print finish_price.
Print walk_row.
Lemma walk_checked:cell_body short_table(Yh guestFn__node_rlp_finish)=Some finish_price /\cell_body(short_table |+ (strlit "_node_rlp_finish",finish_price))Yj0=Some walk_row.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque short_table sharp_rows.

Theorem walk_row_work F:@Ycm F YI Yj0 walk_row.
Proof.
destruct walk_checked as(A & B);refine(YaAa F _ _ _ _ B).
exact(YmI _ _ _ _ _ _(Yg62 F)finish_decl(YaAa F _ _ _(Yg62 F)A)).
Qed.
Definition fill_loop_price:=4+(4+walk_row)*YaKK.
Theorem sharp_walk_work {F} root(start:state 64 F):YbkH root start ->Ycj root start(While YjV Yj0)fill_loop_price.
Proof.
intros(Entry & Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp & frames & Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While YjV Yj0)st /\mapped st /\
((~YapC YjV st /\j=0) \/exists ptr chain,YmP st ptr chain /\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+walk_row)*walk_rank sp frames);
[|unfold fill_loop_price;pose proof(Ycuy _ _ _ Layout);nia].
eapply(YnI YI YjV Yj0 inv walk_row);
[|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here & Map & View)Guard NZ Clock Body NT.
assert(On:YapC YjV st)by(exists w;auto).
destruct View as[(Off & _)|(ptr & chain & Stack & ->)];[contradiction|].
split;[intros h H;exact(walk_row_work F(dec_clock st)res u h Map Body NT H)|].
pose proof(Ycuy _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb9P Yj0 eq_refl F _ _ Body).
- assert(Next:reached root start(While YjV Yj0)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YP _ _ _ _ Body Map)as Mu;destruct(classical_dec(YapC YjV u))as[Active|Off].
+ destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next & after & Packed & Move).
exists(walk_rank next after);split;[apply YfhH;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+ exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Definition fill_price:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some((4+walk_row)*YaKK))(over[])(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Lemma fill_checked:normal_quote_using(fun _ _=>Some((4+walk_row)*YaKK))(over[])(Yh guestFn__node_rlp_fill)=Some fill_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque over walk_row YaKK.
Theorem fill_covered:Yjj(Yh guestFn__node_rlp_fill)fill_price.
Proof.
refine(Yb9 _ _ _(YaI _ _ YcMK YfIH));intros input ctxt s0 k(Env & Size).
refine(Y6m _ _ _ _ Env _ _ _ fill_checked).
cbn[Yh guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;apply(f_equal(fun x:option N=>match x with Some n=>n|None=>0 end))in P;cbn beta iota in P;subst e.
exact(sharp_walk_work _ _ Size).
Qed.
End QcR1.

Module QdgQ.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Qg1 Qfb QaJ.
Import QaH Qil QaUk Qa6x Qj1 QbkX.
Import Qbto QboI Qhw QM9 Qdx QdG.
Import Qa9g Qa3R.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Import Qag7.
Import QboJ QaSk QEP Qab.
Import QbmL QbvT.
Import Qgi Qgl Qqf QmQ.
Import Qa7G QbLR QbQD QJ9 QaUV QbQE QlP QbyU QLl Qnj QqD Qau Qaj QhM.
Import panSem.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QbmJ QaK4 QG Qag7.
Import Qa88 Qaf.
Import Qbd9.
Import QaM.
Import Qp9.

Import Qb2e QbyV QbJg QlP Qayf Qoh Qaw.
Import Qab Qm1.
Import QdQ Qhj Ql6.
Import QaP.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qn6 QiC.
Import Qaw.
Import QLz QcR1 QaUV Qayf Qaqg QoS QaF2 Qbjt QbyV Qm1 QaA0 Qmf QM9 QaYC Qoh QbMY Qrp.
Import Qa0K QceS.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Definition nd_e:exp 64:=match Yj0 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition kind_e:exp 64:=match Yj0 with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Lemma walk_shape:Yj0=Dec(strlit "nd")One nd_e(Dec(strlit "k")One kind_e(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0))(Seq Ywk Y6V)))).
Proof. vm_compute;reflexivity. Qed.
Definition scan_price:N:=Eval vm_compute in match cell_body walk_table Ywk with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match cell_body walk_table YXy with Some n=>n|None=>0 end.
Lemma arms_checked:cell_body walk_table Ywk=Some scan_price /\cell_body walk_table YXy=Some push_price /\
arena_check grows Ywk=true /\arena_check grows YXy=true /\arena_check grows YcQf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition push_row:N:=(1+operand_steps nd_e)+((1+operand_steps kind_e)+((1+operand_steps(panLang.Const(n2w 0):exp 64))+((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(scan_price+(YI Y6V+push_price)))))).
Eval vm_compute in(scan_price,push_price,push_row).
Lemma walk_grows:arena_check grows Yj0=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_table scan_price push_price Yj0 Ywk nd_e kind_e.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->YbV(set_var k v s)q n) ->YbV s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(Yqr k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Lemma taken_if {F} e p q(s t:state 64 F)w b:eval s e=Some(ValWord w) ->w<>n2w 0 ->YbV s p b ->YbV s(If e p q)(YI(If e p q)+b).
Proof.
intros G Nz W r u k E Nt K;rewrite Ybn in K;cbn[work_layer]in K;rewrite G in K.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;rewrite <-?Ybn in K;unfold ValWord in E,K;cbv beta iota in E,K.
destruct(bool_decide(w=n2w 0))eqn:Z;[exfalso;exact(Nz(proj1(bool_decide_spec _)Z))|];cbn[negb]in E,K.
destruct(YaQ YI p s)as[j J];rewrite J in K;cbv beta iota in K.
unfold Ylp in K;cbn[option_map]in K;assert(Eq:k=YI(If e p q)+j)by congruence.
rewrite Eq;pose proof(W r u j E Nt J);lia.
Qed.
Section Step.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:Ya7p root start.
Hypothesis Sites:Ya6h root start.
Theorem walk_step(s t:state 64 F)sp q rest k:reached root start Yj0 s ->mapped s ->Y7 s ->YmP s sp(q::rest) ->
evaluate(Yj0,s)=(None,t) ->source_work YI Yj0 s=Some k ->
exists next after,YmP t next after /\((exists new,after=new::q::rest) /\k<=push_row /\room t<=room s \/after=rest /\k<=walk_row /\room t+2<=room s).
Proof.
intros Here M(hp & fp & ptr & (Hp & Fp & Sp) & Ordered)Packed Run Work;pose proof(proj1 M)as C.
pose proof(walk_row_work F s None t k M Run ltac:(discriminate)Work)as Any.
pose proof(grown Yj0 s t None walk_grows M Run Logic.I)as Mono.
pose proof Run as Run0;pose proof Here as Here0.
destruct Packed as(G & Low & Top & Links);rewrite G in Sp;injection Sp as <-.
rewrite walk_shape in Run,Here.
destruct(YdH _ _ _ _ _ _ Run)as(nd & a & Read & A & ->).
destruct(Yhm _ _ _ Read)as(node & ->).
destruct(YdH _ _ _ _ _ _ A)as(kind & b & Tag & B & ->).
destruct(Yhm _ _ _ Tag)as(kd & ->).
destruct(YdH _ _ _ _ _ _ B)as(child & c & [= <-] & D & ->).
destruct(YdH _ _ _ _ _ _ D)as(found & last & [= <-] & E & ->).
destruct(Ya3 _ _ _ _ E)as(mid & Scan & Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(K:Ya entry YbF q /\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbF,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:YmP entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
pose proof(reached_child _ _ _ _ _ _ Here(dec_run _ _ _ _ _ _ Read eq_refl))as H1.
pose proof(reached_child _ _ _ _ _ _ H1(dec_run _ _ _ _ _ _ Tag eq_refl))as H2.
pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H3.
pose proof(reached_child _ _ _ _ _ _ H3(dec_run(strlit "found")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H4.
assert(Site:reached root start Y6V mid)by exact(reached_child _ _ _ _ _ _ H4(seq_right_run _ _ _ _ Scan)).
pose proof(YbvA entry mid sp q rest C Initial Scan)as Mid.
destruct arms_checked as(Q1 & Q2 & G1 & G2 & G3).
assert(Me:mapped entry)by exact M;pose proof(YP _ _ _ _ Scan Me)as Mm.
pose proof(grown Ywk entry mid None G1 Me Scan Logic.I)as Gs;change(room entry)with(room s)in Gs.
change(room(YcP s _ _))with(room last)in Mono|-*.
destruct(YeOO entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next0 & after0 & Final0 & _).
pose proof Choice as Choice0;unfold Y6V in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval mid YbGF)as[[[w]|?|? ?]|]eqn:Dec0;try discriminate Choice.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Choice.
-  
pose proof(Ycux mid last sp q rest(proj1 Mm)Mid(Protect mid sp q rest Site Mid)Choice)as(Final & Pop).
exists sp,rest;split;[repeat(apply YbLB;[discriminate|]);exact Final|right].
split;[reflexivity|split;[exact Any|]].
rewrite pop_code in Choice;destruct(Ya3 _ _ _ _ Choice)as(fin & Call & Tail).
pose proof(YfX5 root start mid fin sp q rest Sites Mm Site Mid Call)as Drop.
pose proof(grown YcQf fin last None G3(YP _ _ _ _ Call Mm)Tail Logic.I)as Gt.
lia.
-  
assert(Nz:w<>n2w 0)by(intro e;rewrite(proj2(bool_decide_spec _)e)in Z;discriminate Z).
assert(Moved:exists new next,YmP last next(new::q::rest)).
{ destruct(YbzS entry mid Ywk _ _ eq_refl(proj2 K)Scan)as(nod & Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals mid)key=FLOOKUP(globals entry)key).
{ intros key Kk;exact(YbD _ _(Ybw _ 4)Ywk(scan_preserves_pointer key Kk)entry mid None C Scan). }
destruct Ordered as(_ & Fit & Low1 & Order & High & _).
destruct Mid as(Su & _ & TopM & LinksM).
destruct(Yb5z mid last sp fp hp nod(q::rest) (proj1 Mm)Su ltac:(rewrite Keep by(cbn;auto);exact Fp)
ltac:(unfold scratchStart in Low1;lia)TopM LinksM Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low1 Choice)
as(new & _ & _ & _ & New & _).
exists new,new;exact New. }
destruct Moved as(new & next & Final).
exists next,(new::q::rest);split;[repeat(apply YbLB;[discriminate|]);exact Final|left].
split;[exists new;reflexivity|split;[|exact Mono]].
assert(At:YbV s Yj0 push_row);[|exact(At None _ k Run0 ltac:(discriminate)Work)].
clear Run0 Work Any;rewrite walk_shape;unfold push_row.
apply dec_at;intros v V;rewrite V in Read;injection Read as ->.
apply dec_at;intros v V1;rewrite V1 in Tag;injection Tag as ->.
apply dec_at;intros v V2;injection V2 as <-.
apply dec_at;intros v V3;injection V3 as <-.
apply Yze;[exact(fun r1 t1 k1 E1 N1 W1=>YaAa F _ _ _(Ya1k F)Q1 entry r1 t1 k1 Me E1 N1 W1)|].
intros m2 Scan2;change(evaluate(Ywk,entry)=(None,m2))in Scan2;rewrite Scan in Scan2;injection Scan2 as <-.
unfold Y6V;apply(taken_if _ _ _ mid last w _ Dec0 Nz).
exact(fun r1 t1 k1 E1 N1 W1=>YaAa F _ _ _(Ya1k F)Q2 mid r1 t1 k1 Mm E1 N1 W1).
Qed.
End Step.
End QdgQ.

Module QcR2.
Import QlP Qbjt.


Import Qbjw Qo5 QDv.

Import Q5s Qa9m Qbc8 QaTI QaWG.
Import Qbla QbfK.

Import QbhJ.
Import Q22 Qkq Qq1 Qkx Qi1 Qq4 QqN QYD QnM Q2W Qqt.
Import Q6p QaMN Qa78.
Import QaYD QaIi QbfJ QzX QbhI.
Import QbbY Qa35 QbhH QaYC Qao Qa3 QT QU Qac QQ Qau Qaj QdC QcB.
Import QXt.
Import QZc QyG.
Import Qxd QcY Qgi QO1 Qgl QsH.
Import Qbj1.
Import QbE Qce QaZ.
Import Qhn QAd Qnb Qsm.
Import Qjy Qld Qai QbK QaN QJq Qp2.
Import Qaa Qbj Qcy Qa5 QbG Qcz QbH.
Import QG QN Qap QaE QaQ QJ Qaf.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.

Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QRs QkS QaTI.
Import Qxx Qp2 QzD.

Import Q7l QkF QtE QeP Qb2.
Import Q5s Q6p QyG.
Import Qjw Qcc Qek.
Import Q4C QaXL Qji Qlg Qq1 Qbh QA3 Qai Qq4 Qaa QaQ.

Import QT QN QaUp QQ Q22 QqN Qqt Qaj Qau QdC QcB QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS Q2W.
Import QaA1.
Import QbK QJ.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QTe QFR.
Import Qa5l.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Qg1 Qfb QaJ.
Import QaH Qil QaUk Qa6x Qj1 QbkX.
Import Qbto QboI Qhw QM9 Qdx QdG.
Import Qa9g Qa3R.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Import Qag7.
Import QboJ QaSk QEP Qab.
Import QbmL QbvT.
Import Qgi Qgl Qqf QmQ.
Import Qa7G QbLR QbQD QJ9 QaUV QbQE QlP QbyU QLl Qnj QqD Qau Qaj QhM.
Import panSem.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QbmJ QaK4 QG Qag7.
Import Qa88 Qaf.
Import Qbd9.
Import QaM.
Import Qp9.

Import Qb2e QbyV QbJg QlP Qayf Qoh Qaw.
Import Qab Qm1.
Import QdQ Qhj Ql6.
Import QaP.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qn6 QiC.
Import Qaw.
Import QLz QcR1 QaUV Qayf Qaqg QoS QaF2 Qbjt QbyV Qm1 QaA0 Qmf QM9 QaYC Qoh QbMY Qrp.
Import QceS.
Import QdgQ QaEq Qcw Qf2 QcE QzC QGk.
Import Qa0K.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Definition rate:N:=38000000000000.
Local Opaque walk_table Yj0.
Fixpoint straight(p:prog 64) : bool :=
match p with Dec _ _ _ q | DecCall _ _ _ _ q=>straight q
| Seq x y | If _ x y=>straight x && straight y
| panLang.Call(Some(_,None))_ _|panLang.Skip=>true
| While _ b=>straight b
| _=>ordinary_code p end.
Lemma straight_sound {F} p : straight p=true -> forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) -> Yaw8 r.
Proof.
induction p;cbn[straight];intros H st t r E;try solve[exact(Yaod _ H _ _ _ E)|discriminate H].
all: rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- _;exact I.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as <- _;exact(IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as <- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- _;exact I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- remember(clock st)as n eqn:C;revert st C E;induction n as[n IHn]using(well_founded_induction N.lt_wf_0);intros st -> E.
destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection E as <- _;exact I].
destruct(negb _);[|injection E as <- _;exact I];destruct(clock st=?0)eqn:Zero;[injection E as <- _;exact I|].
destruct(evaluate(p,dec_clock st))as[out u]eqn:B;pose proof(IHp H _ _ _ B)as Ok;destruct out as[out|].
+ destruct out;try contradiction;injection E as <- _;exact I.
+ pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;apply N.eqb_neq in Zero.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
exact(IHn(clock u)ltac:(lia)u eq_refl E).
- destruct o as[[dst[[tag[key h]]|]]|];try discriminate H.
destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;exact I].
destruct(clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as <- _;exact I].
destruct(negb _);[injection E as <- _;exact I|];destruct dst as[[kind key]|];[destruct(is_valid_value _ _ _ _)|];injection E as <- _;exact I.
- destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;exact I].
destruct(clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as <- _;exact I].
destruct(_ && _)%bool;[|injection E as <- _;exact I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as <- _;exact(IHp H _ _ _ B).
Qed.
Lemma walk_plain:straight Yj0=true /\straight(While YjV Yj0)=true.
Proof. Local Transparent Yj0. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yj0.
Lemma rate_checked:walk_row+push_row+8<=2*rate /\fill_loop_price<=rate*depth /\fill_price<=rate*depth.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma loop_steps:YI(While YjV Yj0)=4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth YjV.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:Ya7p root start.
Hypothesis Sites:Ya6h root start.
Hypothesis Size:YbkH root start.
Definition A:N:=4+push_row.
Lemma guard_off(s:state 64 F)sp frames:YmP s sp frames ->eval s YjV=Some(ValWord(n2w 0)) ->frames=[].
Proof.
Local Transparent YjV.
intros(_ & _ & Top & Links)G;destruct frames as[|q rest];[reflexivity|exfalso].
destruct Links as(_ & NZ & _).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord q))in Top;cbn[YjV Yyv eval]in G;rewrite Top in G.
cbn -[bool_decide w2n n2w]in G;injection G as G.
unfold asm.word_cmp in G;cbn -[bool_decide w2n n2w]in G;rewrite ?(proj2(bool_decide_spec _)NZ)in G;repeat match type of G with context[bool_decide ?b]=>destruct(bool_decide b)eqn:?;cbn in G end;try discriminate G;
repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;try contradiction.
Qed.
Lemma guard_empty(s:state 64 F)sp v:YmP s sp[] ->eval s YjV=Some(ValWord v) ->v=n2w 0.
Proof.
intros(_ & _ & Top & _)G;change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top;cbn[YjV Yyv eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as <-;reflexivity.
Qed.
Local Opaque YjV.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While YjV Yj0)s ->mapped s ->Y7 s ->YmP s sp frames ->
evaluate(While YjV Yj0,s)=(None,t) ->source_work YI(While YjV Yj0)s=Some k ->
k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt & _ & _).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s YjV)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as <-;injection E as <-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(Yj0,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaQ YI Yj0(dec_clock s))as[j J].
rewrite <-?Ybn,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound Yj0 P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next & after & New & Move).
cbn[YmW]in W;destruct(YaQ YI(While YjV Yj0)u)as[h H];rewrite H in W.
assert(Next:reached root start(While YjV Yj0)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite <-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YP _ _ _ _ B M) (YbSj(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map Ylp Yto YCC]in W;congruence);rewrite Kq.
unfold A in *;destruct Move as[((new & ->) & J1 & R1)|(-> & J1 & R1)];cbn[List.length]in *;rewrite ?Nat2N.inj_succ in *;nia.
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While YjV Yj0)s ->mapped s ->Y7 s ->YmP s q[q] ->
pays rate s(While YjV Yj0)4.
Proof.
intros Here M Ar Packed r t k E Nt W;pose proof rate_checked as(_ & Lp & _).
pose proof(sharp_walk_work root start Size s r t k Here M E Nt W)as Any.
destruct r as[r|];[|unfold left;pose proof(walk_total _ s t q[q]k eq_refl Here M Ar Packed E W);lia].
assert(depth<=room s)by(unfold room;lia).
destruct r;cbn[left];try nia.
all:exfalso;exact(straight_sound _(proj2 walk_plain)_ _ _ E).
Qed.
End Loop.
End QcR2.

Module QdgR.
Import QlP Qbjt.


Import Qbjw Qo5 QDv.

Import Q5s Qa9m Qbc8 QaTI QaWG.
Import Qbla QbfK.

Import QbhJ.
Import Q22 Qkq Qq1 Qkx Qi1 Qq4 QqN QYD QnM Q2W Qqt.
Import Q6p QaMN Qa78.
Import QaYD QaIi QbfJ QzX QbhI.
Import QbbY Qa35 QbhH QaYC Qao Qa3 QT QU Qac QQ Qau Qaj QdC QcB.
Import QXt.
Import QZc QyG.
Import Qxd QcY Qgi QO1 Qgl QsH.
Import Qbj1.
Import QbE Qce QaZ.
Import Qhn QAd Qnb Qsm.
Import Qjy Qld Qai QbK QaN QJq Qp2.
Import Qaa Qbj Qcy Qa5 QbG Qcz QbH.
Import QG QN Qap QaE QaQ QJ Qaf.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.

Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QRs QkS QaTI.
Import Qxx Qp2 QzD.

Import Q7l QkF QtE QeP Qb2.
Import Q5s Q6p QyG.
Import Qjw Qcc Qek.
Import Q4C QaXL Qji Qlg Qq1 Qbh QA3 Qai Qq4 Qaa QaQ.

Import QT QN QaUp QQ Q22 QqN Qqt Qaj Qau QdC QcB QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS Q2W.
Import QaA1.
Import QbK QJ.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QTe QFR.
Import Qa5l.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Qg1 Qfb QaJ.
Import QaH Qil QaUk Qa6x Qj1 QbkX.
Import Qbto QboI Qhw QM9 Qdx QdG.
Import Qa9g Qa3R.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Import Qag7.
Import QboJ QaSk QEP Qab.
Import QbmL QbvT.
Import Qgi Qgl Qqf QmQ.
Import Qa7G QbLR QbQD QJ9 QaUV QbQE QlP QbyU QLl Qnj QqD Qau Qaj QhM.
Import panSem.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QbmJ QaK4 QG Qag7.
Import Qa88 Qaf.
Import Qbd9.
Import QaM.
Import Qp9.

Import Qb2e QbyV QbJg QlP Qayf Qoh Qaw.
Import Qab Qm1.
Import QdQ Qhj Ql6.
Import QaP.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qn6 QiC.
Import Qaw.
Import QLz QcR1 QaUV Qayf Qaqg QoS QaF2 Qbjt QbyV Qm1 QaA0 Qmf QM9 QaYC Qoh QbMY Qrp.
Import QceS.
Import QdgQ QaEq Qcw Qf2 QcE QzC QGk.

Import QvI QzL QcR2 Qa0K.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition walk_facts {F}(start:state 64 F):Prop:=mapped start /\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->Y7 st) /\
Ya6h QG.entry_call start /\Ya7p QG.entry_call start /\YbkH QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1 YaIa)).
intros input ctxt s0 k(D & Funds & Output & Next & Steps & Writers & Arrays & Withdrawals & Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in *.
assert(Roots:YaEJ start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n & Pot & _);exists n;exact Pot).
pose proof(YaZZ input ctxt s0 k D Roots Next)as Records.
destruct(Ya1C input ctxt s0 k D Output Layout Records)as(Sites & Zero).
destruct(YcUg input ctxt s0 k D Sites Writers)as(Setters & Pools).
assert(P:YbQO(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Yajx start).
{ apply(Ya31 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdF1 input ctxt s0 k D Sites(Ycpx input ctxt s0 k D)Entries P)as Measured.
pose proof(YdK7 start M B Sites)as Fill;pose proof(YdF0 QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdBm start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YKD with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YKD=Seq(While YjV Yj0)tail_after.
Proof. vm_compute;reflexivity. Qed.
Definition no_bodies(_:mlstring):option N:=None.
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill")then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp")then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash")then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)with Some n=>n|None=>0 end.
Eval vm_compute in(tail_price,fill_paid,rlp_paid,hash_paid,root_paid).
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)=Some fill_paid /\
heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)=Some rlp_paid /\heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)=Some hash_paid /\
heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)=Some root_paid /\tail_price=1+(4+(tail_price-5)) /\0<fill_paid /\0<rlp_paid /\0<hash_paid /\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YKD,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m]l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\
FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yi g=Some(args,(q,sh)) ->paid rate root start q u ->
forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as <-.
rewrite D in Df;injection Df as _ -> _;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yh guestFn_mpt_root)root_paid.
Proof.
refine(Yb9 _ _ _(YaI _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env & Map & Arena & Sites & Protect & Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in *.
destruct quotes_checked as(Q0 & Q1 & Q2 & Q3 & Q4 & Tp & _);destruct bodies_named as(D1 & D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YKD tail_price).
{ intros s R M;destruct(YeBE start s Map Arena R)as(Ar & q & Packed);rewrite tail_shape in R |- *;rewrite Tp.
apply pays_seq;[exact(walk_pays QG.entry_call start Protect Sites Size s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YP _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as <- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ YbXj P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End QdgR.

Module QdXg.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QJ.
Import Qa0K.
Lemma Yk7Z C available {F} p q(s:state 64 F)a b :
room s<=available -> pays C s p a -> (forall u,evaluate(p,s)=(None,u) -> YbV u q(b+C*room u)) ->
YbV s(Seq p q) (1+((a+C*available)+b)).
Proof.
intros Init left right r t k E good W;pose proof(N.mul_le_mono_l _ _ C Init)as Room;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;pose proof(left _ _ _ L good J);injection W as <-;change(1+j<=1+((a+C*available)+b));lia.
- destruct(YaQ YI q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J)as Cost;cbn[Qa0K.left]in Cost;pose proof(right _ eq_refl _ _ _ E good H).
injection W as <-;change(1+(j+h)<=1+((a+C*available)+b));lia.
Qed.
End QdXg.

Module QdXh.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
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
Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qa0K QdXg.
Import QaEq.












Open Scope N_scope.
Local Opaque evaluate Yi.



















Import QbVK.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition heap_cap_cost available r1 r3 r4 w e L c:=YaqL(count_word "sw") (YaqL zero
(1+((scan_cost(below(strlit "i") (var "cap"))YEj r1 L+c*(available))+tail_cost r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YaoX root start L.
Hypothesis Env:Ykr root start callee.
Hypothesis Wit:paid C root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YXb s ->room s<=available.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start YEj r1 ->Ycj root start YWX r3 ->
Ycj root start account_row r4 ->Ycj root start YacB e ->
Ycj root start YXb(heap_cap_cost available r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbV s YXb(heap_cap_cost available r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab & pos & Tab & Slot & Fit).
destruct phrases as(E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & _).
destruct root_strides as(St & Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(Yacy root start);[exact R|];intros v V R1.
pose proof(YYq _ _ _ _ _ Tab Slot V)as ->.
apply(Yacy root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as <-.
set(s2:=set_var(strlit "i")_ _)in *.
assert(Cap:Ya s2(strlit "cap")pos)by(apply Y7k;[discriminate|apply YNM]).
rewrite E2 in R2|-*.
apply(Yk7Z C available);[exact Initial| |].
{ refine(counted_pays C root start s2(strlit "i")(var "cap")YEj pos r1 L _ small _ _ _ Row1 _ M(YNM _ _ _)Cap Fit).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(YapH "cap" YEj pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
}
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YP _ _ _ _ Run M)as M3.
pose proof(YcrC(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
match goal with |- YbV _ _(?d+(w+?h)+C*room s3) => replace(d+(w+h)+C*room s3)with(d+((w+C*room s3)+h))by lia end.
apply YcIY;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs & _ & Look & _).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(pays_work C _ _ _(Wit _ Rb M3)a b c). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply Y7k;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply YaIe;intros z Z Run4;cbn[zero eval]in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YWX YbaY pos r3 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small
|intros st y;exact(YapH "cap" YWX pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YNM|apply Y7k;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab & apos & Atab & Aslot & Afit).
rewrite E6 in R6|-*;apply(Yacy root start);[exact R6|];intros av AV R7.
pose proof(YYq _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply YaIe;intros z Z Run7;cbn[zero eval]in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YacB apos r4 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small
|intros st y;exact(YapH "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YNM|apply Y7k;[discriminate|apply YNM]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
End Composition.
End QdXh.

Module QdgS.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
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
Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qa0K.
Import QbVK Qh4 QcR0 QcRZ QQI Q6l.
Import QcRt.











Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QcoM QdXh.
Definition fee b:=YI funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YaoX root start L.
Hypothesis Env:Ykr root start callee.
Hypothesis Fund:forall s,reached root start mpt_in s -> mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(YeRk C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(YVC _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v -> Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.
Definition low_root_calc available L c za callee w:=
bind(heap_quote c callee no_marks(paying za)Ybc4) (fun d=>bind(heap_quote c callee(mslot(Yc9Z c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YaCV) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>
bind(heap_quote c callee(at_mpt(fee b)) (paying za)YEj) (fun r1=>
bind(region_quote no_marks no_loops callee YWX) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YacB) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost available r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YaoX root start L.
Hypothesis Env:Ykr root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=YdTv root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s -> mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start YXb s ->room s<=available.
Lemma funded_root_paid n:low_root_calc available L C za callee from_base=Some n ->Ycj root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>Y4f root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d & Qd & Q);apply bind_some in Q as(r & Q0 & Q);apply bind_some in Q as(t & Qt & Q);apply bind_some in Q as(b & Qb & Q);apply bind_some in Q as(r1 & Q1 & Q).
apply bind_some in Q as(r3 & Q3 & Q);apply bind_some in Q as(r4 & Q4 & Q);apply bind_some in Q as(e & Qe & Q).
assert(Copy:paid C root start Ybc4 d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite Ye8V in In;destruct In as[[= <- <-]|[]];exact(Ye8W root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YadL(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start YEj r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C from_base available small Counts Fund Space r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(Y4f root start _ _ replay n Env _ Q);apply Y3M;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost available r1 r3 r4 from_base e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdgS.

Module QdXi.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QcoK QRR QhM Qml QLz.
Definition account_args:=match FLOOKUP Yi(strlit "decode_account_from_leaf")with Some(ps,_)=>ps|None=>[]end.
Lemma account_decl:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some(account_args,(leaf_body,One)).
Proof. vm_compute;reflexivity. Qed.

Definition YhrQ:=(strlit "ws_account_leaf",QaMz.leaf_steps)::root_layers.
Lemma YlRU:Y0V YhrQ.
Proof.
assert(D:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(Yh guestFn_ws_account_leaf,Comb[One;One;One])))by(vm_compute;reflexivity).
refine(YMY _ _ _ _ _ _ root_layers_covered D _).
refine(Yb9 _ _ _ Ydh);intros input ctxt s0 k _;apply Yfu;apply QaMz.YbJf.
Qed.
Definition account_seed:=(strlit "decode_account_from_leaf",leaf_cost)::YhrQ.
Definition price_of m p:=match Yl0(over m)2(Yh p)with Some k=>k|None=>0 end.
Definition optional_cost:=Eval vm_compute in price_of account_seed guestFn_ws_get_account_optional.
Definition root_cost:=Eval vm_compute in price_of((strlit "ws_get_account_optional",optional_cost)::account_seed)guestFn_ws_storage_root_of.
Definition account_layers:=[(strlit "ws_storage_root_of",root_cost);(strlit "ws_get_account_optional",optional_cost)].
Definition refreshed:=account_layers++account_seed.
Lemma account_prices_ok:Y0V refreshed.
Proof.
apply YbJb;[|vm_compute;reflexivity].
refine(YMY _ _ _ _ _ _ YlRU account_decl _).
refine(Yb9 _ _ _ Ydh);intros input ctxt s0 k _;apply Yfu;exact account_price.
Qed.
Definition cache_cost:=Eval vm_compute in price_of refreshed guestFn_cache_get_root.
Definition cached:=(strlit "cache_get_root",cache_cost)::refreshed.
Lemma cached_prices_ok:Y0V cached.
Proof.
refine(YbJb refreshed account_prices_ok[(strlit "cache_get_root",cache_cost)]_);vm_compute;reflexivity.
Qed.

Print cache_cost.
Print optional_cost.
Print root_cost.
End QdXi.

Module QcAZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import QMH Qb2 QT Qb7 Qai QJ QeW Qaa QN QG Qlz.
Import words.
Import Q67 QG Qaby QpX Qrw Qba Qah QQ Qaf QJ QN QT QU.
Import Qlz Qaqn Qagh QtX.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qb7 Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Qax9 QcP.
Import Qbs Qe4 Qax8 QaxA.
Import Qch.
Import Q2E Qazs QVx.
Import Q36 QQZ.
Import Q7E.
Import Qc4 QbM Qjj QjG.
Import Qeb QlC QMH QNe Qe3 Qlz Qdh QanZ Qc8 QMI.
Import Qn8 QPc QOK QdU Qbx.
Import QNX Qrh QiI.


Import Qaoi.
Import Qaoj.
Import QsC Qlc.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas QdI Qb7 QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qft Qih QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1.
Import QalI Qus Qgp.
Import Qalf Qaly Qamz Qale.
Import QdJ QmO QlT Qdp.
Import Qajx Qam3.
Import QoQ.

Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX.
Import Q8z.
Import Qmr Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import QaAF QZs Qn2 QZC Qaj1 QHk QXr Qag1.
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.
Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.

Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.
Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.
Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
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
Import Qmp Qku Ql7 QvS QwD Qkq QuC QvU QanD QCK QQn QeP Qk4 QcB QkF Qkx Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP QnM Qu4 Qju Q7Y QFJ QqT.
Import Qam5 QP6 QCk.
Import QN6.



Import QaqA QaqV Qarg QalK.
Import QAD.


Import QkB QNB Q3w QuD Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.

Import Qam1 QbQ QqV QPM.
Import QfR.
Import QaA Qfm Qho QjJ Qcj Qh8 QdI QiR QaK Qa1 Qbj Qqr Qa5 Qcy QcO Qe6 Qfg Qeo Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr Qlr QcY QaR QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi.
Import QPZ Qsa QO0.
Import QvD.
Import QyL Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qano Qcc.
Import Qacv Qvw QZ6 QeX QlI Qcz Qjy Qoq.
Import Qy4.
Import QmO Qul QoQ Qi0 Qum.
Import BBCopy.
Import Qgj.
Import QuQ.
Import QnE Qxc Quh Qk6 QhR QiF QbE.
Import QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import QEd QazF Q6h Q7Z Qje QkL Qlv QcU Qih QMI QadT QgF Qag1.


Import QTu.
Import QLS.
Import Qax3 Qaw9 Qaws Qafj QahM QJO QpB Qtp Qb4 Qaxa Q2j QpZ Qqh QZ3 Qaz Qagm QadW QSO Qlz.
Import Q9I Q9R Qalw.
Import Q5Y QGI Qan6 Qms Qaok QiK QNW.
Import Qzg Qap8 Qarh.
Import QZE Qcx.
Import QaeJ Q7x Qaxy QUw.

Import QaAW QsT Q7r QaGE.
Import QaPz.

Import Qps QXr Qasb Q7f Q8j.
Import QaFs QaB5 QaBr.
Import Qlo.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qmr QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qgh.

Import Qcs.

Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV Q1Q.
Import QW0 QeC Qwp Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh.
Import Qly QgA Qbm QaL.
Import QtO QT Qah QU Qb7 Qan QQ Qaf QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe Qn7 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qos Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh.
Import QaDW Qn2 QqZ QLR Qnw Qew QZN QaQ QaE.

Import QtG Qab7.
Import QafC.
Import Qk1 QVe QQM QNF Qxb Qej QLf Qdm QJe QL8 Qo4 QMw Qc1 Qb0 QrZ QmI Qd5 QUZ.
Import QvY Qavn QatM QET QfG QOo Qaqa Q3X QRL Qapi Qvq QakK.

Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.


Import QjX QG6 Qwp QtO QL8.
Import Q1K Qaie.
Import Qd8 QeM QeZ QcG Qde Qdv.
Import Qba Qfz QbG Qfj Qa0.
Import QbH QfA Qdb QeA Qbz Qa8.
Import QdR Qda QcT.
Import Qat Qak Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QfK Qbi QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm.
Import Qdh QaaL QPr Qc1.
Import QaCd QasI QaFz QmI.

Import Qase.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaMn QaJa QgY QagF Qbd.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import QaGy Qapu.
Import QaLn QaIV.
Import Qty QaN5 QVh.


Import Qfa QgF Qbk QaU.

Import Qk2 Qcd QY.
Import Qbf Qjc QeE Qa4.

Import QaRS.
Import QbX.
Import Qc5.
Import Qd2 Qaz QjG QaL.
Import QU QaW Qc0 Qav QbR Qaj.
Import QRt.
Import QTb QeC QCp QiW.
Import QW0 Qbpw.
Import Qbpx.
Import QfE Qf9 Qrv Qbt.
Import QbU Qbw.
Import QcA.
Import Qcu Qpw Qn3 Qp3.
Import Qao QkR Qk0 Qax.
Import Qaa QvB QMi QiE QzE Qq3.
Import Qpq Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QaSy QaEZ QtE QwD Qcm QfC Qf1 QbO Qbjz Qbli Q0k.
Import Qc4 QbM QiI QdJ QdU QlC Qrg Qck QM2 QGl Qmb QJ QaN Qac Qd4 QaJ QQ QG QN QT Qaf Qab Qae Qdc Qby QdT QaS Qp5 QjW QLh.
Import Qa9 Qbb QbI QaO QaG QjO Qg6.
Import QaM7 QaOh QaGk Qapv QaeJ QOa QafC.
Import Q9R.
Import Qb7.
Import Qmu QhW Qar Qad QaQv Qbg6 QbiR.
Import QaIU Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo Qap3 Qapi QRL QaFt Qec QET Qbu7 Qbu8.
Import QaQb QbgY.
Import Qajy QbdV Qbfd QaSO Qbfe QbiQ.
Import QiK QbgX QvY Qatp Qb2 Qej QhO Qcg QbJ Qaq QZ Qan Qdj Qcs Qlj ProtectedGlobal Q5D QiO QhV.
Import Qavn QatM QaFj QajY QaIT.
Import Qa3 QakK QtG Q3X QrZ.
Import QX6 QWj QEm Qvq Qk1 Qwq QUZ Qlz Qbkt QazT.
Import QbsK.
Import Qaw QcL Qai QjC Qau QeP QaM Qtr QNy QaKb Qbda Qei Qblh Qa5k Qbc9 Qbra QkF QaGu QaD6 QtX Qagh QaI.
Import Qbah Qbai Qa2l Qbg7 Qbqk QbiS QbdW.
Import Qah Qa2o Qa0A Qaud Qa4R Qbqm.


Import QbcI Qbx4 QbBu Qav0 QvI QbEM.
Import Qag5 Qaig QbtQ QtE Qar QaG QpJ Qay3 Qk2 QaS QKS Qaz2 Qby3 Qbwe Qg6 QaD6 QapX Qbm5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition table_limit:=4194301.
Example table_limit_checked:YFm 20=table_limit.
Proof. vm_compute;reflexivity. Qed.
Lemma capacity_mono stride:20<=stride ->YFm stride<=table_limit.
Proof.
intros W;rewrite <-table_limit_checked;unfold YFm.
apply N.sub_le_mono_r,N.div_le_compat_l;lia.
Qed.
 
Import Qra Qdk.
Definition YbI0:N:=2097150.
Lemma instance_limit {F}(s:state 64 F)hp r:mapped s ->Ybb s hp r ->
exists pos,Yaj s(Yv r)24 pos /\w2n pos<=YbI0.
Proof.
intros M R.
destruct R as(_ & Key & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & _ & _ & Bal & Bound & _).
pose proof(YbJc _ _ _ _ _ _ _ _ _ M Lay)as(Cap & _).
pose proof(proj1(proj2(proj2(proj2(proj2 Lay)))))as Wide.
assert(W:20<=table_stride r).
{ unfold YkQ in Key;lia. }
pose proof(capacity_mono(table_stride r)W)as Width.
exists pos;split;[apply Lay|].
unfold YsZ in Bal;unfold YbI0,table_limit in *.
destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z|];lia.
Qed.
Lemma instance_room {F}(s:state 64 F)hp r:Ybb s hp r ->w2n(Yv r)+88<=w2n hp.
Proof. intros(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);unfold YcT in *;lia. Qed.

Section Replay.
Context {F:Type}.
 
Theorem replay_is_quiet(start en:state 64 F)cache upper bs storage ws lo hi:
mapped start ->base_addr start=n2w 2701131776 ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ygw start ->
reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->
Ya en(strlit "out")upper ->YMy en(strlit "out")32(w2n upper) ->w2n upper+32<=w2n cache ->Y0J start en upper ws lo hi bs storage ->
YeVc en upper hi.
Proof.
intros M B Constants P Pw Sites En H Al Cap External Placed Gap(_ & Low & Sp & Hi & Older & Ws & Layout & Bs & BsFit & (top & row & Hp & Slot & Row & Size) & Sw & Ready & Width & Floor).
unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-.
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
intros q caller D E Path.
destruct(YdRJ start en fin caller cache upper bs row storage ws lo hi q res upper M B Constants P Pw En Whole H Al Cap Row Size Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor ltac:(lia)Sites Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws External Gap Placed D E Path)as(r & _ & _ & Q).
exact Q.
Qed.
End Replay.

Example YV7:keeps_key(strlit "bs")Ydm list_site=true /\keeps_key(strlit "ws")Ydm YaW=true /\
keeps_key(strlit "bs")Ydm YaW=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem root_counts_at_entry input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YbCe start(1+1) ->Ygw start ->
(forall b,reached QG.entry_call start YaW b ->YlA YaW b(YiJ start)YagU) ->
forall en,reached QG.entry_call start replay en ->1<=clock en ->YaoX replay en YbI0.
Proof.
intros D start Arch Pairs Frames en Re Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(YhG start M Base(YhK _(proj1 M)Pairs))as(U & P).
pose proof(path_mapped _ _ _ _ M Re)as Men.
 
destruct(YdPa start en(proj1 M)Re)as(e & site & caller & args & ls & rt & Block & At & Here & Enter & Een).
destruct(YdjV e caller site args(path_mapped _ _ _ _ M Block)At Here)as(b & sys & before0 & Beacon & Rs & Prefix0 & End0).
pose proof(Yn _ _ _ _ _ _ Block Beacon)as Rb.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
assert(L:lreach YaW b site caller)by exact(ProofBatch0064.Qawn.lreach_compose _ _ _ _ _ _(YEt _ _ _ _ _ Prefix0)End0).
destruct before_root_checked as(Mark1 & Mark2 & Checked & Phrase).
destruct(YBI list_mark(strlit "compute_state_root")YaW list_site b caller site args Mark1 L Here)as(y & PathY & Ly).
pose proof(YEt _ _ _ _ _ PathY)as Lb.
pose proof(Yn _ _ _ _ _ _ Rb(Yac _ _ _ _ Lb))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
assert(Alive:1<=clock caller).
{ destruct Enter as(vs & _ & _ & A);lia. }
assert(Tc:1+1<=clock caller)by(rewrite Een in Cut;change(1<=clock caller-1)in Cut;lia).
assert(Ty:1+1<=clock y)by(pose proof(YaH _ _ _ _(Yac _ _ _ _ Ly));lia).
 
destruct(YdAN input ctxt s0 k en D Re U P Frames)
as(ws & lo & hi & bs & storage & upper & cache & H & Al & Lim & Out & Placed & Gap & Layout).
pose proof Layout as(F1 & F2 & F3 & F4 & F5 & Ws & F7 & Bs & F9 & (hc & row & Hc & Slot72 & Row & Size) & Sw & Ready & Width & Floor).
assert(hc=cache)by(unfold Yo in Hc,H;rewrite Hc in H;injection H as X;exact X);subst hc.
destruct location_keys_checked as(_ & _ & CBs & _).
assert(BsY:FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs)).
{ rewrite <-Bs,Een;change(FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals caller)(strlit "bs"));symmetry.
exact(proj2(Yam _ _ CBs _ _ _ _(proj1 My)(proj1 YV7)(Yac _ _ _ _ Ly))). }
 
assert(WsBs:w2n ws+8<=w2n bs).
{ destruct(Ybxq input ctxt s0 k b sys 0 D U P Rb Rs ltac:(lia))as(w0 & b0 & lo0 & hi0 & Ws0 & Bs0 & Room & _).
assert(E1:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals b)(strlit "ws")).
{ rewrite Een;exact(proj2(Yam _ _ Qbqm.witness_name_kept_here _ _ _ _(proj1 Mb)(proj1(proj2 YV7))(Yac _ _ _ _ L))). }
assert(E2:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals b)(strlit "bs")).
{ rewrite Een;exact(proj2(Yam _ _ CBs _ _ _ _(proj1 Mb)(proj2(proj2 YV7))(Yac _ _ _ _ L))). }
rewrite Ws,Ws0 in E1;injection E1 as ->;rewrite Bs,Bs0 in E2;injection E2 as ->;lia. }
 
destruct(YBI YaRo(strlit "compute_state_root")list_site YbN8 y caller site args Mark2 Ly Here)as(before & Path & End).
pose proof(Yn _ _ _ _ _ _ Ry(Yac _ _ _ _(YEt _ _ _ _ _ Path)))as Rbefore.
pose proof(path_mapped _ _ _ _ M Rbefore)as Mbefore.
assert(Entered:exists ll lt,QJ.entry_call y(strlit "build_block_access_list_rlp")[]listbody ll lt).
{ destruct YdEf as(kk & sh & q & Es & _).
destruct(QazT.lreach_first _ _ _ _ Ly)as[(E & _)|(r & u & Step & _)].
- rewrite E,Es in Here;destruct Here as(Bad & _);discriminate Bad.
- rewrite Es in Step;inversion Step as[| | | | | | |k1 s1 f1 a1 q1 st1 bd ll lt v1 u1 Enter1 _ _ _];subst.
exists ll,lt.
pose proof(Qaud.Y1v y _[]bd ll lt listbody My Enter1 ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
exact Enter1. }
destruct Entered as(ll & lt & Eq0).
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ry YcWh Eq0)as Rl.
destruct(Arch y[]ll lt bs Rl Eq0 Ty BsY)as(bo & arr & pl & rows & n & cell & Cat & Room & Reads).
pose proof Cat as(_ & (idx & hj & key & log & owner & tab & Hj & _ & Jy & _ & _ & _ & LogBo & BoArr & _) & _).
set(low:=n2w(w2n log+YH):word 64).
assert(Lw:w2n low=w2n log+YH)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Ydf2 y bs bo arr pl rows n cell log low Reads Cat Room Jy Lw)as Band.
destruct(Yhgx y bs bo arr pl rows n cell log low Reads Cat Room Jy Lw)as(hp & st & ac & Hy & Ty0 & Rst & Rac).
set(J:=spared y bs low arr)in *.
set(P0:=fun s:S=>Ya8S s hp bs st ac J).
assert(Frame:forall s t:S,Yl t=Yl s ->P0 s ->P0 t)by(intros s t E;exact(YgYH s t hp bs st ac J E)).
assert(Calls:YlA list_site y P0 YbbG).
{ intros q u f xs body ls1 rt1 Lq Hq Allowed Eq z r Body Own.
unfold YbbG in Allowed;apply Bool.orb_true_iff in Allowed as[G|G];apply bool_decide_spec in G;subst f.
- destruct(YeFP y q u xs Lq Hq)as(-> & -> & ->).
assert(Own1:P0 y)by exact(Frame(Yl y)y eq_refl Own).
apply(Frame z(Yl z)eq_refl).
pose proof(Qaud.Y1v y _[]body ls1 rt1 listbody My Eq ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ry Hq Eq)as Rl1.
exact(Yhgw start y z ls1 r bo arr pl rows n bs cell low hp st ac M Base Rl1 Body Cat Band Hy Rst Rac Own1).
- exact(YaTE list_site y P0 _ q u _ xs body ls1 rt1(proj1 My)
(Yczv list_site y P0 8(proj1 My))Lq Hq validation_preserves_block_state Eq z r Body Own). }
assert(Before:P0 before).
{ apply(Frame(Yl before)before eq_refl).
refine(Yaj4 list_site y P0(fun _=>false)YaRo YbbG _ _ _ _(proj1 My)_ Calls Path Checked(lr0 _ _)_).
- intros p No;discriminate No.
- exact(Frame y(Yl y)eq_refl Ty0). }
rewrite Phrase in End.
destruct(Yc5r before caller site args replay ls rt Mbefore End Here Enter)
as(upper0 & Hp & _ & Out0 & Heap & Mem & Dom & Byte & Glob & Grow & Cap).
rewrite <-Een in Out0,Heap,Mem,Dom,Byte,Glob.
unfold Ya in Out0,Out;rewrite Out in Out0;injection Out0 as <-.
pose proof Before as((h1 & Hh1 & Lh1 & Lim1) & _).
assert(h1=upper)by(unfold Yo in Hp;rewrite Hh1 in Hp;injection Hp as X;exact X);subst h1.
assert(NotHeap:strlit "bs"<>strlit "heap_ptr")by discriminate.
assert(Ten:Ya8S en hp bs st ac J).
{ refine(YdTD before en hp bs st ac J J Dom Byte _(Glob(strlit "bs")NotHeap)_ _ _ _ Before).
- exists(Yaa upper(n2w 32));split;[exact Heap|specialize(Grow Lim1);lia].
- intros;now rewrite Mem.
- intros ? ? ? _ _;now rewrite Mem.
- intros ? ? ? _ _;now rewrite Mem.
- intros x Jx;split;[intros ? ? ? _ _;now rewrite Mem|exact Jx]. }
destruct Ten as(_ & _ & Bs88 & Ss & Sa & Os & Oa & Rds & Rda & Values).
assert(Same:Yv st=Yv storage).
{ destruct Ss as(_ & A),Sw as(_ & B0);unfold Yj in A,B0;rewrite A in B0;injection B0 as X;exact X. }
rewrite Same in Values.
assert(Counted:forall r,w2n bs+80<=w2n(Yv r) ->Ybb en hp r ->YbpN en upper hi YbI0(Yv r)).
{ intros r Above Rr;split;[lia|split;[pose proof(instance_room en hp r Rr);lia|exact(instance_limit en hp r Men Rr)]]. }
refine(YgYo en cache upper hi row storage bs(Yv ac)YbI0 Men H Al Lim(proj1 Row)Bs Slot72 F9 ltac:(lia)Sw Ready Sa
(replay_is_quiet start en cache upper bs storage ws lo hi M Base(YZB input ctxt s0 k D)U P Pairs Re H Al Lim Out Placed Gap Layout)Floor _ _ _).
- rewrite <-Same;exact(Counted st Os Rds).
- exact(Counted ac Oa Rda).
- refine(YdBE en _ _ _ _ Values);intros v(x & <- & Above & Rx & _);exact(Counted x Above Rx).
Qed.
End QcAZ.

Module QdXj.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QcR0 Qco2.
Import QSz QRR QhM Qml QLz.
Import QRX.
Import QdXi.
Import Qh4 Q8C QcR2 QdgR.
Import Qa0K QbVK QcoM QcRu.


















Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.


Local Abbreviation replay:=(Yh guestFn_compute_state_root).




Import Qau QdC QcB QhM QcAG QdgS.

Theorem YicK:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall en,reached QG.entry_call start replay en ->1<=clock en ->YaoX replay en QcAZ.YbI0).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ YbWP YaIa)))).
intros input ctxt s0 k(D & (_ & Sites & _) & Arch & (_ & _ & _ & _ & Frames & _)).
exact(QcAZ.root_counts_at_entry input ctxt s0 k D Arch Sites Frames).
Qed.



Definition sharper:=(strlit "htab_set",Qbyc.YbPQ)::(strlit "mpt_set",Qb7E.set_price)::cached.
Lemma Ylbf:Y0V sharper.
Proof.
refine(YMY _ _ _ _ _ _ _ Qbvw.set_declared _).
2:{ unfold Yjj,covered_starts;intros;apply Yfu,Qbyc.YbyW. }
refine(YMY _ _ _ _ _ _ cached_prices_ok _ Qb7E.sharp_set).
vm_compute;reflexivity.
Qed.

Definition Yf13:=QcRZ.from_base.
Definition state_at n:=low_root_calc n QcAZ.YbI0 rate root_paid(over sharper)Yf13.
Definition Ybzx:N:=Eval vm_compute in match state_at 0 with Some k=>k|None=>0 end.
Print Ybzx.
Eval vm_compute in rate.
Definition Ye8v n:bool:=match state_at n with Some k=>k=?Ybzx+rate*n|None=>false end.
Lemma YhGX:dead_cost replay<=Ybzx.
Proof. vm_compute;discriminate. Qed.
Example sizes:List.forallb(fun i=>Ye8v(N.of_nat i*1048576)) (List.seq 0 257)=true.
Proof. vm_compute;reflexivity. Qed.
End QdXj.

Module QdXk.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QHX Qa0K QbvA QbFf QcoY QeS Qb3 Qaa QJ Qae.
Theorem ridge_budget {F} root(start:state 64 F)limit b:(forall s,reached root start ridge s->blocks s<=limit)->Ycj root start YkH b ->
let g:=fst YbaD in let c:=YI(While g YkH)in
Ycj root start(While g YkH) (c+(c+b)*(1+limit)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+blocks st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(YnI YI g YkH(fun st k=>mapped st /\ reached root start(While g YkH)st /\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start YkH(dec_clock st))by
(eapply reached_child;[exact At|eapply while_body_run;eassumption || lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YFQ YkH eq_refl _ _ B).

- exists(rank u);split;[|split;[exact(YP _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YezP(dec_clock st)u Map B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;pose proof(Limit s Reached);lia.
Qed.
End QdXk.

Module QcA0.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qb8e QCs.
Import QLa QdXk QbFf QbvA.
Section VariableRoom.
Variable limit:N.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YI(While g body)+row)*(1+limit)).
Definition ridge_work(update digest:N):=(127+4*(1+limit))+(1+limit)*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Yaep update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra Ylp Yto YCC option_map].
f_equal;repeat match goal with |-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;
unfold ridge_work;nia.
Qed.

Lemma ridge_loop {F} root(start:state 64 F)b:
(forall s,reached root start ridge s->blocks s<=limit)->Ycj root start YkH b ->
reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as <-;exact(ridge_budget root start limit b Lim Row).
Qed.
Local Opaque YkH Yaep ridge_extra YbRV guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest:
(forall s,reached root start ridge s->blocks s<=limit)->
Ycj root start(Yh guestFn_mpt_set)update ->
Ycj root start(Yh guestFn_mpt_root)digest ->
Ycj root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(YdXK _ _ _ _ U R)as Env.
apply(Y6m root start(ridge_extra(340+update))(Yaep update digest)Env);
[apply ridge_loop;[exact Lim|];exact(YSo root start _ _ Env YkH _(YVN _) (YdXL update digest))|exact(ridge_reflects update digest)].
Qed.


End VariableRoom.
End QcA0.

Module QbVO.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QfC QpR Qlb QcI Qdg Qax QbFf.
Fixpoint rest_after(n:nat)(p:prog 64):prog 64:=match n,p with
|Datatypes.S j,Seq _ q=>rest_after j q
|_,_=>p end.
Definition YO8:=rest_after 5%nat Ygg.
Example tail_checks:
YjK[]YO8=true /\ YhO YO8=true /\
excludes_site YlV YC7 YO8=true /\
forallb(YaE Ye2j writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylwj {F}(s t:state 64 F)low:code s=Yi ->
YjF(Ykk low)s ->
reached YO8 s ridge t -> YjF(Ykk low)t.
Proof.
intros C Floor Path;destruct tail_checks as(Marks & Pure & NoMem & Table).
destruct output_floor_checks as(_ & Closed & _).
refine(Ym0 YO8 s low C _ Ye2j Table Marks Pure Floor _ _ Path eq_refl).
intros p st args Site Here;pose proof(YaT _ _ Closed _ _ _ _ C NoMem Site)as Absent.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
Import QeS QbvA Qa0K Qh4 QiJ QcA0.
Theorem tail_blocks {F}(s t:state 64 F):mapped s ->has_heap s ->
reached YO8 s ridge t ->blocks t<=(room s+6)/8.
Proof.
intros M(l & h & P & _ & Hi)At.
destruct(Ylwj s t(w2n h) (proj1 M) (ex_intro _ h(conj P(conj(N.le_refl _)Hi)))At)as(g & Q & Low & High).
rewrite(YD9 s h P Hi).
unfold blocks,lift,YwO;rewrite Q;cbn[ValWord].
rewrite(proj2(N.leb_le(w2n g)(w2n Yy))High).
destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n g));[lia|].
apply N.Div0.div_le_mono;lia.
Qed.
Theorem Ylwq {F}(s:state 64 F)update digest:mapped s ->has_heap s ->
Ycj YO8 s(Yh guestFn_mpt_set)update ->
Ycj YO8 s(Yh guestFn_mpt_root)digest ->
Ycj YO8 s(Yh guestFn_build_mpt_indexed) (ridge_work((room s+6)/8)update digest).
Proof.
intros M H;apply ridge_trie_budget;intros t;exact(tail_blocks s t M H).
Qed.
End QbVO.

Module QdXl.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QfC QpR Qlb QcI Qdg Qax QbFf.
Import QbVO QcAG QvI.
Example tail_checks:
YjK[]YO8=true /\ YhO YO8=true /\
excludes_site YlV YC7 YO8=true /\
forallb(YaE Yef9 writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlvR {F}(s t:state 64 F)low:code s=Yi ->
YjF(Ykk low)s ->
reached YO8 s YXb t -> YjF(Ykk low)t.
Proof.
intros C Floor Path;destruct tail_checks as(Marks & Pure & NoMem & Table).
destruct output_floor_checks as(_ & Closed & _).
refine(Ym0 YO8 s low C _ Yef9 Table Marks Pure Floor _ _ Path eq_refl).
intros p st args Site Here;pose proof(YaT _ _ Closed _ _ _ _ C NoMem Site)as Absent.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
Import QeS QbvA Qa0K Qh4 QiJ QcA0.
Theorem tail_blocks {F}(s t:state 64 F):mapped s ->has_heap s ->
reached YO8 s YXb t ->room t<=room s.
Proof.
intros M(l & h & P & _ & Hi)At.
destruct(YlvR s t(w2n h) (proj1 M) (ex_intro _ h(conj P(conj(N.le_refl _)Hi)))At)as(g & Q & Low & High).
rewrite(YD9 s h P Hi),(YD9 t g Q High);lia.
Qed.
End QdXl.

Module Qb7I.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QcR0 Qco2.
Import QSz QRR QhM Qml QLz.
Import QRX.
Import QczG.
Import Qh4 Q8C QcR2 QdgR.
Import Qa0K QbVK QcoM QcRu.


















Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.


Local Abbreviation replay:=(Yh guestFn_compute_state_root).




Import Qau QdC QcB QhM QcAG QdgS.
Import QdXj QbVO QiJ.

Definition bucket x:=(N.min(x+depth+100) (251658241+depth))/1048576+1.
Definition space x:=bucket x*1048576.
Lemma YkBn n:Ye8v n=true ->state_at n=Some(Ybzx+rate*n).
Proof. unfold Ye8v;generalize(state_at n) (Ybzx+rate*n);intros[k|]v H;[apply N.eqb_eq in H;now subst|discriminate]. Qed.
Lemma Ylke x:state_at(space x)=Some(Ybzx+rate*space x).
Proof.
assert(L:bucket x<=256).
{ unfold bucket;pose proof(N.Div0.div_le_mono _ _ 1048576(N.le_min_r(x+depth+100)(251658241+depth)))as A.
change((251658241+depth)/1048576)with 241 in A;lia. }
pose proof sizes as S;rewrite List.forallb_forall in S.
specialize(S(N.to_nat(bucket x))ltac:(apply List.in_seq;lia));rewrite N2Nat.id in S.
exact(YkBn _ S).
Qed.
Definition Yc67:N:=38000000000000.
Definition root_base:=Ybzx+Yc67*(depth+100+1048576).
Definition Yb9J s:=root_base+Yc67*(QiJ.room(s:state 64 HostMemory.HostMemory)).
Lemma YhPA x:N.min(x+depth+100) (251658241+depth)<=space x<=x+depth+100+1048576.
Proof.
unfold space,bucket;pose proof(N.div_mod(N.min(x+depth+100) (251658241+depth))1048576 ltac:(discriminate)).
pose proof(N.mod_lt(N.min(x+depth+100) (251658241+depth))1048576 ltac:(discriminate));lia.
Qed.
Lemma rate_covers:witness_rate<=rate.
Proof. vm_compute;discriminate. Qed.
Local Opaque low_root_calc rate root_paid over Yf13 Ybzx sharper.
Theorem state_root_low:covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YO8 s -> mapped s ->has_heap s -> Ycj YO8 s replay(Yb9J s)).
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh) (YaI _ _ YicK(YaI _ _ Ylbf(YaI _ _(funded_mpt _ rate_covers)root_heap_paid))))).
intros input ctxt s0 k((D&Facts) & Counts & Env & Fund & Rootp)s Site Ms H en r t j At0 M E Good Work.
pose proof(Yn _ _ _ _ _ _ Site At0)as At.
set(x:=QiJ.room s);destruct(YhPA x)as[Lo Hi].
assert(Price:Ybzx+rate*space x<=Yb9J s)by(unfold Yb9J,root_base;change rate with Yc67;unfold Yc67,x in *;lia).
refine(N.le_trans _ _ _ _ Price).
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ybn in Work;exact(N.le_trans _ _ _(YaNp _ _ en j Z Work)(N.le_trans _ _ _ YhGX(N.le_add_r _ _))).
- refine(funded_root_paid replay en QcAZ.YbI0 rate root_paid(space x) (over sharper)_(Counts en At _)_ _ _ _ _ _ _(Ylke x)en r t j(reached_root _ _)M E Good Work).
+ reflexivity.
+ lia.
+ intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+ vm_compute;reflexivity.
+ vm_compute;reflexivity.
+ intros s1 As;exact(Rootp s1(Yn _ _ _ _ _ _ At As)).
+ intros s1 As M1;exact(shifted _ _ _ _(Fund s1(Yn _ _ _ _ _ _ At As)M1)).
+ intros s1 As;refine(N.le_trans _ _ _ _ Lo);apply N.min_glb.
{ pose proof(QdXl.tail_blocks s s1 Ms H(Yn _ _ _ _ _ _ At0 As))as Bound.
unfold Qa0K.room,lift,x,QiJ.room in *;destruct(N.ltb _ _);lia. }
apply YfzU.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M0 & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M0 B(YhK _(proj1 M0)Sites))as(Un & P).
exact(YfzP _ s1 0 M0 B Un P(N.le_0_l _) (Yn _ _ _ _ _ _ At As)).
Qed.
End Qb7I.

Module QdXm.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.

Import QaWF Qbn8 QaTp QaEN QazQ QaKp.


Import Qaww QaYc QasQ Qbmn Qav.


Import Qbal Qex.
Import QbVc Qb3 Qiu QaP Qd3 Qdf Qay QaH.
Local Abbreviation row:=Qavt.bloom_log_row.
Local Abbreviation rows:=Qavt.bloom_rows.

Import QcdX QM9 Qdx QoY Qyy QNp QaBN Qbvd Qi2.
Definition clear_bloom:=YEx(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match Yh guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@Ycm F YI clear_bloom 1000000.
Proof.
refine(Yta F Yayy 4 _[]_(YcaQ F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold Yayy,clear_bloom,YEx,loc;open_step;gwalk;try solve[settle|few_bytes].
all:Y3I;unfold after in *;lia.
Qed.
Lemma bloom_return F:@Ycm F YI(panLang.Return(Const(n2w 0)))2.
Proof.
refine(Yta F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Import QaEN.
Lemma count_by_budget {F}(s:state 64 F)logs:
64*YmO s logs<=receipt_budget s logs.
Proof.
unfold receipt_budget,YNa.
generalize(Yn6 s logs)as d;intro d.
generalize(YmO s logs)as n;intro n.
rewrite <-(N2Nat.id n)at 1.
induction(N.to_nat n)as[|i IH].
- cbn;lia.
- rewrite Nat2N.inj_succ;cbn[row_prefix];unfold Yayc;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:
YP7 s hp out st pad front ->Ya s(strlit "logs")logs ->YCP s logs(YrF front out) ->
receipt_budget s logs<=w2n Yy ->
Qdx.YbV s(Yh guestFn_logs_bloom)56000000000000000000.
Proof.
intros Setup Logs Data Budget;pose proof Setup as(M & O & H & S & Hi & Cap & Fit).
set(cost:=56000000000000000000-2000000).
assert(Q:Qdx.YbV s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yze;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YNX s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L & G & Keep).
assert(Mu:mapped u)by exact(YP _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Preserve:forall a,YrF front out a ->memory u a=memory s a).
{ intros a(_ & [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
destruct(YZM s u _ _ Data Preserve)as(Layout & Same).
pose proof(count_by_budget u logs)as Count;rewrite Same in Count;change(w2n Yy)with 2952790016 in Budget.
apply YVM;intros n Nv p Pv i[= <-].
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc u _ _(n2w 8)Lu)(QbA.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc d _ _(n2w 0)Ld)(QbA.loaded_word _ _)Pv)as PE.
change(p=ValWord(Yn6 u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(Yn6 u logs))d)).
assert(Init:row_inv head hp out st pad front logs(YmO u logs)(YmO u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:YbY u st pad front)by(unfold YbY;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold YmO;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yze rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI rows)with 4 in B;pose proof(proj1(proj1(proj2(proj2 Layout))))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YP _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdXm.

Module QcR3.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.

Import QaWF Qbn8 QaTp QaEN QazQ QaKp.


Import Qaww QaYc QasQ Qbmn Qav.


Import Qa3 QJ Qat QaU9 QaWF.

Import QbVb QdXm Qbal Qdx.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->
Qdx.YbV(set_locals ls(dec_clock en))p 56000000000000000000.
Import QaEN.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad front ->
w2n buf<=w2n hp ->Ya s(strlit "logs")logs ->YCP s logs(YrF front buf) ->
receipt_budget s logs<=w2n Yy ->
lreach(Ycx3 g yes no)s Yad0 en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data Budget R.
destruct(Ycra s en(strlit "bloom")(Const(n2w 256))_ 256 hp M H Fit ltac:(vm_compute;reflexivity)eq_refl R)
as(b & Mb & L & Mem & Hb & Room & Top & Body & G).
pose proof(YedQ _ _ _ _ _ Body)as ->.
assert(Ob:Ya en(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:Ya en(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:YbY en st pad front)by(unfold YbY in *;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh(vs & Args & Look & _).
cbn[OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
match goal with |- Qdx.YbV ?e _ _=>set(entry:=e)end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yy<=heapEnd)by(vm_compute;discriminate || reflexivity).
refine(priced_bloom entry _ hp st pad front logs(conj Mb(conj O(conj Hb(conj Layout(conj Top(conj(N.le_trans _ _ _ Fit Cap)Room))))))B _ _).
all: destruct(YZM s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D & C & Bounds & Cells) & Same).
2: rewrite Same;exact Budget.
assert(Shift:forall a,YrF front buf a ->YrF front hp a).
{ intros a(Hi & Free);split;[exact Hi|unfold Y1o in *;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P & A & Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QcR3.

Module QdXn.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.
Import QaWF QaD4 Qbq0.

Import Qaww QbCA QazQ QaEN QaKp.
Import QbLl QbVb QcR3 Qa3.

Theorem lexical_fields {F}(s t:state 64 F)buf hp st pad front guard g yes no logs:
mapped s ->Yo s hp ->w2n buf<=w2n hp<=w2n Yy ->YbY s st pad front ->
Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->
Ya s(strlit "logs")logs ->YCP s logs(YrF front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
lreach(receipt_fields guard g yes no)s Yad0 t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yy+256<=heapEnd /\heapEnd+256<dimword 64)by(vm_compute;split;discriminate || reflexivity).
set(p:=(buf+n2w 10)%w)in *;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Qd9.lreach_seq _ _ _ _ _ Run)as[(Bad & _)|[Bad|(u & Status & Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(Qd9.lreach_seq _ _ _ _ _ Tail)as[(Bad & _)|[Bad|(v & Advance & Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(YdZg s u guard p P Status)as(L & G & W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YaqC "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in *.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(Qd9.lreach_seq _ _ _ _ _ Tail2)as[(Bad & _)|[Bad|(x & Word & Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(Qd9.lreach_seq _ _ _ _ _ Tail3)as[(Bad & _)|[Bad|(y & Inc & Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(YXq(loc "cumulative_gas"),v)=(None,y))by(exact(YcU2 _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YP _ _ _ _ Status M).
destruct(YbmM v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n & Size & Py & Gy & Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybl(strlit "start")(YXq(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yo y hp)by(unfold Yo;rewrite Gy';exact H).
assert(Layout:YbY y st pad front)by(unfold YbY;rewrite Gy';exact S).
assert(Lv:Ya v(strlit "logs")logs)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:Ya y(strlit "logs")logs)by(unfold Ya;rewrite(Ybl(strlit "logs")(YXq(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,YrF front buf a ->memory y a=memory s a).
{ intros a(_&Free);unfold Y1o in Free;rewrite Area by lia;apply W;lia. }
destruct(YZM s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs(YP _ _ _ _ Both Mv)Hy(proj2 Room)Layout(proj1 Room)Ly DataY ltac:(rewrite Eq;lia)Scope).
Qed.
End QdXn.

Module QdXo.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.
Import QaWF QaD4 Qbq0.
Import QbCA Qbe QqR.

Import QRH QbLl QazQ QaEN Qaww QaKp.

Import QbVb QcR3 QdXn Qa3 QJ.

Theorem receipt_reached_bloom {F}(s t:state 64 F)hp st pad front logs:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad front ->
Ya s(strlit "logs")logs ->YCP s logs(YrF front hp) ->
lreach(Yh guestFn_encode_receipt)s Yad0 t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(Qd9.Ynb _ _ _ _ _ _ _ _ Run)as[(Bad & _)|(pc & ls & sh & val & mid & (vs & Args & Look & _) & Bound & _ & Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(YP _ _ _ _ Bound M).
assert(Hb:Yo b hp)by(unfold Yo;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YZM s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(YcrN entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YasU=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YasU;cbn[eval OPT_MMAP loc];rewrite B;rewrite <-word_add_n2w;reflexivity. }
destruct(Ycra b t(strlit "buf")YasU _(receipt_budget s logs+400)hp Mb Hb Fit Small Sz Alloc)as(c & Mc & Lc & Mcb & Hc & Room & Top & Body & Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:YbY c st pad front)by(unfold YbY in *;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad & _)|(start & Read & Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybc _ _ _ _ Buf)in Read;injection Read as <-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in *.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad & _)|(p & Read & Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybc _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as <-.
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad & _)|(w & _ & Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in * end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(YbhE "succeeded")(YbhE "tx_type")YcEv YcvL)head Yad0 t)in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,YrF front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(YZM s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields).
Qed.
End QdXo.

Module QdgT.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qdl Qbc Qaf.
Import Qax QcG Qct Qpw Qcu QpR QcA QbO Qd8 QcI ProtectedGlobal QaN Qdg Qlb QfC QarF.
Import QCv QRH QMN Qjr Qah QbY Qan QPQ Qiw QaL.

Import Qzn QaCf Qbkh Qaww QazQ.

Import QbiJ QcPJ QdXo QcR3.
Theorem receipt_bloom_bound {F}(s en:state 64 F)out:
mapped s ->YjF(Ykk(w2n out+96))s ->YaxP s out ->
reached YbZ s(Yh guestFn_encode_receipt)en ->
Ybjp en ->
forall t,reached(Yh guestFn_encode_receipt)en(Yh guestFn_logs_bloom)t ->
Qdx.YbV t(Yh guestFn_logs_bloom)56000000000000000000.
Proof.
intros M Floor(Physical & Layout)At Inputs t Path.
destruct(YbGa s out M Floor en At)as(hp & H & Low & Hi).
pose proof(YaNG s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YedO en t(proj1 Me)Path)as(u & ls & rt & Lex & Ent & ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QdgT.

Module QdXp.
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
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp QaBN QGV.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y4P.

Import QE5 QDB.
Definition finish_steps(vs:list(panSem.v 64)):N:=match vs with[panSem.Val(Word d);panSem.Val(Word p)]=>800+Yjg(w2n(p-(d+n2w 9))%w)|_=>800 end.
Definition Ydvo(vs:list(panSem.v 64))(v:panSem.v 64):Prop:=
match vs,v with
|[panSem.Val(Word d);panSem.Val(Word p)],panSem.Val(Word x)=>
exists h:word 64,1<=w2n h /\w2n h<=9 /\ x=(h+(p-(d+n2w 9)))%w
|_,_=>False end.
Theorem finish_list_spec F:@spec_ok F(strlit "rlp_finish_list") (priced finish_steps Ydvo).
Proof.
eapply(body_ok F[(strlit "rlp_list_header_len",_);(strlit "memcpy",_);(strlit "rlp_encode_list_header",_)]20);[tables;[exact(Ybt3 F)|exact(YaaL F)|exact(Ybej F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];destruct vs as[|[[d]|?|? ?] [|[[p]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn[finish_steps]in Hx,Hr;unfold guestFn_rlp_finish_list;walk.
all:repeat match goal with H:_<=Yjg ?a|-_=>progress change a with(w2n(p-(d+n2w 9))%w)in H end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|cbn[Ydvo];eexists;split;[|split;[|reflexivity]];unfold YGV in *;lia]].

Qed.
Definition enc_table:specs:=[(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yr3(w2n n)|_=>0 end)YNy);(strlit "rlp_finish_list",priced finish_steps Ydvo)].
Lemma enc_table_ok F:@specs_ok F enc_table.
Proof. unfold enc_table;tables;[exact(YaGX F)|exact(finish_list_spec F)]. Qed.

Lemma pushed_end(d p h:word 64):
((d+(h+(p-(d+n2w 9))))+n2w 9)%w=(p+h)%w.
Proof.
rewrite(WORD_ADD_COMM d), <-!WORD_ADD_ASSOC,WORD_SUB_ADD,WORD_ADD_COMM. reflexivity.
Qed.
Lemma YiLR(d p h:word 64):
9<=w2n(d+n2w 9)%w /\ w2n(d+n2w 9)%w<=w2n p -> w2n p<=YcQ+100 ->1<=w2n h ->w2n h<=9 ->
w2n(d+(h+(p-(d+n2w 9))))%w+9=w2n p+w2n h.
Proof.
intros A B C D.
destruct(Yat4(d+(h+(p-(d+n2w 9))))%w(n2w 9))as[E|E];
rewrite pushed_end,sum_value, (Y1m 9)in E by(unfold wrap,YcQ in *;lia).
- lia.
- destruct(Yat4 d(n2w 9))as[L|L];rewrite(Y1m 9)in L by(unfold wrap;lia).
+ unfold YcQ,wrap in *;pose proof(Ymv(d+(h+(p-(d+n2w 9))))%w);unfold wrap in *;lia.
+ unfold YcQ,wrap in *;pose proof(Ymv(d+(h+(p-(d+n2w 9))))%w);unfold wrap in *;lia.
Qed.
End QdXp.

Module QcR4.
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
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp QaBN QGV.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y4P.

Import QE5 QDB.
Import QdXp.
Definition enc_price:N:=60000000000000.
Definition enc_state p n logs dst(a0:N) (l:env) (_:world)a:=exists i q,inside p(8*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord dst);(strlit "logs",ValWord logs)] /\a<=a0+10000*i+200*N.min(w2n(q+n2w 9)%w) (YcQ+200).
Definition topics_state p n lg d i q log r nt a(l:env) (_:world)b:=exists j t w,
l=[(strlit "j",ValWord j);(strlit "nt",ValWord nt);(strlit "t",ValWord t);
(strlit "tstart",ValWord r);(strlit "w",ValWord w);(strlit "r",ValWord r);
(strlit "log",ValWord log);(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);
(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord d);(strlit "logs",ValWord lg)] /\
w2n t<=YcQ+100 /\w2n r+9<=w2n t /\b+100*w2n r<=a+2000+100*w2n t.
Ltac enc_reduce:=cbn[vc turn panSem.ValWord ev evs word_of words_of op_word fresh Yic str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name entry_env Yh panLang.body
ZIP map List.map fst snd List.app rev List.rev YaF0 YaEl priced returns Ygt pcost ecost ecosts Pos.add Pos.succ Pos.add_carry];lazy[pcost ecost ecosts Pos.add Pos.succ Pos.add_carry].
Local Opaque goes.
Ltac decomp_cost:=repeat match goal with |- _ /\ _=>split| |- forall _,_=>intro end.
Lemma short_copy n:Yjg n<=1000000000000.
Proof. unfold Yjg,YjN;lia. Qed.
Lemma short_string n:Yr3 n<=1000000000000.
Proof. unfold Yr3,YjN;lia. Qed.
Lemma short_finish vs:finish_steps vs<=1100000000000.
Proof. unfold finish_steps;repeat match goal with |- context[match ?v with _=>_ end]=>destruct v end;try lia.
match goal with |- 800+Yjg ?n<=_=>pose proof(short_copy n);lia end.
Qed.
Ltac tail_pay Cost Small Rest Pay:=
unfold after,enc_price,YcQ in *;
repeat match goal with
| H:?c<=finish_steps ?vs|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_finish vs))as B;clear H
| H:?c<=Yr3 ?n|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_string n))as B;clear H
end;
repeat match goal with
| H:?c<=1100000000000 |- _=>revert H
| H:?c<=1000000000000 |- _=>revert H
end;
clear - Cost Small Rest Pay;intros;lia.
Theorem enc_work F:@Ycm F YI(Yh guestFn_encode_logs)enc_price.
Proof.
refine(Yta F enc_table 6 _[strlit "dst";strlit "logs"]_(enc_table_ok F)_).
intros vs w L;destruct vs as[|d[|lg[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=enc_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=enc_price).
assert(Hx:forall k,k<=enc_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=enc_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=enc_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct lg as[[lg]|?|? ?];destruct d as[[d]|?|? ?];unfold guestFn_encode_logs,enc_table;open_step;gwalk;try solve[apply Hx;unfold after,enc_price;lia].
generalize(YgV w(lg+n2w 0)%w) (YgV w(lg+n2w 8)%w);intros p n.
apply(YfE(enc_state p n lg d 100)).
{ exists 0,(d+n2w 9)%w;split;[left;reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u a(i & q & In & -> & Pay);reduce;pose proof(Y70 _ _ In)as Top;unfold YjN in Top.
assert(Rest:a<=46000000000000)by(unfold YcQ in *;lia).
split;[apply Hx;unfold after,enc_price;lia|split;intro G].
2:{ gwalk;apply Hx;unfold after,enc_price in *;
try match goal with H:?c<=finish_steps ?vs|-_=>pose proof(N.le_trans c _ _ H(short_finish vs));clear H end;lia. }
split;[apply Hx;unfold after,enc_price;lia|intro D].
pose proof(next_cell p i In D)as In'.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,Yr3,YjN in *;lia].
values.
match goal with |- goes ?T(Datatypes.S ?m) ?p ?l ?w ?a ?kx ?kb ?kn ?kr=>refine(YctJ T m p l w a kx kb kn kr eq_refl _)end.
match goal with |- context[Seq(While _ _) ?q] => set(tail:=q)end.
enc_reduce.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,Yr3,YjN in *;lia].
change(w2n(n2w 20:word 64))with 20 in *.
cbn[YNy]in H3.
destruct H3 as(L & _ & _ & Hi & Fit).
apply(YfE(topics_state p n lg d i q(YgV u(p+n2w i*n2w 8)%w) (q+n2w 9+w0)%w(YgV w' (YgV u(p+n2w i*n2w 8)%w+n2w 16)%w)a)).
{ exists(n2w 0),(q+n2w 9+w0+n2w 9)%w,w0;split;[reflexivity|split].
- rewrite sum_value;change(w2n(n2w 9:word 64))with 9;rewrite sum_value;unfold wrap,YcQ in *;lia.
- pose proof(Y1m 9 ltac:(unfold wrap;lia))as Nine.
pose proof(sum_value(q+n2w 9)%w w0 ltac:(unfold wrap,YcQ in *;lia))as Early.
pose proof(sum_value(q+n2w 9+w0)%w(n2w 9)ltac:(unfold wrap,YcQ in *;lia))as Later.
unfold after,Yr3 in *;lia. }
intros l v b(j & t & old & -> & Small & Grow & Cost);unfold turn;enc_reduce.
split;[apply Hx;unfold after,enc_price,YcQ in *;lia|split;intro Test].
- decomp_cost. all:try solve[apply Hx;unfold after,enc_price,YcQ,Yr3,YjN in *;lia].
destruct v0 as[[x]|?|? ?];cbn[YNy]in H6;try solve[tauto].
destruct H6 as(_ & _ & Lo & _ & Safe).
change(w2n(n2w 32:word 64))with 32 in *.
enc_reduce;split;[apply Hx;unfold after,YcQ,enc_price,Yr3 in *;lia|].
exists(j+n2w 1)%w,(t+x)%w,x;split;[reflexivity|].
rewrite sum_value by(unfold wrap,YcQ in *;lia).
split;unfold after,Yr3 in *;lia.
- unfold tail;enc_reduce.
repeat first[progress values|unknown|match goal with |- _ /\ _=>split| |- forall _,_=>intro end];
try exact I;
try solve[apply Hx;tail_pay Cost Small Rest Pay].
exists(i+1),(q+w3)%w;split;[exact In'|split;[rewrite word_add_n2w;reflexivity|]].
cbn[Ydvo]in H5,H11;destruct H5 as(h & A & B & Eq);destruct H11 as(g & C & Dg & Eg).
cbn[YNy]in H9;destruct H9 as(_ & _ & Data & _ & Room).
clear - Pay Fit Cost Grow Small H3 H8 H10 A B Eq C Dg Eg Data Room.
unfold YcQ in *.
pose proof(Y1m 9 ltac:(unfold wrap;lia))as Nine.
pose proof(sum_value(q+n2w 9)%w w0 ltac:(unfold wrap;lia))as E0.
pose proof(sum_value(q+n2w 9+w0)%w(n2w 9)ltac:(unfold wrap;lia))as E1.
assert(E2:w2n(q+n2w 9+w0+w1)%w+9=w2n t+w2n h).
{ rewrite Eq;apply YiLR;unfold YcQ;lia. }
pose proof(sum_value(q+n2w 9+w0+w1)%w w2 ltac:(unfold wrap;lia))as E3.
rewrite Eg,pushed_end,(sum_value _ g)by(unfold wrap;lia).
cbn[finish_steps panSem.ValWord]in H3,H10.
unfold Yjg in H3,H10.
rewrite sub_value in H3,H10 by lia.
unfold after,Yr3 in *;lia.
Qed.
End QcR4.

Module Qb09.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QGl QaH Qay QgF Qaw QcL Qct QalR QZZ Q2j Qa5 QL1 QYt QaZ QbB QalD Qadi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qmb QL8 QWl QKz QSi QbX Qem Qbs Q49 Qc2 QLu QYs QYW QfT QcT Qda Qi5 Qc0 QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap Q0d Qo8 QEM Qre Qi9 QdE Qft QDD QZ0 QtO Qb7 Qt6 QmI Qrg Qc1 QvC QdD QjX QsX QPD Qly Qa9 QaI Qa4 Q1t QkM QeK QjN Qwk QiK QVK Qxi QCA QaB Qtr Q92 Qw8 Qe4 QqT QlL Qaav Qk1 Qvq QbM Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qg6 Qht QuY Qus Qnw QpZ Q9u QT6 QSx QbR Qxb Qlz QET QbH Qaax Qb2 QfG QEd QCm Qwq QzP Qr6 QTP QaaC QM7 Qo4 QUG QQa QRA QaDF Qa8d Q9d QaZT Qa6K Qti Qo2 Qa8c QaOA Qat Qcv QaL QbL QaF QgV Qfw QdF Qc7 Qbd QaJ Qbl QcG QkH Qg0 QbG Qg7 QfO Qcg QeZ QMl Qana QaP QlA QjZ Qjm Qfs Qci Qbu Qbe Qyb Qd1 Qbr Qbw QbU Qam QiH QarF QxU QJa QrA QaNu Qa4B QPQ Ql7 Qaw1 Qqh QAG Qa8m QOl QaS2 QfB Qak QMN QaCf QaWX QaUu Qaq7 Qayk Qei Qs1 QbK ProtectedGlobal QaG4 Qzn Qbv QCV Qa9r QaNi QrJ Q23 QDI Q2m Qlh QiW Qlf QZb Qarn Qa36 QaYd QmF QbW Qcb QdL Q8h QcH QjB Qh0 Q9F QvN Q9t Qcp QY Qah QSM Qan QaK QbZ Qsk Qn5 QTy Qab QlC Qcn QKX QKO Qaq Qad Qvr Qdj Qcs QSZ Q0y QeW Qb4 Qba Qbk Qiw Qmv Q5D QhV QiO Qlj Qez Qav Qabu Qabl QcX Qos QeR QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qgr Qae Qnu Q9H Qag Qig QDP Qac QYI Qbx Qbz Qbi QLK Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Q6S QbY QaW Qapw Qkg Qai5 QfR Qh5 Q0h QaR Qi4 QrX QtB Qf3 Qk2 QauJ QgK QdY Qeu QlV Q4I Qajl QavD Qad9 Qavo Qawf.
Import QgA.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QaM Qao Qch QaU Qax QaC QAc Qa8 QbJ QjH Qdb Qdy Qbt Qdg QcI QCv QbiJ QaG QaN Qcx Qwr QCB Q7y.
Import Qaf Qdv QeM Qag3 Qde QQw.
Import Basic HostMemory.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QD0 QJV QhM QkJ QC8.
Import Qbhc QbiU.
Import QdgT QcR4 QcnG QaPE QnC QuR QJ9 Qb6 Qml QLl Qam.
Import Qch Qax Qbk QaU Qao Qaa QjH Qa8 QAc Qbu Qbak.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Definition receipt_price:N:=Eval vm_compute in match Yl0(Yh7 receipt_table)2 enc with Some n=>n|None=>0 end.
Lemma receipt_computed:Yl0(Yh7 receipt_table)2 enc=Some receipt_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en(Yh guestFn_logs_bloom)t ->Qdx.YbV t(Yh guestFn_logs_bloom)56000000000000000000) ->
Ycj enc en enc receipt_price.
Proof.
intro Bloom;refine(YQU enc en _ 2(YIu enc en receipt_table _)enc _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in *.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
apply Yfu,enc_work.
Qed.
 
Definition enc_name(f:funname):=bool_decide(f=strlit "encode_receipt").
Definition enc_header(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "bound" /\f=strlit "logs_encoded_bound")|_=>false end.
Definition enc_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>enc_name f|_=>false end.
Definition out_mark(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition calls_no_enc f:=negb(enc_name f).
Definition later_calls f:=Yxc f&&negb(enc_name f).
Lemma encoder_checks:
(forallb(YqF enc_header enc_name)(functions guestAst)=true /\forallb(YaE(YhI enc_header(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI enc_header(fun _=>false))(fun _=>true)QG.entry_call=true /\enc_header enc=true /\enc_header QG.entry_call=false) /\
(forallb(cut_entry out_mark enc_call calls_no_enc)(functions guestAst)=true /\Ye0 out_mark enc_call calls_no_enc QG.entry_call=true) /\
YeS out_mark QG.entry_call=[Yex] /\
(forallb(YaE enc_call later_calls)(functions guestAst)=true /\
forallb(fun p=>excludes_site enc_call later_calls p)(YeS YH8 QG.entry_call)=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem encoder_caller(start en:state 64 HostMemory.HostMemory):panSem.code start=Yi ->reached QG.entry_call start enc en ->
exists caller,reached QG.entry_call start Yex caller /\reached YbZ caller enc en.
Proof.
intros C At;destruct encoder_checks as((D & P & Top & Hit & Off) & (Closed & Init) & Only & Ex & Tail).
destruct(Ygb enc_header(fun _=>false)enc_name D P QG.entry_call start en enc C Top Off At Hit)
as(site & v & Path & _ & [Bad|(f & args & ls & rt & N & Here & En & E)]);[discriminate Bad|].
assert(Mk:enc_call site=true)by(destruct site;try contradiction;destruct Here as(-> & _);exact N).
assert(Bad:Ye0 out_mark enc_call calls_no_enc site=false).
{ pose proof N as N0;unfold enc_name in N0;apply bool_decide_spec in N0;subst f.
destruct site as[| | | | | | | | | | | |kind g xs|k sh g xs b| | | | | | |];try contradiction;destruct Here as(-> & _).
- destruct kind as[[dst[[tag[key h]]|]]|];reflexivity.
- reflexivity. }
destruct(Yft _ _ _ Closed QG.entry_call start site v C Init Bad Path)as(q & u & Cut & Ru & Way).
pose proof(Yc9 _ _ _ _ _ C Ru Cut)as In;rewrite Only in In;destruct In as[<-|[]].
exists u;split;[exact Ru|].
pose proof(YN _ _ C _ _ Ru)as Cu.
destruct(Ydlw YH8 _ _ _ _ Way)as[(site1 & R1 & K1)|(m & t & Mm & R1 & R2)].
- specialize(K1 f args Here);refine(reached_child _ _ _ _ _ _ R1 _);rewrite E;exact(Qh7.call_child _ _ _ _ _ _ _ K1 En).
- exfalso;pose proof(Yn _ _ _ _ _ _ Ru R1)as Rm.
pose proof(Yc9 _ _ _ _ _ C Rm Mm)as Im;rewrite forallb_forall in Tail;specialize(Tail m Im).
pose proof(YaT enc_call later_calls Ex _ _ _ _(YN _ _ C _ _ Rm)Tail R2);congruence.
Qed.
Theorem covered_receipt:Yjj enc receipt_price.
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YdP3 Ydh Yf7)));intros input ctxt s0 k(Facts & Callers).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller & Rc & Way).
destruct(Callers caller Rc)as(out & _ & Floor & Sponge & Inputs).
refine(receipt_work en _ en r t j(reached_root _ _)Me E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.


Print receipt_price.
End Qb09.

Module QdXq.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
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
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Import QDV Qws QJv QKE Q0K Qaao QaaH.
Import Q8Q Q8W QPn QjQ Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q70 QMZ QnC.
Import QbL8 QaaX.
Import QaZu Qa0H.
Import Qbbr Q4f QbMh.
Import Qbos Qbvs.
Import QbIE.
Theorem hot_frames_flat five rate cheap dear deposit last terminal middle high clean:
cheap<=dear ->five<=dear*5 ->middle<=last ->N.max(cheap*3) (6*five)<=middle ->N.max middle(N.max cheap 4100000000000+deposit)<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->
covered_starts(fun _ _ s0 k=>QbIE.focused_split QG.entry_call(set_clock k s0)rate middle) ->
cleanup_bound rate clean ->139+Qbbs.storage_cheap<=last ->139+YUn<=cheap ->
covered_starts(fun _ _ s0 k=>QbIE.self_shallow QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>QbIE.dual_split QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>QbIE.hash_split QG.entry_call(set_clock k s0)rate cheap) ->YGj rate YU terminal ->
covered_starts(fun _ _ s0 k=>QbIE.whole_split QG.entry_call(set_clock k s0)rate high) ->
covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
Ych rate Yar sys(Yh guestFn_run_frames) (YavI terminal YBu(dear*(YBu+98)+last))).
Proof.
intros Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Med Cl Cs Cc Old Hash Split Dear Done.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1(YaI _ _(YaI _ _ Split(YaI _ _ Hash Old)) (YaI _ _ Med Cl)))(YaI _ _(YaI _ _(YaI _ _ Dear Done)YbaF)
(YaI _ _ Ydh(YaAs _ 3(YaI _ _ Ydh Yf7)))))).
intros input ctxt s0 k((D & (Rounds & HashRows & OldRows) & Medium & Clean) & ((Row & Fin) & Fund) & Facts & Late & Meter & _)sys Top.
unfold start_setup in D;unfold Ygu in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_ & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(YasJ input ctxt s0(k+3)D Meter Checked)as Prem.
refine(YcQM _ _(money dear deposit last)terminal rate _ _
(YoE rate _ _ Yar sys YU terminal Top Row)_ _ _ _).
- intros s t n R;exact(Pay s t n(Yn _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QbIE.priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last D Prem Pay Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Rounds HashRows OldRows Cs Cc Medium _ _ s u n p j(Yn _ _ _ _ _ _ Top R)).
+ intros a b i Reach Run Map Has Step;exact(Clean a b i Reach Run Map Has Step).
+ exact Fin.
- intros s t q Me G;exact(money_data dear deposit last s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n & q & G & B & (m & l & P & L & ->) & Cap).
pose proof(YJn h _ _ G P)as ->.
assert(A:deposit<=dear*98)by lia.
pose proof(N.mul_le_mono_r _ _(N.of_nat l)A)as A1;rewrite <-N.mul_assoc in A1.
assert(A2:dear*(m+98*N.of_nat l)<=dear*(YBu+98))by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in A2 at 1.
exists m,(dear*m+deposit*N.of_nat l+last);(split;[exact G|split;[exact B|split;[|lia]]]).
exists m,l,last;auto 6.
Qed.
End QdXq.

Module QdgU.

Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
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
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Import QDV Qws QJv QKE Q0K Qaao QaaH.
Import Q8Q Q8W QPn QjQ Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q70 QMZ QnC.
Import Qaej QNY.
Import QadZ QN7 QKF QMo QLq QaaI Qaek Qael Qad0 Q5l QadK QUg Q6k.
Import QNZ Qaug Q1d QQx QczV QaaX Qbs1 QczW Q47.
Import Qbqr Q4f Qbvs QdXq.





Definition small_round:=Eval vm_compute in N.max QbQ4.push_price((QcRg.copy_price+2)/3).
Definition last_round:=QbQ1.dry_price.
Definition frame_deposit:=Eval vm_compute in QbBJ.Ybp5+last_round.

Definition five_fee:=Eval vm_compute in(Qbs1.YcRA+5)/6.
 
Definition unit_fee:=Eval vm_compute in N.max(N.max small_round((five_fee+4)/5))
(N.max((N.max QbQ1.dry_price(4100000000000+frame_deposit)+97)/98) (N.max((QbBK.whole_price+97)/98) ((QbBK.whole_price+frame_deposit+195)/196))).
Definition joint_frames_total:=Eval vm_compute in YavI revert_exit YBu(unit_fee*(YBu+98)+last_round).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
Ych lean_rate Yar sys(Yh guestFn_run_frames)joint_frames_total).
Lemma expanded:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>QbIE.hash_split QG.entry_call(set_clock k s0)lean_rate small_round).
Proof.
intro G;refine(Yb9 _ _ _(YaI _ _
(QcRg.cheap_rounds G)
(QcRh.cheap_rounds G))).
intros input ctxt s0 k(Rows & Quick);split.
2:{ assert(Q:QbQ4.push_price<=small_round)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots.
destruct(Quick a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia. }
assert(Le:QcRg.copy_price<=small_round*3)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots;destruct(Rows a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia.
Qed.
Lemma hashed:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>QbIE.dual_split QG.entry_call(set_clock k s0)lean_rate five_fee).
Proof.
intro G;refine(Yb9 _ _ _(split_given _ _ YcRA Qbs1.YiTd G)).
assert(Le:YcRA<=6*five_fee)by(vm_compute;discriminate).
intros input ctxt s0 k Rows.
intros a b i Reach Map Has Run W;destruct(Rows a b i Reach Map Has Run W)as[H[K|K]];split;auto;left;lia.
Qed.
Lemma selfish:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>QbIE.self_shallow QG.entry_call(set_clock k s0)lean_rate five_fee).
Proof.
intro G;refine(Yb9 _ _ _(QdfJ.Yg3P YIk G)).
assert(Le:QcAx.YbPz<=five_fee)by(vm_compute;discriminate).
intros input ctxt s0 k Rows a b i Reach Map Has Run W Sh;destruct(Rows a b i Reach Map Has Run W Sh)as[H[K|K]];split;auto;left;lia.
Qed.
Theorem joint_frames:Ys9 Yi8 ->joint_frames_paid.
Proof.
intro G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
Ych lean_rate Yar sys(Yh guestFn_run_frames) (YavI revert_exit YBu(unit_fee*(YBu+98)+last_round)))).
refine(hot_frames_flat five_fee lean_rate small_round unit_fee frame_deposit last_round revert_exit QbQ1.dry_price QbBK.whole_price QbBJ.Ybp5 _ _ _ _ _ _ _ _(QcAi.split_given YIk G) (QbBJ.Ydqx YIk G)_ _(selfish G) (hashed G) (expanded G) (revert_dear YIk G) (QbBK.whole_given YIk G));vm_compute;discriminate.
Qed.
 
Theorem joint_frames_hold:Yjj YDV YDg ->YJF ->joint_frames_paid.
Proof. intros A C;exact(joint_frames(Ybki(Y9T YU _ _ A)C)). Qed.




Print joint_frames_total.
Print unit_fee.
Print small_round.
Print five_fee.
End QdgU.
