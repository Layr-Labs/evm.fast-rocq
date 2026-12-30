From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0006 ProofBatch0005 ProofBatch0009 ProofBatch0014 ProofBatch0011 ProofBatch0007 ProofBatch0012 ProofBatch0018 ProofBatch0003 ProofBatch0008 ProofBatch0015 ProofBatch0001 ProofBatch0016 ProofBatch0010 ProofBatch0013 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.semantics Require targetSem.

Module QEU.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Definition YaUO n:=QU.increment(strlit "e") (n2w n).
Definition source_slot n:=QU.increment(strlit "msg") (n2w n).
Fixpoint copy_message_fields(fields:list(N*N)) (tail:prog 64) :=
match fields with[]=>tail|(dst,src)::rest=>
Seq(Store(YaUO dst) (panLang.Load One(source_slot src))) (copy_message_fields rest tail)end.
Definition Ycjm(e msg:word 64) (fields:list(N*N)) :=
fun(mem:word 64->word_lab 64) =>
List.fold_left(fun m f=>fun a=>if decide(a=(e+n2w(fst f))%w)then m(msg+n2w(snd f))%w else m a)fields mem.
Lemma YjGo {F} (s t:state 64 F)e msg dst src :
Ya s(strlit "e")e -> Ya s(strlit "msg")msg ->
evaluate(Store(YaUO dst) (panLang.Load One(source_slot src)),s)=(None,t) ->
memory t=Ycjm e msg[(dst,src)] (memory s).
Proof.
intros De Sr E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
unfold YaUO,source_slot in E;rewrite(Ybc _ _ _ _ De)in E.
cbn[eval]in E;rewrite(Ybc _ _ _ _ Sr)in E.
cbn[ValWord mem_load mem_load_f is_wf_shape]in E;destruct(classical_dec _)in E;try discriminate E.
cbn[flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;try discriminate E.
injection E as <-;apply functional_extensionality;intro a.
cbn[set_memory memory Ycjm List.fold_left fst snd];rewrite combin.APPLY_UPDATE_THM;repeat destruct(decide _);congruence.
Qed.
Lemma YdGD {F} fields tail(s t:state 64 F)e msg ret :
Ya s(strlit "e")e -> Ya s(strlit "msg")msg ->
evaluate(copy_message_fields fields tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ memory u=Ycjm e msg fields(memory s) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s;induction fields as[|[dst src]rest IH];intros s De Sr E.
- exists s;auto.
- destruct(YcM _ _ _ _ _ _ E)as(v & W & T).
destruct(Ybi _ _ _ _ W)as(L & G).
pose proof(YjGo _ _ _ _ _ _ De Sr W)as M.
assert(V:Ya v(strlit "e")e /\ Ya v(strlit "msg")msg)by(unfold Ya;rewrite L;auto).
destruct V as[V1 V2];destruct(IH _ V1 V2 T)as(u & Lu & Gu & Mu & Finish).
exists u;rewrite Lu,Gu,Mu,L,G,M;auto.
Qed.

Fixpoint after_memory_allocation(p:prog 64):prog 64:=
match p with DecCall k _ _ _ q => if bool_decide(k=strlit "mem")then q else after_memory_allocation q
| Seq _ q | Dec _ _ _ q => after_memory_allocation q | _ => Skip end.
Definition Ycjg:=after_stores 3(after_memory_allocation(Yh guestFn_frame_new)).
Definition YY0:=after_stores 4 Ycjg.
Definition Ya4N:list(N*N):=[(48,112);(56,120);(64,40);(72,48)].
Lemma YdgJ : Ycjg=copy_message_fields Ya4N YY0.
Proof. reflexivity. Qed.
Theorem Yjg8 {F} (s t:state 64 F)e msg gas bank ret :
Ya s(strlit "e")e -> Ya s(strlit "msg")msg ->
w2n e+280<=dimword 64 ->
(w2n msg+176<=w2n e \/ w2n e+280<=w2n msg) -> w2n msg+176<=dimword 64 ->
Yj s msg 40=panSem.Word gas -> Yj s msg 48=panSem.Word bank ->
evaluate(Ycjg,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\
Yj u e 64=panSem.Word gas /\ Yj u e 72=panSem.Word bank /\
(forall addr,(w2n addr<w2n e \/ w2n e+280<=w2n addr) -> memory u addr=memory s addr) /\
evaluate(YY0,u)=(Some(panSem.Return ret),t).
Proof.
intros E M Bounds Sep Room G B;rewrite YdgJ;intro Run.
destruct(YdGD Ya4N YY0 s t e msg ret E M Run)as(u & L & Gl & Mem & Tail).
exists u;split;[exact L|split;[exact Gl|]].
assert(Eoff:forall i,i<=72 -> w2n(e+n2w i)%w=w2n e+i)by(intros;apply Yq;lia).
assert(Moff:forall i,i<=120 -> w2n(msg+n2w i)%w=w2n msg+i)by(intros;apply Yq;lia).
unfold Yj in *;rewrite Mem.
cbn[Ycjm Ya4N List.fold_left fst snd].
Ltac slot_decide Eoff Moff := repeat match goal with
| |- context[decide(?a = ?b)] => let Eq:=fresh in let Ne:=fresh in destruct(decide(a=b))as[Eq|Ne];
[try solve[pose proof(f_equal w2n Eq)as Bad;repeat rewrite Eoff in Bad by lia;repeat rewrite Moff in Bad by lia;lia]|try contradiction]
end.
split;[slot_decide Eoff Moff;exact G|split;[slot_decide Eoff Moff;exact B|]].
split;[intros addr Above;slot_decide Eoff Moff;reflexivity|exact Tail].
Qed.



Import Qay QaH QdG Qb3 QAi.
Fixpoint Yjg(fields:list(N*N)) : N:=
match fields with[]=>0 |(dst,src)::rest=>
1+YI(Store(YaUO dst) (panLang.Load One(source_slot src)))+Yjg rest end.
End QEU.

Module Qt1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QhP Qib.
Open Scope N_scope.













Lemma YgR1 {F} (s t:state 64 F)key mark value :
Ya s(strlit "m")mark ->
evaluate(Seq(Assign Global key(Var Local(strlit "m"))) (panLang.Return(Const(n2w 0))),s)=
(Some(panSem.Return value),t) ->
globals t=globals s |+ (key,ValWord mark).
Proof.
intros arg E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite arg in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.







Import Qae Qkp QZ QnN QaX.
Import alignment.
Import lemmas.
Lemma YcfN {F} field(s t:state 64 F)p q value :
Ya s(strlit "p")p -> Ya s(strlit "q")q ->
evaluate(Seq(Assign Global(field) (Var Local(strlit "q")))
(panLang.Return(Var Local(strlit "p"))),s)=(Some(panSem.Return value),t) ->
value=ValWord p /\ memory t=memory s /\ globals t=globals s |+ (field,ValWord q).
Proof.
intros P Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Q in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval set_kvar set_global globals locals set_globals]in E.
rewrite P in E;destruct(_<=?_)in E;[injection E as <- <-;auto|discriminate E].
Qed.
End Qt1.

Module Qjm.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.
Import Qaw Qae.
Import Parameters.
Import Qdw.
Definition YdUf(fp m:word 64):=w2n fp<=w2n m /\ w2n m<=scratchEnd /\ aligned 3 m.
Definition YU8(sp m:word 64):=scratchStart<=w2n m /\ w2n m<=w2n sp /\aligned 3 m.
Theorem YkLG {F} (s t:state 64 F)hp fp sp m rv:
YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "m")m ->YdUf fp m ->
evaluate(Yh guestFn_scratch_release,s)=(Some(panSem.Return rv),t) ->
YaL t hp fp m /\YbK hp fp m.
Proof.
intros(Hp & Fp & Sp)Ord M Safe Run;pose proof(YgR1 s t(strlit "scratch_ptr")m rv M Run)as G.
split;[unfold YaL;rewrite G,!FLOOKUP_UPDATE;auto|unfold YbK,YdUf in *;tauto].
Qed.
Theorem YkLF {F} (s t:state 64 F)hp fp sp m rv:
YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "m")m ->YU8 sp m ->
evaluate(Yh guestFn_frame_mem_release,s)=(Some(panSem.Return rv),t) ->
YaL t hp m sp /\YbK hp m sp.
Proof.
intros(Hp & Fp & Sp)Ord M Safe Run;pose proof(YgR1 s t(strlit "frame_mem_ptr")m rv M Run)as G.
split;[unfold YaL;rewrite G,!FLOOKUP_UPDATE;auto|unfold YbK,YU8 in *;tauto].
Qed.
End Qjm.

Module QVC.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.
Import Qaw Qae.
Import Parameters.
Lemma YgYV p n sp:w2n p<=w2n sp ->w2n sp<=scratchEnd ->w2n n<=w2n(sp-p)%w ->
w2n p+w2n n<=w2n(Yaa p n).
Proof.
intros P Top Bytes;rewrite word_sub_w2n in Bytes by(apply WORD_LS;assumption).
change scratchEnd with 2965299200 in Top;unfold Yaa;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n n+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n+7))8 ltac:(discriminate));lia.
Qed.
Theorem YcQX {F} (s t:state 64 F)val:code s=Yi ->Y7 s ->
evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->Y7 t.
Proof.
intros C(hp & fp & sp & (Hp & Fp & Sp) & Low & Hcap & Floor & Order & End & Ah & Af & As0)E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & u & P & First & ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in P;rewrite Fp in P;injection P as <-.
apply Y0H in First;[|exact C];destruct First as(Test & Next).
destruct(YMW _ _ _ Test)as(avail & n & Diff & Narg & Enough).
destruct(YaR8 _ _ _ _ Diff)as(lim & p & High & Plocal & ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as <-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as <-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(qv & v & Calc & Second & ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Narg in Calc.
assert(Q:qv=ValWord(Yaa fp n))by(unfold Yaa;rewrite align_bitwise_and;injection Calc as <-;reflexivity).
subst qv;apply Y0H in Second;[|exact C];destruct Second as(Test2 & Done).
destruct(YMW _ _ _ Test2)as(z & q & High2 & Qlocal & Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z))in High2;rewrite Sp in High2;injection High2 as <-.
cbn[eval set_var set_locals locals]in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as <-.
apply(YcfN _ _ _ fp(Yaa fp n)_)in Done;
try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(_ & Mem & G);exists hp,(Yaa fp n),sp;split.
- unfold YaL;cbn[globals set_locals];rewrite G,!FLOOKUP_UPDATE;auto.
- pose proof(YgYV fp n sp Order End Enough)as Grow.
unfold YbK;repeat split;try assumption;try lia;unfold Yaa;apply aligned_align.
Qed.
End QVC.

Module QdhU.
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

Import QaP QRB.
Import QWV Qb3 Qay QaH.
Theorem Yi9m {F} name key rhs body b :
nested_stride name body=Some 0 -> nested_stride key body=Some 1 ->
(forall(s t:state 64 F),mapped s -> evaluate(body,s)=(None,t) ->
exists v,eval s(LoadByte(indexed_address name key 1))=Some v) ->
@Ycm F YI body b ->
let p:=While(Cmp Lower(Var Local key)rhs)body in
@Ycm F YI p(YI p+(YI p+b)*Yj2 1).
Proof.
intros frame step inside price p s r t k M E nt W.
set(rank:=fun st:state 64 F=>1+match eval st(indexed_address name key 1)with Some(Val(Word w))=>Ywx w 1|_=>0 end).
unfold p in *;clear p.
set(g:=Cmp Lower(Var Local key)rhs:exp 64)in *.
assert(cost:k<=YI(While g body)+(YI(While g body)+b)*rank s).
{ eapply(YnI YI g body(fun st j=>mapped st /\ j=rank st)b);[|split;[exact M|reflexivity]|exact E|exact nt|exact W].
intros st j v res u[Map ->]G nz clk B good.
destruct(lower_true _ _ _ _ G nz)as(i & up & I & U & L).
pose proof(YhS _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta.
split;[intros h H;exact(price(dec_clock st)_ _ h Map B good H)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia|contradiction].
destruct(inside(dec_clock st)u Map B)as(val & Read).
destruct(Y5V true _(dec_clock st)_(proj2 Map)Read)as(w & A & valid).
destruct(YajT _ _ _ _ _ A)as(p & idx & P & Idx & Eq);injection Eq as ->.
change(Ya st key idx)in Idx;unfold Ya in Idx,I;rewrite I in Idx;injection Idx as <-.
pose proof(YhS _ _ _ frame(dec_clock st)p P)as same;rewrite B,(proj1 WORD_ADD_0)in same.
exists(rank u);split;[|split;[exact(YP _ _ _ _ B Map)|reflexivity]].
unfold rank;rewrite(Yud u name key p _ 1 same delta),Yans.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Y9M;[split;reflexivity || discriminate|exact valid].
}
unfold rank in cost;eapply N.le_trans;[exact cost|].
apply N.add_le_mono_l,N.mul_le_mono_l;unfold Yj2.
destruct(eval s _)as[[[w]| | ]|];try lia.
unfold Ywx;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
End QdhU.

Module QdhV.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import Ast.
Import QdhU Qg1 QaVM Qb6 Qb3 QT QN Qay QaH QQ Qiz.
Open Scope N_scope.
Lemma Yjsj {F} (s t:state 64 F): evaluate(snd YanM,s)=(None,t) ->
exists v,eval s(LoadByte(indexed_address(strlit "p") (strlit "i")1))=Some v.
Proof.
set(ld:=LoadByte(indexed_address(strlit "p") (strlit "i")1)).
set(sh:=panLang.Shift ast.Lsl(Var Local(strlit "v")) (Const(n2w 8)):exp 64).
destruct(eval s ld)eqn:L;[eauto|].
intro Run;change(evaluate(Seq(Assign Local(strlit "v") (Op Or[sh;ld])) (Assign Local(strlit "i") (Op Add[Var Local(strlit "i");Const(n2w 1)])),s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run.
assert(B:eval s(Op Or[sh;ld])=None)by(cbn[eval extra.OPT_MMAP];destruct(eval s sh);now rewrite ?L).
rewrite B in Run;discriminate.
Qed.
Definition YeE3 callee g b:=option_map(fun price=>(YI(While g b)+price)*Yj2 1) (YdL callee b).
Lemma Yjsm {F} callee n: @Ydk F callee ->
normal_quote_using(YeE3 callee)callee(Yh guestFn_rlp_read_length)=Some n ->
@Ycm F YI(Yh guestFn_rlp_read_length)n.
Proof.
intro Env;apply YAk;[exact Env|].
cbn[Yh guestFn_rlp_read_length body loop_obligations];repeat split.
intros extra Q;unfold YeE3 in Q.
change(option_map(fun price=>(YI(While(fst YanM) (snd YanM))+price)*Yj2 1) (YdL callee(snd YanM))=Some extra)in Q.
destruct(YdL callee(snd YanM))as[b|]eqn:Quote;[|discriminate];injection Q as <-.
apply(@Yi9m F(strlit "p") (strlit "i") (Var Local(strlit "n")) (snd YanM)b);[reflexivity|reflexivity|intros;eapply Yjsj;eassumption|].
exact(Ye7 _ Env _ _ Quote).
Qed.
End QdhV.

Module Q3I.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QdhV Qcv QpK Qdn Qml Qb6 QS9 QcSK Qdt QqD QN QT Qb3 Qay.
Open Scope N_scope.
Definition YcUB(m:Yoa):=match normal_quote_using(YeE3(YaZ m))
(YaZ m) (Yh guestFn_rlp_read_length)with
|Some price=>m |+ (strlit "rlp_read_length",price) |None=>m end.
Lemma Ygcb {F} m:@Ydk F(YaZ m) -> @Ydk F(YaZ(YcUB m)).
Proof.
intro Env;unfold YcUB;destruct(normal_quote_using _ _ _)as[n|]eqn:Q;[|exact Env].
exact(YmI m _ _ _ _ n Env YdPn(Yjsm _ _ Env Q)).
Qed.
Local Opaque Yi traversal_quote YaZ.
Definition YbxG(m:Yoa)f:Yoa:=
match FLOOKUP Yi f with Some(args,(p,_))=>
match traversal_quote f args(YaZ m)p with
|Some n=>m |+ (f,n)|None=>m end |None=>m end.
Lemma YeZZ {F} m f: @Ydk F(YaZ m) -> @Ydk F(YaZ(YbxG m f)).
Proof.
intro Env;unfold YbxG;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact Env].
destruct(traversal_quote f ps _ p)as[n|]eqn:Q;[|exact Env].
exact(YmI m f ps p sh n Env D(Yddi _ _ _ _ _ _ Env D Q)).
Qed.
Definition YeEY:=map strlit["rlp_item_header";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";
"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"tx_scalar_item";
"tx_scalar_word";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item";"tx_list_item"].
Definition YeEZ:=fold_left YcyU YcJD
(fold_left YbxG YeEY(YcUB decoder_table)).
Local Opaque YcUB YbxG YcyU decoder_table.
Lemma YghP {F}:@Ydk F(YaZ YeEZ).
Proof.
apply(YaBb YcyU(fun m=>@Ydk F(YaZ m))YcJD(@YkIg F));
[intros;assumption|].
apply(YaBb YbxG(fun m=>@Ydk F(YaZ m))YeEY);
[intros;apply YeZZ;assumption|intros;assumption|apply Ygcb,YinV].
Qed.
Definition Ybur:=5760375972377554782940392174565145127918624695372098818900296729599450.
Example mapped_decoder_checked:YaZ YeEZ(strlit "decode_transaction")=Some Ybur.
Proof. vm_compute;reflexivity. Qed.
Theorem YjBE {F}:@Ycm F YI(Yh guestFn_decode_transaction)Ybur.
Proof.
eapply(@YghP F(strlit "decode_transaction") [(strlit "p",One);(strlit "len",One)]_ One);
[vm_compute;reflexivity|exact mapped_decoder_checked].
Qed.
End Q3I.

Module Qaxk.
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
Lemma YdAg {F} guard body base key scale stride byte b :
Yb0j body=Some(byte,indexed_address base key scale) ->
nested_stride base body=Some 0 -> nested_stride key body=Some stride ->
0<stride*scale<=32 -> @Ycm F YI body b ->
let cost:=YI(While guard body)in @Ycm F YI(While guard body) (cost+(cost+b)*Yj2(stride*scale)).
Proof.
intros read base_fixed step range price cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+YZx base key scale stride st).
assert(bound:h<=cost+(cost+b)*rank s).
{ eapply(YnI YI guard body(fun st k=>mapped st /\ k=rank st)b);
[|split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u[Map ->]G nz clk B nt.
split;[intros j;exact(price(dec_clock st)res u j Map B nt)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
all: destruct(Ya4K _ _ _ _ _ _ read B ltac:(auto))as[val V];
destruct(Y5V _ _(dec_clock st)_(proj2 Map)V)as(w & A & inside);
destruct(YajT _ _ _ _ _ A)as(p & i & P & I & Eq);injection Eq as ->.
- pose proof(YhS _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhS _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhS _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
exists(rank u);split;[|split;[exact(YP _ _ _ _ B Map)|reflexivity]].
unfold rank,YZx;rewrite(Yud _ _ _ _ _ scale p' i'),Yans.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Y9M;assumption.
}
unfold rank,YZx in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold Yj2;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Ywx;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.

Import string.
Import mlstring.
Import Ast.
Import QT QN Qdn Qml Q3I Qb6.
Definition YRp:=Yh guestFn_is_valid_versioned_hashes.
Definition YaeO:=match YRp with
| Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While g b)_)))))))=>(g,b)
| _=>(Const(n2w 0),panLang.Skip)end.
Definition Yfhz:=YaS5 YeEZ(strlit "tx_is_blob").
Definition YlIK:=Yl0(YaZ Yfhz)1(snd YaeO).
Definition Yd4g:=5760375972377554782940392174565145128012725467914448658134553160905133.
Example versioned_row_checked:YlIK=Some Yd4g.
Proof. vm_compute;reflexivity. Qed.
Lemma YlIJ {F}:@Ydk F(YaZ Yfhz).
Proof. exact(YbTq _ _(@YghP F)). Qed.
Local Opaque Yfhz YaZ.
Lemma YlIL {F}:@Ycm F YI(snd YaeO)Yd4g.
Proof.
exact(Yacr _ 1 YlIJ _ _ versioned_row_checked).
Qed.
Definition Yhm1(g:exp 64)(b:prog 64):=Some((YI(While g b)+Yd4g)*Yj2 16).
Definition Yhm2:=normal_quote_using Yhm1(fun _=>None)YRp.
Lemma YlIM {F} n:Yhm2=Some n ->@Ycm F YI YRp n.
Proof.
intro Q;refine(@YAk F Yhm1(fun _=>None)_ YRp n _ Q);[intros f args p sh k D H;discriminate H|].
unfold YRp,Yh;cbn[guestFn_is_valid_versioned_hashes body loop_obligations];split;[|repeat split].
intros extra[= <-];exact(@YdAg F(fst YaeO) (snd YaeO) (strlit "txs") (strlit "i")16 1 false Yd4g eq_refl eq_refl eq_refl ltac:(split;reflexivity || discriminate) (@YlIL F)).
Qed.
Definition Yfhy:=11198515775532184686996086594514917693225842687524903165283631176766436040362507.
Example versioned_scan_checked:Yhm2=Some Yfhy.
Proof. vm_compute;reflexivity. Qed.
End Qaxk.

Module QBx.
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

 
Definition YadG:Type:=(N*list mlstring)%type.
Definition Y4v(n:N):YadG:=(n,[]).
Definition Yd8J(x y:YadG):YadG:=(fst x+fst y,snd x++snd y).
Definition YcXG(x y:YadG):option YadG:=match snd x,snd y with
|[],[]=>Some(Y4v(N.max(fst x)(fst y)))|_,_=>None end.
Definition Ycqb op(x y:option YadG):option YadG:=
match x,y with Some a,Some b=>op a b|_,_=>None end.
Definition YbzP:=Ycqb(fun a b=>Some(Yd8J a b)).
Definition Yc2g n:=option_map(fun x:YadG=>(n+fst x,snd x)).
Fixpoint fine_open_quote(env:mlstring->option YadG) (p:prog 64):option YadG:=
Yc2g(YI p) (match p with
|Dec _ _ _ q=>fine_open_quote env q
|Seq a b=>YbzP(fine_open_quote env a)(fine_open_quote env b)
|If _ a b=>Ycqb YcXG(fine_open_quote env a)(fine_open_quote env b)
|DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>YbzP(env f)(fine_open_quote env q)
|panLang.Call _ f _=>env f
|While g b=>option_map Y4v(YaWW YI g b)
|_=>Some(Y4v 0)end).
Definition open_value(prices:mlstring->N) (x:YadG):=fst x+fold_right N.add 0(map prices(snd x)).
Definition YU1 prices(x:option YadG)(y:option N):=forall t,x=Some t ->y=Some(open_value prices t).
Lemma Yaew prices v:YU1 prices(option_map Y4v v)v.
Proof. destruct v as[n|];intros x;[intros[= <-];unfold open_value,Y4v;cbn;rewrite N.add_0_r;reflexivity|discriminate]. Qed.
Lemma YdMV prices n a b:YU1 prices a b ->YU1 prices(Yc2g n a)(Ylp n b).
Proof.
intros A;destruct a as[x|];intros t;[|discriminate];intros[= <-];rewrite(A _ eq_refl);unfold Ylp,open_value;cbn[option_map fst snd];f_equal;lia.
Qed.
Lemma YjRP prices x y:open_value prices(Yd8J x y)=open_value prices x+open_value prices y.
Proof.
destruct x as[a xs],y as[b ys];unfold open_value,Yd8J;cbn[fst snd];rewrite map_app,fold_right_app.
assert(Sum:forall l z,fold_right N.add z l=fold_right N.add 0 l+z)by(induction l;intros z;cbn;[lia|rewrite IHl;lia]).
rewrite Sum;lia.
Qed.
Lemma Ya0D prices a b c d:YU1 prices a c ->YU1 prices b d ->YU1 prices(YbzP a b)(Yto c d).
Proof.
intros A B;destruct a as[x|],b as[y|];intros t Q;try discriminate Q;injection Q as <-.
rewrite(A _ eq_refl),(B _ eq_refl),YjRP;reflexivity.
Qed.
Lemma YdFT prices a b c d:YU1 prices a c ->YU1 prices b d ->YU1 prices(Ycqb YcXG a b)(YCC N.max c d).
Proof.
intros A B;destruct a as[[x xs]|],b as[[y ys]|];intros t Q;try discriminate Q.
destruct xs,ys;try discriminate Q;injection Q as <-;rewrite(A _ eq_refl),(B _ eq_refl).
unfold open_value,Y4v;cbn[fst snd map fold_right YCC];rewrite !N.add_0_r;reflexivity.
Qed.
Theorem YcQi prices env callee:(forall f,YU1 prices(env f)(callee f)) ->
forall p,YU1 prices(fine_open_quote env p)(YdL callee p).
Proof.
intros Calls;fix IH 1;intro p;destruct p;apply YdMV;try solve[exact(Yaew prices(Some 0))|apply Yaew|apply IH|apply Ya0D;apply IH|apply YdFT;apply IH|apply Ya0D;[apply Calls|apply IH]].
destruct o as[[dst[[tag[key h]]|]]|];try apply Calls;apply Ya0D;[apply Calls|apply IH].
Qed.
End QBx.

Module Qu1.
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
Definition Ydio:=YaOm |+ (strlit "validate_headers",Yfg5)
.
Lemma YhET {F}:@YK0 F Ydio.
Proof.
unfold Ydio;apply YasG;[exact Ycoy|exact YlG6].
Qed.
Definition Ybye table f:=match FLOOKUP Yi f,FLOOKUP table f with
|Some(args,(p,sh)),Some ticks=>if ALL_DISTINCT(List.map fst args)then Some(YlO p ticks)else None
|_,_=>None end.
Lemma Yc7f {F} table:@YK0 F table ->@Ydk F(Ybye table).
Proof.
intros Env f args p sh n Decl;unfold Ybye;rewrite Decl;destruct(FLOOKUP table f)as[ticks|]eqn:T;[|discriminate].
destruct(ALL_DISTINCT _)eqn:Ok;[|discriminate];intros[= <-];exact(YcDI f args p sh ticks Decl Ok(Env _ _ T)).
Qed.
Definition Yfg9:=List.map strlit["u256_from_word";"mul64x64";"u256_mul";"u256_is_zero";"u256_add";"u256_mul_full";"trap_with";"u256_lt";"udivmod";"u256_to_digits";"digits_len";"digits_to_u256";"div64by32";"nlz32";"divmnu";"digits_divmod";"u256_divmod";"u256_div";"taylor_exponential";"calculate_blob_gas_price";"u256_gt";"udiv";"calculate_excess_blob_gas";"check_gas_limit";"u256_sub";"calculate_base_fee_per_gas";"u256_eq";"memeq";"heap_mark";"alloc";"memzero";"keccak_f1600";"keccak_absorb_block";"memcpy";"keccak256";"heap_release";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"bit_length64";"u256_bit_length";"u256_byte_length";"u256_limb";"u256_to_be_min";"rlp_put_u256";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_encode_list_header";"encode_header";"header_hash";"validate_header"].
Definition Ya1b:=fold_left YtH Yfg9 Yavt.
Definition YcEV {F}:@Ydk F(YaZ Ya1b):=
YaBb YtH(fun m=>@Ydk F(YaZ m))Yfg9
(fun a b H _=>YIh a b H)Yfg9 Yavt(fun b H=>H)Ybq6.
Definition YaFu f:=match YaZ Ya1b f with
|Some fine=>match Ybye Ydio f with Some fallback=>Some(N.min fine fallback)|None=>Some fine end
|None=>Ybye Ydio f end.
Lemma YaMl {F}:@Ydk F YaFu.
Proof.
intros f args p sh n D;unfold YaFu;pose proof(@Yc7f F _ YhET)as Env.
destruct(YaZ Ya1b f)as[a|]eqn:A;[|exact(Env _ _ _ _ _ D)].
destruct(Ybye _ f)as[b|]eqn:B;[|intros[= <-];exact(YcEV _ _ _ _ _ D A)].
intros[= <-]s r t k M E Good W;apply N.min_glb;[exact(YcEV _ _ _ _ _ D A s r t k M E Good W)|exact(Env _ _ _ _ _ D B s r t k M E Good W)].
Qed.
Import Qaxk.




Import QBx.
Definition Ybim(si ph eb:N)f:=
if bool_decide(f=strlit "execute_block")then eb else
if bool_decide(f=strlit "payload_header")then ph else si.


Definition YiNJ:=358531296895923429249071799423985120077309291951829286287985426715806731383808634138.






Example attempt_decls:
FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)) /\
FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yh guestFn_payload_header,One)) /\
FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yh guestFn_execute_block,One)) /\
FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(YRp,One)).
Proof. vm_compute;repeat split. Qed.
Local Opaque Yi YaFu YiNJ.
End Qu1.

Module QcBu.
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
Import QaHN QfX Qxv QqF QaD0.
Definition Ya9d {F} (need:bool)p n := forall(s:state 64 F)r t,
mapped s -> (need=true -> Y7 s) -> evaluate(p,s)=(r,t) -> r<>Some TimeOut -> clock s<=n+clock t.
Definition YaMh {F} f n := forall(args:list(panSem.v 64))p ls sh,lookup_code Yi f args=Some(p,(ls,sh)) ->
@Ya9d F true p n.

Lemma YbhO {F} need p n : @Ysi F p n -> @Ya9d F need p n.
Proof. intros P s r t M _;apply P,M. Qed.
Lemma YjUB {F} f n : @Y2s F f n -> @YaMh F f n.
Proof. intros P args p ls sh L;apply YbhO,(P _ _ _ _ L). Qed.
Lemma Ydh6 {F} f args p shape n :
FLOOKUP Yi f=Some(args,(p,shape)) -> @Ya9d F true p n -> @YaMh F f n.
Proof. intros D B vs body ls sh L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool;[injection L as <- <- <-;exact B|discriminate L]. Qed.
Lemma scoped_decl {F} need key sh e p n : @Ya9d F need p n -> @Ya9d F need(Dec key sh e p)n.

Proof. intros P s r t M A E good. rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e); [|injection E as <- <-;lia]. destruct(bool_decide _); [|injection E as <- <-;lia].
destruct(evaluate(p,_))as[o u]eqn:L. injection E as <- <-. match type of L with evaluate(_,?entry) = _ => exact(P entry _ _ M A L good)end.
Qed.
Lemma scoped_seq {F} need p q m n :
@Ya9d F true p m -> @Ya9d F need q n ->
(need=true -> forall(s t:state 64 F),mapped s -> Y7 s -> evaluate(p,s)=(None,t) -> Y7 t) ->
@Ya9d F true(Seq p q) (m+n).
Proof.
intros P Q Keep s r t M A E good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[exit|]u]eqn:L.
- injection E as <- <-;specialize(P _ _ _ M A L good);lia.
- specialize(P _ _ _ M A L ltac:(discriminate));specialize(Q _ _ _(YP _ _ _ _ L M) (fun H=>Keep H s u M(A eq_refl)L)E good);lia.
Qed.
Lemma YcAD {F} need key shape f args tail m n :
@YaMh F f m -> @Ya9d F need tail n ->
(need=true -> @frame_call F f) -> @Ya9d F true(DecCall key shape f args tail) (1+m+n).
Proof.
intros P Q Keep s r t M Arena E good. rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]; [|injection E as <- <-;lia].
rewrite(proj1 M)in E. destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L; [|injection E as <- <-;lia].
destruct(clock s =? 0)eqn:Z; [apply N.eqb_eq in Z;lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[o u]eqn:A.
assert(Y0P : o<>Some panSem.TimeOut)by(intros ->;injection E as <- _;contradiction).
specialize(P _ _ _ _ L(set_locals ls(dec_clock s))_ _ M Arena A Y0P). cbn[clock set_locals dec_clock set_clock]in P.
destruct o as[res|]; [|injection E as <- <-;lia].
destruct res;try solve[injection E as <- <-;cbn[clock empty_locals set_locals];lia].
destruct(_ && _)%bool; [|injection E as <- <-;lia].
match type of E with context[evaluate(tail,?u')] => destruct(evaluate(tail,u'))as[ret st]eqn:B end.
injection E as <- <-.
assert(Pres:need=true -> Y7 u).
{ intro Needed;destruct(Arena eq_refl)as(hp & fp & sp & Ptr & Ord).
assert(Fr:framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(Keep Needed _ _ _ _ L _ _ _ _ _ _ _ Fr A)as(_ & Ot & Pt & _);exists hp,fp,sp;auto. }
match type of B with evaluate(_,?entry)=_=>specialize(Q entry _ _(YP _ _ _ _ A M)Pres B good)end.
cbn[clock set_var set_locals]in *;lia.
Qed.
Lemma Yk3i {F} dest tag slot handler f args m n :
@YaMh F f m -> @Ysi F handler n ->
@Ya9d F true(panLang.Call(Some(dest,Some(tag,(slot,handler))))f args) (1+m+n).
Proof.
intros P H s r t M Arena E good. rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]; [|injection E as <- <-;lia].
rewrite(proj1 M)in E. destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L; [|injection E as <- <-;lia].
destruct(clock s =? 0)eqn:Z; [apply N.eqb_eq in Z;lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[o u]eqn:A.
assert(Y0P : o<>Some panSem.TimeOut)by(intros ->;injection E as <- _;contradiction).
specialize(P _ _ _ _ L(set_locals ls(dec_clock s))_ _ M Arena A Y0P). cbn[clock set_locals dec_clock set_clock]in P.
destruct o as[res|]; [destruct res|];try solve[injection E as <- <-;cbn[clock empty_locals set_locals];lia].
- destruct(negb _); [injection E as <- <-;lia|]. destruct dest as[[kind key]|]; [|injection E as <- <-;cbn[clock set_locals];lia].
destruct(is_valid_value _ _ _ _); [destruct kind|];injection E as <- <-;cbn[clock set_kvar set_var set_global upd_locals set_locals set_globals];lia.
- destruct(bool_decide _); [|injection E as <- <-;cbn[clock empty_locals set_locals];lia].
destruct(FLOOKUP _ _)as[shape|]; [|injection E as <- <-;lia]. destruct(_ && _)%bool; [|injection E as <- <-;lia].
match type of E with context[evaluate(handler,?u')] => specialize(H u' _ _(YP _ _ _ _ A M)E good)end.
cbn[clock set_var set_locals upd_locals]in H;lia.
Qed.
End QcBu.

Module QbFm.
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
Import QaK1 Qa7S QaPI QaFN Qfx QaBQ Q8D QaBv QmR Qaix QaY Qf2.
Import QcBu QaHN QfX Qxv QqF QaD0 Qag Qcv QhD QaJ.
Definition YjTP := fold_left YaFd Yja0
(YbSM |+ (strlit "_decode_witness_node_body",YeM8)).
Definition Yb4V f := match FLOOKUP YjTP f with Some n=>n | None=>0 end.

Lemma YjTH {F} : @YaMh F(strlit "_decode_witness_node_body")YeM8.
Proof.
apply(Ydh6 _[(strlit "db",One);(strlit "p",One);(strlit "n",One)] (Yh guestFn__decode_witness_node_body)One);[vm_compute;reflexivity|].
intros s r t M A E Nt;destruct(A eq_refl)as(hp & fp & sp & P & O).
refine(Yil8 _ _ _ _ r t E Nt).
eapply Ydhg;[|exact(YjUm s hp fp sp M P O)].
intros u Scan res z Run Good.
change(evaluate(Seq witness_scan(panLang.Return(Var Local(strlit "result"))),u)=(res,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(witness_scan,u))as[[exit|]v]eqn:Loop;[injection Run as <- <-;exact(Scan _ _ Loop Good)|].
pose proof(Scan _ _ Loop ltac:(discriminate))as Price;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _);[destruct(_<=?_)|];injection Run as <- <-;exact Price.
Qed.
Lemma YjCp {F} : @frame_call F(strlit "scratch_mark").
Proof. eapply YajG;[exact mark_lookup|];apply YbZt;apply(Yf6 _ YgZ);reflexivity. Qed.

Lemma Yeae {F} (s t:state 64 F) :
mapped s -> Y7 s -> evaluate(panLang.Call(Some(Some(Global,strlit "ws"),None)) (strlit "alloc") [panLang.Const(n2w 40)],s)=(None,t) -> Y7 t.
Proof.
intros M(hp & fp & sp & Ptr & O)E;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;cbn[option.OPTION_BIND]in E;match type of E with context[lookup_code ?tab ?fn ?args]=>destruct(lookup_code tab fn args)as[[pc[ls sh]]|]eqn:L end;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
destruct(YAB _ _ _ _(dec_clock s)z hp fp sp _(proj1 M)Ptr O L B)as(-> & _ & P & Ord & _).
exists(Yaa hp(n2w 40)),fp,sp;split;[|exact Ord];unfold YaL;cbn[set_kvar set_global set_globals set_locals globals];rewrite !FLOOKUP_UPDATE;exact P.
Qed.
Lemma YlnV {F} a e(s t:state 64 F) : mapped s -> Y7 s ->
evaluate(panLang.Store a e,s)=(None,t) -> Y7 t.
Proof. intros _(hp & fp & sp & P & O)E;destruct(Ybi _ _ _ _ E)as[_ G];exists hp,fp,sp;split;[unfold YaL;rewrite G;exact P|exact O]. Qed.
Lemma YiYj {F} g yes(s t:state 64 F) :
(forall(a b:state 64 F),code a=Yi -> evaluate(yes,a)<>(None,b)) ->
mapped s -> Y7 s -> evaluate(If g yes panLang.Skip,s)=(None,t) -> Y7 t.
Proof. intros No M A E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exfalso;exact(No s t(proj1 M)E)|rewrite evaluate_eqn in E;injection E as <-;exact A]. Qed.

Lemma Ye33 {F} f m n : @YaMh F f m -> m=n -> @YaMh F f n.
Proof. intros B <-;exact B. Qed.
Ltac ordinary_witness_price :=
match goal with |- @Ysi ?F ?p ?n =>
let price := eval vm_compute in(nested_quote YbSM p)in
lazymatch price with Some ?m => eapply(Ybhu YbSM(@YfjX F)p m);vm_compute;reflexivity end end.
Ltac ordinary_witness_call :=
match goal with |- @YaMh ?F ?f ?n =>
let price := eval vm_compute in(FLOOKUP YbSM f)in
lazymatch price with Some ?m => apply YjUB;exact(YfjX f m ltac:(vm_compute;reflexivity))end end.
Ltac keep_prefix :=
first[apply Yeae|apply YlnV|apply YiYj;intros a b C;
first[exact(fun E=>Y8e a b _ None C E I)|apply Y5r;reflexivity]].
Ltac wrapper_price inner :=
first[apply YbhO;ordinary_witness_price
|eapply scoped_decl;wrapper_price inner
|eapply(Yk3i _ _ _ _ _ _ _ _);[exact inner|ordinary_witness_price]
|eapply(YcAD false);[exact inner|apply YbhO;ordinary_witness_price|intros Bad;discriminate Bad]
|eapply(YcAD true);[ordinary_witness_call|wrapper_price inner|intros _;first[apply YjCp|apply Yb3C|apply Ya3v]]
|eapply(scoped_seq false);[wrapper_price inner|apply YbhO;ordinary_witness_price|intros Bad;discriminate Bad]
|eapply(scoped_seq true);[apply YbhO;ordinary_witness_price|wrapper_price inner|intros _ s0 t0;keep_prefix]].
Ltac price_wrapper d params result inner :=
eapply Ye33;[apply(Ydh6 _ params(Yh d)result);[vm_compute;reflexivity|unfold Yh;cbn[d body];wrapper_price inner]|vm_compute;reflexivity].

Theorem YjTX {F} : @YaMh F(strlit "_decode_witness_node_mpt") (Yb4V(strlit "_decode_witness_node_mpt")).
Proof. price_wrapper guestFn__decode_witness_node_mpt[(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)]One(@YjTH F). Qed.
Theorem YjT0 {F} : @YaMh F(strlit "_decode_witness_node") (Yb4V(strlit "_decode_witness_node")).
Proof. price_wrapper guestFn__decode_witness_node[(strlit "db",One);(strlit "p",One);(strlit "n",One)]One(@YjTX F). Qed.
Theorem Ygvm {F} : @YaMh F(strlit "decode_witness_to_mpt") (Yb4V(strlit "decode_witness_to_mpt")).
Proof.
eapply Ye33.
2: shelve.
apply(Ydh6 _[(strlit "db",One);(strlit "root_hash",One)] (Yh guestFn_decode_witness_to_mpt)One);[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_decode_witness_to_mpt body].
eapply(YcAD true);[ordinary_witness_call| |intros _;apply Yb3C].
eapply(scoped_seq true);[apply YbhO;ordinary_witness_price| |intros _ s0 t0;keep_prefix].
eapply(YcAD true);[ordinary_witness_call| |intros _;apply Ya3v].
eapply(scoped_seq true);[apply YbhO;ordinary_witness_price| |intros _ s0 t0;keep_prefix].
eapply(YcAD false).
- exact(@YjT0 F).
- apply YbhO. ordinary_witness_price.
- intros Bad;discriminate Bad.
Unshelve. vm_compute;reflexivity.
Qed.
Theorem YjUh {F} : @YaMh F(strlit "state_init") (Yb4V(strlit "state_init")).
Proof.
eapply Ye33.
2: shelve.
apply(Ydh6 _[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)] (Yh guestFn_state_init)One);[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_state_init body].
do 4(eapply(scoped_seq true);[apply YbhO;ordinary_witness_price| |intros _ s0 t0;keep_prefix]).
eapply(YcAD false).
- exact(@Ygvm F).
- apply YbhO. ordinary_witness_price.
- intros Bad;discriminate Bad.
Unshelve. vm_compute;reflexivity.
Qed.
End QbFm.

Module QuJ.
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
Import QVB QSI QpK QS9 QGy QVA Qsx Qfi Qrp.
Import QJ QzL QhZ QaNK.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import QeI QbVX QBz Qa40 Qtt QG Qaj Q0M QnM.
Import Qtk Qu1.
Import QbFm Qaw QcBu QTR.
Import list.
Definition YcT7:=YlO(Yh guestFn_state_init)
(Yb4V(strlit "state_init")).
Lemma YktI {F} root(start:state 64 F):
(forall s,reached root start(Yh guestFn_state_init)s -> mapped s -> Y7 s) ->
Ycj root start(Yh guestFn_state_init)YcT7.
Proof.
intros Layout s r t k R M E Nt W.
pose proof(proj1 attempt_decls)as D.
set(args:=[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)]).
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code Yi(strlit "state_init")vs=Some(Yh guestFn_state_init,(FEMPTY |++ ZIP(List.map fst args,vs),One))).
{ unfold lookup_code;rewrite D;change[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)]with args.
assert(Dist:ALL_DISTINCT(List.map fst args)=true)by reflexivity;rewrite Dist.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply YdW3);rewrite B end;reflexivity. }
pose proof(@YjUh F vs _ _ One L s r t M(fun _=>Layout s R M)E Nt)as T.
pose proof(YbQu _ s k(proj1(Ydx8 _ _ _ _ D)) (proj1 M)W)as B.
rewrite E in B;cbn[snd]in B;unfold YcT7,YlO;lia.
Qed.
End QuJ.

Module QHX.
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
Import Qaxk Qib QaY.
Import string.
Import mlstring.
Import Ast.
Import QT QN.
Definition YbaD:=match Yh guestFn_build_mpt_indexed with
DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While g b)_)))=>(g,b)
| _=>(Const(n2w 0),panLang.Skip)end.
Definition YkH:=snd YbaD.
Definition Ya0Z:=indexed_address(strlit "slice_arr") (strlit "i")16.
Lemma YffG {F} (s t:state 64 F):mapped s ->evaluate(YkH,s)=(None,t) ->
exists w,eval s Ya0Z=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(Yhj _ _ _ _ _ s t E)as(vs & p & ls & sh & val & z & u & Args & Look & Run & Tail & _).
destruct(Ya3 _ _ _ _ Tail)as(v & Call & _).
set(mid:=set_var(strlit "klen")val(set_locals(locals s)z))in *.
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
match type of Call with context[extra.OPT_MMAP _ ?es]=>destruct(extra.OPT_MMAP(eval mid)es)eqn:All;[|discriminate Call]end.
change(extra.OPT_MMAP(eval mid)
[Var Local(strlit "m");Var Global(strlit "mpt_key_scratch");Var Local(strlit "klen");
panLang.Load One Ya0Z;panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)])]=Some l)in All.
destruct(eval mid(panLang.Load One Ya0Z))as[loaded|]eqn:Read.
2:{ cbn[extra.OPT_MMAP]in All;rewrite Read in All;
destruct(eval mid(Var Local(strlit "m"))), (eval mid(Var Global(strlit "mpt_key_scratch"))),
(eval mid(Var Local(strlit "klen")));discriminate All. }
assert(Map:mapped mid)by(exact(YP _ _ _ _ Run M)).
destruct(Y5V false Ya0Z mid loaded(proj2 Map)Read)as(w & A & Inside).
destruct(YajT mid(strlit "slice_arr") (strlit "i")16 _ A)as(base & idx & B & I & Eq);injection Eq as ->.
exists(Ygh base idx 16);split;[|exact Inside].
unfold Ya0Z;apply Yud;unfold Ya,mid in *;cbn[set_var set_locals locals]in B,I;
rewrite FLOOKUP_UPDATE in B,I;exact B || exact I.
Qed.

Definition YbRV:=Yj2 16.
Import QJ.
Theorem YlC9 {F} root(start:state 64 F)b:Ycj root start YkH b ->
let g:=fst YbaD in let c:=YI(While g YkH)in
Ycj root start(While g YkH) (c+(c+b)*YbRV).
Proof.
intros Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+YZx(strlit "slice_arr") (strlit "i")16 1 st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(YnI YI g YkH(fun st k=>mapped st /\ reached root start(While g YkH)st /\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start YkH(dec_clock st))by
(eapply reached_child;[exact At|eapply while_body_run;eassumption || lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YFQ YkH eq_refl _ _ B).
- destruct(YffG(dec_clock st)u Map B)as(w & A & Inside).
destruct(YajT(dec_clock st) (strlit "slice_arr") (strlit "i")16 _ A)as(p & i & P & I & Eq);injection Eq as ->.
pose proof(YhS(strlit "slice_arr")YkH 0 eq_refl(dec_clock st)p P)as Fixed.
pose proof(YhS(strlit "i")YkH 1 eq_refl(dec_clock st)i I)as Step.
rewrite B,(proj1 WORD_ADD_0)in Fixed;rewrite B in Step.
exists(rank u);split;[|split;[exact(YP _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
unfold rank,YZx;rewrite(Yud _ _ _ _ _ 16 Fixed Step),Yans.
unfold Ya0Z,dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn[ValWord].
apply N.add_lt_mono_l,Y9M;[split;reflexivity || discriminate|exact Inside]. }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,YZx,YbRV,Yj2;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Ywx;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Example trie_window_checked:YbRV=1944059872.
Proof. vm_compute;reflexivity. Qed.
End QHX.

Module QDs.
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
Definition YlC2:=YtH Ya1b(strlit "mpt_new").
Definition Yddk f:=YaZ YlC2 f.
Definition YbAq(update digest:N)f:=
if bool_decide(f=strlit "mpt_set")then Some update else
if bool_decide(f=strlit "mpt_root")then Some digest else Yddk f.
Definition YcEg row(g:exp 64)(body:prog 64):=Some((YI(While g body)+row)*YbRV).


Definition Yhke update digest:=7776239615+1944059872*(350488137400481480873+update)+digest.
Ltac reduce_trie_calls update digest:=
change(YbAq update digest(strlit "heap_mark"))with(Some 2);
change(YbAq update digest(strlit "heap_release"))with(Some 5);
change(YbAq update digest(strlit "rlp_encode_word"))with(Some 350488137400481480848);
change(YbAq update digest(strlit "mpt_new"))with(Some 100);
change(YbAq update digest(strlit "mpt_set"))with(Some update);
change(YbAq update digest(strlit "mpt_root"))with(Some digest).




Lemma Yhkf {F}:@Ydk F Yddk.
Proof. exact(YIh Ya1b(strlit "mpt_new") (@YcEV F)). Qed.
Local Opaque Yddk.
Lemma YlC6 {F} root(start:state 64 F)update digest:
Ycj root start(Yh guestFn_mpt_set)update ->
Ycj root start(Yh guestFn_mpt_root)digest ->
Ykr root start(YbAq update digest).
Proof.
intros U R f ps p sh n D;unfold YbAq.
destruct(bool_decide(f=strlit "mpt_set"))eqn:C.
{ apply bool_decide_spec in C;subst;intros[= <-].
assert(L:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact U. }
destruct(bool_decide(f=strlit "mpt_root"))eqn:C2.
{ apply bool_decide_spec in C2;subst;intros[= <-].
assert(L:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact R. }
intros Q;apply Yfu;exact(@Yhkf F f ps p sh n D Q).
Qed.
End QDs.

Module QUn.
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
Import QBx.
Section OpenLoops.
Variable symbolic:exp 64->prog 64->option YadG.
Fixpoint symbolic_loop_quote(env:mlstring->option YadG) (p:prog 64):option YadG:=
Yc2g(YI p) (match p with
|Dec _ _ _ q=>symbolic_loop_quote env q
|Seq a b=>YbzP(symbolic_loop_quote env a)(symbolic_loop_quote env b)
|If _ a b=>Ycqb YcXG(symbolic_loop_quote env a)(symbolic_loop_quote env b)
|DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>YbzP(env f)(symbolic_loop_quote env q)
|panLang.Call _ f _=>env f
|While g b=>symbolic g b
|_=>Some(Y4v 0)end).
Theorem Yfct loops prices env callee:(forall g b,YU1 prices(symbolic g b)(loops g b)) ->(forall f,YU1 prices(env f)(callee f)) ->
forall p,YU1 prices(symbolic_loop_quote env p)(normal_quote_using loops callee p).
Proof.
intros Loops Calls;fix IH 1;intro p;destruct p;apply YdMV;try solve[exact(Yaew prices(Some 0))|apply Loops|apply IH|apply Ya0D;apply IH|apply YdFT;apply IH|apply Ya0D;[apply Calls|apply IH]].
destruct o as[[dst[[tag[key h]]|]]|];try apply Calls;apply Ya0D;[apply Calls|apply IH].
Qed.

End OpenLoops.
Definition YdIB(loops:exp 64->prog 64->option N):=
symbolic_loop_quote(fun g b=>option_map Y4v(loops g b)).
Lemma YeMx loops prices env callee:(forall f,YU1 prices(env f)(callee f)) ->
forall p,YU1 prices(YdIB loops env p)(normal_quote_using loops callee p).
Proof. apply Yfct;intros;apply Yaew. Qed.
End QUn.

Module QqE.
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
Import QDs Qut QqF QbP.
Definition Yj6Z:=List.map strlit["rlp_bytes_encoded_len";"rlp_word_encoded_len";"withdrawal_rlp_len";"block_rlp_length";"rlp_finish_list";"encode_withdrawal_rlp";"encode_execution_requests";"sha256_state_init";"sha256_block";"bswap64";"st_be32";"st_be64";"sha256_finish";"sha256";"compute_requests_hash"].
Definition Yj7o:=fold_left YaFd Yj6Z(YaOm |+ (strlit "sha256",Yg6j)).
Definition Yb55:=Ybye Yj7o.
Definition YcSD(trie:N)f:=if bool_decide(f=strlit "build_mpt_indexed")then Some trie else Yb55 f.
Import QUn QBx.
Definition YdeY:=counted_loop_extra Yb55 1.
Definition Yf6n trie:=normal_quote_using YdeY(YcSD trie) (Yh guestFn_payload_header).
Definition Yfcs f:=if bool_decide(f=strlit "build_mpt_indexed")then Some(0,[f])
else option_map Y4v(Yb55 f).
Definition YaVX:=27726207308597639136739510229484723174299859.
Example header_structure:YdIB YdeY Yfcs(Yh guestFn_payload_header)=Some(YaVX,[strlit "build_mpt_indexed";strlit "build_mpt_indexed"]).
Proof. vm_compute;reflexivity. Qed.
Lemma Yi2x trie:Yf6n trie=Some(YaVX+2*trie).
Proof.
assert(C:forall f,YU1(fun _=>trie) (Yfcs f) (YcSD trie f)).
{ intros f;unfold Yfcs,YcSD;destruct(bool_decide _);[|apply Yaew].
intros t[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity. }
pose proof(YeMx _ _ _ _ C _ _ header_structure)as H;unfold Yf6n;rewrite H;f_equal;
change(YaVX+(trie+(trie+0))=YaVX+2*trie);lia.
Qed.
Lemma YeQz {F}:@Ydk F Yb55.
Proof.
apply Yc7f;apply(YoB YaFd(@YK0 F) (@YcGV F)).
apply YasG;[apply Ycoy|exact Ylaq].
Qed.
Lemma YlNu {F} p:@loop_obligations YdeY F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[loop_obligations];try exact I;try solve[split;apply IH|apply IH].
- intros extra Q;unfold YdeY in Q;cbn[counted_loop_extra]in Q.
destruct(normal_quote_using _ Yb55 p)as[n|]eqn:B;[|discriminate].
exact(Yd1Z _ _ _ _ Q(YAk _ _(@YeQz F)_ _(YVN p)B)).
- destruct o as[[dst[[tag[v handler]]|]]|];try exact I;apply IH.
Qed.
Local Opaque Yb55.
End QqE.

Module Qpc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb0 Qbl Q3I QJ Qb3 Qb6 Qay QaH QdG QN QT QQ Qa5 Qam Qc2.
Open Scope N_scope.
Definition Ye3s(processing:N)f:=if bool_decide(f=strlit "process_transaction")then Some processing
else if bool_decide(f=strlit "decode_transaction")then Some Ybur else None.
Lemma row_quote processing:YdL(Ye3s processing)Yd1=Some(26+Ybur+processing).
Proof.
change(Some(14+(Ybur+(1+(1+(1+((3+processing)+(1+(1+4))))))))=Some(26+Ybur+processing));f_equal;lia.
Qed.
Lemma priced_row {F} root(start:state 64 F)processing:
Ycj root start Yar processing -> Ycj root start Yd1(26+Ybur+processing).
Proof.
intro P;refine(YSo root start _ _ _ _ _(YVN _) (row_quote processing)).
intros f ps p sh n D;unfold Ye3s;destruct(bool_decide(f=strlit "process_transaction"))eqn:C.
{ apply bool_decide_spec in C;subst;intros[= <-].
assert(L:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yar,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact P. }
destruct(bool_decide(f=strlit "decode_transaction"))eqn:C2;[|discriminate].
apply bool_decide_spec in C2;subst;intros[= <-].
assert(L:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_transaction,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;apply Yfu,YjBE.
Qed.
Import Qib.
Section LoopCredit.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable credit:state 64 F->N.

 


Definition row_fixed:=30+Ybur.





End LoopCredit.
Import GasLimit.
Section FundedLoop.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variables(available credit:state 64 F->N).






End FundedLoop.
End Qpc.

Module Qxn.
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
Import QDs Qut QqF QbP.
Import QqE QUn QBx Qpc.
Definition Yedu:=List.map strlit["lst_new";"htab_new";"bal_init";"state_fresh_tx";"track_ancestor_access";"add_to_bloom";"logs_bloom";"validate_block_access_list_gas_limit";"max"].
Definition YedG:=fold_left YtH Yedu Ya1b.
Definition outside_price f:=match YaZ YedG f with Some n=>Some n|None=>Yb55 f end.
Import Qb0.
Definition Y9P:=List.map strlit["process_unchecked_system_transaction";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed"].
Definition Yady:=strlit "$transaction_loop".
Definition YaFP:=List.map strlit["process_unchecked_system_transaction";"process_unchecked_system_transaction";"$transaction_loop";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Definition Yedy:=370039900350725829049161433898367866962774903232904086765344000339461.
Definition Ygxp f:=if existsb(fun k=>bool_decide(f=k))Y9P then Some(0,[f])else option_map Y4v(outside_price f).
Definition YdJS(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))Y9P then Some(cost f)else outside_price f.
Definition YhMd cost:=normal_quote_using(fun _ _=>Some(cost Yady)) (YdJS cost)Yjd.
Definition Ydj3 cost:=open_value cost(Yedy,YaFP).
Lemma YhL6:symbolic_loop_quote(fun _ _=>Some(0,[Yady]))Ygxp Yjd=Some(Yedy,YaFP).
Proof. vm_compute;reflexivity. Qed.
Lemma named_quote cost f:YU1 cost(Some(0,[f])) (Some(cost f)).
Proof. intros t[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity. Qed.
Theorem YhLi cost:YhMd cost=Some(Ydj3 cost).
Proof.
refine(Yfct _ _ _ _ _ _ _ _ _ YhL6).
- intros;apply named_quote.
- intro f;unfold Ygxp,YdJS;destruct(existsb _ _);[apply named_quote|apply Yaew].
Qed.
Lemma Ygxm {F}:@Ydk F outside_price.
Proof.
assert(Env:@Ydk F(YaZ YedG)).
{ exact(YaBb YtH(fun m=>@Ydk F(YaZ m))Yedu
(fun a b H _=>YIh a b H)Yedu Ya1b(fun b H=>H)YcEV). }
intros f args p sh n D;unfold outside_price;destruct(YaZ YedG f)eqn:P;[intros[= <-];exact(Env _ _ _ _ _ D P)|exact(YeQz _ _ _ _ _ D)].
Qed.
Local Opaque outside_price.
Definition Yafd {F} root(start:state 64 F)cost:=forall f args p sh,List.In f Y9P ->
FLOOKUP Yi f=Some(args,(p,sh)) ->Ycj root start p(cost f).
Theorem YkrS {F} root(start:state 64 F)cost:
Yafd root start cost -> Ycj root start YeU(4+cost Yady) ->
Ycj root start Yjd(Ydj3 cost).
Proof.
intros Calls Loop;refine(Y6m root start(fun _ _=>Some(cost Yady)) (YdJS cost)_ Yjd _ _(YhLi cost)).
- intros f ps p sh n D;unfold YdJS;destruct(existsb(fun k=>bool_decide(f=k))Y9P)eqn:H.
+ intros[= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply Yfu;exact(Ygxm _ _ _ _ _ D Q).
- unfold Yjd,Yh;cbn[guestFn_execute_block body reached_loops].
repeat apply conj;try exact I;intros extra H;apply(f_equal(fun o:option N=>match o with Some n=>n|None=>0 end))in H;cbn beta iota in H;subst extra;exact Loop.
Qed.
End Qxn.

Module QKC.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qam Qc2 QaM QaX Qhj QU QJ QT QnN Qfb QdQ.
Open Scope N_scope.
Definition YaOR:=Yh guestFn_calculate_intrinsic_cost.
Definition YhG2:=match declaration_named(strlit "base_regular_gas")YaOR with
|Some p=>p|None=>Skip end.


Lemma Yjif {F} (s t:state 64 F)ret recipient tokens:
Ya s(strlit "recipient_regular_gas")recipient ->
Ya s(strlit "total_floor_tokens")tokens ->
evaluate(YhG2,s)=(Some(panSem.Return ret),t) ->
exists regular,ret=panSem.RStruct[regular;ValWord(n2w 0);
ValWord(tokens*n2w 16+(n2w 12000+recipient))%w].
Proof.
intros Recipient Tokens Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(base & u & B & Rest & _).
cbn[eval extra.OPT_MMAP]in B;rewrite Recipient in B.
change(Some(ValWord(n2w 12000+(recipient+n2w 0))%w)=Some base)in B.
rewrite(proj1 WORD_ADD_0)in B;injection B as <-.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(regular & v & _ & Rest' & _).
destruct(returned_decl _ _ _ _ _ _ _ Rest')as(floor & z & Fl & Done & _).
cbn[eval extra.OPT_MMAP locals set_var set_locals]in Fl;rewrite !FLOOKUP_UPDATE in Fl;rewrite Tokens in Fl.
change(Some(ValWord((tokens*n2w 16)+((n2w 12000+recipient)+n2w 0))%w)=Some floor)in Fl.
rewrite(proj1 WORD_ADD_0)in Fl;injection Fl as <-.
apply Yuw in Done;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Done;rewrite !FLOOKUP_UPDATE in Done.
exists regular;injection Done as <-;reflexivity.
Qed.





 
End QKC.

Module Qyj.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QKC Qhj Qam Qc2 QaM Qa8 QJ Qaa QT QN QdQ QcN.
Open Scope N_scope.
Definition Yfg3:=Yh guestFn_validate_transaction.
Definition validate_tail:=match Yfg3 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition return_mark(p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Example validated_return:prefix_target return_mark[strlit "ic"]validate_tail=Some(panLang.Return(loc "ic")).
Proof. reflexivity. Qed.






Import Q49 QbFl Q4S QaX Qat QU Qgk.
Import extra.
Import QY.
End Qyj.

Module Qyt.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Definition YlVa(update digest cap:N) (other:mlstring->N)f:=
if bool_decide(f=Yady)then row_fixed*16667+cap
else if bool_decide(f=strlit "build_mpt_indexed")then Yhke update digest else other f.
End Qyt.

Module Qkz.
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
Import QDs Qut QqF QbP.
Import QqE QUn QBx Qpc.
Import QXV.
Definition system_helpers:=List.map strlit["htab_new";"state_fresh_tx";"te_new";"msg_new";"is_zero_bytes";"ld_be64";"extract_deposit_data";"requests_append";"scratch_release";"frame_mem_release"].
Definition system_table:=fold_left YtH system_helpers QXV.access_leaf_table.
Definition YcDc:=YaZ system_table.
Definition YdRW:=counted_loop_extra YcDc 2.
Definition YgqY(allowed:list mlstring)f:=if existsb(fun k=>bool_decide(f=k))allowed then Some(0,[f])
else option_map Y4v(YcDc f).
Definition YeS8(allowed:list mlstring)cost f:=if existsb(fun k=>bool_decide(f=k))allowed then Some(cost f)else YcDc f.
Definition request_shape allowed fn:=YdIB YdRW(YgqY allowed) (Yh fn).
Definition YeVD:=List.map strlit["process_message_call";"incorporate_tx_into_block"].
Definition check_sites:=[strlit "process_unchecked_system_transaction"].
Definition Yf24:=[strlit "process_checked_system_transaction"].
Definition Yc3D:=4971464577897956904325267353802505861108327783672033485668820.
Definition Yeha:=4971464577897956904325267353802505861108327783663026656286374.
Definition YcRN:=1242866154889606434550655056883688600822341367964948145268068.
Lemma YkqE:request_shape YeVD guestFn_process_unchecked_system_transaction=Some(Yc3D,YeVD).
Proof. vm_compute;reflexivity. Qed.
Lemma checked_quote:request_shape check_sites guestFn_process_checked_system_transaction=Some(Yeha,check_sites).
Proof. vm_compute;reflexivity. Qed.
Lemma YiVm:request_shape Yf24 guestFn_process_general_purpose_requests=
Some(YcRN,List.repeat(strlit "process_checked_system_transaction")4).
Proof. vm_compute;reflexivity. Qed.
Lemma YfcU {F}:@Ydk F YcDc.
Proof.
exact(YaBb YtH(fun m=>@Ydk F(YaZ m))system_helpers
(fun a b H _=>YIh a b H)system_helpers QXV.access_leaf_table(fun b H=>H)QXV.Yfly).
Qed.
Lemma YkIC {F} p:@loop_obligations YdRW F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[loop_obligations];try exact I;try solve[split;apply IH|apply IH].
- intros extra Q;unfold YdRW in Q;cbn[counted_loop_extra]in Q.
destruct(normal_quote_using _ YcDc p)as[n|]eqn:B;[|discriminate].
exact(Yd1Z _ _ _ _ Q(Yacr _ 1 YfcU _ _ B)).
- destruct o as[[dst[[tag[v handler]]|]]|];try exact I;apply IH.
Qed.
Local Opaque YcDc.
Definition Yd0U {F} root(start:state 64 F)allowed cost:=forall f args p sh,
List.In f allowed ->FLOOKUP Yi f=Some(args,(p,sh)) ->Ycj root start p(cost f).
Theorem YeS9 {F} root(start:state 64 F)allowed cost fn profile:
Yd0U root start allowed cost -> request_shape allowed fn=Some profile ->
Ycj root start(Yh fn) (open_value cost profile).
Proof.
intros Calls Q;refine(YSo root start YdRW(YeS8 allowed cost)_ _ _(YkIC _)_).
- intros f args p sh n D;unfold YeS8;destruct(existsb _ allowed)eqn:E.
+ intros[= <-];apply existsb_exists in E as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro V;apply Yfu;exact(YfcU _ _ _ _ _ D V).
- refine(YeMx _ _ _ _ _ _ _ Q);intro f;unfold YgqY,YeS8.
destruct(existsb _ allowed);[|apply Yaew].
intros x[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity.
Qed.
Definition Ybi2 message merge:=Yc3D+message+merge.
Definition YdmM message merge:=Yeha+Ybi2 message merge.
Definition YcnT message merge:=YcRN+4*YdmM message merge.
Ltac use_decl D fn body args result H:=
let L:=fresh in assert(L:FLOOKUP Yi(strlit fn)=Some(args,(Yh body,result)))by(vm_compute;reflexivity);
rewrite L in D;injection D as _ <- _;exact H.
Lemma YgKZ {F} root(start:state 64 F)message merge:
Ycj root start(Yh guestFn_process_message_call)message ->
Ycj root start(Yh guestFn_incorporate_tx_into_block)merge ->
Ycj root start(Yh guestFn_process_unchecked_system_transaction) (Ybi2 message merge).
Proof.
intros M B;set(cost:=fun f=>if bool_decide(f=strlit "process_message_call")then message else merge).
assert(Env:Yd0U root start YeVD cost).
{ intros f ps p sh Mem D;change(strlit "process_message_call"=f \/strlit "incorporate_tx_into_block"=f \/ False)in Mem.
destruct Mem as[<-|[<-|[]]].
- change(Ycj root start p message);use_decl D "process_message_call" guestFn_process_message_call[(strlit "msg",One)]One M.
- change(Ycj root start p merge);use_decl D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block(@nil(mlstring*shape))One B. }
pose proof(YeS9 _ _ _ _ _ _ Env YkqE)as W.
change(Ycj root start(Yh guestFn_process_unchecked_system_transaction) (Yc3D+(message+(merge+0))))in W.
unfold Ybi2;replace(Yc3D+message+merge)with(Yc3D+(message+(merge+0)))by lia;exact W.
Qed.
Lemma Yh0A {F} root(start:state 64 F)message merge:
Ycj root start(Yh guestFn_process_unchecked_system_transaction) (Ybi2 message merge) ->
Ycj root start(Yh guestFn_process_checked_system_transaction) (YdmM message merge).
Proof.
intro U;set(cost:=fun _:mlstring=>Ybi2 message merge).
assert(Env:Yd0U root start check_sites cost).
{ intros f ps p sh[<-|[]]D;use_decl D "process_unchecked_system_transaction" guestFn_process_unchecked_system_transaction
[(strlit "target",One);(strlit "data",One);(strlit "data_n",One)]One U. }
pose proof(YeS9 _ _ _ _ _ _ Env checked_quote)as W.
change(Ycj root start(Yh guestFn_process_checked_system_transaction) (Yeha+(Ybi2 message merge+0)))in W.
rewrite N.add_0_r in W;exact W.
Qed.
Theorem YiVn {F} root(start:state 64 F)message merge:
Ycj root start(Yh guestFn_process_message_call)message ->
Ycj root start(Yh guestFn_incorporate_tx_into_block)merge ->
Ycj root start(Yh guestFn_process_general_purpose_requests) (YcnT message merge).
Proof.
intros M B;pose proof(Yh0A _ _ _ _(YgKZ _ _ _ _ M B))as C.
set(cost:=fun _:mlstring=>YdmM message merge).
assert(Env:Yd0U root start Yf24 cost).
{ intros f ps p sh[<-|[]]D;use_decl D "process_checked_system_transaction" guestFn_process_checked_system_transaction[(strlit "target",One)]One C. }
pose proof(YeS9 _ _ _ _ _ _ Env YiVm)as W.
set(v:=YdmM message merge)in *.
change(Ycj root start(Yh guestFn_process_general_purpose_requests) (YcRN+(v+(v+(v+(v+0))))))in W.
unfold YcnT;fold v;replace(YcRN+4*v)with(YcRN+(v+(v+(v+(v+0)))))by lia;exact W.
Qed.
End Qkz.

Module QaFd.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbp Qrd QgZ Qay QaH QdG QU QT QN Qav Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qar1 QbMD QahO QajO QaM Qbu QQ.





Definition YhTj:=(YhtO-1+83+4+48+99)/100.



 
End QaFd.

Module Qdi.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qf2 Qa5.
Import Qbj Qdu QbmG.
Definition YbM {F} (s t:state 64 F)k:=
exists mid u j,evaluate(Ygf,Ya2 s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\ Yl mid=Yl s /\
evaluate(Ybv,mid)=(None,u) /\ source_work YI Ybv mid=Some j /\
Yl t=Yl u /\ (k=12+j \/ k=19+j \/ k=31+j).
Lemma Yf0H {F} (s t:state 64 F):
Yl t=Yl s -> Y5A s -> Y5A t.
Proof.
intros Same Mark;change(Y5A(Yl t));rewrite Same;exact Mark.
Qed.
Theorem YdZn {F} (s t:state 64 F)k:
Y5A s -> evaluate(YU,s)=(None,t) -> source_work YI YU s=Some k ->
exists mid u j,evaluate(Ygf,Ya2 s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\ Yl mid=Yl s /\
evaluate(Ybv,mid)=(None,u) /\ source_work YI Ybv mid=Some j /\
Yl t=Yl u /\ k=12+j.
Proof.
intros Stop E W;destruct(YatD _ _ _ _ _ _ _ E W)as(v & u & n & [= <-] & Body & N & -> & K).
destruct(YaaR _ _ _ _ _ Body N)as(mid & j & h & Sel & J & Fin & H & ->).
destruct(Yllc(Ya2 s)mid j Stop Sel J)as(-> & ->).
exists(set_var(strlit "done")(ValWord(n2w 1))(Ya2 s)),u,h.
split;[exact Sel|];split;[apply YaS|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|change(k=2+(1+9+h))in K;lia]]]]].
Qed.
Theorem YcUX {F} (s t:state 64 F)k:
code s=Yi -> evaluate(YU,s)=(None,t) -> source_work YI YU s=Some k ->
YbM s t k \/
exists pc(b:word 8)z j,let at_call:=Ybj(Ya2 s)pc in let entry:=YaY at_call(w2w b)in
eval s(Ya7(strlit "ev")0)=Some pc /\ eval at_call Yan=Some(ValWord(w2w b)) /\
source_work YI dispatcher entry=Some j /\
((exists rv,evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ Yl t=Yl z /\ k=44+j) \/
(exists exn h,evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\
Y5A t /\ h<=95 /\ k=44+j+h)).
Proof.
intros C E W;destruct(Ynt _ _ _ C E W)as[Done|(pc & u & b & n & Pc & Byte & Call & N & End & ->)];[left;exact Done|right].
set(at_call:=Ybj(Ya2 s)pc)in *.
destruct(YgY at_call u _ n C Byte Call N)as(z & j & J & [(rv & Run & -> & ->)|(exn & h & Run & Handler & H & ->)]).
- exists pc,b,z,j;split;[exact Pc|split;[exact Byte|split;[exact J|left;exists rv;split;[exact Run|split;[exact End|lia]]]]].
- exists pc,b,z,j;split;[exact Pc|split;[exact Byte|split;[exact J|right;exists exn,h;split;[exact Run|]]]].
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
split;[apply(Yf0H u t End);exact(Yeuy caught u Cz Handler)|].
split;[exact(QG9.YZv YI 3 _ _ YajH caught h Cz H)|lia].
Qed.
End Qdi.

Module Qek.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qf2 Qa5.
Import Qbj Qdu QbmG.
Import Qdi.
Inductive frame_event:Type:=
| frame_cleanup(work:N)
| opcode_returned(op:word 8) (dispatch:N)
| opcode_failed(op:word 8) (dispatch handler:N).
Definition Ya3Z e:=match e with
|frame_cleanup j=>4+j | opcode_returned _ j=>48+j |opcode_failed _ j h=>48+j+h end.
Fixpoint events_work es:=match es with[]=>0 | e::tl=>Ya3Z e+events_work tl end.




Definition Ysm {F} (s t:state 64 F)e:Prop:=match e with
| frame_cleanup j=>YbM s t j
| opcode_returned b j=>exists pc z rv,let at_call:=Ybj(Ya2 s)pc in
let entry:=YaY at_call(w2w b)in eval s(Ya7(strlit "ev")0)=Some pc /\
eval at_call Yan=Some(ValWord(w2w b)) /\ source_work YI dispatcher entry=Some j /\
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ Yl t=Yl z
| opcode_failed b j h=>exists pc z exn,let at_call:=Ybj(Ya2 s)pc in
let entry:=YaY at_call(w2w b)in eval s(Ya7(strlit "ev")0)=Some pc /\
eval at_call Yan=Some(ValWord(w2w b)) /\ source_work YI dispatcher entry=Some j /\
evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\ Y5A t /\ h<=95
end.
Inductive frame_events {F}:state 64 F->state 64 F->list frame_event->Prop:=
| events_end s:eval s Yap=Some(ValWord(n2w 0)) -> frame_events s s[]
| events_next s u t e es:Yal Yap s=true -> Ysm(dec_clock s)u e ->
evaluate(YU,dec_clock s)=(None,u) ->
(exists j,source_work YI YU(dec_clock s)=Some j /\ 4+j=Ya3Z e) ->
frame_events u t es -> frame_events s t(e::es).
Lemma Ya4q {F} (s t:state 64 F)k:
code s=Yi -> evaluate(YU,s)=(None,t) -> source_work YI YU s=Some k ->
exists e,Ysm s t e /\ 4+k=Ya3Z e /\ (Y5A s -> exists j,e=frame_cleanup j).
Proof.
intros C E W;destruct(classical_dec(Y5A s))as[Stop|Live].
- destruct(YdZn _ _ _ Stop E W)as(mid & u & j & Select & D & Same & End & J & Final & K).
exists(frame_cleanup k);split;[exists mid,u,j;repeat split;try assumption;auto|split;[reflexivity|eauto]].
- destruct(YcUX _ _ _ C E W)as[Cleanup|(pc & b & z & j & Pc & Byte & J & [(rv & Run & Final & ->)|(exn & h & Run & Stop & H & ->)])].
+ exists(frame_cleanup k);split;[exact Cleanup|split;[reflexivity|eauto]].
+ exists(opcode_returned b j);split;[exists pc,z,rv;auto|split;[cbn[Ya3Z];lia|contradiction]].
+ exists(opcode_failed b j h);split;[exists pc,z,exn;auto 8|split;[cbn[Ya3Z];lia|contradiction]].
Qed.
End Qek.

Module QbRt.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QaFd QahO Qar1 QajO Qek Qa1 Qca QaK Qdi Qbj QQ Qay QaH QT Qak Qbp Qrd QU Qac Qbu QaM.
Open Scope N_scope.

Definition YcGj(b:word 8):=(w2n b=?244) || (w2n b=?250).
Definition Ykgf e:=match e with opcode_returned b _=>YcGj b | _=>false end.





 
Inductive access_row {F} (s t:state 64 F) : frame_event -> N -> N -> N -> Prop :=
| other_access_row e : Ykgf e=false -> Ysm s t e -> access_row s t e 0 0(Ya3Z e)
| paid_access_row b j pc z rv f paid next inner before after fee prefix remainder(suffix:state 64 F) :
YcGj b=true ->
let at_call:=Ybj(Ya2 s)pc in let entry:=YaY at_call(w2w b)in
eval s(Ya7(strlit "ev")0)=Some pc -> eval at_call Yan=Some(ValWord(w2w b)) ->
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) -> Yl t=Yl z ->
source_work YI dispatcher entry=Some j ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
Yflo(Yh f) (set_locals FEMPTY(dec_clock entry))paid next inner before after fee ->
caller_path Yd9u(after_access(Yh f))suffix(Yh f) (set_locals FEMPTY(dec_clock entry)) ->
source_work YI(after_access(Yh f))suffix=Some remainder ->
48+j=prefix+remainder -> prefix<=YhTj*w2n fee ->
access_row s t(opcode_returned b j) (w2n fee)prefix remainder.



Inductive access_trace {F}:state 64 F -> state 64 F -> list frame_event -> list N -> list N -> list N -> Prop :=
| access_end s:access_trace s s[] [] [] []
| access_next s u t e es fee prefix rest fees prefixes rests:
access_row(dec_clock s)u e fee prefix rest -> evaluate(YU,dec_clock s)=(None,u) ->
access_trace u t es fees prefixes rests -> access_trace s t(e::es) (fee::fees) (prefix::prefixes) (rest::rests).
End QbRt.

Module Qqs.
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
Import asm.
Import QaM QJ Qhj Qak QY QaF QiG QaJ Qa7 Qfb QT QU.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yirq(p:prog 64):=match p with Seq(If _ _ _)_=>true|_=>false end.
Definition Yiru:=List.map strlit["gas";"reservoir"].
Definition YaAN:=match prefix_target Yirq Yiru(Yh guestFn_generic_call)with
| Some p=>p | None=>panLang.Skip end.
Definition Yt5 off key:=panLang.Store(Yfl(strlit "ev")off)
(Op Add[Ya7(strlit "ev")off;Var Local(strlit key)]).
Definition Yw8:=match YaAN with Seq(If g(Seq _(Seq _ tail))panLang.Skip)q=>(g,tail,q)
| _=>(panLang.Const(n2w 0),panLang.Skip,panLang.Skip)end.
Definition YirE tail:=Seq(Yt5 64 "gas") (Seq(Yt5 72 "reservoir")tail).



Definition YgjE(e:exp 64):=match e with panLang.Const w=>bool_decide(w=n2w 1)|_=>false end.
Lemma YeEp {F} (s t:state 64 F)v :
evaluate(snd Yw8,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 1).
Proof.
apply(YK8 YgjE(fun v=>v=ValWord(n2w 1))).
- intros e T st x E;destruct e;try discriminate T;apply bool_decide_spec in T;subst;injection E;auto.
- reflexivity.
Qed.




Lemma YaYZ {F} (s t:state 64 F)off key :
evaluate(Yt5 off key,s)=(None,t) ->
exists ev a b,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Ya s(strlit key)b /\
Yj s ev off=panSem.Word a /\ Yj t ev off=panSem.Word(a+b)%w /\
(forall x,x<>(ev+n2w off)%w -> memory t x=memory s x).
Proof.
intro E;destruct(Yuk _ _ _ _ E)as(v & V).
destruct(YDM _ _ _ _ V)as(a & b & A & B & ->).
destruct(FLOOKUP(globals s)(strlit "ev"))as[[[ev]|fs|tag fs]|]eqn:P;
try solve[unfold Ya7,Yfl in A;cbn[eval extra.OPT_MMAP]in A;rewrite P in A;discriminate].
exists ev,a,b;split;[reflexivity|split;[exact B|]].
pose proof(Ydy s _ ev off P)as Addr.
split;[exact(Ym5 _ _ _ _ Addr A)|exact(proj2(YbE _ _ _ _ _ _ Addr V E))].
Qed.

 
End Qqs.

Module Qv6.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qqs Qbu QaM Qay QaH QdG QT QJ QQ Qdn Qb6 QqD QPo.
Open Scope N_scope.


Definition YOy:=YirE(snd(fst Yw8)).


Import Qa8 Qbl.


Local Opaque YI evaluate source_work Yh.
End Qv6.

Module QkZ.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Open Scope N_scope.
Definition Yhe(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "generic_call")|_=>false end.
Definition YdN p:=before_mark Yhe p.
Definition Yj9 p:=match prefix_target Yhe[]p with Some(DecCall _ _ _ args q)=>(args,q)|_=>([],Skip)end.
Import extra.
Import finite_map.
Import QJ Qa8 Qbl.
Definition Y2l p:=let '(args,q):=Yj9 p in DecCall(strlit "started")One(strlit "generic_call")args q.




Definition YhIY:=9942929155795913808849599892253760723394554302685421378526551.





Local Opaque evaluate source_work.
End QkZ.

Module QG2.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Open Scope N_scope.
Import finite_map.
Import QN QkZ QJ Qa8 Qbl.
Local Opaque evaluate source_work Yi Yh.
Lemma YajO(vs:list(panSem.v 64))b ls rt :
lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)) -> b=Yh guestFn_generic_call.
Proof.
unfold lookup_code.
assert(D:exists ps,FLOOKUP Yi(strlit "generic_call")=Some(ps,(Yh guestFn_generic_call,One))).
{ eexists;vm_compute;reflexivity. }
destruct D as(ps & D);rewrite D;destruct(_ && _)%bool;[congruence|discriminate].
Qed.

Definition YjpY:=YhIY+51.
End QG2.

Module Qbyt.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.


Import QL6 Qid.
Lemma Yg7P {F} n p(s t:state 64 F)v:
evaluate(p,s)=(Some(panSem.Return v),t) ->exists u,locals u=locals s /\
evaluate(after_stores n p,u)=(Some(panSem.Return v),t).
Proof.
revert p s;induction n as[|n IH];intros p s Run;[exists s;auto|].
destruct p;try(exists s;split;[reflexivity|exact Run]).
destruct p1;try(exists s;split;[reflexivity|exact Run]).
destruct(YcM _ _ _ _ _ _ Run)as(u & Store & More).
destruct(IH _ _ More)as(z & Loc & Tail).
exists z;split;[rewrite Loc;exact(proj1(Ybi _ _ _ _ Store))|exact Tail].
Qed.
Definition YfoD:=List.skipn 2 Ybie.
Example length_store_suffix:after_stores 9 YawQ=
Seq(Store(message_slot 96)(local_arg "data_n")) (write_fields YfoD YbXJ).
Proof. reflexivity. Qed.
Theorem YjGS {F} (s t:state 64 F)m parent gas bank n transfer ret:
Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->
Yake s gas bank ->Ya s(strlit "data_n")n ->
Ya s(strlit "transfer")transfer ->
evaluate(YawQ,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\Yj t m 96=panSem.Word n /\Yj t m 136=panSem.Word transfer.
Proof.
intros M P(Sc & G & B & V & tr & stat & dis & Tr & St & Dis)N Tr' E;unfold Ya in Tr';rewrite Tr in Tr';injection Tr' as <-.
destruct(Yg7P 9 _ _ _ _ E)as(u & Loc & Run).
rewrite length_store_suffix in Run;destruct(YcM _ _ _ _ _ _ Run)as(v & Store & More).
destruct(local_store_frame u v m(strlit "data_n")n 96 ltac:(unfold Ya;rewrite Loc;exact M)
ltac:(unfold Ya;rewrite Loc;exact N)Store)as(Lv & Cell & Other).
assert(Sv:scalar_inputs v)by(unfold scalar_inputs,Ya;rewrite Lv,Loc;exact Sc).
destruct(YbmW YfoD _ _ _ m ret ltac:(unfold Ya;rewrite Lv,Loc;exact M)
Sv ltac:(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12)More)as(z & Lz & Keep & End).
assert(L:locals z=locals s)by congruence.
destruct(YdrC z t m parent tr stat dis ret)as(d & Old & Result & Depth & Flag & Last);
try solve[unfold Ya;rewrite L;assumption];try exact End.
split;[exact Result|split;[|exact Flag]];unfold Yj;rewrite Last,Keep;[exact Cell| |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
Qed.



Theorem YdmY {F} (s t:state 64 F)fp sp gas bank n transfer ret:
code s=Yi ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
Yake s gas bank ->Ya s(strlit "data_n")n ->
Ya s(strlit "transfer")transfer ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\Yj t m 96=panSem.Word n /\Yj t m 136=panSem.Word transfer.
Proof.
intros C Sp Fp Order Args N T E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
destruct(YPI _ _ _ Read)as([parent] & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & V & Look & New & Fields & ->).
injection V as <-.
assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[code set_var set_locals]in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?st)=_=>destruct(Yb4d st u fp sp val C Sp Fp Order New)as(m & -> & _)end.
lazymatch type of Fields with evaluate(_,?st)=_=>exists m;exact(YjGS st z m parent gas bank n transfer ret eq_refl eq_refl
(YbWx s u parent m gas bank Args)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T)Fields)end.
Qed.
End Qbyt.
