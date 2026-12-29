From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0007 ProofBatch0001 ProofBatch0003 ProofBatch0006.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast ByteCodec HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Stdlib Require List.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.
From InitE.Baseline Require BitmapImageFacts SourceMemoryInstallation.

Module Qll.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QhP.
Open Scope N_scope.
Import Qag Qcv QT.
Import Ast.
Import Qik.
Import QmZ QaC QaP QaY QT.
Definition inactive {F} key(s:state 64 F) := Ya s key(n2w 0).
Definition Yf5j {F} key(s t:state 64 F) := inactive key t \/ Yaek(globals t)<Yaek(globals s).
Definition Ykie {F} key p := forall(s t:state 64 F),code s=Yi -> inactive key s ->
evaluate(p,s)=(None,t) -> Yf5j key s t.

Definition YgDv allow key p := globals_check allow p && QaP.framed key p.
Definition Yc8l(args:list(exp 64)) := match args with[Const w]=>8<=?w2n w|_=>false end.
Fixpoint progress_after_reset allow key(p:prog 64) := match p with
| Seq a b=>YgDv allow key a && progress_after_reset allow key b
| If _ a b=>progress_after_reset allow key a && progress_after_reset allow key b
| Dec name _ _ b=>bool_decide(name<>key) && progress_after_reset allow key b
| DecCall name _ f args b=>if bool_decide(f=strlit "scratch_alloc")then
Yc8l args && globals_check allow b
else bool_decide(name<>key) && allow f && progress_after_reset allow key b
| _=>QaP.framed key p end.

Lemma YdEG {F} key name v(s u:state 64 F) : name<>key -> inactive key s ->
inactive key(set_var name v(set_locals(locals s)u)).
Proof. intros D I;unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _);congruence || exact I. Qed.
Lemma Yb2v {F} key name(s z:state 64 F) : name<>key -> inactive key z -> inactive key(YcP s z name).
Proof. intros D I;unfold inactive,Ya,YcP;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;
destruct(decide _);congruence || exact I. Qed.
Lemma Ykaj {F} allow key p : @global_env F allow -> YgDv allow key p=true ->
forall(s t:state 64 F),code s=Yi -> inactive key s -> evaluate(p,s)=(None,t) ->
inactive key t /\ globals t=globals s.
Proof.
intros Env C s t Code Old E;apply Bool.andb_true_iff in C as[G Fr];split;
[unfold inactive,Ya;rewrite(Ybl key p Fr s t None E Logic.I);exact Old|
exact(globals_check_sound _ Env _ G s t _ Code E)].
Qed.
Lemma Yg2x {F} args(s:state 64 F)vs : Yc8l args=true ->
extra.OPT_MMAP(eval s)args=Some vs -> exists bytes,vs=[ValWord bytes] /\ 8<=w2n bytes.
Proof.
destruct args as[|e[|e2 es]];try discriminate;destruct e;try discriminate;
cbn[Yc8l extra.OPT_MMAP eval];intros Size[= <-];exists w;split;[reflexivity|apply N.leb_le,Size].
Qed.
Local Opaque Yi evaluate.
Theorem Ykid {F} allow key : @global_env F allow ->
forall p,progress_after_reset allow key p=true -> @Ykie F key p.
Proof.
intros Env p;induction p;cbn[progress_after_reset];
try solve[intros C s t Code I E;left;unfold inactive,Ya;rewrite(Ybl key _ C s t None E Logic.I);exact I].
- intros C st t Code I E;apply Bool.andb_true_iff in C as[D C];apply bool_decide_spec in D.
destruct(YdH _ _ _ _ _ _ E)as(v & u & _ & B & ->).
destruct(IHp C(set_var m v st)u Code(YdEG _ _ _ st st D I)B)as[H|H];
[left;apply Yb2v;assumption|right;exact H].
- intros C st t Code I E;apply Bool.andb_true_iff in C as[Ca Cb];destruct(Ya3 _ _ _ _ E)as(u & A & B).
destruct(Ykaj _ _ _ Env Ca _ _ Code I A)as[Old G];destruct(IHp2 Cb u t(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)Old B)as[H|H];
[left;exact H|right;rewrite <-G;exact H].
- intros C st t Code I E;apply Bool.andb_true_iff in C as[Ca Cb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[apply(IHp1 Ca st t Code I E)|apply(IHp2 Cb st t Code I E)].
- intros C st t Code I E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & u & z & Args & L & Run & B & ->);rewrite Code in L.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)as Cu.
destruct(bool_decide _)eqn:Alloc.
+ apply bool_decide_spec in Alloc;subst;apply Bool.andb_true_iff in C as[Size G];
destruct(Yg2x _ _ _ Size Args)as(w & -> & W).
right;change(Yaek(globals z)<Yaek(globals st)).
rewrite(globals_check_sound _ Env _ G(set_var m v(set_locals(locals st)u))_ _ Cu B).
exact(Yk3E _ _ _ _(dec_clock st)_ _ Code W L Run).
+ repeat rewrite Bool.andb_true_iff in C;destruct C as[[D Safe]Tail];apply bool_decide_spec in D.
pose proof(Env _ Safe _ _ _ _ L(set_locals ls(dec_clock st))_ _ Code Run)as G.
match type of B with evaluate(_,?entry)=_=>destruct(IHp Tail entry z Cu(YdEG _ _ _ st u D I)B)as[H|H]end.
* left;apply Yb2v;assumption.
* right;change(Yaek(globals z)<Yaek(globals st));change(Yaek(globals z)<Yaek(globals u))in H;rewrite G in H;exact H.
Qed.
End Qll.

Module QoF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QhP.
Open Scope N_scope.
Import Qag Qcv QT.
Import Ast.
Import Qik.
Definition YaJG allow f := match FLOOKUP Yi f with
| Some(_,(p,_))=>if Ylk allow p then grant f allow else allow | None=>allow end.
Lemma Ya7O {F} allow f : @read_env F allow -> @read_env F(YaJG allow f).
Proof.
intro Env;unfold YaJG;destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|exact Env].
destruct(Ylk allow p)eqn:Check;[|exact Env];apply YaBn;[exact Env|eapply YaxJ;eassumption].
Qed.
Definition YaVb := fold_left YaJG(map strlit["min";"mpt_fail";"memeq";"common_prefix_length"])no_reads.
Import QbP.
Lemma YNZ {F} : @read_env F YaVb.
Proof. exact(YoB YaJG(@read_env F) (@Ya7O F)_ _(@YgZ F)). Qed.
Definition Ydt0 := grant(strlit "node_invalidate")YaVb.
Lemma Yjiq : FLOOKUP Yi(strlit "node_invalidate") =
Some([(strlit "nd",One)],(Yh guestFn_node_invalidate,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma YfUF {F} : @global_env F Ydt0.
Proof.
intros f A;unfold Ydt0,grant in A;destruct(decide _)as[Eq|D].
- subst f. intros vs pc ls sh L. unfold lookup_code in L. rewrite Yjiq in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
assert(Empty:@global_env F(fun _=>false))by(intros n Bad;discriminate Bad).
exact(globals_check_sound(fun _=>false)Empty(Yh guestFn_node_invalidate)eq_refl).
- intros vs pc ls sh L s t r C E;exact(f_equal snd
(YNZ f A _ _ _ _ L s t r C E)).
Qed.
End QoF.

Module Qib.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QhP.
Open Scope N_scope.
Import Qag Qcv QT.
Import Ast.
Import Qik.
Import QmZ QaC QaP QaY QT.
Import Qll QoF QhB Qkn QaHN.
Import asm.
Import panLang.
Definition YiH := outer_step guestFn__mpt_delete_node_body.
Definition YaVc := match YiH with Seq _ p=>p | _=>panLang.Skip end.
Example erase_reset_site : YiH=Seq(Assign Local(strlit "go") (Const(n2w 0)))YaVc.
Proof. reflexivity. Qed.
Example erase_tail_progress : progress_after_reset Ydt0(strlit "go")YaVc=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiDb {F} (s t:state 64 F) : code s=Yi ->
evaluate(YiH,s)=(None,t) -> Yf5j(strlit "go")s t.
Proof.
intros C E;rewrite erase_reset_site in E;destruct(Ya3 _ _ _ _ E)as(u & Reset & Tail).
rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as <-|discriminate Reset].
match type of Tail with evaluate(_,?st)=_=>refine(Ykid _ _(@YfUF F)
YaVc erase_tail_progress st t C _ Tail)end.
unfold inactive,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition Ybq9 {F} (s:state 64 F) :=
if classical_dec(inactive(strlit "go")s)then 0 else Yaek(globals s).
Lemma Yfgv {F} dst f args(s t:state 64 F) : evaluate(panLang.Call(Some(dst,None))f args,s)<>(Some panSem.Continue,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate E];
destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E];destruct(clock s=?0);[discriminate E|];
rewrite fix_clock_evaluate in E;destruct(evaluate(pc,_))as[[exit|]u];[destruct exit|];try discriminate E;
destruct(negb _);[discriminate E|];destruct dst as[[k name]|];[destruct(is_valid_value _ _ _ _)|];discriminate E.
Qed.
Fixpoint no_continue_check(p:prog 64) := match p with
| Seq a b|If _ a b=>no_continue_check a && no_continue_check b
| Dec _ _ _ b|DecCall _ _ _ _ b=>no_continue_check b
| panLang.Call(Some(_,None))_ _=>true
| _=>body_without_continue p end.
Lemma YFQ {F} p : no_continue_check p=true -> forall(s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;cbn[no_continue_check];try apply Yd5F.
all:intros C st t E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[|discriminate];destruct(bool_decide _);[|discriminate];
destruct(evaluate(p,_))as[r u]eqn:B;injection E as -> _;exact(IHp C _ _ B).
- apply Bool.andb_true_iff in C as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(p1,st))as[[r|]u]eqn:L;[injection E as -> _;exact(IHp1 A _ _ L)|exact(IHp2 B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct o as[[dst[h|]]|];try exact(Yd5F _ C _ _ E);exact(Yfgv _ _ _ _ _ E).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate].
destruct(clock st=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u];[destruct exit|];try discriminate E.
destruct(_ && _)%bool;[|discriminate];destruct(evaluate(p,_))as[o z]eqn:B;injection E as -> _;exact(IHp C _ _ B).
Qed.
Import QQ.
Lemma YiCZ {F} (s:state 64 F)v r t :
mapped s -> eval s Yff=Some(ValWord v) -> v<>n2w 0 -> 0<clock s ->
evaluate(YiH,dec_clock s)=(r,t) -> r<>Some TimeOut ->
match r with None|Some panSem.Continue=>Ybq9 t<Ybq9 s | _=>0<Ybq9 s end.
Proof.
intros M G NZ Pos Run Good.
assert(Active:~inactive(strlit "go")s).
{ intro Z;unfold inactive,Ya in Z;cbn[Yff Yyv eval]in G;rewrite Z in G;injection G as <-;apply NZ;reflexivity. }
assert(Credit:Ybq9 s=Yaek(globals s))by(unfold Ybq9;destruct(classical_dec _);[contradiction|reflexivity]).
pose proof(Yk3F(globals s))as Bound.
destruct r as[exit|];[destruct exit|];rewrite Credit;try lia.
+ exfalso;exact(YFQ YiH eq_refl _ _ Run).
+
destruct(YiDb(dec_clock s)t(proj1 M)Run)as[Stop|Spent];
unfold Ybq9;destruct(classical_dec _);try contradiction;cbn[dec_clock set_clock globals]in Spent || idtac;lia.
Qed.
End Qib.

Module QaNf.
Import Base.
Import panLang.
Import panSem.
Import Qbbx QfX QaH.
Import List.
Import ListNotations.
Open Scope N_scope.

 
Section Walk.
Context {F:Type} (charge:prog 64->N) (p:prog 64) (frame:N->state 64 F)
(size terminal edge:N).
Local Definition at_index i fuel := set_clock fuel(frame i).
Variable advance : forall i fuel r t k,i<size ->
evaluate(p,at_index i fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p(at_index i fuel)=Some k ->
k<=terminal \/ exists j fuel' h,j<size /\ fuel'<fuel /\
evaluate(p,at_index j fuel')=(r,t) /\ source_work charge p(at_index j fuel')=Some h /\ k<=edge+h.

Theorem Yf9t fuel i r t k : i<size ->
evaluate(p,at_index i fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p(at_index i fuel)=Some k -> k<=terminal+edge*size.
Proof.
intros small run good work.
assert(trace:forall f x h,x<size -> evaluate(p,at_index x f)=(r,t) ->
source_work charge p(at_index x f)=Some h -> exists path:list N,List.NoDup path /\
(forall y,List.In y path -> y<size /\ exists n,n<=f /\ evaluate(p,at_index y n)=(r,t)) /\
h<=terminal+edge*N.of_nat(List.length path)).
{ induction f as[f IH]using(well_founded_induction N.lt_wf_0).
intros x h fits E W. destruct(advance x f r t h fits E good W)as[stop|(y & f' & j & ys & lt & next & grade & spent)].
- exists[];split;[constructor|split;[intros a bad;inversion bad|cbn;lia]].
- destruct(IH f' lt y j ys next grade)as(path & unique & seen & cost).
exists(x::path);split.
+ constructor;[|exact unique]. intro twice. destruct(seen x twice)as[_(n & nf & again)].
apply good. eapply(YbWf p(at_index x f)n r t);[cbn;lia|exact E|exact again].
+ split.
* intros a[<-|prev];[split;[exact fits|exists f;split;[lia|exact E]]|].
destruct(seen a prev)as[asize(n & nf & visit)];split;[exact asize|exists n;split;[lia|exact visit]].
* cbn[List.length];rewrite Nat2N.inj_succ;nia. }
destruct(trace fuel i k small run work)as(path & unique & seen & cost).
set(all:=List.map N.of_nat(List.seq 0(N.to_nat size))).
assert(incl:List.incl path all).
{ intros j J;destruct(seen _ J)as[fit _];apply List.in_map_iff;exists(N.to_nat j);split;
[apply N2Nat.id|apply List.in_seq;lia]. }
pose proof(List.NoDup_incl_length unique incl)as limit.
unfold all in limit;rewrite List.length_map,List.length_seq in limit;nia.
Qed.
End Walk.

Import words.
Import panProps.
Import Qa5 Qb3 QQ QdG.
Theorem YjaP {F} charge g b(frame:N->state 64 F)size price :
@Ycm F charge b price ->
(forall i,i<size -> mapped(frame i)) ->
(forall i f r u,i<size -> 0<f ->
evaluate(b,dec_clock(set_clock f(frame i)))=(r,u) -> YmW r=true ->
(exists j,j<size /\ u=set_clock(clock u) (frame j)) \/ Yal g u=false) ->
forall i f r t k,i<size -> evaluate(While g b,set_clock f(frame i))=(r,t) ->
r<>Some TimeOut -> source_work charge(While g b) (set_clock f(frame i))=Some k ->
k<=charge(While g b)+(charge(While g b)+price)*(size+1).
Proof.
intros cost mapped_frame edge i f r t k fit run ok work.
set(guard:=charge(While g b)).
assert(bound:k<=guard+(guard+price)+(guard+price)*size).
{ eapply(Yf9t charge(While g b)frame size(guard+(guard+price)) (guard+price));
[|exact fit|exact run|exact ok|exact work].
intros x fuel out st h small E good W;unfold at_index in *.
set(s:=set_clock fuel(frame x))in *.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[left;injection W as <-;unfold guard;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,E;[left;injection W as <-;unfold guard;lia|].
destruct(clock s=?0)eqn:Z;[left;injection W as <-;unfold guard;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W. destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ charge b(dec_clock s))as[j J].
pose proof(cost(dec_clock s)_ _ _(mapped_frame x small)B nt J)as cap.
rewrite <-Ybn,J in W.
destruct(YmW res)eqn:R.
2:{ left;injection W as <-;unfold guard;lia. }
assert(tail:evaluate(While g b,u)=(out,st))by(destruct res as[res|];[destruct res|];try discriminate R;exact E).
destruct(YaQ charge(While g b)u)as[a A];rewrite A in W;injection W as <-.
destruct(edge x fuel res u small ltac:(change(clock s<>0)in Z;change(0<clock s);lia)B R)
as[(y & ys & U)|stop].
- right;exists y,(clock u),a;pose proof(evaluate_clock _ _ _ _ B)as less.
cbn[clock dec_clock set_clock]in less;change(clock s)with fuel in less,Z.
split;[exact ys|split;[lia|split;[rewrite <-U;exact tail|split;[rewrite <-U;exact A|unfold guard;lia]]]].
- rewrite Ybn in A;cbn[work_layer]in A;rewrite stop in A;injection A as <-;left;unfold guard;lia. }
unfold guard in *;nia.
Qed.
End QaNf.

Module Qrp.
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
Import Qkp QZ QU QnN QT QN.
Open Scope N_scope.

Import QbBS.
Import QaJ QaX QaC QvO QQ.
Import Qbby Qa2E Qu8.
Import Qb1i QaFZ Qcv Qag.
Import Qb1j QmR.
Import Qb7P QfX Qxv QbRj.

Import Qb3 Qay QaH QdG Qb6 Qdt QaUW QaOr.
Definition count_extra callee(_:exp 64) (_:prog 64) :=
option_map(fun price=>(YI(While count_guard count_body)+price)*dimword 64)
(YdL callee count_body).
Lemma Yibs {F} price : @Ycm F YI count_body price ->
let p:=While count_guard count_body in
@Ycm F YI p(YI p+(YI p+price)*dimword 64).
Proof.
intros paid p s r t k M E ok W.
eapply N.le_trans with(m:=YI p+(YI p+price)*(dimword 64-YaUf s));[|nia].
eapply(YnI YI _ _(fun st j=>mapped st /\ j=dimword 64-YaUf st)price);
[|exact(conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u[S ->]G nz clk run good;split.
- intros h H;exact(paid(dec_clock st)res u h S run good H).
- pose proof(YdoM st). destruct res as[res|];[destruct res|];try lia.
all:pose proof(Ydx4 st u v _ S G nz run ltac:(auto));
exists(dimword 64-YaUf u);pose proof(YdoM u);split;[lia|split;[exact(YP _ _ _ _ run S)|reflexivity]].
Qed.
Lemma Yibq {F} callee : @Ydk F callee ->
@loop_obligations(count_extra callee)F(Yh guestFn_rlp_list_count).
Proof.
intros env;cbn[Yh guestFn_rlp_list_count body loop_obligations];repeat split.
intros extra P;unfold count_extra in P;destruct(YdL callee count_body)as[price|]eqn:Q in P;[|discriminate].
injection P as <-;exact(Yibs price(Ye7 _ env _ _ Q)).
Qed.

Import Qfb.
Lemma Yj6b {F} price base limit n(s t:state 64 F)r k :
@Ycm F YI(snd YtU)price ->
mapped s -> YaXR base limit s n -> evaluate(While(fst YtU) (snd YtU),s)=(r,t) ->
r<>Some TimeOut -> source_work YI(While(fst YtU) (snd YtU))s=Some k ->
let g:=YI(While(fst YtU) (snd YtU))in k<=g+(g+price)*n.
Proof.
intros paid M inv run good W;cbv zeta.
eapply(YnI YI _ _(fun st j=>mapped st /\ YaXR base limit st j)price);
[|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok;split.
- intros h H;exact(paid(dec_clock st)res u h Map B ok H).
- destruct I as[[Go _]|(pos & finish & top & floor & ends & R & ->)].
+ rewrite Ydd3 in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as <-;contradiction.
+ destruct res as[res|];[destruct res|];try solve[unfold YaaF,YaP3;lia].
* exfalso;exact(YcP4(snd YtU)eq_refl _ _ B).
* destruct(YeF5(dec_clock st)u base limit pos finish top floor ends Map R B)as(m & lt & post).
exists m;split;[exact lt|split;[exact(YP _ _ _ _ B Map)|exact post]].
Qed.
Lemma Yqr {F} key sh e p(s t:state 64 F)r k n :
(forall v,eval s e=Some v -> forall u o h,
evaluate(p,set_var key v s)=(o,u) -> o<>Some TimeOut -> source_work YI p(set_var key v s)=Some h -> h<=n) ->
evaluate(Dec key sh e p,s)=(r,t) -> r<>Some TimeOut -> source_work YI(Dec key sh e p)s=Some k ->
k<=(1+operand_steps e)+n.
Proof.
intros step E ok W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[destruct(bool_decide _)|];try solve[injection W as <-;cbn[YI];lia].
destruct(YaQ YI p(set_var key v s))as[h H].
rewrite <-Ybn in W;change(Ylp(YI(Dec key sh e p)) (source_work YI p(set_var key v s))=Some k)in W;rewrite H in W;destruct(evaluate(p,set_locals(locals s |+ (key,v))s))as[res u]eqn:B.
injection E as <- _;pose proof(step v eq_refl _ _ _ B ok H);injection W as <-;apply N.add_le_mono_l;assumption.
all: injection W as <-;change((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.

Definition YeP9 price := 17+(4+price)*(1+2*YaWX).
Lemma Yj59 {F} price : @Ycm F YI(snd YtU)price ->
@Ycm F YI(Yh guestFn__rlp_validate_items_body) (YeP9 price).
Proof.
intros paid s r t k M E nt W;rewrite Ydd2 in E,W.
unfold YeP9.
replace(17+(4+price)*(1+2*YaWX))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+
((1+operand_steps(Op Add[local_word "p";local_word "len"]))+
((1+operand_steps(Const(n2w 1):exp 64))+(7+(4+price)*(1+2*YaWX))))))by(change(2+(2+(4+(2+(7+(4+price)*(1+2*YaWX)))))=17+(4+price)*(1+2*YaWX));lia).
eapply Yqr;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as <-.
refine(Yqr _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(Yqr _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YDM _ _ _ _ End)as(base & len & Base & Len & ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as <-.
refine(Yqr _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as <-.
match type of Run with evaluate(_,?st)=_ => set(entry:=st)in * end.
set(limit:=Yrd base(base+len)%w).
assert(off:Yrd base base=0)by(unfold Yrd;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:YaXR base limit entry(YaaF base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold YAq,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite Ybn in Work;cbn[work_layer]in Work.
set(loop:=While(fst YtU) (snd YtU))in *.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as <- _;contradiction).
destruct(YaQ YI loop entry)as[q Q].
pose proof(Yj6b price base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+(4+price)*YaaF base limit base[])in bound.
assert(upper:YaaF base limit base[]<=1+2*YaWX).
{ unfold YaaF,YaP3;rewrite off;unfold limit,Yrd,YaWX.
pose proof(w2n_lt((base+len)-base)%w)as lt;change(w2n((base+len)-base)%w<18446744073709551616)in lt;cbn[List.length];lia. }
rewrite Ybn in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as <-;
change(1+q<=7+(4+price)*(1+2*YaWX)) || change(1+(q+2)<=7+(4+price)*(1+2*YaWX));nia.
Qed.
End Qrp.

Module QOO.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qbp QxH QG9 Qay QaH Qdt QN QQ QU.
Open Scope N_scope.
Import QT Qb6 Qoy Q2H QfX Qb3 Qb1l.


Import Qac QaP QaC Qfb QZn QaY QXz QDq Qib Qex QaNf.

Import asm.
Import panProps.
Definition YcEi := match Yh guestFn_trie_walk with
| Dec _ _ _(Seq(While g b)_) =>(g,b)|_=>(panLang.Const(n2w 0),panLang.Skip)end.
Definition YAY := snd YcEi.
Definition Y0w := fst YcEi.
Definition YT5:=strlit "node".
Definition YPW:=strlit "pos".
Definition YbAV f:=bool_decide(f=strlit "memeq") || bool_decide(f=strlit "mpt_fail").
Local Opaque Yi.
Lemma YdIg {F} f args body ret :
FLOOKUP Yi f=Some(args,(body,ret)) ->
@Qac.Yb6R F _(fun x=>x)body ->
@Qac.Yctv F _(fun x=>x)f.
Proof.
intros D H vs p ls sh L. unfold lookup_code in L. rewrite D in L.
destruct(_ && _)%bool;[|discriminate L]. injection L as <- _ _. exact H.
Qed.
Lemma YeLo {F} : @Qac.Ybu6 F _(fun x=>x) (fun _=>false).
Proof. intros name bad;discriminate bad. Qed.
Lemma Yhnc {F} : @Qac.Ybu6 F _(fun s=>s)YbAV.
Proof.
intros f allow;unfold YbAV in allow;apply Bool.orb_true_iff in allow.
destruct allow as[M|M];apply bool_decide_spec in M;subst f.
- eapply YdIg;[exact Ycsv|]. exact(@Qac.YBX F _(fun x=>x) (fun _=>false)YeLo memeq eq_refl).
- assert(D:FLOOKUP Yi(strlit "mpt_fail")=Some([(strlit "code",One)],(Yh guestFn_mpt_fail,One)))by(vm_compute;reflexivity).
eapply YdIg;[exact D|]. exact(@Qac.YBX F _(fun x=>x) (fun _=>false)YeLo(Yh guestFn_mpt_fail)eq_refl).
Qed.
Lemma walk_frame {F} (s t:state 64 F)r :
code s=Yi -> evaluate(YAY,s)=(r,t) -> Yl t=Yl s.
Proof. exact(Qac.YBX(fun x=>x)YbAV Yhnc YAY eq_refl s t r). Qed.
Lemma Ydel {F} name(s t:state 64 F) :
name<>YT5 -> name<>YPW -> evaluate(YAY,s)=(None,t) ->
FLOOKUP(locals t)name=FLOOKUP(locals s)name.
Proof.
intros N P E. assert(checked:framed name YAY=true).
{ cbn[YAY snd YcEi Yh guestFn_trie_walk body framed].
unfold YT5 in N;unfold YPW in P.
destruct(bool_decide(name=strlit "node"))eqn:A;[apply bool_decide_spec in A;contradiction|].
destruct(bool_decide(name=strlit "pos"))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]. }
exact(Ybl _ _ checked s t None E Logic.I).
Qed.

Definition word_local {F} key(st:state 64 F) := exists w,Ya st key w.
Fixpoint keeps_word key(p:prog 64) : bool := if framed key p then true else
match p with
| Assign Local dst(Op Add[_;_])=>bool_decide(dst=key)
| Dec dst _ _ b|DecCall dst _ _ _ b=>if bool_decide(dst=key)then true else keeps_word key b
| Seq a b|If _ a b=>keeps_word key a && keeps_word key b
| _=>false end.
Lemma Yhrr {F} key dst(s u:state 64 F) : word_local key s ->
(key<>dst -> word_local key u) -> word_local key(YcP s u dst).
Proof.
intros[w W]U;destruct(decide(key=dst))as[->|D].
- exists w;unfold Ya,YcP;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
- destruct(U D)as[v V];exists v;unfold Ya,YcP;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
Qed.
Lemma Yhrm {F} key dst v(s:state 64 F) : key<>dst -> word_local key s -> word_local key(set_var dst v s).
Proof. intros D[w W];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YcVn {F} key : forall p,keeps_word key p=true -> forall(s t:state 64 F),
word_local key s -> evaluate(p,s)=(None,t) -> word_local key t.
Proof.
induction p;intros C st u V E;cbn -[framed]in C;
match type of C with context[if framed key ?p then _ else _]=>destruct(framed key p)eqn:Fm in C end;
try solve[destruct V as[w W];exists w;unfold Ya;rewrite(Ybl _ _ Fm st u None E Logic.I);exact W|discriminate C].
- destruct(YdH _ _ _ _ _ _ E)as(v & mid & val & run & ->).
apply Yhrr;[exact V|];intro D;destruct(bool_decide _)eqn:A in C;[apply bool_decide_spec in A;congruence|].
exact(IHp C _ _(Yhrm _ _ _ _ D V)run).
- destruct v;[|discriminate C];destruct e;try discriminate C;match goal with op:asm.binop |- _=>destruct op end;try discriminate C.
destruct l as[|a[|b[|c tl]]];try discriminate C.
apply bool_decide_spec in C;subst. destruct(YanP _ _ _ _ E)as(value & A & U).
destruct(YDM _ _ _ _ A)as(x & y & _ & _ & ->).
exists(x+y)%w;unfold Ya;rewrite U,FLOOKUP_UPDATE;destruct(decide _);congruence.
- apply Bool.andb_true_iff in C as[A B];destruct(Ya3 _ _ _ _ E)as(mid & left & right).
exact(IHp2 B _ _(IHp1 A _ _ V left)right).
- apply Bool.andb_true_iff in C as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ V E)|exact(IHp2 B _ _ V E)].
- destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & mid & args & L & call & run & ->).
apply Yhrr;[exact V|];intro D;destruct(bool_decide _)eqn:A in C;[apply bool_decide_spec in A;congruence|].
exact(IHp C _ _(Yhrm _ _ _(set_locals(locals st)z)D V)run).
Qed.

Import Qa5 QdG.
Definition Ybuj {F} (s:state 64 F)i :=
YMR YT5 YPW(ValWord(n2w(i/dimword 64))) (ValWord(n2w(i mod dimword 64)))s.
Lemma Ybuk {F} (s:state 64 F)pos node :
Ybuj s(word_pair pos node)=YMR YT5 YPW(ValWord pos) (ValWord node)s.
Proof. unfold Ybuj;rewrite pair_high,pair_low;reflexivity. Qed.
Lemma Ybms {F} (s u:state 64 F)pos node :
Yl u=Yl s ->
(forall x,x<>YT5 -> x<>YPW -> FLOOKUP(locals u)x=FLOOKUP(locals s)x) ->
Ya u YPW pos -> Ya u YT5 node ->
u=set_clock(clock u) (Ybuj s(word_pair pos node)).
Proof.
intros frame other P N;rewrite Ybuk.
assert(loc:locals u=locals(YMR YT5 YPW(ValWord pos) (ValWord node)s)).
{ apply fmap_eq_flookup;intro x;cbn[YMR set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[eq|D];[subst x;exact N|]. destruct(decide _)as[eq|D'];[subst x;exact P|apply other;congruence]. }
destruct s,u;cbn[Yl set_clock set_locals]in frame;injection frame;intros;subst;cbn[panSem.locals YMR set_var set_locals]in loc;subst;reflexivity.
Qed.
Lemma lookup_pos {F} (s:state 64 F)i : Ya(Ybuj s i)YPW(n2w(i/dimword 64)).
Proof. unfold Ya,Ybuj,YMR;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. Qed.
Lemma YbuH {F} (s:state 64 F) :
(forall w,~Ya s YT5 w) -> Yal Y0w s=false.
Proof.
intro bad;unfold Yal;change Y0w with(Cmp NotEqual(Var Local YT5) (panLang.Const(n2w 0)):exp 64).
cbn[eval];destruct(FLOOKUP(locals s)YT5)as[[[w]|fs|nm fs]|]eqn:L;try reflexivity.
exfalso;exact(bad w L).
Qed.
Lemma YaSI {F} g b(s t:state 64 F) : evaluate(While g b,s)<>(Some panSem.Continue,t).
Proof.
remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s C E;subst n;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
all:pose proof(evaluate_clock _ _ _ _ B)as less;cbn[clock dec_clock set_clock]in less;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma Yc3V {F} allow p : Qac.Ylk allow p=true -> forall(s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;cbn[Qac.Ylk];intros C st u E;try discriminate C;
try solve[exact(YFQ _ eq_refl st u E)].
all:pose proof E as orig;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[r t]eqn:B;injection E as -> _;exact(IHp C _ _ B).
- destruct v;[|discriminate C];destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];discriminate E.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as -> _;exact(IHp1 A _ _ R)|exact(IHp2 B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- exact(YaSI _ _ _ _ orig).
- destruct o as[[[dst|] [h|]]|];try discriminate C;exact(Yfgv _ _ _ _ _ orig).
- destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E;
destruct(andb _ _)in E;[|discriminate E];destruct(evaluate(p,_))as[r t']eqn:R;injection E as -> _;apply Bool.andb_true_iff in C as[_ C];exact(IHp C _ _ R).
- destruct(FLOOKUP _ _),(eval st e);try discriminate E;destruct(andb _ _);discriminate E.
- destruct(eval st e);[destruct(_<=?_)|];discriminate E.
Qed.
Lemma YjyL {F} price : @Ycm F YI YAY price ->
forall(s t:state 64 F)r k,mapped s -> word_local YPW s ->
evaluate(While Y0w YAY,s)=(r,t) -> r<>Some TimeOut ->
source_work YI(While Y0w YAY)s=Some k ->
k<=4+(4+price)*(YaI8+1).
Proof.
intros paid s t r k M[pos P]E ok W.
destruct(FLOOKUP(locals s)YT5)as[[[node]|fs|nm fs]|]eqn:N.
2-4:assert(off:Yal Y0w s=false)by(apply YbuH;unfold Ya;intros w H;rewrite N in H;discriminate H);
rewrite Ybn in W;cbn[work_layer]in W;rewrite off in W;injection W as <-;change(4+0<=4+(4+price)*(YaI8+1));nia.
assert(init:s=set_clock(clock s) (Ybuj s(word_pair pos node)))by
(apply Ybms;[reflexivity|intros;reflexivity|exact P|exact N]).
change 4 with(YI(While Y0w YAY)).
eapply(YjaP YI Y0w YAY(Ybuj s)YaI8 price paid).
- intros;exact M.
- intros i fuel res u small positive run repeats.
set(st:=dec_clock(set_clock fuel(Ybuj s i)))in *.
destruct res as[res|];[destruct res|];try discriminate repeats.
{ exfalso;exact(Yc3V YbAV YAY eq_refl st u run). }
destruct(YcVn YPW YAY eq_refl st u(ex_intro _ _(lookup_pos s i))run)as[nextpos NP].
destruct(FLOOKUP(locals u)YT5)as[[[nextnode]|fs|nm fs]|]eqn:NN.
2-4:right;apply YbuH;unfold Ya;intros w H;rewrite NN in H;discriminate H.
left;exists(word_pair nextpos nextnode);split;[apply YdK4|].
apply Ybms;[exact(walk_frame st u None(proj1 M)run)| |exact NP|exact NN].
intros x n p;rewrite(Ydel x st u n p run).
unfold st,Ybuj,YMR;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- exact(YdK4 pos node).
- rewrite <-init;exact E.
- exact ok.
- rewrite <-init;exact W.
Qed.

Import Qrp.
Definition YeHu price := 12+(4+price)*(YaI8+1).
Definition Ybg0 : exp 64 := panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Lemma YaA5 {F} p e(s t:state 64 F)r k n :
(forall o u h,evaluate(p,s)=(o,u) -> o<>Some TimeOut -> source_work YI p s=Some h -> h<=n) ->
evaluate(Seq p(panLang.Return e),s)=(r,t) -> r<>Some TimeOut ->
source_work YI(Seq p(panLang.Return e))s=Some k -> k<=1+n+(1+operand_steps e).
Proof.
intros bound E ok W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybn in W;cbn[work_layer]in W.
destruct(YaQ YI p s)as[h H];rewrite <-Ybn,H in W.
destruct(evaluate(p,s))as[[res|]u]eqn:B.
- injection E as <- _;pose proof(bound _ _ h eq_refl ok H);injection W as <-;change(1+h<=1+n+(1+operand_steps e));lia.
- pose proof(bound _ _ h eq_refl ltac:(discriminate)H);injection W as <-.
change(1+(h+(1+operand_steps e+0))<=1+n+(1+operand_steps e));lia.
Qed.
Theorem YlC4 {F} price : @Ycm F YI YAY price ->
@Ycm F YI(Yh guestFn_trie_walk) (YeHu price).
Proof.
intros paid s r t k M E good W.
change(Yh guestFn_trie_walk)with(Dec YPW One(panLang.Const(n2w 0))
(Seq(While Y0w YAY) (panLang.Return Ybg0)))in E,W.
unfold YeHu;replace(12+(4+price)*(YaI8+1))with
((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(4+(4+price)*(YaI8+1))+(1+operand_steps Ybg0)))
by(change(2+(1+(4+(4+price)*(YaI8+1))+5)=12+(4+price)*(YaI8+1));lia).
eapply Yqr;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as <-.
eapply YaA5;[|exact B|exact ok|exact H].
intros res mid j run nt J;eapply(YjyL price paid(set_var YPW(ValWord(n2w 0))s)mid res j);[exact M| |exact run|exact nt|exact J].
exists(n2w 0);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QOO.

Module Qml.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qdt QU Qdz Qd3 QtJ Qa6m Qa0L Qb3 QQ Qb6 QaH Qay Qoy.
Open Scope N_scope.

Lemma Yhhu {F} project key guard body limit price
(next:forall w:word 64,project w<limit -> project(w+n2w 1)%w=project w+1)
(taken:forall(s:state 64 F)v,eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,Ya s key w /\ project w<limit)
(stride:nested_stride key body=Some 1)
(cost:@Ycm F YI body price) :
let p:=While guard body in @Ycm F YI p(YI p+(YI p+price)*limit).
Proof.
intros p s r t k M E good W.
set(rank:=fun st:state 64 F=>limit-Yuf project st key).
eapply N.le_trans with(m:=YI p+(YI p+price)*rank s);[|unfold rank;nia].
eapply(YnI YI guard body(fun st j=>mapped st /\ j=rank st)price);
[|exact(conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u[Map ->]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h Map run ok H).
- destruct(taken _ _ G nz)as(w & word & lt).
pose proof(YhS _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(YvB _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[exact(YP _ _ _ _ run Map)|rewrite(YvB _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma Yd1Z {F} g body b extra :
Yagh YI g body b=Some extra -> @Ycm F YI body b ->
@Ycm F YI(While g body) (YI(While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[Yagh]in Q;match type of Q with context[?l <? ?u]=>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];
destruct(nested_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as <-.
- eapply(Yhhu w2n);[| |exact S|exact B].
+ intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+ intros st v G nz;destruct(lower_true _ _ _ _ G nz)as(w & upper & word & U & L).
exists w;split;[exact word|pose proof(YbJq _ _ _ U);lia].
- eapply(Yhhu YfG);[| |exact S|exact B].
+ intros;apply(YTR _ 1(Y4s g2));lia.
+ intros;eapply Yape;eassumption.
Qed.

Fixpoint counted_loop_extra callee depth(g:exp 64) (b:prog 64) : option N :=
match depth with O=>YaWW YI g b
| S d=>match normal_quote_using(counted_loop_extra callee d)callee b with
|Some price=>Yagh YI g b price|None=>None end end.
Definition Yl0 callee depth := normal_quote_using(counted_loop_extra callee depth)callee.
Lemma Yacr {F} callee d : @Ydk F callee -> forall p n,
Yl0 callee d p=Some n -> @Ycm F YI p n.
Proof.
intros env;induction d as[|d IH].
- exact(Ye7 _ env).
- intros p n;apply YAk;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn[loop_obligations];try exact Logic.I;try solve[split;apply rec|apply rec].
+ intros extra E;cbn[counted_loop_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
exact(Yd1Z _ _ _ _ E(IH p price P)).
+ destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End Qml.

Module QcBm.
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

Import Qa5 Qb6 QfX.
Definition Yayw := normal_quote_using(fun _ _=>Some 0).
Definition Yd9f {F} rate p base :=
forall(s:state 64 F)r t k,mapped s -> evaluate(p,s)=(r,t) -> r<>Some TimeOut ->
source_work YI p s=Some k -> k<=base+rate*(clock s-clock t).

 
Lemma YhyU {F} rate g body base :
@Yd9f F rate body base -> YI(While g body)+base<=rate ->
@Yd9f F rate(While g body) (YI(While g body)).
Proof.
intros body_bound fits s. remember(clock s)as fuel eqn:C;revert s C.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s C r t k M E good W;subst fuel. rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;nia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in E,W;[injection W as <-;nia|].
destruct(clock s=?0)eqn:Z;[injection W as <-;nia|apply N.eqb_neq in Z].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(dec_clock s))as[j J].
pose proof(body_bound(dec_clock s)res u j M B nt J)as bound.
pose proof(evaluate_clock _ _ _ _ B)as dec;cbn[clock set_clock dec_clock]in bound,dec.
rewrite <-Ybn,J in W.
destruct res as[res|];[destruct res|];cbn[YmW]in W;
try solve[injection E as _ <-;injection W as <-;nia].
all:destruct(YaQ YI(While g body)u)as[h H];
pose proof(IH(clock u)ltac:(lia)u eq_refl _ _ h(YP _ _ _ _ B M)E good H);
pose proof(evaluate_clock _ _ _ _ E);rewrite H in W;injection W as <-;nia.
Qed.

Fixpoint rate_checks(rate:N) (callee:mlstring->option N) (p:prog 64) : bool :=
match p with
| Seq a b|If _ a b=> rate_checks rate callee a && rate_checks rate callee b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>rate_checks rate callee b
| While _ b=>match Yayw callee b with Some n=>(YI p+n<=?rate) && rate_checks rate callee b|None=>false end
| _=>true end.
Local Opaque Yi evaluate source_work.
Lemma Ye7v {F} rate callee : @Ydk F callee -> forall p n,
rate_checks rate callee p=true -> Yayw callee p=Some n -> @Yd9f F rate p n.
Proof.
intros prices;fix IH 1;intros p n checked Q s r t k M E good W.
pose proof W as full. rewrite Ybn in W. destruct p;cbn[Yayw normal_quote_using]in Q;cbn[rate_checks]in checked;cbn[work_layer]in W;
try solve[rewrite Q in W;injection W as <-;nia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(Yayw callee p)as[a|]eqn:A;[|discriminate Q]. injection Q as <-.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try solve[injection W as <-;nia].
rewrite <-Ybn in W. match type of W with context[source_work _ _ ?entry] =>
destruct(YaQ YI p entry)as[j J];rewrite J in W;
destruct(evaluate(p,entry))as[z u]eqn:B;injection E as <- <-;
pose proof(IH _ _ checked A entry _ _ j M B good J)end. injection W as <-;cbn[clock set_var set_locals upd_locals]in *;lia.
- apply Bool.andb_true_iff in checked as[left right]. destruct(Yayw callee p1)as[a|]eqn:A,(Yayw callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as <-. destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p1 s)as[j J];rewrite J in W.
+ injection E as <- <-;pose proof(IH _ _ left A s _ _ _ M L good J);injection W as <-;change(1+j<=1+(a+b)+rate*(clock s-clock u));lia.
+ destruct(YaQ YI p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ left A s _ _ _ M L ltac:(discriminate)J).
pose proof(IH _ _ right B u _ _ _(YP _ _ _ _ L M)E good H).
injection W as <-;change(1+(j+h)<=1+(a+b)+rate*(clock s-clock t));pose proof(evaluate_clock _ _ _ _ L);pose proof(evaluate_clock _ _ _ _ E);nia.
- apply Bool.andb_true_iff in checked as[left right]. destruct(Yayw callee p1)as[a|]eqn:A,(Yayw callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as <-. destruct(eval s e)as[[[v]|fs|nm fs]|];try solve[injection W as <-;nia].
destruct(negb _);rewrite <-Ybn in W;
match type of E with evaluate(?q,_)=_ =>
destruct(YaQ YI q s)as[j J];rewrite J in W;
first[pose proof(IH _ _ left A s _ _ _ M E good J)|pose proof(IH _ _ right B s _ _ _ M E good J)]end;
injection W as <-;nia.
- injection Q as <-. destruct(Yayw callee p)as[b|]eqn:P in checked;[|discriminate].
apply Bool.andb_true_iff in checked as[fits nested];apply N.leb_le in fits.
rewrite N.add_0_r;exact(YhyU rate e p b(IH _ _ nested P)fits s r t k M original good full).
- unfold Yi4 in W. destruct(callee m)as[a|]eqn:A;
destruct o as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(Yayw callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as <-.
all:destruct(OPT_MMAP _ _)as[vs|];[|injection W as <-;nia];
unfold lookup_code in W,E;rewrite(proj1 M)in W,E;
destruct(FLOOKUP Yi m)as[[ps[body ret]]|]eqn:L;[|injection W as <-;nia];
destruct(andb _ _);[|injection W as <-;nia];destruct(clock s=?0);[injection W as <-;nia|];
rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid;pose proof(evaluate_clock _ _ _ _ R)as spent;cbn[clock set_locals set_clock dec_clock]in spent end.
all:destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;nia].
destruct(bool_decide(m0=tag));[destruct(FLOOKUP(eshapes s)m0)as[sh|];[destruct(bool_decide(shape_of v=sh) && is_valid_value s Local var v)|]|];try solve[injection W as <-;nia].
match type of W with context[source_work _ h ?entry] =>
destruct(YaQ YI h entry)as[z H];rewrite H in W;
pose proof(IH _ _ checked B entry _ _ _ mid E good H)end. injection W as <-;cbn[clock set_locals set_var]in *;nia.
- destruct(callee m0)as[a|]eqn:A,(Yayw callee p)as[b|]eqn:B;try discriminate Q.
injection Q as <-. unfold Yi4 in W.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as <-;nia];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi m0)as[[ps[body ret]]|]eqn:L;[|injection W as <-;nia].
destruct(andb _ _);[|injection W as <-;nia];destruct(clock s=?0);[injection W as <-;nia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid;pose proof(evaluate_clock _ _ _ _ R)as spent;cbn[clock set_locals set_clock dec_clock]in spent end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;nia].
destruct(andb _ _);[|injection W as <-;nia].
match type of W with context[source_work _ p ?entry] =>
destruct(YaQ YI p entry)as[z H];rewrite H in W;
destruct(evaluate(p,entry))as[end_r end_s]eqn:T;injection E as <- <-;
pose proof(IH _ _ checked B entry _ _ _ mid T good H)end. injection W as <-;cbn[clock set_locals set_var upd_locals]in *;nia.
Qed.


Fixpoint YaPa(callee:mlstring->option N) (p:prog 64) : N :=
match p with
| Seq a b|If _ a b=>N.max(YaPa callee a) (YaPa callee b)
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>YaPa callee b
| While _ b=>match Yayw callee b with Some n=>N.max(YI p+n) (YaPa callee b)|None=>0 end
| _=>0 end.
Definition Ydhc callee p ticks :=
let rate:=YaPa callee p in
if rate_checks rate callee p then option_map(fun base=>base+rate*ticks) (Yayw callee p)else None.
Theorem YhyT {F} callee p ticks n :
@Ydk F callee -> @Ysi F p ticks -> Ydhc callee p ticks=Some n ->
@Ycm F YI p n.
Proof.
intros env budget;unfold Ydhc;set(rate:=YaPa callee p).
destruct(rate_checks rate callee p)eqn:C;[|discriminate].
destruct(Yayw callee p)as[base|]eqn:B;[|discriminate].
intros[= <-]s r t k M E ok W.
pose proof(Ye7v rate callee env p base C B s r t k M E ok W).
pose proof(budget s r t M E ok);nia.
Qed.
End QcBm.

Module QbvF.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QfX Qb3 QQ QaH.
Open Scope N_scope.

 
Theorem YlLT {F} charge g body price ticks :
@Ycm F charge body price -> @Ysi F(While g body)ticks ->
@Ycm F charge(While g body)
(charge(While g body)+(charge(While g body)+price)*ticks).
Proof.
intros cost time s r t k M E ok W.
pose proof(time _ _ _ M E ok)as elapsed.
eapply N.le_trans with(m:=charge(While g body)+(charge(While g body)+price)*(clock s-clock t));[|nia].
eapply(YnI charge g body
(fun st j=>mapped st /\ evaluate(While g body,st)=(r,t) /\ j=clock st-clock t)price);
[|exact(conj M(conj E eq_refl))|exact E|exact ok|exact W].
intros st j v res u[S[loop ->]]guard nz fuel run good;split.
- intros h H;exact(cost(dec_clock st)res u h S run good H).
- rewrite evaluate_eqn in loop;cbn[evaluate_body]in loop;rewrite fix_clock_evaluate,guard in loop.
assert(nonzero:bool_decide(v=n2w 0)=false)by(destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]).
assert(positive:(clock st=?0)=false)by(apply N.eqb_neq;lia).
cbn[ValWord]in loop. rewrite nonzero,positive,run in loop.
pose proof(evaluate_clock _ _ _ _ run)as decrease;cbn[clock dec_clock set_clock]in decrease.
destruct res as[res|];[destruct res|];try solve[injection loop as _ <-;lia].
all:pose proof(evaluate_clock _ _ _ _ loop);
exists(clock u-clock t);split;[lia|split;[exact(YP _ _ _ _ run S)|auto]].
Qed.
End QbvF.

Module QbBT.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import QbN Qa6m.
Lemma YibU {F} key a e :
@Ysi F(While(positive_guard key) (Seq(Store a e) (Ywp key))) (dimword 64-1).
Proof.
set(p:=Seq(Store a e) (Ywp key)).
assert(delta:@acts F key p(fun w=>(w-n2w 1)%w)).
{ unfold p;apply(YceS _ _ _(fun w=>w) (fun w=>(w-n2w 1)%w));[apply Ybnb;reflexivity|].
intros s w W;pose proof(YfbX key s w W)as D;destruct(evaluate(Ywp key,s))as[[res|]t];[destruct res|];easy. }
intros s r t M E nt.
assert(B:clock s<=1*Yuf w2n s key+clock t).
{ eapply(YbiZ _ _(fun st k=>k=Yuf w2n st key)1);[|reflexivity|exact E|exact nt].
intros st k val res u -> G nz clk R good;destruct(Ybv8 _ _ _ G nz)as(w & W & pos).
pose proof(YCX p 0 eq_refl(dec_clock st))as spent;rewrite R in spent.
split;[cbn[snd clock set_clock dec_clock]in spent;lia|];rewrite(YvB _ _ _ _ W).
pose proof(delta(dec_clock st)w W)as D;rewrite R in D;destruct res as[res|];[destruct res|];try solve[exact pos|contradiction].
exists(Yuf w2n u key);split;[|reflexivity];rewrite(YvB _ _ _ _ D),word_sub_w2n;
[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n w);lia]. }
unfold Yuf in B;destruct(FLOOKUP _ _)as[[[w]|fs|nm fs]|];try lia;pose proof(w2n_lt w);lia.
Qed.
Lemma YiaR {F} : @Ysi F YbFW(dimword 64).
Proof.
intros s r t M E nt;pose proof(YfRG s t r M E nt)as B;unfold Ya1Y,Yuf in B.
destruct(bool_decide(FLOOKUP(locals s)aga=Some(ValWord(n2w 1))));[|lia].
change(dimword 64)with 18446744073709551616 in *;destruct(FLOOKUP(locals s)qhat)as[[[w]|fs|nm fs]|];try lia;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in *;lia.
Qed.
Definition division_prices := Yc9I |+ (strlit "nlz32",0).
Lemma YfRA {F}: @YK0 F division_prices.
Proof.
apply YasG;[apply Ye8a|].
apply(YayY(strlit "nlz32") [(strlit "x",One)] (Yh guestFn_nlz32)One);
[vm_compute;reflexivity|apply(YblU Yc9I Ye8a);reflexivity].
Qed.

Ltac divide_quote :=
lazymatch goal with |- @Ysi ?F ?p _ =>
let ans := eval vm_compute in(nested_quote division_prices p)in
lazymatch ans with
| Some ?n => exact(@Ybhu F division_prices YfRA p n eq_refl)
| None => lazymatch p with
| Seq _ _ => eapply YayZ;divide_quote
| If _ _ _ => eapply Yd1X;divide_quote
| Dec _ _ _ _ => apply Yapv;divide_quote
| DecCall _ _ ?f _ _ => eapply YcDE;[apply(YfRA f);reflexivity|divide_quote]
| While(Cmp Equal _ _)_ => exact(@YiaR F)
| While(Cmp Lower(Const _) (Var Local ?k)) (Seq(Store _ _)_) => apply YibU
| While(Cmp Lower(Const _) (Var Local ?k)) (Seq _ ?rest) => eapply(YibT k rest);[reflexivity|divide_quote]
end end end.
Definition YjKH : { n:N | forall F,@Ysi F(Yh guestFn_divmnu)n }.
Proof.
eexists;intro F;cbv[Yh guestFn_divmnu body] ;divide_quote.
Defined.

Definition YjKI := proj1_sig YjKH.
End QbBT.

Module QbvG.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Definition YfRi := match loop_prices YI(Yh guestFn_div64by32)with
| Some(base,rate)=>Some(base+rate*32)|None=>None end.
Definition YcOO f := if bool_decide(f=strlit "div64by32")then YfRi else None.
Local Opaque Yi.
Lemma YdsC {F} : @Ydk F YcOO.
Proof.
intros f args p ret n L Q;unfold YcOO in Q;destruct(bool_decide _)eqn:A in Q;[|discriminate].
apply bool_decide_spec in A;subst.
assert(D:FLOOKUP Yi(strlit "div64by32")=Some([(strlit "hi",One);(strlit "lo",One);(strlit "d",One)],(Yh guestFn_div64by32,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. assert(P:loop_prices YI(Yh guestFn_div64by32)=Some(15,35))by(vm_compute;reflexivity).
unfold YfRi in Q;rewrite P in Q;injection Q as <-. intros s r t k M E ok W.
change(evaluate(Yh guestFn_div64by32,s)=(r,t))in E.
pose proof(Yas0 YI(Yh guestFn_div64by32)15 35 s k P W)as H.
pose proof(YfRo s(proj1 M))as T;change(clock s<=32+clock(snd(evaluate(Yh guestFn_div64by32,s))))in T.
rewrite E in H,T;cbn[snd]in H,T;nia.
Qed.
End QbvG.

Module QbBU.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import asm.
Import Qwi QbBT QbvG QaP Qa6m QbN.
Definition YaU0 f :=
if bool_decide(f=strlit "nlz32")then YdL YcOO(Yh guestFn_nlz32)
else YcOO f.
Lemma Ybd9 {F} : @Ydk F YaU0.
Proof.
intros f args p ret n D P;unfold YaU0 in P;destruct(bool_decide _)eqn:A in P;
[|exact(YdsC _ _ _ _ _ D P)].
apply bool_decide_spec in A;subst f.
assert(L:FLOOKUP Yi(strlit "nlz32")=Some([(strlit "x",One)],(Yh guestFn_nlz32,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. exact(Ye7 _ YdsC _ _ P).
Qed.

Definition YbSP := dimword 64.
Fixpoint division_loop_extra(depth:nat) (g:exp 64) (p:prog 64) : option N :=
match depth with O=>None | S d=>
option_map(fun b=>(YI(While g p)+b)*YbSP)
(normal_quote_using(division_loop_extra d)YaU0 p)end.
Definition YfRD :=
normal_quote_using(division_loop_extra 2)YaU0(Yh guestFn_divmnu).

Lemma YfH6 {F} key rest price : framed key rest=true ->
@Ycm F YI(Seq(Ywp key)rest)price ->
let p:=While(positive_guard key) (Seq(Ywp key)rest)in
@Ycm F YI p(YI p+(YI p+price)*YbSP).
Proof.
intros frame body p s r t k M E ok W.
assert(cap:Yuf w2n s key<=YbSP).
{ unfold Yuf,YbSP;destruct(FLOOKUP _ _)as[[[w]|fs|nm fs]|];try lia;pose proof(w2n_lt w);lia. }
eapply N.le_trans;[|apply N.add_le_mono_l;apply N.mul_le_mono_l;exact cap].
eapply(YnI YI _ _(fun st j=>mapped st /\ j=Yuf w2n st key)price);
[|exact(conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u[S ->]G nz fuel run good;split.
- intros h H;exact(body(dec_clock st)res u h S run good H).
- destruct(Ybv8 _ _ _ G nz)as(w & input & pos).
rewrite(YvB _ _ _ _ input). destruct res as[res|];[destruct res|];try exact pos.
all:pose proof(YcMD key rest(dec_clock st)u w _ frame input run ltac:(auto))as after;
exists(Yuf w2n u key);split;
[rewrite(YvB _ _ _ _ after),word_sub_w2n;
[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n w);lia]
|split;[exact(YP _ _ _ _ run S)|reflexivity]].
Qed.

Lemma YfRu {F} d g p :
@loop_obligations(division_loop_extra d)F p ->
(forall price,@Ycm F YI p price ->
@Ycm F YI(While g p)
(YI(While g p)+(YI(While g p)+price)*YbSP)) ->
forall extra,division_loop_extra(S d)g p=Some extra ->
@Ycm F YI(While g p) (YI(While g p)+extra).
Proof.
intros loops count extra Q;cbn[division_loop_extra]in Q.
destruct(normal_quote_using _ _ _)as[b|]eqn:B in Q;[|discriminate].
injection Q as <-;apply count;exact(YAk _ _ Ybd9 _ _ loops B).
Qed.
Lemma YixJ {F} g p b : @Ysi F(While g p)b ->
b<=YbSP -> @Ysi F(While g p)YbSP.
Proof. intros bound cap s r t M E ok;pose proof(bound s r t M E ok);lia. Qed.
Ltac division_iterations :=
lazymatch goal with |- forall _,_ => intros price cost end;
first[apply YfH6;[reflexivity|assumption]|
eapply YlLT;[assumption|
eapply YixJ;[divide_quote|vm_compute;discriminate || reflexivity]]].
Ltac division_obligations :=
cbn[loop_obligations];repeat split;
match goal with
| |- forall _,division_loop_extra(S _)_ _ = _ -> _ =>
apply YfRu;[division_obligations|division_iterations]
| |- True => exact Logic.I
end.
Lemma YixK {F} :
@loop_obligations(division_loop_extra 2)F(Yh guestFn_divmnu).
Proof. cbv[Yh guestFn_divmnu body];division_obligations. Qed.
Theorem YixR {F} n : YfRD=Some n ->
@Ycm F YI(Yh guestFn_divmnu)n.
Proof. apply YAk;[apply Ybd9|apply YixK]. Qed.
End QbBU.

Module QdhL.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import Qwi QhQ QkY Qmq QoM Qxv Qa0 Qwm Qb1l QG9 QdG.
Import panProps.

Definition scalar_tail := match YbX3 with Seq _ p=>p|_=>panLang.Skip end.
Lemma Yk0j {F} : @YPd F scalar_tail 64.
Proof.
set(i:=strlit "i").
change scalar_tail with(Seq YdsF
(Dec(strlit "q")One(Const(n2w 0)) (Dec(strlit "r")One(Const(n2w 0))
(Dec i One(Const(n2w 64)) (Seq(While(YaUg i)
(Seq(Ywp i)YdsG))YdsE))))).
change 64 with(0+64);apply YbPK;[exact(Ya0v 32 YdsF 0 eq_refl)|].
apply Ya3z,Ya3z. intros s C. apply YafD with(w:=n2w 64); [reflexivity|].
cbv zeta. set(entry := set_locals _ s). apply(YOE _ _ entry 64 0).
- exact(Yekc i YdsG 0 eq_refl eq_refl entry(n2w 64)
ltac:(unfold Ya,entry;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)).
- intros t _;exact(YCX YdsE 0 eq_refl t).
Qed.

Definition Ye4A :=
match YdL(Ybca(guest_prices 3))YbX4,loop_prices YI scalar_tail with
| Some a,Some(b,rate)=>Some(1+a+b+rate*64)|_,_=>None end.
Lemma Yk0m {F} n : Ye4A=Some n -> @Ycm F YI YbX3 n.
Proof.
unfold Ye4A.
destruct(YdL _ YbX4)as[a|]eqn:A;[|discriminate].
destruct(loop_prices _ scalar_tail)as[[b rate]|]eqn:B;[|discriminate].
intros[= <-]s r t k M E ok W. change YbX3 with(Seq YbX4 scalar_tail)in E,W.
rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(YaQ YI YbX4 s)as[j J].
rewrite <-Ybn,J in W.
assert(env:@Ydk F(Ybca(guest_prices 3)))by
(intros f args p sh x L Q st out u h Map Run good Work;exact(Yew4 3 _ _ _ _ _ L Q st h Map Work)).
destruct(evaluate(YbX4,s))as[[res|]u]eqn:R.
- injection E as <- <-;pose proof(Ye7 _ env _ _ A s _ _ _ M R ok J).
injection W as <-;change(1+j<=1+a+b+rate*64);lia.
- pose proof(Ye7 _ env _ _ A s _ _ _ M R ltac:(discriminate)J).
destruct(YaQ YI scalar_tail u)as[h Htail];rewrite <-Ybn,Htail in W.
pose proof(Yas0 YI scalar_tail b rate u h B Htail)as bound.
pose proof(Yk0j u(proj1(YP _ _ _ _ R M)))as fuel.
change(clock u<=64+clock(snd(evaluate(scalar_tail,u))))in fuel;rewrite E in bound,fuel;cbn[snd]in bound,fuel.
injection W as <-;change(1+(j+h)<=1+a+b+rate*64);nia.
Qed.
Example scalar_work_checked : Ye4A=Some 2297.
Proof. vm_compute;reflexivity. Qed.
End QdhL.

Module Qbft.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import Qb1k QbBT Qzp QqF QfX Qp0.
Open Scope N_scope.
Definition YhDQ := Yfga |+ (strlit "divmnu",YjKI) |+ (strlit "digits_len",dimword 64-1).
Definition YhDO := List.map strlit["u256_from_word";"mul64x64";"u256_mul";"u256_is_zero";"u256_add";"u256_mul_full";"trap_with";"u256_lt";"udivmod";"u256_to_digits";"digits_to_u256";"digits_divmod";"u256_divmod";"u256_div"].
Definition YlUJ := fold_left YaFd YhDO YhDQ.



Import Ast.
Import QT Qex Qdt.
Import panLang.
Definition YbRC := Yh guestFn_taylor_exponential.
Definition Ya0P := match first_loop YbRC with Some(_,p)=>p|None=>panLang.Skip end.
End Qbft.

Module Qcpg.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Qbft.
Definition Ybmi(w:word 64) := if w2n w =? 0 then 1 else 1+(dimword 64-w2n w).
Lemma YhlV w : 0<Ybmi w.
Proof. unfold Ybmi;destruct(_=?_);lia. Qed.
Lemma YlGh w : w2n w<>0 -> Ybmi(w+n2w 1)%w < Ybmi w.
Proof.
unfold Ybmi;intros nz;destruct(N.eqb_spec(w2n w)0);[contradiction|].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1.
pose proof(w2n_lt w);destruct(N.eq_dec(w2n w+1) (dimword 64))as[->|diff].
- rewrite N.mod_same by discriminate;cbn[N.eqb];lia.
- rewrite N.mod_small by lia;destruct(N.eqb_spec(w2n w+1)0);lia.
Qed.

 


Definition YcDC := Cmp Equal(Var Local(strlit "nz")) (Const(n2w 0)):exp 64.
End Qcpg.

Module Q0v.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Qbft Qcpg.
Definition zw : panSem.v 64 := ValWord(n2w 0).
Definition zero256 : panSem.v 64 := panSem.RStruct[zw;zw;zw;zw].
Definition zero512 : panSem.v 64 := panSem.RStruct[zw;zw;zw;zw;zw;zw;zw;zw].
Lemma YbOt {F} e(s t:state 64 F)v :
evaluate(panLang.Return e,s)=(Some(panSem.Return v),t) -> eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(_<=?_);[intros[= ->];reflexivity|discriminate]. Qed.
Lemma YfY3 {F} g e p(s t:state 64 F)v :
eval s g=Some(ValWord(n2w 1)) ->
evaluate(Seq(If g(panLang.Return e)panLang.Skip)p,s)=(Some(panSem.Return v),t) ->
eval s e=Some v.
Proof.
intros G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true.
rewrite(evaluate_eqn(panLang.Return e));cbn[evaluate_body];destruct(eval s e);[|discriminate].
destruct(_<=?_);[intros[= -> _];reflexivity|discriminate].
Qed.
Lemma YiSS {F} (s t:state 64 F)v : Ya s(strlit "w") (n2w 0) ->
evaluate(Yh guestFn_u256_from_word,s)=(Some(panSem.Return v),t) -> v=zero256.
Proof.
intros W E;apply YbOt in E;cbn[eval extra.OPT_MMAP]in E;rewrite W in E;injection E as <-;reflexivity.
Qed.
Lemma Yjji {F} (s t:state 64 F)v : FLOOKUP(locals s) (strlit "a")=Some zero256 ->
evaluate(Yh guestFn_u256_is_zero,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 1).
Proof.
intros W E;eapply YfY3 in E;[injection E as <-;reflexivity|cbn[eval extra.OPT_MMAP];rewrite W;reflexivity].
Qed.
Lemma Yix2 {F} (s t:state 64 F)v : FLOOKUP(locals s) (strlit "b")=Some zero256 ->
evaluate(Yh guestFn_u256_divmod,s)=(Some(panSem.Return v),t) -> v=zero512.
Proof.
intros W E;eapply YfY3 in E;[injection E as <-;reflexivity|cbn[eval extra.OPT_MMAP];rewrite W;reflexivity].
Qed.

Lemma YdSK {F} name sh f es p(s t:state 64 F)out :
evaluate(DecCall name sh f es p,s)=(Some(panSem.Return out),t) ->
exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs /\
lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val(set_locals(locals s)z))=(Some(panSem.Return out),u).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_ && _)%bool;[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> _];exists vs,b,ls,rt,v,z,u;repeat split;assumption || reflexivity.
Qed.
Lemma YixZ : FLOOKUP Yi(strlit "u256_divmod")=
Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],
(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Lemma Yixm {F} (s t:state 64 F)v : code s=Yi ->
FLOOKUP(locals s) (strlit "b")=Some zero256 ->
evaluate(Yh guestFn_u256_div,s)=(Some(panSem.Return v),t) -> v=zero256.
Proof.
intros C W E;destruct(YdSK _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & u & args & L & calc & ret).
cbn[extra.OPT_MMAP eval]in args;rewrite W in args.
destruct(FLOOKUP(locals s) (strlit "a"))as[a|];[|discriminate];injection args as <-.
unfold lookup_code in L;rewrite C,YixZ in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
apply Yix2 in calc;[subst val|change(FLOOKUP(FEMPTY |+ (strlit "a",a) |+ (strlit "b",zero256)) (strlit "b")=Some zero256);rewrite FLOOKUP_UPDATE;reflexivity].
apply YbOt in ret;cbn[eval extra.OPT_MMAP set_var set_locals locals]in ret;rewrite FLOOKUP_UPDATE in ret;injection ret as <-;reflexivity.
Qed.
End Q0v.

Module QaF0.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Definition zero128 : panSem.v 64 := panSem.RStruct[zw;zw].
Lemma Yc6i {F} dst op es p(s t:state 64 F)out :
evaluate(Seq(Primitive dst op es)p,s)=(Some(panSem.Return out),t) ->
exists vs v,extra.OPT_MMAP(eval s)es=Some vs /\ pan_primop op vs=Some v /\ evaluate(p,set_var dst v s)=(Some(panSem.Return out),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Primitive _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate];destruct(pan_primop _ _)as[v|]eqn:P;[|discriminate].
destruct(is_valid_value _ _ _ _);[intro E;exists vs,v;repeat split;assumption || reflexivity|discriminate].
Qed.
Lemma YcYt(w:word 64) : (n2w 0*w)%w=n2w 0.
Proof. exact(proj1(WORD_MULT_CLAUSES w w)). Qed.
Lemma YjKE {F} (s t:state 64 F)b v :
Ya s(strlit "a") (n2w 0) -> Ya s(strlit "b")b ->
evaluate(Yh guestFn_mul64x64,s)=(Some(panSem.Return v),t) -> v=zero128.
Proof.
intros A B E;unfold Yh in E;cbn[guestFn_mul64x64 body]in E;unfold Ya in A,B.
Ltac Ya6u H A B :=
cbn[eval extra.OPT_MMAP set_var set_locals locals]in H;
repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context[if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y)in first[change q with x in H|change q with y in H]end;
rewrite ?A,?B in H.
repeat lazymatch type of E with
| evaluate(Dec _ _ _ _,_)=_ =>
let D:=fresh "D" in let v':=fresh "v" in let u:=fresh "u" in
destruct(returned_decl _ _ _ _ _ _ _ E)as(v' & u & D & E' & _);clear E;rename E' into E;
Ya6u D A B;injection D as <-
| evaluate(Seq(Primitive _ _ _)_,_)=_ =>
let D:=fresh "D" in let vs:=fresh "vs" in let v':=fresh "v" in
destruct(Yc6i _ _ _ _ _ _ _ E)as(vs & v' & D & P & E');clear E;rename E' into E;
Ya6u D A B;injection D as <-;injection P as <-
end.
apply YbOt in E;Ya6u E A B;injection E as <-.
change((n2w 0:word 64) >>> (32 mod dimword 64))%w with(n2w 0:word 64).
repeat rewrite YcYt;reflexivity.
Qed.

Definition word256(w:word 64) : panSem.v 64 := panSem.RStruct[ValWord w;zw;zw;zw].
Lemma YcYr : FLOOKUP Yi(strlit "mul64x64")=
Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_mul64x64,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
End QaF0.

Module Qcph.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaF0 QaX.
Local Opaque Yi.
Lemma YjKt {F} (s t:state 64 F)v :
evaluate(Yh guestFn_mul64x64,s)=(Some(panSem.Return v),t) -> exists w,Ya s(strlit "b")w.
Proof.
intros E;unfold Yh in E;cbn[guestFn_mul64x64 body]in E.
do 2(destruct(returned_decl _ _ _ _ _ _ _ E)as(? & ? & L & E' & _);clear E;rename E' into E;try clear L).
destruct(returned_decl _ _ _ _ _ _ _ E)as(z & u & D & _).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in D;rewrite !FLOOKUP_UPDATE in D.
destruct(FLOOKUP(locals s) (strlit "b"))as[[[w]|fs|nm fs]|]eqn:W;try discriminate;exists w;exact W.
Qed.
Lemma YjKs {F} (s t:state 64 F)pc ls sh b v :
lookup_code Yi(strlit "mul64x64") [zw;b]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> v=zero128.
Proof.
intros L E;unfold lookup_code in L;rewrite YcYr in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
destruct(YjKt _ _ _ E)as[w W];eapply YjKE;[|exact W|exact E].
unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "a",zw) |+ (strlit "b",b)) (strlit "a")=Some zw);
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma YlUe {F} dst sh a b p(s t:state 64 F)out :
code s=Yi -> eval s a=Some zw ->
evaluate(DecCall dst sh(strlit "mul64x64") [a;b]p,s)=(Some(panSem.Return out),t) ->
exists z u:state 64 F,code z=Yi /\ evaluate(p,set_var dst zero128(set_locals(locals s)z))=(Some(panSem.Return out),u).
Proof.
intros C A E;destruct(YdSK _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & value & z & u & args & L & calc & R).
cbn[extra.OPT_MMAP]in args;rewrite A in args;destruct(eval s b);[injection args as <-|discriminate].
rewrite C in L;pose proof(YjKs(dec_clock s)z _ _ _ _ _ L calc)as ->.
exists z,u;split;[rewrite(evaluate_code_invariant _ _ _ _ calc);exact C|exact R].
Qed.
Lemma Yfol {F} dst e p(s t:state 64 F)out :
evaluate(Seq(Assign Local dst e)p,s)=(Some(panSem.Return out),t) ->
exists v,eval s e=Some v /\ evaluate(p,set_var dst v s)=(Some(panSem.Return out),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Assign _ _ _));cbn[evaluate_body];destruct(eval s e);[|discriminate].
destruct(is_valid_value _ _ _ _);[eauto|discriminate].
Qed.
Definition YeKu := match Yh guestFn_u256_mul with
|Seq(If _ fast _)slow=>(fast,slow)|_=>(panLang.Skip,panLang.Skip)end.
Definition Ya6J {F} (s:state 64 F)e := forall v,eval s e=Some v -> v=zw.
Lemma YjKz {F} (s:state 64 F)a b : eval s a=Some zw -> Ya6J s(Panop Mul[a;b]).
Proof. unfold Ya6J;intros A v;cbn[eval extra.OPT_MMAP];rewrite A;destruct(eval s b)as[[[w]|fs|nm fs]|];try discriminate.
change(Some(ValWord(n2w 0*w)%w)=Some v -> v=zw);rewrite YcYt;intros[= <-];reflexivity.
Qed.
Lemma Yhw7 {F} (s:state 64 F)a b c d e f g h :
Ya6J s a -> Ya6J s b -> Ya6J s c -> Ya6J s d -> Ya6J s e -> Ya6J s f -> Ya6J s g -> Ya6J s h -> Ya6J s(Op Add[a;b;c;d;e;f;g;h]).
Proof.
intros A B C D E Fz G H v;cbn[eval extra.OPT_MMAP].
destruct(eval s a)as[x|]eqn:L;[pose proof(A x L)as ->;clear L|discriminate].
destruct(eval s b)as[x|]eqn:L;[pose proof(B x L)as ->;clear L|discriminate].
destruct(eval s c)as[x|]eqn:L;[pose proof(C x L)as ->;clear L|discriminate].
destruct(eval s d)as[x|]eqn:L;[pose proof(D x L)as ->;clear L|discriminate].
destruct(eval s e)as[x|]eqn:L;[pose proof(E x L)as ->;clear L|discriminate].
destruct(eval s f)as[x|]eqn:L;[pose proof(Fz x L)as ->;clear L|discriminate].
destruct(eval s g)as[x|]eqn:L;[pose proof(G x L)as ->;clear L|discriminate].
destruct(eval s h)as[x|]eqn:L;[pose proof(H x L)as ->;clear L|discriminate].
intros[= <-];reflexivity.
Qed.
Lemma YgqJ {F} (s t:state 64 F)v(fast:bool) :
code s=Yi -> FLOOKUP(locals s) (strlit "a")=Some zero256 ->
evaluate((if fast then fst YeKu else snd YeKu),s)=(Some(panSem.Return v),t) -> v=zero256.
Proof.
intros C A E;destruct fast;cbn[YeKu Yh guestFn_u256_mul body fst snd]in E.
Ltac local_rhs H :=
cbn[eval extra.OPT_MMAP set_var set_locals locals]in H;
repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context[if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y)in first[change q with x in H|change q with y in H]end.
Ltac known_zero A :=
cbn[eval set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;
repeat match goal with |- context[if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y)in first[change q with x|change q with y]end;rewrite A;reflexivity.
all: repeat lazymatch type of E with
| evaluate(DecCall _ _ _[?a;_]_,?st)=_ =>
let AZ:=fresh "AZ" in assert(AZ:eval st a=Some zw)by(known_zero A);
let z:=fresh "z" in let u:=fresh "u" in let Cz:=fresh "Cz" in
destruct(YlUe _ _ _ _ _ st _ _ ltac:(cbn[set_var set_locals code];assumption)AZ E)as(z & u & Cz & E');clear E AZ;rename E' into E
| evaluate(Dec _ _(Op Add[_;_;_;_;_;_;_;_])_,?st)=_ =>
destruct(returned_decl _ _ _ _ _ _ _ E)as(v' & ? & D & E' & _);clear E;rename E' into E;
assert(Z:v'=zw)by(eapply Yhw7;[| | | | | | | |exact D];
first[apply YjKz;known_zero A|intros value H;local_rhs H;injection H as <-;reflexivity]);subst v'
| evaluate(Dec _ _ _ _,_)=_ =>
destruct(returned_decl _ _ _ _ _ _ _ E)as(? & ? & D & E' & _);clear E;rename E' into E;local_rhs D;try(change(Some zw=Some _)in D);injection D as <-
| evaluate(Seq(Assign _ _ _)_,_)=_ =>
destruct(Yfol _ _ _ _ _ _ E)as(? & D & E');clear E;rename E' into E;local_rhs D;injection D as <-
| evaluate(Seq(Primitive _ _ _)_,_)=_ =>
destruct(Yc6i _ _ _ _ _ _ _ E)as(? & ? & D & P & E');clear E;rename E' into E;local_rhs D;injection D as <-;try(change(Some zero128=Some _)in P);injection P as <-
end.
all:apply YbOt in E;local_rhs E;injection E as <-;reflexivity.
Qed.

Lemma YhPa {F} g a b(s t:state 64 F)v :
(forall u,evaluate(a,s)<>(None,u)) ->
evaluate(Seq(If g a panLang.Skip)b,s)=(Some(panSem.Return v),t) ->
evaluate(a,s)=(Some(panSem.Return v),t) \/ evaluate(b,s)=(Some(panSem.Return v),t).
Proof.
intros nofall;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body].
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate;destruct(negb _).
- destruct(evaluate(a,s))as[[r|]u]eqn:R;[intros[= -> ->];auto|exfalso;exact(nofall _ eq_refl)].
- rewrite(evaluate_eqn panLang.Skip);auto.
Qed.
Lemma YjKF {F} (s t:state 64 F)v :
code s=Yi -> FLOOKUP(locals s) (strlit "a")=Some zero256 ->
evaluate(Yh guestFn_u256_mul,s)=(Some(panSem.Return v),t) -> v=zero256.
Proof.
intros C A E;eapply YhPa in E;[destruct E as[U|U];[exact(YgqJ s t v true C A U)|exact(YgqJ s t v false C A U)]|].
intros u U;destruct(Yhj _ _ _ _ _ _ _ U)as(vs & pc & ls & sh & value & z & q & args & L & calc & R & _).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;match type of R with context[eval ?st ?expr]=>destruct(eval st expr)end;[match type of R with context[if ?c then _ else _]=>destruct c end|];discriminate.
Qed.
End Qcph.

Module Qfe.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import QaF0 Q0v Qcpg Qbft Qcph.
Definition YdTc {F} name args value := forall pc ls sh(s t:state 64 F)v,
code s=Yi -> lookup_code Yi name args=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> v=value.
Lemma Yf10 : FLOOKUP Yi(strlit "u256_from_word")=
Some([(strlit "w",One)],(Yh guestFn_u256_from_word,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YeB9 : FLOOKUP Yi(strlit "u256_is_zero")=
Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YbUD := [(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])].
Lemma YgG7 : FLOOKUP Yi(strlit "u256_mul")=Some(YbUD,(Yh guestFn_u256_mul,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma Ycxa : FLOOKUP Yi(strlit "u256_div")=Some(YbUD,(Yh guestFn_u256_div,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Ltac guest_entry L tab :=
unfold lookup_code in L;rewrite tab in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
Lemma YiST {F} : @YdTc F(strlit "u256_from_word") [zw]zero256.
Proof.
intros pc ls sh s t v C L E;guest_entry L Yf10;eapply YiSS;[|exact E]. unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "w",zw)) (strlit "w")=Some zw);rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ygdk {F} : @YdTc F(strlit "u256_is_zero") [zero256] (ValWord(n2w 1)).
Proof.
intros pc ls sh s t v C L E;guest_entry L YeB9;eapply Yjji;[|exact E].
change(FLOOKUP(FEMPTY |+ (strlit "a",zero256)) (strlit "a")=Some zero256);rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ykh9 {F} b : @YdTc F(strlit "u256_mul") [zero256;b]zero256.
Proof.
intros pc ls sh s t v C L E;guest_entry L YgG7;eapply YjKF;[| |exact E];[exact C|].
change(FLOOKUP(FEMPTY |+ (strlit "a",zero256) |+ (strlit "b",b)) (strlit "a")=Some zero256);rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YkoU {F} a : @YdTc F(strlit "u256_div") [a;zero256]zero256.
Proof.
intros pc ls sh s t v C L E;guest_entry L Ycxa;eapply Yixm;[| |exact E];[exact C|].
change(FLOOKUP(FEMPTY |+ (strlit "a",a) |+ (strlit "b",zero256)) (strlit "b")=Some zero256);rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YqM {F} dst f args(s t:state 64 F) :
evaluate(Call(Some(Some(Local,dst),None))f args,s)=(None,t) ->
exists vs pc ls sh val u,extra.OPT_MMAP(eval s)args=Some vs /\ lookup_code(code s)f vs=Some(pc,(ls,sh)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) /\ t=set_var dst val(set_locals(locals s)u).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(pc,_))as[[res|]u]eqn:U;[destruct res|];try discriminate.
destruct(negb _);[discriminate|];destruct(is_valid_value _ _ _ _);[intros[= <-];exists vs,pc,ls,sh,v,u;repeat split;assumption || reflexivity|discriminate].
Qed.
End Qfe.

Module QdhM.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Qfe Q0v QaF0 Qcph Qcpg Qbft.
Local Opaque Yi.
Ltac clean_slots H :=
cbn[extra.OPT_MMAP eval set_var set_locals locals YcP]in H;
repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context[if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y)in first[change q with x in H|change q with y in H]end.
Lemma Ydwo {F} p(s t:state 64 F)key : evaluate(p,s)=(None,t) -> framed key p=true -> FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof. intros E H;exact(Ybl _ _ H s t None E Logic.I). Qed.
Lemma Ylw4 {F} (s t:state 64 F) : mapped s -> Ya s(strlit "i") (n2w 0) ->
evaluate(Ya0P,s)=(None,t) -> eval t YcDC=Some zw.
Proof.
intros M I E;cbv[Ya0P YbRC first_loop Yh guestFn_taylor_exponential body]in E.
destruct(Ya3 _ _ _ _ E)as(s1 & call_out & tail).
assert(I1:Ya s1(strlit "i") (n2w 0))by
(unfold Ya;rewrite(Ydwo _ s s1(strlit "i")call_out eq_refl);exact I).
destruct(Yhj _ _ _ _ _ _ _ tail)as(vs & pc & ls & sh & val & z & u & args & L & calc & R & ->).
set(prod:=set_var _ _ _)in R.
assert(Ip:Ya prod(strlit "i") (n2w 0))by
(unfold Ya,prod;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I1).
assert(Cp:code prod=Yi)by(unfold prod;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ calc);cbn[dec_clock set_locals set_clock code];rewrite(evaluate_code_invariant _ _ _ _ call_out);exact(proj1 M)).
destruct(Ya3 _ _ _ _ R)as(s2 & guard & rest).
assert(I2:Ya s2(strlit "i") (n2w 0))by(unfold Ya;rewrite(Ydwo _ prod s2(strlit "i")guard eq_refl);exact Ip).
assert(C2:code s2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ guard);exact Cp).
destruct(YdH _ _ _ _ _ _ rest)as(pv & u2 & P & D & ->).
set(st:=set_var _ _ _)in D.
destruct(Yhj _ _ _ _ _ _ _ D)as(va & pc2 & ls2 & sh2 & di & z2 & u3 & vaeq & L2 & calc2 & tail2 & ->).
unfold st in vaeq;clean_slots vaeq;rewrite I2 in vaeq;injection vaeq as <-.
assert(Cst:code st=Yi)by exact C2;rewrite Cst in L2.
pose proof(@YiST F _ _ _(dec_clock st)z2 di Cst L2 calc2)as ->.
set(d:=set_var _ _ _)in tail2.
assert(Dcode:code d=Yi)by(unfold d;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ calc2);exact Cst).
destruct(Ya3 _ _ _ _ tail2)as(s3 & mul & tail3).
destruct(YqM _ _ _ _ _ mul)as(xs & pc3 & ls3 & sh3 & vd & z3 & xsE & L3 & calc3 & ->).
unfold d in xsE;clean_slots xsE;destruct(FLOOKUP(locals st) (strlit "den"));[injection xsE as <-|discriminate].
rewrite Dcode in L3;pose proof(@Ykh9 F _ _ _ _(dec_clock d)z3 _ Dcode L3 calc3)as ->.
set(den:=set_var _ _ _)in tail3.
assert(Cden:code den=Yi)by(unfold den;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ calc3);exact Dcode).
destruct(Ya3 _ _ _ _ tail3)as(s4 & div & tail4).
destruct(YqM _ _ _ _ _ div)as(ys & pc4 & ls4 & sh4 & acc & z4 & ysE & L4 & calc4 & ->).
unfold den in ysE;clean_slots ysE;destruct(FLOOKUP(locals d) (strlit "p"));[injection ysE as <-|discriminate].
rewrite Cden in L4;pose proof(@YkoU F _ _ _ _(dec_clock den)z4 _ Cden L4 calc4)as ->.
set(ac:=set_var _ _ _)in tail4.
assert(Cac:code ac=Yi)by(unfold ac;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ calc4);exact Cden).
destruct(Ya3 _ _ _ _ tail4)as(s5 & incremented & test).
assert(Acc:FLOOKUP(locals s5) (strlit "acc")=Some zero256).
{ rewrite(Ydwo _ ac s5(strlit "acc")incremented eq_refl);unfold ac;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(C5:code s5=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ incremented);exact Cac).
destruct(YqM _ _ _ _ _ test)as(zs & pc5 & ls5 & sh5 & nz & z5 & zsE & L5 & calc5 & ->).
clean_slots zsE;rewrite Acc in zsE;injection zsE as <-;rewrite C5 in L5;pose proof(@Ygdk F _ _ _(dec_clock s5)z5 _ C5 L5 calc5)as ->.
cbn[YcDC YcP eval set_var set_locals locals];repeat rewrite FLOOKUP_pan_res_var_thm;rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdhM.

Module Qboz.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Qfe Q0v QaF0 Qcph Qcpg Qbft.

Import Qib QdhM QbN Qb3 QaH Qay Qb6.
Local Opaque Yi.
Lemma Ylw7 {F} (s t:state 64 F) :
evaluate(Ya0P,s)=(None,t) -> exists w,Ya t(strlit "i")w.
Proof.
intro E;cbv[Ya0P YbRC first_loop Yh guestFn_taylor_exponential body]in E.
destruct(Ya3 _ _ _ _ E)as(s1 & first & tail).
destruct(Yhj _ _ _ _ _ _ _ tail)as(vs & pc & ls & sh & val & z & u & args & L & calc & R & ->).
destruct(Ya3 _ _ _ _ R)as(s2 & guard & rest).
destruct(YdH _ _ _ _ _ _ rest)as(pv & u2 & P & D & ->).
destruct(Yhj _ _ _ _ _ _ _ D)as(va & pc2 & ls2 & sh2 & di & z2 & u3 & vaeq & L2 & calc2 & tail2 & ->).
destruct(Ya3 _ _ _ _ tail2)as(s3 & mul & tail3).
destruct(Ya3 _ _ _ _ tail3)as(s4 & div & tail4).
destruct(Ya3 _ _ _ _ tail4)as(s5 & inc & test).
destruct(YcU _ _ _ _ inc)as(v & valof & ->).
cbn[eval extra.OPT_MMAP]in valof.
destruct(FLOOKUP(locals s4) (strlit "i"))as[[[w]|fs|nm fs]|]eqn:I;try discriminate valof.
injection valof as <-.
unfold Ya;cbn[YcP locals set_var set_locals];repeat rewrite FLOOKUP_pan_res_var_thm.
rewrite(Ydwo _ _ _(strlit "i")test eq_refl);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.

Lemma YlGg w : Ybmi w<=dimword 64.
Proof. unfold Ybmi;destruct(N.eqb_spec(w2n w)0);change(dimword 64)with 18446744073709551616;lia. Qed.

Definition Ydcx callee(_:exp 64) (_:prog 64) :=
option_map(fun n=>(YI(While YcDC Ya0P)+n)*(1+dimword 64))
(YdL callee Ya0P).
Lemma Ylw6 {F} price : @Ycm F YI Ya0P price ->
let p:=While YcDC Ya0P in
@Ycm F YI p(YI p+(YI p+price)*(1+dimword 64)).
Proof.
intros paid p s r t k M E ok W.
set(inv:=fun(st:state 64 F)j=>mapped st /\
(j=1+dimword 64 \/ (j=0 /\ eval st YcDC=Some(ValWord(n2w 0))) \/
exists w,Ya st(strlit "i")w /\ j=Ybmi w)).
eapply(YnI YI YcDC Ya0P inv price);
[|exact(conj M(or_introl eq_refl))|exact E|exact ok|exact W].
intros st j v res u[Map rank]G nz fuel run good;split.
- intros h H;exact(paid(dec_clock st)res u h Map run good H).
- destruct rank as[->|[[-> off]|[x[X ->]]]].
+ destruct res as[res|];[destruct res|];try solve[change(0<1+dimword 64);lia].
* exfalso;exact(YFQ Ya0P eq_refl _ _ run).
* destruct(Ylw7 _ _ run)as(w & V);exists(Ybmi w);split;
[pose proof(YlGg w);lia|split;[exact(YP _ _ _ _ run Map)|right;right;eauto]].
+ rewrite off in G;injection G as <-;contradiction.
+ pose proof(YhS(strlit "i")Ya0P 1 eq_refl(dec_clock st)x X)as step;rewrite run in step.
destruct res as[res|];[destruct res|];try solve[apply YhlV|contradiction].
destruct(N.eqb_spec(w2n x)0)as[z|pos].
* assert(x=n2w 0)by(apply word_eq_w2n;exact z);subst x.
exists 0;split;[apply YhlV|split;[exact(YP _ _ _ _ run Map)|right;left;split;[reflexivity|exact(Ylw4(dec_clock st)u Map X run)]]].
* exists(Ybmi(x+n2w 1)%w);split;[apply YlGh,pos|split;[exact(YP _ _ _ _ run Map)|right;right;eauto]].
Qed.
Lemma Yhhk {F} callee : @Ydk F callee ->
@loop_obligations(Ydcx callee)F YbRC.
Proof.
intros env;cbn[YbRC Yh guestFn_taylor_exponential body loop_obligations];repeat split.
intros extra P;unfold Ydcx in P;destruct(YdL callee Ya0P)as[price|]eqn:Q in P;[|discriminate].
injection P as <-;exact(Ylw6 price(Ye7 _ env _ _ Q)).
Qed.
End Qboz.

Module QdhN.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qa0 QD7 Qiz QaY Qb3 QaH Qay QQ Qb6 Qb1l.
Open Scope N_scope.

Definition YcSt := 4754648284998636942772.
Example hash_iteration_checked :
YdL(Ybca(guest_prices 3))hash_step = Some YcSt.
Proof. vm_compute;reflexivity. Qed.

Lemma Yi0z {F} : @Ycm F YI hash_step YcSt.
Proof.
eapply Ye7;[|exact hash_iteration_checked].
intros f args p sh n L Q s r t k M E ok W.
exact(Yew4 3 _ _ _ _ _ L Q s k M W).
Qed.

Definition Yf5O(_:exp 64) (_:prog 64) :=
Some((YI YXF+YcSt)*Yj2 136).
Lemma Yi0C {F} :
@Ycm F YI YXF
(YI YXF+(YI YXF+YcSt)*Yj2 136).
Proof.
intros s r t k M E ok W.
assert(cap:1+YaHE s<=Yj2 136).
{ unfold Yj2;apply N.add_le_mono_l. unfold YaHE.
destruct(eval s YEy)as[[[w]|fs|nm fs]|];try lia;unfold Ywx;apply N.Div0.div_le_mono;lia. }
eapply N.le_trans;[|apply N.add_le_mono_l;apply N.mul_le_mono_l;exact cap].
unfold YXF;fold hash_step.
eapply(YnI YI _ hash_step(fun st j=>mapped st /\ j=1+YaHE st)YcSt);
[|exact(conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u[S ->]G NZ Pos run good;split.
- intros h H. exact(Yi0z(dec_clock st)res u h S run good H).
- destruct res as[res|];[destruct res|];try lia.
+ exfalso;exact(Ya6A hash_step eq_refl _ _ run).
+ exists(1+YaHE u);split.
* pose proof(Yf5Y(dec_clock st)u S run)as P.
change(YaHE(dec_clock st))with(YaHE st)in P;lia.
* split;[exact(YP _ _ _ _ run S)|reflexivity].
Qed.
Lemma Yi0D {F} : @loop_obligations Yf5O F Yt1.
Proof.
cbn[Yt1 Yh guestFn_keccak256 body loop_obligations];repeat split;
intros extra H;injection H as <-;exact Yi0C.
Qed.
End QdhN.

Module Qdn.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qbp QxH QG9 Qay QaH Qdt QN QQ QU.
Open Scope N_scope.
Import QXz QT Qb6 Qoy Q2H QZn QfX Qb3 Qb1l.

Definition YaHp p ticks := match loop_prices YI p with
| Some(base,rate)=>Some(base+rate*ticks) | None=>None end.
Lemma Ya4y {F} p ticks n : YaHp p ticks=Some n ->
@Ysi F p ticks -> @Ycm F YI p n.
Proof.
unfold YaHp;destruct(loop_prices _ p)as[[base rate]|]eqn:P;[|discriminate].
intros[= <-]bound s r t k M E ok W.
pose proof(Yas0 _ _ _ _ s k P W)as K;rewrite E in K;cbn[snd]in K.
pose proof(bound _ _ _ M E ok);nia.
Qed.

Definition Yd2R f :=
if bool_decide(f=strlit "htab_find_leaf")then YaHp(Yh guestFn_htab_find_leaf)Yb2u else
if bool_decide(f=strlit "htab_first_diff")then YaHp(Yh guestFn_htab_first_diff)Yclh else
if bool_decide(f=strlit "memeq")then YaHp memeq 39853227350 else YdGc f.
Local Opaque Yi guest_prices.
Lemma Yhkk {F} : @Ydk F Yd2R.
Proof.
intros name args p ret n L Q;unfold Yd2R in Q. destruct(bool_decide _)eqn:A in Q.
- apply bool_decide_spec in A;subst.
assert(decl:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))
by(vm_compute;reflexivity).
rewrite decl in L;injection L as _ <- _. exact(Ya4y _ _ _ Q leaf_budget).
- destruct(bool_decide _)eqn:A' in Q.
+ apply bool_decide_spec in A';subst.
assert(decl:FLOOKUP Yi(strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(Yh guestFn_htab_first_diff,One)))
by(vm_compute;reflexivity).
rewrite decl in L;injection L as _ <- _. apply(Ya4y _ _ _ Q),Y9q,YfYS.
+ destruct(bool_decide _)eqn:Eq in Q.
* apply bool_decide_spec in Eq;subst;rewrite Ycsv in L;injection L as _ <- _.
apply(Ya4y _ _ _ Q),Y9q;exact(YfF1 _ _ memeq_checks YbJ6).
* intros s r t k M _ _ W;exact(Ygol _ _ _ _ _ L Q s k M W).
Qed.

Import QbBU QdhL Qwi Qzp.
Definition YeLT f :=
if bool_decide(f=strlit "udivmod")then Some 2297 else
if bool_decide(f=strlit "divmnu")then YfRD else
if bool_decide(f=strlit "digits_len")then YaHp(Yh guestFn_digits_len) (dimword 64-1)
else Yd2R f.
Lemma YaPI {F} : @Ydk F YeLT.
Proof.
intros f args p ret n D Q;unfold YeLT in Q.
destruct(bool_decide(f=strlit "udivmod"))eqn:U in Q.
{ apply bool_decide_spec in U;subst f;rewrite YcON in D;injection D as _ <- _;injection Q as <-.
exact(Yk0m _ scalar_work_checked). }
destruct(bool_decide(f=strlit "divmnu"))eqn:A in Q.
- apply bool_decide_spec in A;subst f.
assert(L:FLOOKUP Yi(strlit "divmnu")=Some
([(strlit "q",One);(strlit "r",One);(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One)],(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. exact(YixR _ Q).
- destruct(bool_decide(f=strlit "digits_len"))eqn:B in Q;[|exact(Yhkk _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f.
assert(L:FLOOKUP Yi(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_digits_len,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. apply(Ya4y _ _ _ Q).
eapply(Yiuf[ValWord(n2w 0);ValWord(n2w 0)]).
unfold lookup_code;rewrite L.
match goal with |- context[bool_decide ?P] => assert(B0:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B0 end.
reflexivity.
Qed.

Definition YaZ(m:Yoa)f :=
match FLOOKUP m f with Some n=>Some n|None=>YeLT f end.
Import QDq QaoU.
Definition Yg41(_:exp 64) (_:prog 64) := Some(46*Yb1B).
Lemma Yk8r {F} : @loop_obligations Yg41 F(Yh guestFn_htab_set).
Proof.
cbn[Yh guestFn_htab_set body loop_obligations];repeat split;intros extra H;injection H as <-.
change(@Ycm F YI YrD(4+46*Yb1B)).
intros s r t k M E ok W.
destruct(YjfY s r t M E ok)as(j & run & bound).
pose proof(YcBV _ _ _ _ _ run)as exact_work.
change(source_work YI YrD s=Some j)in exact_work;congruence || (assert(k=j)by congruence;lia).
Qed.
Import Qboz Qbft QdhN QD7 Qa0.
Definition named_quote f callee p :=
if bool_decide(f=strlit "taylor_exponential")then normal_quote_using(Ydcx callee)callee p else
if bool_decide(f=strlit "htab_set")then normal_quote_using Yg41 callee p else
if bool_decide(f=strlit "keccak256")then normal_quote_using Yf5O callee p else YdL callee p.
Lemma YgqW {F} f args p ret callee n : @Ydk F callee ->
FLOOKUP Yi f=Some(args,(p,ret)) -> named_quote f callee p=Some n ->
@Ycm F YI p n.
Proof.
intros S L;unfold named_quote;destruct(bool_decide(f=strlit "taylor_exponential"))eqn:T.
{ apply bool_decide_spec in T;subst f.
assert(D:FLOOKUP Yi(strlit "taylor_exponential")=Some([(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)],(YbRC,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. apply YAk;[exact S|apply Yhhk,S]. }
destruct(bool_decide(f=strlit "htab_set"))eqn:C.
2: { destruct(bool_decide(f=strlit "keccak256"))eqn:H;[|apply Ye7,S].
apply bool_decide_spec in H;subst;rewrite YaWt in L;injection L as _ <- _.
apply YAk;[exact S|apply Yi0D]. }
apply bool_decide_spec in C;subst;rewrite(proj1(proj2 database_declarations))in L;injection L as _ <- _.
apply YAk;[exact S|apply Yk8r].
Qed.
Definition YaS5 m f :=
match YaZ m f with Some _=>m |None=>
match FLOOKUP Yi f with Some(_, (p,_))=>
match named_quote f(YaZ m)p with Some n=>m |+ (f,n)|None=>m end
|None=>m end end.
Definition YgsM m(ds:list(decl 64)) := List.fold_left(fun a d=>match d with
| Function f=>YaS5 a(name f)|_=>a end)ds m.
Fixpoint normal_prices(n:nat) :=match n with O=>guest_prices 3|S d=>YgsM(normal_prices d)guestAst end.
Lemma YbTq {F} m f :
@Ydk F(YaZ m) -> @Ydk F(YaZ(YaS5 m f)).
Proof.
intro S. unfold YaS5;destruct(YaZ m f);[exact S|].
destruct(FLOOKUP Yi f)as[[args[p ret]]|]eqn:L;[|exact S].
destruct(named_quote f(YaZ m)p)as[n|]eqn:Q;[|exact S].
intros name params q sh price found P;unfold YaZ in P;rewrite FLOOKUP_UPDATE in P.
destruct(decide _)as[same|diff];[subst name;rewrite L in found;injection found as _ <- _;injection P as <-;exact(YgqW _ _ _ _ _ _ S L Q)|exact(S _ _ _ _ _ found P)].
Qed.
Lemma YjPi {F} d : @Ydk F(YaZ(normal_prices d)).
Proof.
induction d.
- intros name args p ret n L Q;unfold YaZ in Q;cbn[normal_prices]in Q.
destruct(FLOOKUP(guest_prices 3)name)as[price|]eqn:A in Q;[|exact(YaPI _ _ _ _ _ L Q)].
injection Q as <-. intros s r t k M _ _ W.
apply(Yew4 3 _ _ _ _ _ L)with(s:=s);[unfold Ybca;rewrite A;reflexivity|exact M|exact W].
-
assert(pass:forall ds m,@Ydk F(YaZ m)->@Ydk F(YaZ(YgsM m ds))).
{ induction ds as[|decl ds IH];intros m S;[exact S|apply IH;destruct decl;try exact S;apply YbTq,S]. }
apply pass,IHd.
Qed.

Definition YgsG m op :=
match YfR(n2w op)dispatcher with Some(j,Some p)=>Ylp j(YdL(YaZ m)p)|_=>None end.





Definition Yj88 : list nat :=
[49;59;60;63;71;84;85;240;241;242;244;245;250;255]%nat.
Definition YjOY := 130668428897640370113433071407011505053101.
Definition YjOz(op:N) :=
if op=?74 then 803469022129495138740445509528334983873955396634265171994966 else YjOY.
End Qdn.

Module QpK.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QOO Qay Qml QcBm Qdn Qb1l Qdt QN Qb6 Qb3 QfX Qp0 QaKt Qav QaFZ Qrp QaOr Qog Qb1h.
Import string.
Open Scope N_scope.

Fixpoint shape_argument(sh:shape) : panSem.v 64 :=
match sh with One=>ValWord(n2w 0) | Comb fields=>panSem.RStruct(List.map shape_argument fields)
| Named name=>panSem.NStruct name[]end.


Lemma YdW3 sh : shape_of(shape_argument sh)=sh.
Proof.
revert sh;fix IH 1;intros[|fields|name];try reflexivity.
cbn[shape_of shape_argument];f_equal;induction fields as[|h tl tail];[reflexivity|].
cbn[List.map MAP];rewrite IH,tail;reflexivity.
Qed.
Definition Yc98 : Yoa :=
FEMPTY |+ (strlit "key_to_nibbles",Ycs7) |+ (strlit "rlp_be_len",8)
|+ (strlit "rlp_put_be",dimword 64-1)
|+ (strlit "nibble_list_to_compact",Yei0).
Lemma YhYi {F} : @YK0 F Yc98.
Proof.
unfold Yc98;repeat apply YasG.
- intros f n L;discriminate L.
- apply Ygfz.
- apply(@Yee4 F(strlit "rlp_be_len")8);reflexivity.
- apply(@Yee4 F(strlit "rlp_put_be") (dimword 64-1));reflexivity.
- apply YfFV.
Qed.
Local Opaque Ydhc Yi Yc98.
Definition YeVl f(args:list(mlstring*shape))callee p :=
match FLOOKUP Yc98 f with Some ticks=>
if ALL_DISTINCT(List.map fst args)then Ydhc callee p ticks else None |None=>None end.
Lemma YkoQ {F} f args p ret callee n :
@Ydk F callee -> FLOOKUP Yi f=Some(args,(p,ret)) ->
YeVl f args callee p=Some n -> @Ycm F YI p n.
Proof.
intros env D;unfold YeVl.
destruct(FLOOKUP Yc98 f)as[ticks|]eqn:T;[|discriminate].
destruct(ALL_DISTINCT _)eqn:distinct;[|discriminate].
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code Yi f vs=Some(p,(FEMPTY |++ ZIP(List.map fst args,vs),ret))).
{ unfold lookup_code;rewrite D,distinct.
match goal with |- context[bool_decide ?P]=> assert(ok:bool_decide P=true)by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply YdW3);rewrite ok end;reflexivity. }
intros Q;exact(YhyT callee p ticks n env(@YhYi F f ticks T vs _ _ _ L)Q).
Qed.
Definition traversal_quote f args callee p :=
if bool_decide(f=strlit "trie_walk")then option_map YeHu(YdL callee YAY)else
if bool_decide(f=strlit "_rlp_validate_items_body")then option_map YeP9(YdL callee(snd YtU))else
if bool_decide(f=strlit "rlp_list_count")then normal_quote_using(count_extra callee)callee p else
match Yl0 callee 2 p with Some n=>Some n|None=>YeVl f args callee p end.
Lemma Yddi {F} f args p ret callee n :
@Ydk F callee -> FLOOKUP Yi f=Some(args,(p,ret)) ->
traversal_quote f args callee p=Some n -> @Ycm F YI p n.
Proof.
intros env D;unfold traversal_quote;destruct(bool_decide(f=strlit "trie_walk"))eqn:Tr.
{ apply bool_decide_spec in Tr;subst f.
assert(L:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(QT.Yh guestFn_trie_walk,Comb[One;One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. destruct(YdL callee YAY)as[b|]eqn:B;[|discriminate].
intros[= <-];apply YlC4;exact(Ye7 _ env _ _ B). }
destruct(bool_decide(f=strlit "_rlp_validate_items_body"))eqn:A.
- apply bool_decide_spec in A;subst f;rewrite validate_lookup in D;injection D as _ <- _.
destruct(YdL callee(snd YtU))as[b|]eqn:B;[|discriminate].
intros[= <-];apply Yj59;exact(Ye7 _ env _ _ B).
- destruct(bool_decide(f=strlit "rlp_list_count"))eqn:C.
2:{ destruct(Yl0 callee 2 p)as[price|]eqn:R;[intros[= <-];exact(Yacr _ _ env p price R)|apply(YkoQ _ _ _ _ _ _ env D)]. }
apply bool_decide_spec in C;subst f.
assert(L:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(QT.Yh guestFn_rlp_list_count,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. apply YAk;[exact env|apply Yibq,env].
Qed.
Local Opaque YaZ named_quote traversal_quote.
Definition YtH(m:Yoa) (f:mlstring) : Yoa :=
match YaZ m f return Yoa with Some _=>m|None=>
match FLOOKUP Yi f return Yoa with Some(args,(p,_))=>
match named_quote f(YaZ m)p return Yoa with Some price=>m |+ (f,price)
|None=>match traversal_quote f args(YaZ m)p return Yoa with Some price=>m |+ (f,price)|None=>m end end
|None=>m end end.
Local Transparent YaZ.
Lemma YIh {F} m f : @Ydk F(YaZ m) -> @Ydk F(YaZ(YtH m f)).
Proof.
intros S;unfold YtH;destruct(YaZ m f);[exact S|].
destruct(FLOOKUP Yi f)as[[args[p ret]]|]eqn:D;[|exact S].
assert(put:forall n,@Ycm F YI p n -> @Ydk F(YaZ(m |+ (f,n)))).
{ intros n cost name params q sh price found P;unfold YaZ in P;rewrite FLOOKUP_UPDATE in P.
destruct(decide _)as[same|diff];[subst name;rewrite D in found;injection found as _ <- _;injection P as <-;exact cost|exact(S _ _ _ _ _ found P)]. }
destruct(named_quote f(YaZ m)p)as[n|]eqn:Q;[apply put;exact(YgqW _ _ _ _ _ _ S D Q)|].
destruct(traversal_quote f args(YaZ m)p)as[n|]eqn:A;[apply put;exact(Yddi _ _ _ _ _ _ S D A)|exact S].
Qed.

Definition Yfoe m(ds:list(decl 64)) := List.fold_left(fun a d=>match d with Function f=>YtH a(name f)|_=>a end)ds m.
Fixpoint affine_prices d := match d with O=>normal_prices 2|S k=>Yfoe(affine_prices k)guestAst end.
Lemma Y7d {F} d : @Ydk F(YaZ(affine_prices d)).
Proof.
induction d;[exact(@YjPi F 2)|].
assert(pass:forall ds m,@Ydk F(YaZ m)->@Ydk F(YaZ(Yfoe m ds))).
{ induction ds as[|decl ds IH];intros m S;[exact S|apply IH;destruct decl;try exact S;apply YIh,S]. }
apply pass,IHd.
Qed.


 
End QpK.

Module QbvH.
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
Definition Yhqk := YdL(YaZ(affine_prices 2)) (snd YmS).
Definition YcdV := match Yhqk with Some n=>n|None=>0 end.
Example witness_body_priced : Yhqk=Some YcdV.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YcdV affine_prices YdL.
Lemma YlPO {F} : @Ycm F YI(snd YmS)YcdV.
Proof. exact(Ye7(YaZ(affine_prices 2)) (Y7d 2) (snd YmS)YcdV witness_body_priced). Qed.
Local Opaque YcdV.
Definition Yd5X n := YI witness_scan + (YI witness_scan+YcdV)*n.

Theorem YlQr {F} (s:state 64 F)rank :
YW2 s rank -> forall r t k,evaluate(witness_scan,s)=(r,t) -> r<>Some TimeOut ->
source_work YI witness_scan s=Some k -> k<=Yd5X rank.
Proof.
intros Start r t k E Nt W. refine(YnI YI _ _ YW2 YcdV _ rank s r t Start E Nt k W).
intros z n v res u I Guard NZ Clock Body Good.
destruct I as[(-> & Stopped)|(hp & fp & sp & root & frames & mode & Config & ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as <-;contradiction.
- split.
+ intros j J. exact(YlPO(dec_clock z)res u j(proj1 Config)Body Good J).
+ destruct res as[exit|].
* destruct exit;try(unfold Ynk;lia);exfalso;exact(YcFQ _ _ Body).
* exact(YbmI(dec_clock z)u hp fp sp root frames mode Config Body).
Qed.
Theorem YjUn {F} (s:state 64 F)hp fp sp :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
after_declarations s(Yh guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) -> r<>Some TimeOut -> source_work YI witness_scan u=Some k -> k<=Yd5X(scratchEnd-scratchStart+2)).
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
intros r t k E Nt W;pose proof(YlQr entry _ Rank r t k E Nt W)as Price.
assert(Bound:Ynk(w2n sp-w2n fp) []1 <= scratchEnd-scratchStart+2).
{ unfold Ynk;cbn[chain_work];destruct O as(_ & _ & Low & Ord & High & _);lia. }
eapply N.le_trans;[exact Price|];unfold Yd5X;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.
End QbvH.

Module Qdx.
Import Base.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import Ast.
Import Parameters.
Import QT QQ Qaw Qaix QbvH Qay QaH Qrp QOO.
Open Scope N_scope.

Definition YbV {F} (s:state 64 F)p n := forall r t k,
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work YI p s=Some k -> k<=n.

Fixpoint declaration_work(p:prog 64)n :=
match p with Dec _ _ e q=>(1+operand_steps e)+declaration_work q n | _=>n end.

Lemma YVM {F} p(s:state 64 F)n :
after_declarations s p(fun u=>YbV u(drop_declarations p)n) ->
YbV s p(declaration_work p n).
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations declaration_work];intros H r t k E ok W.
eapply Yqr;[|exact E|exact ok|exact W].
intros v V u o h;exact(IH p _(H v V)o u h).
Qed.

Definition Ydq0 := declaration_work(Yh guestFn__decode_witness_node_body)
(1+Yd5X(scratchEnd-scratchStart+2)+(1+operand_steps(Var Local(strlit "result")))).
Theorem YjTK {F} (s:state 64 F)hp fp sp :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
YbV s(Yh guestFn__decode_witness_node_body)Ydq0.
Proof.
intros M P O. apply YVM.
eapply Ydhg;[|exact(YjUn s hp fp sp M P O)].
intros u bound r t k;exact(YaA5 witness_scan(Var Local(strlit "result"))u t r k _ bound).
Qed.
End Qdx.

Module QbMy.
Import Base Classical.
Import words byte.
Import lemmas.
Import list rich_list.
Import ffi.
Import panLang.
Import panSem panProps.
Import ByteCodec HostMemory GasLimit.
Import Parameters SourceSemantics.

Open Scope N_scope.

Lemma Yi7g(w:word 64):leBytes w=word_to_bytes w false.
Proof.
change(word_to_bytes w false)with(List.map(fun i=>get_byte(n2w i)w false)[0;1;2;3;4;5;6;7]).
unfold leBytes;change(COUNT_LIST 8)with[0;1;2;3;4;5;6;7].
cbn[MAP List.map];unfold get_byte,w2w;rewrite !w2n_lsr.

assert(Z:forall x,(n2w(x mod 256):word8)=n2w x)by(intro x;exact(@n2w_mod 8 x)).
rewrite !Z;reflexivity.
Qed.
Lemma Ykuo input:
readHost(guestHostMemory input) (MAP(fun i=>(n2w(inputStart+8)+n2w i:word 64)%w)(COUNT_LIST 8))=
Some(leBytes(n2w(LENGTH input))).
Proof. reflexivity. Qed.
Lemma YlaR input:sharedOracle MappedRead(guestHostMemory input) [n2w 0]
(word_to_bytes(n2w(inputStart+8):word 64)false)=Oracle_return(guestHostMemory input)(leBytes(n2w(LENGTH input))).
Proof. unfold sharedOracle;change(wordOfLeBytes(word_to_bytes(n2w(inputStart+8):word 64)false))with(n2w(inputStart+8):word 64);change(sharedWidth[n2w 0])with 8;rewrite Ykuo;rewrite app_nil_r;reflexivity. Qed.
Theorem YcTH input vk name(s:state 64 HostMemory):
ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s(n2w(inputStart+8)) ->
let addr:word 64:=n2w(inputStart+8)in let bytes:=leBytes(n2w(LENGTH input))in
exists t,sh_mem_load vk name addr 0 s=(None,t) /\
t=set_ffi(mk_ffi_state sourceOracle(guestHostMemory input)
(io_events(panSem.ffi s)++[IO_event(SharedMem MappedRead)[n2w 0](ZIP(word_to_bytes addr false,bytes))]))
(set_kvar vk name(ValWord(n2w(LENGTH input)))s).
Proof.
intros O H Shared addr bytes;unfold sh_mem_load;cbn[N.eqb].
destruct(classical_dec _)as[|Bad];[|contradiction].
unfold call_FFI;rewrite O,H;cbn[sourceOracle];unfold addr;rewrite YlaR.
match goal with |-context[negb ?b]=>replace b with false by reflexivity end.
unfold bytes;eexists;split;[reflexivity|];rewrite !Yi7g;rewrite word_to_bytes_word_of_bytes_64;reflexivity.
Qed.
End QbMy.

Module QaBR.
Import Base.
Import words.
Import lemmas.
Open Scope N_scope.
Lemma pack_lanes lo hi bits : lo<2^bits ->
N.lor lo(hi*2^bits)=lo+hi*2^bits.
Proof.
intro Bound;assert(Clear:N.land lo(hi*2^bits)=0).
{ apply N.bits_inj;intro i;rewrite N.land_spec,N.bits_0.
destruct(N.lt_ge_cases i bits).
- rewrite <-N.shiftl_mul_pow2,N.shiftl_spec_low by lia;apply andb_false_r.
- assert(Z:N.testbit lo i=false)by(apply N.testbit_false;rewrite N.div_small by(eapply N.lt_le_trans;[exact Bound|apply N.pow_le_mono_r;lia]);reflexivity);rewrite Z;reflexivity. }
rewrite N.add_nocarry_lxor,N.lxor_lor by exact Clear;reflexivity.
Qed.
Lemma pack_words lo hi bits :
lo<2^bits -> bits<64 -> hi*2^bits<dimword 64 ->
word_or(n2w lo:word 64) (word_lsl(n2w hi)bits)=n2w(lo+hi*2^bits).
Proof.
intros Low Bits Fits;rewrite word_lsl_n2w;change(dimindex 64-1)with 63.
destruct(N.ltb_spec 63 bits);[lia|];unfold word_or;rewrite !w2n_n2w.
assert(L:lo<dimword 64)by(change(lo<2^64);eapply N.lt_le_trans;[exact Low|apply N.pow_le_mono_r;lia]).
rewrite(N.mod_small lo _ L),(N.mod_small _ _ Fits),pack_lanes by exact Low;reflexivity.
Qed.
End QaBR.

Module Qkq.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q8D Q51 QaBQ QZ QaF QaJ Qfx QbN.
Import QaUW Qa7.
Import option.
Import Quu Qag Qcv.
Import QaaY Q0L QSS QbmD Qbs9.
Import Qf2 QaOr QnN Qa2E.
Import SourceSemantics Parameters.
Import Qbby QaJ QaF QaX Qaw QhP.
Import Qfb Qat.
Import GasLimit.

Import list.
Import Qak.

Definition pack_lanes:=QaBR.pack_lanes.
Definition pack_words:=QaBR.pack_words.
Definition Yctx(offsets:list N) : exp 64 :=
LoadByte(Op Add(Var Local(strlit "p")::List.map(fun n=>Const(n2w n))offsets)).
Definition YdXc offsets shift := panLang.Shift ast.Lsl(Yctx offsets) (Const(n2w shift)).
Definition YbG6 offsets : list(exp 64) := [Yctx offsets;YdXc(offsets++[1])8;
YdXc(offsets++[2])16;YdXc(offsets++[3])24].
Definition YevZ : exp 64 := Op Or(YbG6[412]++
[panLang.Shift ast.Lsl(Op Or(YbG6[412;4])) (Const(n2w 32))]).
Fixpoint payload_field(p:prog 64) : option(exp 64) :=
match p with
| Store(Op Add[Var Local key;Const off])e =>if bool_decide(key=strlit "pl" /\ off=n2w 88)then Some e else None
| Seq a b|If _ a b=>match payload_field a with Some x=>Some x|None=>payload_field b end
| Dec _ _ _ q|DecCall _ _ _ _ q=>payload_field q|_=>None end.



Fixpoint word_operands {F} (s:state 64 F)es ws :=
match es,ws with[],[]=>True | e::es',w::ws'=>eval s e=Some(ValWord w) /\ word_operands s es' ws'|_,_=>False end.
Lemma Ydt5 {F} (s:state 64 F)op es ws w :
word_operands s es ws -> wordLang.word_op op ws=Some w -> eval s(Op op es)=Some(ValWord w).
Proof.
intros H OpW;assert(Args:extra.OPT_MMAP(eval s)es=Some(List.map ValWord ws)).
{ clear OpW;revert ws H;induction es as[|e es IH];intros[|x xs]H;cbn[word_operands]in H;try contradiction;[reflexivity|].
cbn[extra.OPT_MMAP];rewrite(proj1 H),(IH _(proj2 H));reflexivity. }
cbn[eval];rewrite Args.
assert(OK:EVERY(fun x:panSem.v 64=>match x with panSem.Val(panSem.Word _)=>true|_=>false end) (List.map ValWord ws)=true)
by(clear H OpW Args;induction ws;cbn;auto).
rewrite OK.
assert(Same:List.map(fun x:panSem.v 64=>match x with panSem.Val(panSem.Word n)=>n|_=>ARB end) (List.map ValWord ws)=ws)
by(clear H OpW Args OK;induction ws;cbn;congruence).
rewrite Same,OpW;reflexivity.
Qed.
Lemma Yerq {F} (s:state 64 F)e w k : k<64 -> eval s e=Some(ValWord w) ->
eval s(panLang.Shift ast.Lsl e(Const(n2w k)))=Some(ValWord(word_lsl w k)).
Proof.
intros K E;cbn[eval];rewrite E;cbn[ValWord];unfold wordLang.word_sh;rewrite w2n_n2w,N.mod_small by(change(k<18446744073709551616);lia).
change(dimindex 64)with 64;destruct(N.leb_spec 64 k);[lia|];rewrite Bool.andb_false_r;reflexivity.
Qed.
Definition field_offset(offsets:list N) := fold_right N.add 0 offsets.
Lemma Ygtn {F} (s:state 64 F)p offsets raw :
Ya s(strlit "p")p ->
mem_load_byte(memory s) (memaddrs s) (be s) (p+n2w(field_offset offsets))%w=Some raw ->
eval s(Yctx offsets)=Some(ValWord(w2w raw)).
Proof.
intros P B;assert(A:eval s(Op Add(Var Local(strlit "p")::List.map(fun n=>Const(n2w n))offsets))=Some(ValWord(p+n2w(field_offset offsets))%w)).
{ apply(Ydt5 _ _ _(p::List.map(fun n=>n2w n)offsets)).
- split;[exact P|];clear B;induction offsets;cbn[List.map word_operands];[exact Logic.I|split;[reflexivity|assumption]].
- cbn[wordLang.word_op FOLDR];f_equal;f_equal;unfold field_offset;clear B;induction offsets;cbn[List.map FOLDR fold_right];[reflexivity|rewrite IHoffsets,word_add_n2w;reflexivity]. }
unfold Yctx;remember(Op Add(Var Local(strlit "p")::List.map(fun n=>Const(n2w n))offsets):exp 64)as address.
cbn[eval];rewrite A;cbn[ValWord];rewrite B;reflexivity.
Qed.

Definition YaHg(input:InputBlob)at0 : list(word 64) :=
[n2w(byte input at0);word_lsl(n2w(byte input(at0+1)))8;
word_lsl(n2w(byte input(at0+2)))16;word_lsl(n2w(byte input(at0+3)))24].
Lemma YbDo input i : byte input i<256.
Proof. exact(w2n_lt(nthN i input(n2w 0:word8))). Qed.
Lemma YdDg input i : le32 input i<4294967296.
Proof. unfold le32;pose proof(YbDo input i);pose proof(YbDo input(i+1));pose proof(YbDo input(i+2));pose proof(YbDo input(i+3));lia. Qed.
Lemma Yeum input i : FOLDR word_or(n2w 0) (YaHg input i)=n2w(le32 input i).
Proof.
pose proof(YbDo input i);pose proof(YbDo input(i+1));pose proof(YbDo input(i+2));pose proof(YbDo input(i+3)).
cbn[YaHg FOLDR];rewrite(proj1(proj2(proj2(proj2(WORD_OR_CLAUSES _)))));repeat rewrite <-WORD_OR_ASSOC.
Ltac pack k := rewrite(pack_words _ _ k)by(change(dimword 64)with 18446744073709551616 in *;cbn[N.pow];lia).
pack 8;pack 16;pack 24;reflexivity.
Qed.
Definition YaVn {F} (s:state 64 F)p(input:InputBlob)start :=
forall j,412<=j<420 -> mem_load_byte(memory s) (memaddrs s) (be s) (p+n2w j)%w=Some(nthN(start+j)input(n2w 0)).
Lemma YfZW {F} (s:state 64 F)p input start os :
Ya s(strlit "p")p -> YaVn s p input start -> 412<=field_offset os<=416 ->
word_operands s(YbG6 os) (YaHg input(start+field_offset os)).
Proof.
intros P Read Range.
assert(Here:eval s(Yctx os)=Some(ValWord(n2w(byte input(start+field_offset os)))))by
(exact(Ygtn s p os _ P(Read(field_offset os)ltac:(lia)))).
assert(Next:forall k,1<=k<=3 -> eval s(Yctx(os++[k]))=Some(ValWord(n2w(byte input(start+field_offset os+k))))).
{ intros k K;assert(Eq:field_offset(os++[k])=field_offset os+k).
{ unfold field_offset;clear -k;induction os;cbn;lia. }
replace(start+field_offset os+k)with(start+field_offset(os++[k]))by lia;
exact(Ygtn s p(os++[k])_ P(Read(field_offset(os++[k]))ltac:(lia))). }
cbn[word_operands YbG6 YaHg];repeat split;try exact Here;unfold YdXc;apply Yerq;try lia;apply Next;lia.
Qed.

Definition YPD(input:InputBlob) :=
let requestStart:=2+le32 input 2 in requestStart+le32 input requestStart.
Theorem Yimn {F} (s:state 64 F)p input :
Ya s(strlit "p")p -> YaVn s p input(YPD input) ->
eval s YevZ=Some(ValWord(n2w(declaredGasLimit input))).
Proof.
intros P Read;set(start:=YPD input)in *;set(i:=start+412).
assert(Low:word_operands s(YbG6[412]) (YaHg input i))by
(apply(YfZW _ p _ start);[exact P|exact Read|cbn;lia]).
assert(High:word_operands s(YbG6[412;4]) (YaHg input(i+4))).
{ replace(i+4)with(start+field_offset[412;4])by(unfold i;cbn;lia).
apply(YfZW _ p _ start);[exact P|exact Read|cbn;lia]. }
assert(Upper:eval s(Op Or(YbG6[412;4]))=Some(ValWord(n2w(le32 input(i+4)))))by
(apply(Ydt5 _ _ _ _ _ High);cbn[wordLang.word_op];rewrite Yeum;reflexivity).
unfold YevZ;apply(Ydt5 _ _ _(YaHg input i++[word_lsl(n2w(le32 input(i+4)))32])).
- cbn[YbG6 YaHg word_operands app]in Low|-*;repeat split;try tauto;apply Yerq;[lia|exact Upper].
- change(Some(FOLDR word_or(n2w 0) (YaHg input i++[word_lsl(n2w(le32 input(i+4)))32]))=Some(n2w(le64 input i))).
replace(FOLDR word_or(n2w 0) (YaHg input i++[word_lsl(n2w(le32 input(i+4)))32]))with
(word_or(FOLDR word_or(n2w 0) (YaHg input i)) (word_lsl(n2w(le32 input(i+4)))32)).
+ rewrite Yeum,pack_words;[reflexivity|exact(YdDg input i)|lia|].
pose proof(YdDg input(i+4));change(le32 input(i+4)*4294967296<18446744073709551616);lia.
+ cbn[YaHg FOLDR app];repeat rewrite(proj1(proj2(proj2(proj2(WORD_OR_CLAUSES _)))));repeat rewrite WORD_OR_ASSOC;reflexivity.
Qed.
End Qkq.

Module Qkx.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q8D Q51 QaBQ QZ QaF QaJ Qfx QbN.
Import QaUW Qa7.
Import option.
Import Quu Qag Qcv.
Import QaaY Q0L QSS QbmD Qbs9.
Import Qf2 QaOr QnN Qa2E.
Import SourceSemantics Parameters.
Import Qbby QaJ QaF QaX Qaw QhP.
Import Qfb Qat.
Import GasLimit.

Import list.
Import Qak.
Import Qkq.
Definition Ycty(key:decname)k : exp 64 :=
LoadByte(if k=?0 then Var Local key else Op Add[Var Local key;Const(n2w k)]).
Definition YdIm key := Op Or[Ycty key 0;
panLang.Shift ast.Lsl(Ycty key 1) (Const(n2w 8));
panLang.Shift ast.Lsl(Ycty key 2) (Const(n2w 16));
panLang.Shift ast.Lsl(Ycty key 3) (Const(n2w 24))].
Fixpoint source_site(select:prog 64->option(exp 64))p :=
match select p with Some e=>Some e|None=>
match p with Seq a b|If _ a b=>match source_site select a with Some x=>Some x|None=>source_site select b end
| Dec _ _ _ q|DecCall _ _ _ _ q=>source_site select q|_=>None end end.
Definition assigned_value(key:decname) (p:prog 64) :=
match p with Assign Local k e|Dec k _ e _=>if bool_decide(k=key)then Some e else None|_=>None end.












Definition YaBS {F} (s:state 64 F)base input start count :=
forall k,k<count -> mem_load_byte(memory s) (memaddrs s) (be s) (base+n2w k)%w=
Some(nthN(start+k)input(n2w 0)).
Lemma YfUR {F} (s:state 64 F)key base input start :
Ya s key base -> YaBS s base input start 4 ->
eval s(YdIm key)=Some(ValWord(n2w(le32 input start))).
Proof.
intros P Bytes;assert(Get:forall k,k<4 -> eval s(Ycty key k)=Some(ValWord(n2w(byte input(start+k))))).
{ intros k K;unfold Ycty;destruct(N.eqb_spec k 0)as[->|NZ].
- cbn[eval];rewrite P;cbn[ValWord];pose proof(Bytes 0 K)as B;rewrite(proj1 WORD_ADD_0)in B;rewrite B;reflexivity.
- remember(Op Add[Var Local key;Const(n2w k)]:exp 64)as a.
assert(A:eval s a=Some(ValWord(base+n2w k)%w))by(subst a;apply Ybc,P).
cbn[eval];rewrite A;cbn[ValWord];rewrite Bytes by exact K;reflexivity. }
unfold YdIm;apply(Ydt5 _ _ _(YaHg input start));[|cbn[wordLang.word_op];rewrite Yeum;reflexivity].
cbn[YaHg word_operands];repeat split.
all: try(pose proof(Get 0 ltac:(lia))as Zero;rewrite N.add_0_r in Zero;exact Zero).
all: apply Yerq;[lia|apply Get;lia].
Qed.

Lemma Yjft {F} (s:state 64 F)base input start count offset n :
YaBS s base input start count -> offset+n<=count ->
YaBS s(base+n2w offset)%w input(start+offset)n.
Proof. intros All Fit k K;rewrite <-WORD_ADD_ASSOC,word_add_n2w,<-N.add_assoc;apply All;lia. Qed.
Definition Y1Y input:=2+le32 input 2.
Lemma Yj7m input : YPD input=Y1Y input+le32 input(Y1Y input).
Proof. reflexivity. Qed.
End Qkx.

Module Qcfo.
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

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q8D Q51 QaBQ QZ QaF QaJ Qfx QbN.
Import QaUW Qa7.
Import option.
Import Quu Qag Qcv.
Import QaaY Q0L QSS QbmD Qbs9.
Import Qf2 QaOr QnN Qa2E.
Import SourceSemantics Parameters.
Import Qbby QaJ QaF QaX Qaw QhP.
Import Qfb Qat.
Import GasLimit.

Import list.
Import Qak.
Import Qkq.
Import rich_list.
Import HostMemory ByteCodec.
Import BitmapImageFacts SourceMemoryInstallation.
Import Qkx.
Lemma YlUg n k : nthN k(REPLICATE n(n2w 0:word8)) (n2w 0)=n2w 0.
Proof. rewrite nthN_eq_nth;generalize(N.to_nat k);induction n using N.peano_ind;intros[|j];rewrite ?(proj1(REPLICATE_thm _ _)),?(proj2(REPLICATE_thm _ _));cbn;auto.
Qed.
Lemma Yi7f input k : nthN(16+k) (hostInputBytes input) (n2w 0)=nthN k input(n2w 0).
Proof.
unfold hostInputBytes.
assert(Z:LENGTH(REPLICATE 8(n2w 0:word8))=8)by reflexivity.
assert(L:LENGTH(leBytes(n2w(LENGTH input)))=8)by reflexivity.
rewrite nthN_append_right by(rewrite Z;lia);rewrite Z.
rewrite nthN_append_right by(rewrite L;lia);rewrite L.
replace(16+k-8-8)with k by lia.
destruct(N.lt_ge_cases k(LENGTH input))as[Inside|Beyond].
- apply nthN_append_left,Inside.
- rewrite nthN_append_right by exact Beyond;rewrite YlUg,nthN_eq_nth;symmetry;apply nth_overflow;rewrite LENGTH_length in Beyond;lia.
Qed.

Lemma Yezo input k : inputStart+16+k<inputEnd ->
guestHostMemory input(n2w(inputStart+16+k))=Some(nthN k input(n2w 0)).
Proof.
intro Bound;unfold guestHostMemory;rewrite w2n_n2w,N.mod_small by(unfold inputEnd,inputSize,inputStart in *;change(1073741824+16+k<18446744073709551616);lia).
assert(Inside:((inputStart<=?inputStart+16+k) && (inputStart+16+k<?inputEnd))%bool=true)by(apply Bool.andb_true_iff;split;[apply N.leb_le|apply N.ltb_lt];lia).
rewrite Inside;replace(inputStart+16+k-inputStart)with(16+k)by lia;rewrite Yi7f;reflexivity.
Qed.
Definition Yi7c {F} (s:state 64 F)base input bytes :=
forall k,k<bytes -> mem_load_byte(memory s) (memaddrs s) (be s) (base+n2w k)%w=
guestHostMemory input(n2w(inputStart+16+k)).



Definition YaBE input k offsets := List.map(fun j=>nthN(k+j)input(n2w 0:word8))offsets.
Lemma Ykul input k offsets :
List.Forall(fun j=>inputStart+16+k+j<inputEnd)offsets ->
readHost(guestHostMemory input)
(List.map(fun j=>(n2w(inputStart+16+k)+n2w j:word 64)%w)offsets)=Some(YaBE input k offsets).
Proof.
intro In;induction In as[|j offsets Bound _ IH];[reflexivity|].
cbn[List.map readHost YaBE]in *;rewrite word_add_n2w.
replace(inputStart+16+k+j)with(inputStart+16+(k+j))by lia.
rewrite Yezo by lia;rewrite IH;reflexivity.
Qed.
Theorem YlaQ input k configuration bytes :
sharedWidth configuration=8 -> wordOfLeBytes bytes=n2w(inputStart+16+k) ->
LENGTH bytes=8 -> inputStart+16+k+8<=inputEnd ->
sharedOracle ffi.MappedRead(guestHostMemory input)configuration bytes=
ffi.Oracle_return(guestHostMemory input) (YaBE input k(COUNT_LIST 8)).
Proof.
intros Width Address Size Room;unfold sharedOracle;rewrite Width,Address,Size.
rewrite Ykul.
- change(REPLICATE(8-8) (n2w 0:word8))with([]:list word8);rewrite app_nil_r;reflexivity.
- change(List.Forall(fun j=>inputStart+16+k+j<inputEnd) [0;1;2;3;4;5;6;7]);repeat constructor;lia.
Qed.
End Qcfo.

Module QcSC.
Import Base.
Import words byte.
Import lemmas.
Import list rich_list.
Import ffi.
Import ByteCodec HostMemory.
Import Parameters SourceSemantics.
Import panLang.
Import panSem.
Import Classical.
Import Qcfo.
Open Scope N_scope.

Lemma YiA2(addr : word 64) :
wordOfLeBytes(word_to_bytes addr false) = addr.
Proof.
change(word_to_bytes addr false)with
(List.map(fun i=>get_byte(n2w i)addr false) [0;1;2;3;4;5;6;7]).
cbn[List.map].
unfold wordOfLeBytes;cbn[fold_right];unfold get_byte,w2w;
rewrite !w2n_n2w,!w2n_lsr.
change(dimword 8)with 256.
repeat match goal with
| |- context[2 ^ byte_index ?j false] =>
let d:=eval vm_compute in(2 ^ byte_index j false)in
change(2 ^ byte_index j false)with d
end.
transitivity(n2w(w2n addr):word 64);[f_equal|apply n2w_w2n].
set(x:=w2n addr).
assert(bound:x<18446744073709551616)by exact(w2n_lt addr).
assert(digits:forall i,x/(256^i) = 256*(x/(256^(i+1)))+(x/(256^i))mod 256).
{ intro i;rewrite N.pow_add_r,N.pow_1_r, <- N.Div0.div_div.
apply N.div_mod;discriminate. }
assert(top:x/18446744073709551616=0)by(apply N.div_small;exact bound).
Ltac digit x digits top i :=
let D:=fresh "D" in pose proof(digits i)as D;
let lo:=eval vm_compute in(256^i)in
let hi:=eval vm_compute in(256^(i+1))in
change(x/lo=256*(x/hi)+(x/lo)mod 256)in D;
rewrite(N.mul_comm 256)in D;try rewrite top in D;rewrite <-D.
let step i := digit x digits top i in
step 7;step 6;step 5;step 4;step 3;step 2;step 1;step 0.
now rewrite N.div_1_r.
Qed.

Corollary Yk72 input k configuration :
sharedWidth configuration=8 -> inputStart+16+k+8<=inputEnd ->
sharedOracle ffi.MappedRead(guestHostMemory input)configuration
(word_to_bytes(n2w(inputStart+16+k):word 64)false)=
ffi.Oracle_return(guestHostMemory input) (YaBE input k(COUNT_LIST 8)).
Proof.
intros Width Room;apply YlaQ;try assumption.
- apply YiA2.
- reflexivity.
Qed.

 
Theorem YjfE input k vk v(s : state 64 HostMemory) :
let addr := (n2w(inputStart+16+k):word 64)in
let bytes := YaBE input k(COUNT_LIST 8)in
ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s addr -> inputStart+16+k+8<=inputEnd ->
exists t,sh_mem_load vk v addr 0 s=(None,t) /\
t=set_ffi(mk_ffi_state sourceOracle(guestHostMemory input)
(io_events(panSem.ffi s)++[IO_event(SharedMem MappedRead) [n2w 0]
(ZIP(word_to_bytes addr false,bytes))]))
(set_kvar vk v(ValWord(word_of_bytes false(n2w 0)bytes))s).
Proof.
intros addr bytes Oracle Host Mapped Room;unfold sh_mem_load;cbn[N.eqb].
destruct(classical_dec _)as[|Bad];[|contradiction].
unfold call_FFI;rewrite Oracle,Host;cbn[sourceOracle].
pose proof(Yk72 input k[n2w 0]eq_refl Room)as Read.
fold addr in Read;rewrite Read.
match goal with |- context[negb ?b] => replace b with false by reflexivity end.
change(LENGTH(YaBE input k(COUNT_LIST 8)))with 8.
change(LENGTH(word_to_bytes addr false))with 8.
eexists;split;reflexivity.
Qed.

Import finite_map.
Import string.
Import mlstring.
Import asm.
Import QaeY QaY QU QaF.

Lemma YgbA input k base old(s t:state 64 HostMemory) :
Ya s(strlit "i") (n2w k) -> Ya s(strlit "p")base ->
Ya s(strlit "w")old ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s(n2w(inputStart+16+k)) -> inputStart+16+k+8<=inputEnd ->
evaluate(copy_step,s)=(None,t) ->
let dst := (base+n2w k)%w in
memory t dst=Word(word_of_bytes false(n2w 0) (YaBE input k(COUNT_LIST 8))) /\
(forall other,other<>dst -> memory t other=memory s other) /\
memaddrs t dst /\ ffi_state_ffi_state(panSem.ffi t)=guestHostMemory input /\
locals t=(locals s |+ (strlit "w",ValWord(word_of_bytes false(n2w 0) (YaBE input k(COUNT_LIST 8)))) |+ (strlit "i",ValWord(n2w(k+8)))).
Proof.
intros Idx Base Old Oracle Host Mapped Room Run dst.
destruct(Ya3 _ _ _ _ Run)as(s1 & SharedRead & Rest).
destruct(Ya3 _ _ _ _ Rest)as(s2 & Store & Next).
destruct(YjfE input k Local(strlit "w")s Oracle Host Mapped Room)
as(loaded & Read & Structure).
rewrite evaluate_eqn in SharedRead;cbn[evaluate_body eval extra.OPT_MMAP lookup_kvar]in SharedRead.
rewrite Idx,Old in SharedRead.
change(sh_mem_load Local(strlit "w") (n2w 1073741840+(n2w k+n2w 0))%w 0 s=(None,s1))in SharedRead.
rewrite(proj1 WORD_ADD_0),word_add_n2w in SharedRead.
change(sh_mem_load Local(strlit "w") (n2w(inputStart+16+k))0 s=(None,s1))in SharedRead.
rewrite Read in SharedRead;apply(f_equal snd)in SharedRead;cbn[snd]in SharedRead;subst s1.

assert(D:eval loaded(Op Add[Var Local(strlit "p");Var Local(strlit "i")])=Some(ValWord dst)).
{ rewrite Structure;cbn[eval extra.OPT_MMAP set_ffi set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite Base,Idx;unfold dst;change(Some(ValWord(base+(n2w k+n2w 0))%w)=Some(ValWord(base+n2w k)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(V:eval loaded(Var Local(strlit "w"))=Some(ValWord(word_of_bytes false(n2w 0) (YaBE input k(COUNT_LIST 8))))).
{ rewrite Structure;cbn[eval set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YbE _ _ _ _ _ _ D V Store)as(Dom & Written & Other).
assert(StoreState:exists m,s2=set_memory m loaded).
{ rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;rewrite D,V in Store;cbn[ValWord]in Store.
match type of Store with context[mem_stores ?a ?b ?c ?d]=>destruct(mem_stores a b c d)end;[injection Store as <-;eauto|discriminate Store]. }
destruct StoreState as(m & ->).
assert(Index:Ya(set_memory m loaded) (strlit "i") (n2w k)).
{ rewrite Structure;unfold Ya;cbn[set_memory set_ffi set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;exact Idx. }
pose proof(Ybc _ _ _(n2w 8)Index)as Inc.
rewrite evaluate_eqn in Next;cbn[evaluate_body]in Next.
unfold increment in Inc;rewrite Inc,word_add_n2w in Next;destruct(is_valid_value _ _ _ _);[|discriminate Next].
injection Next as <-;split;[exact Written|]. split;[rewrite Structure in Other;exact Other|].
split;[exact Dom|]. rewrite Structure;split;reflexivity.
Qed.
End QcSC.
