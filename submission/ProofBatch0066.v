From Candidate Require Import ProofBatch0063 ProofBatch0013 ProofBatch0012 ProofBatch0000 ProofBatch0004 ProofBatch0014 ProofBatch0022 ProofBatch0005 ProofBatch0064 ProofBatch0065 ProofBatch0055 ProofBatch0043 ProofBatch0047 ProofBatch0054 ProofBatch0023 ProofBatch0015 ProofBatch0024 ProofBatch0059 ProofBatch0018 ProofBatch0042 ProofBatch0034 ProofBatch0030 ProofBatch0044 ProofBatch0045 ProofBatch0049 ProofBatch0056 ProofBatch0051 ProofBatch0046 ProofBatch0027 ProofBatch0035 ProofBatch0038 ProofBatch0001 ProofBatch0009 ProofBatch0058 ProofBatch0026 ProofBatch0039 ProofBatch0033 ProofBatch0041 ProofBatch0007 ProofBatch0006 ProofBatch0031 ProofBatch0040 ProofBatch0050 ProofBatch0032 ProofBatch0029 ProofBatch0037 ProofBatch0028 ProofBatch0008 ProofBatch0003 ProofBatch0019 ProofBatch0016 ProofBatch0053 ProofBatch0062 ProofBatch0060 ProofBatch0052 ProofBatch0061 ProofBatch0036 ProofBatch0011 ProofBatch0057 ProofBatch0020 ProofBatch0010 ProofBatch0025.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module QdnF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qchi Qa6J QaQo QaQq QbtM Qbo6 QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC QyT.
Import Classical.
Import QwB.
Local Opaque evaluate.
Import QbfQ QbjB QyT.
Theorem Yhuv {F}(s t:state 64 F)cache roots(upper:word 64)h hp next out root sec row peer live kinds p res:
Yv row=cache ->Yv peer=roots ->Yas row=20 ->Yas peer=20 ->Yat(YV peer)row ->YaM s hp row ->YaM s hp peer ->
YlP s h hp out root sec live kinds ->Ygr s(w2n hp)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds ->
w2n upper<=w2n h ->(forall n,live n ->w2n upper<=w2n n) ->
(forall a,YAT s h hp root sec live kinds a ->YCs hp row a /\YCs hp peer a) ->
Yo t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(res,t) ->
(forall r,r=row \/r=peer ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a) ->
(forall a,YAT s h hp root sec live kinds a ->memory t a=memory s a) ->
YRr t cache roots upper h out sec.
Proof.
intros A B Z Sz ApartTables Row Peer G Paths Base Floor Apart Hp Grow Hash Run Tables Words.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
set(writes:=fun a=>~YAT s h hp root sec live kinds a).
assert(Change:Yva writes(memory s)(memory t)).
{ intros a Not;destruct(classic(YAT s h hp root sec live kinds a));[now apply Words|contradiction]. }
assert(Nodes:Yh8(cells(YLU h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:Yh8(cells(Y6S h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:Yh8(Yauk s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
pose proof(YbSI s t h hp next out root sec live kinds p res writes G Hp Grow Hash Run Change Nodes Head Slices)as End.
pose proof G as(_ & _ & _ & _ & _ & _ & Blocks & _).
exists next,row,peer,root,live,kinds;split;[exact A|];split;[exact B|];split;[exact Z|];split;[exact Sz|];split;[exact ApartTables|];split;[exact(YbN6 s t hp row next Row Grow D Byte(Tables row(or_introl eq_refl)))|split;[exact(YbN6 s t hp peer next Peer Grow D Byte(Tables peer(or_intror eq_refl)))|split;[exact End|split;[|split;[exact Base|split;[exact Floor|]]]]]].
- exact(YaVy s t h hp next out root sec live kinds _ writes Blocks Paths Change Nodes End).
- intros a In;destruct(Apart a(YdUk s t h hp next root sec live kinds Blocks(fun a N=>Words a(or_introl N))a In))as(R & Q).
split;apply(YcH6 hp next);assumption.
Qed.
End QdnF.

Module QcrF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbfQ Qa6J QaQo QaQq QaQp QcEh Qcru Qb2n Qblg QtX QbaI Qs1 QbK QbG Qai Qan Qdj Qdw QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC QyT QcEi QiO Qa2 Qah ProtectedGlobal.
Import QbW7 QbjB QdnF.
Theorem YjSh {F}(start s t:state 64 F)cache roots upper h out sec ret:
w2n cache<=w2n roots ->
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YJZ s ->w2n YF<=w2n cache ->
(forall p,FLOOKUP(globals(YcA start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->
YRr s cache roots upper h out sec ->evaluate(YJZ,s)=(Some(panSem.Return ret),t) ->
YRr t cache roots upper h out sec.
Proof.
intros Order M B Constants P S At Floor Scratch(hp & row & peer & root & live & kinds & Addr & PeerAddr & Size & Sz & AD & Row & Peer & G & Paths & Base & Nodes & Apart)Run.
destruct(YeMN start s M B At)as(old & Ptr & _ & Lim & Al).
pose proof(proj1 G)as H;unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
assert(Alloc:YaG(w2n hp)(globals s))by(exists hp;split;[exact H|split;[lia|exact Lim]]).
set(lo:=N.min(w2n cache)(Ygm out)).
assert(Sp:w2n YF<=lo)by(unfold lo,Ygm;lia).
assert(Nib:forall p,FLOOKUP(globals(YcA start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p Found;pose proof(YeMT start s M B At out(proj1(proj2 G))p Found);pose proof(Scratch p Found);unfold lo,Ygm;lia. }
assert(End:lo<=w2n hp)by(destruct G as(_ & _ & Room & Low & _);unfold lo;lia).
destruct(YcAG true start s t hp lo 0(Some(panSem.Return ret))
M B Constants P S At Run(N.le_0_l _)Sp Nib End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl)))
as((top & Last & Grow & _) & Words).
eapply(Yhuv s t cache roots upper h hp top out root sec row peer live kinds YJZ _ Addr PeerAddr Size Sz AD Row Peer G Paths Base Nodes Apart Last Grow);
[exact(Yao _ _(proj1 mpt_scratch_checks)(YJZ,s)(YN _ _(proj1 M)_ _ At)eq_refl _ _ Run)|exact Run| |].
- intros r[->| ->]b n a Seg Cell;[destruct(YaoK s hp row b n a(proj1 Row)Seg Cell)|destruct(YaoK s hp peer b n a(proj1 Peer)Seg Cell)];apply Words;unfold lo;rewrite ?Addr,?PeerAddr in *;lia.
- intros a In;destruct(YdxD s h hp out root sec live kinds a G Al In);apply Words;unfold lo;lia.
Qed.
End QcrF.

Module QdnG.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qa3 QJ Qdf Qf2 Qac QaC QaY.
Open Scope N_scope.
Local Opaque evaluate.

Import Q0o.
Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis same:forall s t,Yl t=Yl s ->clock t<=clock s ->P s ->P t.
Local Abbreviation phrase := (YPw root en P).
Hypothesis atomic:forall p,leaf p=true ->phrase p.
Hypothesis binding:forall key sh f args tail(s u:state 64 F),
bound f=true ->lreach root en(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail u ->P s ->P u.

Local Lemma normal_region_while g b:ordinary_with_bytes b=true ->phrase b ->phrase(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(YfQ b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in *;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.

Theorem YfEF p:normal_region_check leaf bound p=true ->phrase p.
Proof.
induction p;cbn[normal_region_check];match goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;
try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & u & Ev & Body & ->).
lazymatch type of At with lreach _ _(Dec _ ?sh _ _)_=>assert(Shape:sh=shape_of v)end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(same u(YcP st u _)eq_refl(N.le_refl _) (IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(same st(set_var _ v st)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)Body)).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;destruct(Ya3 _ _ _ _ Run)as(u & Left & Right).
exact(IHp2 B _ _(lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _(lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O & B);apply normal_region_while;auto.
- rewrite andb_true_iff;intros(C & B)st t At Own Run.
destruct(Ya6F _ _ _ _ _ _ _ Run)as(u & v & Edge & Body & ->).
exact(same v(YcP st v _)eq_refl(N.le_refl _) (IHp B _ _(lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem Yh4J q t:
normal_region_check leaf bound root=true ->P en ->lreach root en q t ->
(normal_region_check leaf bound q=true /\P t) \/
exists mark s,leaf mark=true /\lreach root en mark s /\P s /\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe & Own)|(m & u & Hit & Start & Entry & Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(same s(set_var x val s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(YfEF p(proj1 Safe)s u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+ exact(YfEF p Body(dec_clock s)u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)H2).
+ pose proof(YfQ p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End QdnG.

Module QcrG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaK9 Qa38 Qbel Qa9o Q0o QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QbN Qac Qasv QaY Qd9 Q93 Qcr QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbfN.
Import QbF7 QdnG.
Theorem Yh4E {F}(en caller:state 64 F)p(P:state 64 F->Prop):
(forall a b,Yl b=Yl a ->clock b<=clock a ->P a ->P b) ->
(forall q,account_leaf q=true ->YPw account_tail en P q) ->
(forall key sh f args tail(st u:state 64 F),account_bound f=true ->lreach account_tail en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u) ->
P en ->lreach account_tail en p caller ->Ybm7 p=true ->P caller.
Proof.
intros Same Atomic Bind Init At Mut.
destruct(Yh4J account_tail en P account_leaf account_bound Same Atomic Bind p caller(proj1 ProofBatch0064.QaK9.account_checked)Init At)as[(_ & Done)|(q & u & Leaf & Reach & Own & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & v & Edge & Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)ProofBatch0065.QbF7.marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change(negb(account_leaf q)||ProofBatch0065.QbF7.YbV0 q=true)in Clear;rewrite Leaf in Clear;change(ProofBatch0065.QbF7.YbV0 q=true)in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[ProofBatch0065.QbF7.YbV0]in Clear;try discriminate;
match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;
try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|
destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(Ybm7 p)=true)in No;now rewrite Mut in No.
Qed.
End QcrG.

Module QaYG.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaI Qat Qae Qad Qe0 Qa4 QaG Qc9 Qds QY Qar QaQp Qaq.
Open Scope N_scope.
Local Lemma Yhgn a b c d h :
a+(2*b+1)*(8*c)<=d -> d<h -> 8*c<h.
Proof. nia. Qed.
Local Lemma YfzX x y h: x+(2*y+1)*8<=h ->2*y<=h.
Proof. lia. Qed.
Local Lemma Yfdt x y m:x<m ->y<m ->x mod m=y mod m ->x=y.
Proof. intros L R;rewrite(N.mod_small x m L),(N.mod_small y m R);auto. Qed.
Lemma Y4e {F}(s:state 64 F)hp top r old:
Ybb s hp r ->Ybb s top old ->Yv r=Yv old ->r=old.
Proof.
destruct r as[addr size lanes[keys nodes ord half]],old as[addr' size' lanes' [keys' nodes' ord' half']].
intros(_ & _ & _ & _ & _ & _ & _ & End & pos & nx & live & slots & (_ & _ & Kn & _ & Fits & Sz & Str & Ks & Ns & _ & Ord) & Header & _)
(_ & _ & _ & _ & _ & _ & _ & Prior & pos' & nx' & live' & slots' & (_ & _ & Kn' & _ & Fits' & Sz' & Str' & Ks' & Ns' & _ & Ord') & Header' & _)Eq.
cbn in Eq;subst addr'.
pose proof(proj2(Header 80 _ ltac:(right;right;left;reflexivity)))as Cap.
pose proof(proj2(Header' 80 _ ltac:(right;right;left;reflexivity)))as Cap'.
unfold Yaj in *;destruct Sz as(_ & Wsz),Sz' as(_ & Wsz'),Str as(_ & Wstr),Str' as(_ & Wstr'),Ks as(_ & K),Ks' as(_ & K'),Ns as(_ & Nw),Ns' as(_ & Nw'),Ord as(_ & O),Ord' as(_ & O').
cbn[Yv Yas table_lanes table_arrays_at array_keys array_nodes array_order]in *.
rewrite Wsz in Wsz';rewrite Wstr in Wstr';rewrite K in K';rewrite Nw in Nw';rewrite O in O';rewrite Cap in Cap'.
injection Wsz' as Size;injection Wstr' as Stride;injection Cap' as Capacity;injection K' as <-;injection Nw' as <-;injection O' as <-.
unfold YcT,Qar.table_stride in *;cbn[array_half table_arrays_at table_lanes]in *.
pose proof(w2n_lt hp);pose proof(w2n_lt top);pose proof(w2n_lt nodes).
assert(L1:8*lanes<dimword 64)by(exact(Yhgn _ _ _ _ _ Kn(w2n_lt nodes))).
assert(L2:8*lanes'<dimword 64)by(exact(Yhgn _ _ _ _ _ Kn' (w2n_lt nodes))).
pose proof(YfzX _ _ _ End)as Cap1;pose proof(YfzX _ _ _ Prior)as Cap2.
assert(Ehalf:2*half=2*half')by(apply(Yfdt _ _(dimword 64));[exact(N.le_lt_trans _ _ _ Cap1(w2n_lt hp))|exact(N.le_lt_trans _ _ _ Cap2(w2n_lt top))|exact Capacity]).
assert(Estride:8*lanes=8*lanes')by(exact(Yfdt _ _ _ L1 L2 Stride)).
assert(Esize:size=size')by(exact(Yfdt _ _ _(N.le_lt_trans _ _ _ Fits L1)(N.le_lt_trans _ _ _ Fits' L2)Size)).
assert(Eh:half=half')by(clear -Ehalf;lia);assert(El:lanes=lanes')by(clear -Estride;lia);now rewrite Eh,El,Esize.
Qed.
End QaYG.

Module QdnH.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qchi QbfQ QbW7 Qa6J QaQo QaQq QbtM Qbo6 QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC QyT Qty QiB Qf9 QdP.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbjB QaYG QbNq.
Theorem Yhua {F}(s t:state 64 F)cache roots upper h out sec key value ret hp:
YRr s cache roots upper h out sec ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
w2n key+20+7<=w2n cache ->mapped s ->Ya s(strlit "t")cache ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YRr t cache roots upper h out sec.
Proof.
intros(top & row & peer & root & live & kinds & A & B & Z & Sz & ApartTables & R & Q & G & Paths & Base & Nodes & Apart)Hp Al Lim Fit M T K V Run.
pose proof(proj1 G)as P;unfold Yo in Hp,P;rewrite P in Hp;injection Hp as <-.
assert(KeyBound:w2n key+Yas row+7<=w2n(Yv row))by(now rewrite Z,A).
assert(Ht:Ya s(strlit "t")(Yv row))by(now rewrite A).
destruct(YfyV s t h top out root sec live kinds row key value ret _ G Paths R Al Lim KeyBound M Ht K V(fun a In=>proj1(Apart a In))Run)
as(next & fresh & Ptr & Grow & Addr & Size & New & Graph & Zone & Sep).
destruct(YgtD s t top row peer key value ret R Q ApartTables P Al Lim KeyBound M Ht K V Run)as(Preserved & _).
pose proof(Ya2H _ top next _ Preserved(proj1 Grow))as Peer.
assert(Both:YyT cache roots(fun _=>False)s).
{ exists top,row,peer;split;[exact P|split;[exact Lim|split;[exact A|split;[exact B|split;[exact Z|split;[exact Sz|split;[exact R|split;[exact Q|split;[exact ApartTables|tauto]]]]]]]]]. }
destruct(YgSX s t cache roots _ key value ret Both ltac:(intros z Pz;unfold Yo in Pz;rewrite P in Pz;injection Pz as <-;exact Al)Fit M T K V Run)
as((stop & r & q & Hstop & _ & Ar & D & _ & _ & Rr & Qq & AD & _) & _).
pose proof(Y4e t next stop fresh r(proj1 New)(proj1 Rr)ltac:(congruence))as <-.
pose proof(Y4e t next stop peer q(proj1 Peer)(proj1 Qq)ltac:(congruence))as <-.
exists next,fresh,peer,root,live,kinds;split;[congruence|split;[exact B|split;[congruence|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Peer|split;[exact Graph|split;[exact Zone|split;[exact Base|split;[exact Nodes|]]]]]]]]]]].
intros w In;split;[exact(Sep w In)|]. apply(YcH6 top next peer w(proj1 Grow)).
enough(Prev:YAT s h top root sec live kinds w)by(exact(proj2(Apart w Prev))).
refine(YdUk s t h top next root sec live kinds _ _ w In);[exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2 G)))))))|].
intros a Cell;apply(YdWz s t top row key value ret a(proj1 R)P Lim M Ht K V Run);exact(proj1(Apart a(or_introl Cell))).
Qed.
End QdnH.

Module QcrH.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qchi QbfQ QbW7 Qa6J QaQo QaQq QbtM Qbo6 QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC QyT Qty QiB Qf9 QdP.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbjB QbJp QdnH.
Theorem Yhuc {F}(start en caller t:state 64 F)cache roots upper h out sec pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en YVr caller ->Ya caller(strlit "cache")cache ->(forall x,lreach replay en YapQ x ->clock caller<=clock x ->exists row,Ya x(strlit "sw")(Yv row) /\Ybb x cache row /\Yas row=20) ->
YRr caller cache roots upper h out sec ->
QJ.entry_call caller(strlit "htab_set")[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->YRr t cache roots upper h out sec.
Proof.
intros M B Outer At Tab Items Prior Enter Run.
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct ProofBatch0064.Qavu.cache_heap_checked as(W & I).
destruct(YAX _ W I eq_refl eq_refl eq_refl start caller YVr M B eq_refl Site)as(top & Ptr & _ & Lim & Al).
set(args:=[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]:list(exp 64))in *.
destruct(Ydi caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter ProofBatch0064.Qavu.table_decl eq_refl eq_refl)as(tab & -> & E & T).
change(Ya caller(strlit "cache")tab)in E;unfold Ya in E,Tab;rewrite Tab in E;injection E as <-.
destruct(Ydi caller _ args _ ls rt _ _ _ 1%nat _ _(proj1 Ms)Enter ProofBatch0064.Qavu.table_decl eq_refl eq_refl)as(key & _ & Ev & K).
destruct(Ydi caller _ args _ ls rt _ _ _ 2%nat _ _(proj1 Ms)Enter ProofBatch0064.Qavu.table_decl eq_refl eq_refl)as(value & _ & _ & V).
pose proof(Yd7c en caller cache key(path_mapped _ _ _ _ M Outer)At Ev Items)as Fit.
set(z:=set_locals ls(dec_clock caller))in *.
apply(Yhua z t cache roots upper h out sec key value ret top);[exact(YaL2 caller z cache roots upper h out sec eq_refl Prior)|exact Ptr|exact Al|exact Lim|exact Fit|exact Ms|exact T|exact K|exact V|exact Run].
Qed.
End QcrH.

Module QcEx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa38 Qbel Qa9o Q0o QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QbN Qac Qasv QaY Qd9 Q93 Qcr QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QaK9 QcrD QbF7 QbjB QbJp QcrE QaAN QcrF QgM Qaq8 Qblg QcB QbG Qai Qan Qdj Qs1 QbK QiO QbaI Qavk.
Import QyT.
Import QcrG QcrH QaC1 Qar QaN.
Import QaG.
Theorem Yfmf {F}(start en s caller:state 64 F)cache roots upper h out sec p:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->Ya s(strlit "cache")cache ->
Ygm out<=w2n cache ->w2n cache<=w2n roots ->w2n YF<=w2n cache ->
(forall ptr,FLOOKUP(globals(YcA start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en YapQ x ->clock caller<clock x ->exists row,Ya x(strlit "sw")(Yv row) /\Ybb x cache row /\Yas row=20) ->YRr s cache roots upper h out sec ->lreach account_tail s p caller -> Ybm7 p=true ->YRr caller cache roots upper h out sec.
Proof.
intros M B Sites Constants P S Outer Visit Handle Cache Floor Order Sp Nib Items Init Path Mark.
assert(Table:forall a b,lreach account_tail s YVr a ->YRr a cache roots upper h out sec ->evaluate(YVr,a)=(None,b) ->clock caller<=clock b ->YRr b cache roots upper h out sec).
{ intros a b At Own Run EndTime;destruct(call_none _ _ _ _ Run)as(pc & ls & rt & ret & fin & Enter & Exec & ->).
assert(Tab:Ya a(strlit "cache")cache)by(unfold Ya;rewrite(YiQ(strlit "cache")account_tail s _ a ltac:(vm_compute;reflexivity)At);exact Cache).
assert(Before:clock caller<clock a)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Exec);cbn[set_locals dec_clock clock set_clock]in *;lia).
apply(YaL2 fin);[reflexivity|exact(Yhuc start en a fin cache roots upper h out sec pc ls rt ret M B Outer(ProofBatch0064.QaK9.compose _ _ _ _ _ _ Visit At)Tab(fun x AtX Time=>Items x AtX ltac:(lia))Own Enter Exec)]. }
assert(Opt:Qblg.optional_account_frame account_tail s(fun st=>YRr st cache roots upper h out sec)).
{ intros a b ret At Exec Own;exact(YjSh start a b cache roots upper h out sec ret Order M B Constants P S(Yn _ _ _ _ _ _ Outer(Yn _ _ _ _ _ _(Yac _ _ _ _ Visit)At))Sp Nib Own Exec). }
destruct(YhuX start en s cache roots upper h out sec M B Sites Outer Visit Handle Floor ltac:(lia)Opt)as(Plain & Optional).
set(OwnAt:=fun st:state 64 F=>clock caller<=clock st ->YRr st cache roots upper h out sec).
enough(Done:OwnAt caller)by(exact(Done(N.le_refl _))).
eapply(Yh4E s caller p OwnAt);[intros a b E Time Before Active;apply(YaL2 a);[exact E|apply Before;lia]| | |intros _;exact Init|exact Path|exact Mark].
- intros q Leaf st t At Before Run Time;pose proof(evaluate_clock _ _ _ _ Run)as Le;pose proof(Before ltac:(lia))as Own;rename p into target;rename q into p.
destruct(Y2y p)eqn:Alloc.
{ assert(H:Ya st(strlit "state_mpt")h)by(unfold Ya;rewrite(YiQ _ _ _ _ _(proj2 ProofBatch0064.QaK9.account_checked)At);exact Handle).
assert(Seen:List.In p(List.filter Y2y(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
pose proof(ProofBatch0064.QaK9.compose _ _ _ _ _ _ Visit At)as Actual.
let sites:=eval vm_compute in(List.filter Y2y(subs account_tail))in change(List.In p sites)in Seen.
destruct Seen as[<-|[<-|[]]].
all:eapply(YjOs start en st t);[exact M|exact B|exact Sites|exact Outer|exact Actual|reflexivity|exact Floor|exact Order|exact Own|exact H|discriminate|discriminate|discriminate|exact Run].
}
destruct(ProofBatch0064.QaK9.YbL7 p)eqn:W.
{ destruct(classical_dec(p=YVr))as[->|Diff];[exact(Table st t At Own Run Time)|exact(Plain p Diff W _ _ At Own Run)]. }
destruct(ProofBatch0064.QaK9.Ya4g p)eqn:End.
{ destruct p;cbn[ProofBatch0064.QaK9.Ya4g]in End;try discriminate;destruct p1,p2;cbn in End;try discriminate;
destruct(Ya3 _ _ _ _ Run)as(u & _ & Return);rewrite evaluate_eqn in Return;cbn[evaluate_body]in Return;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
destruct p;cbn[account_leaf]in Leaf;try solve[rewrite Alloc,W,End in Leaf;discriminate];try discriminate.
+ rewrite evaluate_eqn in Run;injection Run as <-;exact Own.
+ destruct v;try discriminate;destruct(YcU _ _ _ _ Run)as(x & _ & ->);apply(YaL2 st);[reflexivity|exact Own].
- intros key sh f args tail st u Check At Edge Before Time;pose proof(YaH _ _ _ _(Yac _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Edge)))as Le;pose proof(Before ltac:(lia))as Own;unfold account_bound in Check;apply orb_true_iff in Check as[Read|Name].
2:{ apply bool_decide_spec in Name;subst;exact(Optional key sh args tail st u At Edge Own). }
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _ |- _=>destruct Enter as(vs & _ & Lookup & _)end.
pose proof(YcV _ _ _ _(YcV _ _ _ _(YN _ _(proj1 M)_ _ Outer)Visit)At)as C;rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qasv.Yate f Read vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(YaL2 st _ cache roots upper h out sec);[exact Eq|exact Own].
Qed.
End QcEx.

Module QcrI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbfN QaK9 Qa38 Q93 Qcr Qd9 QaZS Qawn Qa8b QaXM QaOy Qb2m QtX QapX QbG Qai Qan Qad Qae QapC Qar5 QyT QJ Qaf Qa3 QQ QG Qaa Qao QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).

Local Definition constructor_mark(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Import QbF7 Qaq8.
Definition Ybm1:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "state_mpt");Var Local(strlit "out")].
Local Definition digest_mark(p:prog 64):=match p with
|Call _ f[Var Local k;Var Local arg]=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "state_mpt") &&bool_decide(arg=strlit "out")|_=>false end.
Local Definition marker:=Eval vm_compute in List.hd Skip(List.filter ProofBatch0064.QaK9.Ya4g(subs account_tail)).
Local Example account_digest_sites:
inside_mark constructor_mark digest_mark replay=true /\List.filter constructor_mark(subs replay)=[Y2z] /\
inside_mark ProofBatch0064.QaK9.Ya4g digest_mark account_tail=true /\List.filter ProofBatch0064.QaK9.Ya4g(subs account_tail)=[marker].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YflP {F}(en caller:state 64 F):
lreach replay en Ybm1 caller ->exists s,lreach replay en account_tail s /\lreach account_tail s marker caller /\Ybm7 marker=true.
Proof.
intros At;destruct account_digest_sites as(C & Cs & R & Rs).
destruct(YZI constructor_mark digest_mark replay en caller Ybm1 C At eq_refl)as(q & before & Is & Visit & Path).
assert(In:List.In q(List.filter constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Cs in In;destruct In as[<-|[]].
let args:=eval vm_compute in(match Y2z with DecCall _ _ _ a _=>a|_=>[]end)in
change(lreach(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)before Ybm1 caller)in Path;
destruct(lreach_first _ _ _ _ Path)as[(D & _)|(next & u & Edge & Tail)];[discriminate D|].
assert(Eq:next=account_tail)by(inversion Edge;reflexivity);subst next.
destruct(YZI ProofBatch0064.QaK9.Ya4g digest_mark account_tail _ caller Ybm1 R Tail eq_refl)as(q & atroot & Mark & Seen & Route).
assert(In:List.In q(List.filter ProofBatch0064.QaK9.Ya4g(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Seen)|exact Mark]).
rewrite Rs in In;destruct In as[<-|[]].
let last:=eval vm_compute in(match marker with Seq _ p=>p|_=>Skip end)in change(lreach(Seq Ybm1 last)atroot Ybm1 caller)in Route.
destruct(lreach_seq _ _ _ _ _ Route)as[(Bad & _)|[Direct|(mid & _ & Bad)]];[discriminate Bad| |].
2:{ destruct(lreach_first _ _ _ _ Bad)as[(Eq & _)|(next & v & E & _)];[discriminate Eq|inversion E]. }
destruct(lreach_first _ _ _ _ Direct)as[(_ & ->)|(next & v & E & _)];[|inversion E].
eexists;split;[eapply lrs;[exact Visit|exact Edge]|split;[exact Seen|reflexivity]].
Qed.
End QcrI.

Module Qb9b.
Import QyT.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbrc Qbwd Qa9q Qby1 QtX QbNz Qan Qdj QbG Qai QaOy Qar5 QOc QapC QaQo QaQq QaQp Qbo6 Qam.
Import QcEw.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbjB QaYG.
Local Example root_decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yhul {F}(en caller:state 64 F)cache roots upper h out args ls rt:
mapped en ->lreach replay en(Call(Some(None,None))(strlit "mpt_root")args)caller ->
args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] ->
Ya caller(strlit "new_roots")roots ->Ya caller(strlit "state_mpt")h ->
YRr caller cache roots upper h out(n2w 1) ->
QJ.entry_call caller(strlit "mpt_root")args(Yh guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
exists hp root live kinds,Ya body(strlit "m")h /\YlP body h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,YaM body hp row ->(Yv row=cache \/Ya caller(strlit "new_roots")(Yv row)) ->
forall w,YAT body h hp root(n2w 1)live kinds w ->YCs hp row w.
Proof.
intros M At -> Rs H(hp & r & peer & root & live & kinds & A & D & _ & _ & _ & R & Q & G & Paths & Base & Nodes & Apart)Enter body.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
destruct(Ydi caller _ _ _ ls rt _ _ _ 0%nat _ _ C Enter root_decl eq_refl eq_refl)as(w & _ & Ev & Arg).
change(Ya caller(strlit "state_mpt")w)in Ev;unfold Ya in Ev,H;rewrite H in Ev;injection Ev as <-.
exists hp,root,live,kinds;split;[exact Arg|split;[exact G|split;[exact Nodes|]]].
intros row Row Cases x In;pose proof(YhL body caller hp row eq_refl Row)as CallerRow.
destruct(Apart x In)as(ForR & ForQ);destruct Cases as[Addr|Local].
- rewrite(Y4e caller hp hp row r(proj1 CallerRow)(proj1 R)ltac:(congruence));exact ForR.
- unfold Ya in Rs,Local;rewrite Rs in Local;injection Local as Addr.
rewrite(Y4e caller hp hp row peer(proj1 CallerRow)(proj1 Q)ltac:(congruence));exact ForQ.
Qed.
End Qb9b.

Module QcWt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa38 Qbel Qa9o Q0o QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QbN Qac Qasv QaY Qd9 Q93 Qcr QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QaK9 QcrD QbF7 QbjB QbJp QcrE QaAN QcrF QgM Qaq8 Qblg QcB QbG Qai Qan Qdj Qs1 QbK QiO QbaI Qavk.
Import QyT.
Import QcrG QcrH QaC1 Qar QaN.
Import QcEx QcrI Qb9b QaBi QapX QtX Qad QaQq QaQo QaQp QapC Qae Qar5 Qcd.
Import QaG.
Import Qab.
Import QbJo QbfN.
Theorem YhuU {F}(start en caller:state 64 F) (cache roots upper ws:word 64)lo hi protect p:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n upper<=w2n cache ->w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yp1 start en ws lo hi ->
(forall s,lreach replay en account_tail s ->Ya s(strlit "cache")cache) ->
(forall out,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->Ygm out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(YcA start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en YapQ x ->clock caller<clock x ->exists row,Ya x(strlit "sw")(Yv row) /\Ybb x cache row /\Yas row=20) ->
(forall st,lreach replay en Y2z st ->clock caller<clock st ->Ypl en ws hi st /\YyT cache roots protect st) ->
lreach replay en p caller ->YaL1 p=true ->
exists h out,Ya caller(strlit "state_mpt")h /\FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\YRr caller cache roots upper h out(n2w 1).
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Scratch Order Nib Items History At Mut.
destruct(YZI ProofBatch0064.QbJo.constructor_mark YaL1 replay en caller p(proj1 ProofBatch0064.QbJo.account_region)At Mut)as(q & before & Is & Make & Route).
assert(In:List.In q(List.filter ProofBatch0064.QbJo.constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Make)|exact Is]).
rewrite(proj2 ProofBatch0064.QbJo.account_region)in In;destruct In as[<-|[]].
destruct(lreach_first _ _ _ _ Route)as[(Eq & _)|(next & s & Edge & Path)];[subst p;discriminate Mut|].
let args:=eval vm_compute in(match Y2z with DecCall _ _ _ a _=>a|_=>[]end)in change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)before next s)in Edge.
assert(Eq:next=account_tail)by(inversion Edge;reflexivity);subst next.
pose proof(lrs _ _ _ _ _ _ Make Edge)as Visit.
assert(Mark:Ybm7 p=true)by(unfold Ybm7;rewrite Mut;reflexivity).
pose proof(YaH _ _ _ _(Yac _ _ _ _ Path))as Time.
destruct(Yfmz start en s cache roots upper ws lo hi protect M B P S En U Floor Space Hp Lim Fit Hi Ws Layout Visit
(fun st Make Prior=>History st Make ltac:(lia)))as(h & out & Handle & Hash & Graph).
pose proof(Yfmf start en s caller cache roots upper h out(n2w 1)_ M B Sites Constants P S En Visit Handle(Cache s Visit)(Scratch out Hash)Order ltac:(lia)Nib Items Graph Path Mark)as Done.
assert(H:Ya caller(strlit "state_mpt")h)by(unfold Ya;rewrite(YiQ _ _ _ _ _(proj2 ProofBatch0064.QaK9.account_checked)Path);exact Handle).
exists h,out;exact(conj H(conj Hash Done)).
Qed.
End QcWt.

Module QcWu.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qby4 QbND QbNB QbNA QhU QbNC QbfQ QbjA Qa6J Qbrc Qbwc QaQq QaQo QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC Qa9p Qbq7 QyT Qayl Qbwb QbJn.
Import Qpk Qan.
Import Qb2u Qb2v Qb2w QcB.
Import Qb9a QbW9 QbjB.
Import Qbrb QaYG.
Theorem Yhvt {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret cache roots upper row peer bound protect:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start setter_body s ->
Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Ya s(strlit "klen")(n2w 20) ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\Yy0 hp h kinds live vp vn)) ->
Ygm out<=w2n cache ->Ygm out<=w2n roots ->Yazv s cache roots upper h out sec hp row peer root live kinds ->
YE9 cache roots protect bound s ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
YE9 cache roots protect bound t /\
forall w,Ygm out<=w2n w ->w2n w+8<=w2n upper ->memory t w=memory s w.
Proof.
intros M B Sites At H P L K Cases Cfloor Rfloor(A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart)Tables Run.
destruct(Yfms start s t h hp out root sec live kinds vp vn ret M B Sites At H P L K Cases G Paths Run)
as(next & r & more & ks & End & Zone & Grow & Origin & Words & Fr).
pose proof G as(_ & _ & Room & _).
split.
- destruct Tables as(Alloc & Owned);split.
+ destruct Alloc as(top & Top & Fit & Cap);pose proof(proj1 G)as Hp;unfold Yo in Hp;rewrite Hp in Top;injection Top as <-.
destruct(YgMf start s t ret M B At Run)as(final & Last & _ & Limit & Al).
pose proof(proj1 End)as Hnext;unfold Yo in Hnext,Last;rewrite Hnext in Last;injection Last as <-.
exists next;split;[exact Hnext|split;[exact(N.le_trans _ _ _ Fit(proj1 Grow))|exact Limit]].
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _);apply(YgUe _ _ _ _ s t Owned Dom Byte).
intros r0 R0 Choices b n w Seg C.
assert(Keep:forall rr,YaM s hp rr ->Ygm out<=w2n(Yv rr) ->
(forall x,YAT s h hp root sec live kinds x ->YCs hp rr x) ->YV rr b n ->memory t w=memory s w).
{ intros rr Rr Early Away Segment;destruct(YaoK s hp rr b n w(proj1 Rr)Segment C)as(Low & High).
assert(Off:~YAT s h hp root sec live kinds w)by(intro It;exact(Yefs hp rr w b n(Away w It)Segment C)).
apply Words;[lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(Ydlt s h hp root sec live kinds rr b n w);[destruct G as(_ & _ & _ & _ & _ & _ & Blocks & _);exact Blocks|exact Away|exact Segment|exact C]]. }
destruct Choices as[Eq|Eq].
* rewrite(Y4e s bound hp r0 row(proj1 R0)(proj1 R)ltac:(congruence))in Seg.
exact(Keep row R ltac:(now rewrite A)(fun w In=>proj1(Apart w In))Seg).
* rewrite(Y4e s bound hp r0 peer(proj1 R0)(proj1 Q)ltac:(congruence))in Seg.
exact(Keep peer Q ltac:(now rewrite D)(fun w In=>proj2(Apart w In))Seg).
- intros w Floor Hi;apply Words;try lia;[intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia].
Qed.
End QcWu.

Module QdnI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qby4 QbND QbNB QbNA QhU QbNC QbfQ QbjA Qa6J Qbrc Qbwc QaQq QaQo QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat QaOy Qfh QYC Qa9p Qbq7 QyT Qayl Qbwb QbJn.
Import Qpk Qan.
Import Qb2u Qb2v Qb2w QcB.
Import Qb9a QbW9 QbjB.
Import QcrC Qblf QlG QbJp.
Import QcWu Qbrb.
Theorem Yhvq {F}(start caller last:state 64 F)args body ls rt ret kind h hp out root sec live kinds vp vn cache roots upper row peer bound protect:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) ->
(exists e,List.nth_error args 3=Some e /\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e /\eval caller e=Some(ValWord vn)) ->
Ya caller(strlit "state_mpt")h ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\Yy0 hp h kinds live vp vn)) ->
Ygm out<=w2n cache ->Ygm out<=w2n roots ->Yazv caller cache roots upper h out sec hp row peer root live kinds ->
YE9 cache roots protect bound caller ->QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
YE9 cache roots protect bound last /\forall w,Ygm out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At Arg0 Arg2(ep & Arg3 & E3) (el & Arg4 & E4)H Cases Cmin Rmin Contents Tables Enter Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ydi caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qblf.setter_decl eq_refl Arg0)as(handle & -> & Handle & Hm).
destruct(Ydi caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.Qblf.setter_decl eq_refl Arg2)as(len & _ & Size & K).
destruct(Ydi caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.Qblf.setter_decl eq_refl Arg3)as(ptr & _ & Ptr & P).
destruct(Ydi caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.Qblf.setter_decl eq_refl Arg4)as(value & _ & Len & L).
change(Ya caller(strlit "state_mpt")handle)in Handle;unfold Ya in Handle,H;rewrite H in Handle;injection Handle as <-.
injection Size as <-;rewrite E3 in Ptr;injection Ptr as <-;rewrite E4 in Len;injection Len as <-.
set(st:=set_locals ls(dec_clock caller)).
destruct Contents as(A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart).
assert(Input:Yazv st cache roots upper h out sec hp row peer root live kinds).
{ unfold Yazv;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(YhL caller st hp row eq_refl R)|split;[exact(YhL caller st hp peer eq_refl Q)|exact(conj G(conj Paths(conj Base(conj Nodes Apart))))]]]]]]]. }
exact(Yhvt start st last h hp out root sec live kinds vp vn ret cache roots upper row peer bound protect M B Sites
(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter))Hm P L K Cases Cmin Rmin Input(YcJF cache roots protect bound caller st eq_refl Tables)Run).
Qed.
End QdnI.

Module QdnJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa9o Qbjy Qayl QapC Qae QU Qad QJ Qa3 Qcr Qd9 QgM Q93 QG Qaa Qao Qty QiB Qjv Qf9 QQ QN QT Qaf.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition account_insert_site addr buf len:prog 64:=Call(Some(None,None))(strlit "mpt_set")
[loc "state_mpt";addr;Const(n2w 20);Var Local buf;Var Local len].
Local Definition account_target(p:prog 64):=match p with
|Call _ f[Var Local k;_;_;Var Local b;Var Local n]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "state_mpt")
|_=>false end.
Local Definition encoder_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_account")|_=>false end.
Local Example marked_encoders:inside_mark encoder_mark account_target replay=true.
Proof. vm_compute;reflexivity. Qed.

Import QyT.
Import Qbel QbjB QbW9 Qa6J Qcd QaQq QaQo QaQp Qar5 QOc.
Theorem YkrE {F}(start en caller:state 64 F)addr buf len:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en(account_insert_site addr buf len)caller ->
exists s site hp,lreach replay en(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)s /\Y2y(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)=true /\clock caller<clock s /\Yo s hp /\
forall cache roots upper h out sec,Ya s(strlit "state_mpt")h ->Ygm out<=w2n cache ->w2n cache<=w2n roots ->YRr s cache roots upper h out sec ->
exists bytes row peer root live kinds,1<=bytes<=110 /\Ya caller buf hp /\Ya caller len(n2w bytes) /\Ya caller(strlit "state_mpt")h /\
Yazv caller cache roots upper h out sec(Yaa hp(n2w 128))row peer root live kinds /\Yy0(Yaa hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros M Base Visit Hit.
destruct(YZI encoder_mark account_target replay en caller _ marked_encoders Hit eq_refl)
as(q & u & Mark & At & Route).
assert(Seen:List.In q(List.filter encoder_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
let two:=eval vm_compute in(List.filter encoder_mark(subs replay))in change(List.In q two)in Seen.
destruct Seen as[<-|[<-|[]]].
all:
destruct(lreach_first _ _ _ _ Route)as[(Bad & _)|(next & st & Edge & Tail)];try discriminate Bad;
inversion Edge;subst;
destruct(YGB _ _ _ _ _ _ Tail)as(E & ->);
injection E as Ea Eb El;subst addr buf len;
match type of At with lreach _ _ ?site _ =>
destruct(YgSJ en u site _ At(conj eq_refl eq_refl))
as(s & key & a & als & art & ptr & t & Parent & Alloc & Returns & -> & Operand)
end;
cbn in Operand;injection Operand as <-;
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Parent))as Reach;
destruct account_alloc_checked as(W & I & Init);
match type of Parent with lreach _ _ ?parent _ =>
destruct(YAX Y2y W I Init eq_refl eq_refl start s parent M Base eq_refl Reach)
as(hp & Heap & _ & Lim & Al)
end;
do 3 eexists;split;[exact Parent|split;[reflexivity|split;[|split;[exact Heap|]]]];
[pose proof Alloc as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Returns);match goal with R:evaluate(_,_)=(Some(panSem.Return _),?z) |- clock(set_var _ _(set_locals _ ?z))<_=>pose proof(evaluate_clock _ _ _ _ R)end;cbn[set_var set_locals dec_clock set_clock clock]in *;lia|];
intros cache roots upper h out sec Handle Early Order(top & row & peer & root & live & kinds & A & D & Z & Sz & AD & R & Q & G & Paths & Floor & Nodes & Apart);
pose proof(proj1 G)as Hptr;unfold Yo in Hptr,Heap;rewrite Hptr in Heap;injection Heap as <-;
match goal with Enter:QJ.entry_call _ _ ?xs ?body ?ls ?rt,Run:evaluate(?body,_)=(Some(panSem.Return ?rv),?last) |- _ =>
destruct(YfpJ s t last cache roots upper h top out root sec row peer live kinds _ a als art ptr xs body ls rt rv
(YN _ _(proj1 M)_ _ Reach)Lim Al A D Z Sz AD R Q Floor Nodes G Paths Apart ltac:(unfold Ygm in Early;lia)ltac:(unfold Ygm in Early;lia)Alloc Returns eq_refl Enter Run)
as(Ptr & Ready & bytes & Width & Ret & Value);
exists bytes,row,peer,root,live,kinds;split;[exact Width|];split;[|split;[|split;[|split;[|exact Value]]]];
[unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;now rewrite Ptr
|unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;now rewrite Ret
|unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact Handle
|destruct Ready as(A2 & D2 & Z2 & Sz2 & AD2 & R2 & Q2 & Graph & Zone & Low & Ns & Away);
unfold Yazv;split;[exact A2|];split;[exact D2|];split;[exact Z2|];split;[exact Sz2|];split;[exact AD2|];
split;[eapply(YhL last);[reflexivity|exact R2]|];
split;[eapply(YhL last);[reflexivity|exact Q2]|];
exact(conj Graph(conj Zone(conj Low(conj Ns Away))))]end.
Qed.
End QdnJ.

Module QcWv.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qby4 QbND QbNB QbNA QhU QbNC QbfQ QbjA Qa6J Qbrc Qbwc QaQq QaQo QaQp QaPQ QapC QaAy QaL Qo5 QOc QO8 Qar5 Qakw QZ Qa4 Qat Qfh QYC Qa9p Qbq7 QyT Qayl Qbwb QbJn.
Import Qpk Qan.
Import Qb2u Qb2v Qb2w QcB.
Import Qb9a QbW9 QbjB.
Import QcrC Qblf QlG QbJp.
Import QcWu Qbrb.
Import QdnI QdnJ QbfN QaK9 Qbel Qchj Qa9o QbF7 QaOy.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Yhvs {F}(start en caller last:state 64 F)cache roots upper hi bound protect p args pc ls rt ret:
(p=YbBC \/exists addr buf len,p=Qbel.account_insert_site addr buf len) ->YJ p(strlit "mpt_set")args ->
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start replay en ->lreach replay en p caller ->
w2n cache<=w2n roots ->
(forall q st,lreach replay en q st ->YaL1 q=true ->clock caller<=clock st ->
exists h out,Ya st(strlit "state_mpt")h /\Ygm out<=hi /\Ygm out<=w2n cache /\YRr st cache roots upper h out(n2w 1)) ->
QJ.entry_call caller(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
YE9 cache roots protect bound caller ->Ypl en upper hi caller ->
YE9 cache roots protect bound last /\Ypl en upper hi last.
Proof.
intros Choices Here M B Sites Outer At Order Mut Enter Run Tables(Alloc & Old).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
assert(Use:forall h hp out root live kinds vp vn row peer,
List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) ->
(exists e,List.nth_error args 3=Some e /\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e /\eval caller e=Some(ValWord vn)) ->
Ya caller(strlit "state_mpt")h ->((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\Yy0 hp h kinds live vp vn)) ->
Ygm out<=hi ->Ygm out<=w2n cache ->
Yazv caller cache roots upper h out(n2w 1)hp row peer root live kinds ->
reached QG.entry_call start(Call(Some(None,None))(strlit "mpt_set")args)caller ->
YE9 cache roots protect bound last /\Ypl en upper hi last).
{ intros h hp out root live kinds vp vn row peer A0 A2 A3 A4 H Cases Low Floor Contents Actual.
destruct(Yhvq start caller last args pc ls rt ret(Some(None,None))h hp out root(n2w 1)live kinds vp vn cache roots upper row peer bound protect M B Sites Actual A0 A2 A3 A4 H Cases Floor ltac:(lia)Contents Tables Enter Run)as(Table & Words).
split;[exact Table|split;[exact(Ye18 caller last args pc ls rt ret _ C Alloc Enter Run)|intros w L U;rewrite(Words w ltac:(lia)U);exact(Old w L U)]]. }
destruct Choices as[->|(addr & buf & len & ->)];destruct Here as(_ & <-).
- destruct(Mut _ caller At eq_refl(N.le_refl _))as(h & out & H & Low & Floor & hp & row & peer & root & live & kinds & Contents).
exact(Use h hp out root live kinds(n2w 0)(n2w 0)row peer eq_refl eq_refl(ex_intro _(Const(n2w 0))(conj eq_refl eq_refl)) (ex_intro _(Const(n2w 0))(conj eq_refl eq_refl))H(or_introl(conj eq_refl eq_refl))Low Floor Contents Site).
- destruct(YkrE start en caller addr buf len M B Outer At)as(s & tail & hp & Parent & Mark & Time & Heap & Encode).
assert(Op:YaL1(DecCall buf One(strlit "alloc")[Const(n2w 128)]tail)=true)by(unfold YaL1;rewrite Mark;reflexivity).
destruct(Mut _ s Parent Op ltac:(lia))as(h & out & H & Low & Floor & Graph).
destruct(Encode cache roots upper h out(n2w 1)H Floor Order Graph)as(bytes & row & peer & root & live & kinds & Width & Ptr & Len & Handle & Contents & Value).
destruct(Yb6E _ _ _ _ _ bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Value)as(Pnz & Lnz & Ext).
exact(Use h(Yaa hp(n2w 128))out root live kinds hp(n2w bytes)row peer eq_refl eq_refl(ex_intro _(Var Local buf)(conj eq_refl Ptr))(ex_intro _(Var Local len)(conj eq_refl Len))Handle(or_intror(conj Pnz(conj Lnz Value)))Low Floor Contents Site).
Qed.
End QcWv.

Module QbNE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q0o Qa8b QaLH QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP QbN Qcw Qac Qasv QaP QqR Qis Qh2 Qcr Qd9 QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.QaLH.scalar_site.
Import Qawn.
Theorem Yhcn {F}(en s t:state 64 F)(P:state 64 F->Prop):
mapped en ->lreach replay en YsN s ->(forall a b,Yl b=Yl a ->P a ->P b) ->
YPw YsN s P scalar ->
YPw YsN s P Yapn ->P s ->evaluate(YsN,s)=(None,t) ->P t.
Proof.
intros M Visit Same Insert Delete Initial Run.
refine(YdH9 YsN s P ProofBatch0064.Qawn.YaLe Yad7 Same _ _ _(proj1 ProofBatch0064.Qawn.pass_checked)s t(lr0 _ _)Initial Run).
- intros p Leaf st u At Own Step;destruct(ProofBatch0064.Qawn.YaaO p)eqn:Mark.
2:{ destruct p;cbn[ProofBatch0064.Qawn.YaLe]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate.
- rewrite evaluate_eqn in Step;injection Step as <-;exact Own.
- destruct v;try discriminate;destruct(YcU _ _ _ _ Step)as(x & _ & ->);apply(Same st _);[reflexivity|exact Own]. }
assert(Hit:List.In p(List.filter ProofBatch0064.Qawn.YaaO(subs YsN)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.Qawn.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];[exact(Insert _ _ At Own Step)|exact(Delete _ _ At Own Step)].
- intros key sh f args tail st u Reader At Edge Own;inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _ |- _=>destruct Enter as(vs & _ & Lookup & _)end.
pose proof(YcV _ _ _ _(YcV _ _ _ _(proj1 M)Visit)At)as C.
rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qasv.Yate f Reader vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(Same st _);[exact Eq|exact Own].
Qed.
End QbNE.

Module Qblj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qawn QaLH QaXM QJ Qa3 Q93 Qcr Qd9 QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Import QaZS.
Definition YafH:=ProofBatch0064.QaZS.Ycfb.
Local Definition Ydik(p:prog 64):=match p with Seq loop _ =>ProofBatch0064.Qawn.Ycvi loop|_=>false end.
Local Definition YaiH(p:prog 64):=match p with
|DecCall k _ f[Const n]_=>bool_decide(k=strlit "root") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 32)
|_=>false end.
Local Example previous_pass:
inside_mark Ydik YaiH replay=true /\List.filter Ydik(subs replay)=[Seq YsN YafH] /\
List.filter YaiH(subs YsN)=[] /\YaiH YafH=true /\
match YafH with DecCall _ _ _ _ tl=>List.filter YaiH(subs tl)=[]|_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YllE {F}(en before:state 64 F):
lreach replay en YafH before ->exists s,lreach replay en YsN s /\evaluate(YsN,s)=(None,before).
Proof.
intros Site;destruct previous_pass as(Check & Pairs & NoLoop & Mark & NoTail).
destruct(YZI Ydik YaiH replay en before YafH Check Site Mark)as(q & s & Pick & At & Path).
assert(In:List.In q(List.filter Ydik(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Pick]).
rewrite Pairs in In;destruct In as[<-|[]].
destruct(lreach_seq _ _ _ _ _ Path)as[(Bad & _)|[Inside|(z & Run & Tail)]];[discriminate Bad| |].
{ assert(In:List.In YafH(List.filter YaiH(subs YsN)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Inside)|exact Mark]).
now rewrite NoLoop in In. }
exists s;split;[exact(lrs _ _ _ _ _ _ At(l_seql _ _ _))|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(p & t & Edge & Route)];[exact Run|].
inversion Edge;subst.
match type of Route with lreach ?tl _ _ _=>assert(In:List.In YafH(List.filter YaiH(subs tl)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|exact Mark])end.
rewrite NoTail in In;contradiction.
Qed.
End Qblj.

Module QbNF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qawn QaLH QaXM QJ Qa3 Q93 Qcr Qd9 QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Import QaZS.
Import Qblj.
Local Abbreviation YaiH:=Qblj.YaiH.
Local Lemma open_binding {F} root(en s caller:state 64 F)target key sh f args tail:
YaiH target=true ->lreach root en(DecCall key sh f args tail)s ->
lreach(DecCall key sh f args tail)s target caller ->YaiH(DecCall key sh f args tail)=false ->
exists body ls rt v z,QJ.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let u:=set_var key v(set_locals(locals s)z)in lreach root en tail u /\lreach tail u target caller.
Proof.
intros M At Path Bad;destruct(lreach_first _ _ _ _ Path)as[(E & _)|(q & u & Edge & Tail)];[congruence|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Theorem YllG {F}(en before:state 64 F):
lreach replay en Qblj.YafH before ->
exists st pc ls rt v z,lreach replay en Y2m st /\QJ.entry_call st(strlit "mpt_from_witness")YbQU pc ls rt /\
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),z) /\
let u:=set_var(strlit "mpt")v(set_locals(locals st)z)in
exists a als art val t,lreach replay en YdaV u /\QJ.entry_call u(strlit "alloc")[Const(n2w 96)]a als art /\
evaluate(a,set_locals als(dec_clock u))=(Some(panSem.Return val),t) /\
let first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals u)t))in
lreach replay en YsN first /\evaluate(YsN,first)=(None,before).
Proof.
intros Site.
assert(C:inside_mark ProofBatch0064.QaZS.YbJW YaiH replay=true)by(vm_compute;reflexivity).
destruct(YZI ProofBatch0064.QaZS.YbJW YaiH replay en before YafH C Site(proj1(proj2(proj2(proj2 Qblj.previous_pass)))))as(q & st & Is & Make & Path).
assert(In:List.In q(List.filter ProofBatch0064.QaZS.YbJW(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Make)|exact Is]).
rewrite(proj1(proj2 ProofBatch0064.QaZS.actual_storage_region))in In;destruct In as[<-|[]].
destruct(open_binding _ _ _ _ YafH _ _ _ _ _ eq_refl Make Path eq_refl)as(pc & ls & rt & v & z & Enter & Run & BufAt & Tail).
exists st,pc,ls,rt,v,z;split;[exact Make|split;[exact Enter|split;[exact Run|]]].
destruct(open_binding _ _ _ _ YafH _ _ _ _ _ eq_refl BufAt Tail eq_refl)as(a & als & art & val & t & Alloc & Returns & Pass & Next).
exists a,als,art,val,t;split;[exact BufAt|split;[exact Alloc|split;[exact Returns|]]].
destruct(lreach_first _ _ _ _ Next)as[(D & _)|(q & s & Edge & Rest)];[discriminate D|].
pose proof(lrs _ _ _ _ _ _ Pass Edge)as Pair;inversion Edge;subst.
match goal with Eq:eval _(Const _) = Some _ |- _=>cbn[eval]in Eq;injection Eq as <- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(D & _)|[Inside|(last & Done & Last)]];[discriminate D| |].
{ assert(In:List.In YafH(List.filter YaiH(subs YsN)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Inside)|reflexivity]).
rewrite(proj1(proj2(proj2 Qblj.previous_pass)))in In;contradiction. }
split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|].
destruct(lreach_first _ _ _ _ Last)as[(_ & ->)|(p & u & E & Route)];[exact Done|].
inversion E;subst.
match type of Route with lreach ?tl _ _ _=>assert(In:List.In YafH(List.filter YaiH(subs tl)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|reflexivity])end.
rewrite(proj2(proj2(proj2(proj2 Qblj.previous_pass))))in In;contradiction.
Qed.
End QbNF.

Module Qb2x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa8b QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import Qbo8 QbCD QcB QgM QqR Qawn.
Open Scope N_scope.
Import QbNE Qab Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem YlmY {F}(start en s t:state 64 F)h out buf low:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start replay en ->
lreach replay en YsN s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->
Ygm out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
Y9j s h out(n2w 1)buf low ->evaluate(YsN,s)=(None,t) ->Y9j t h out(n2w 1)buf low.
Proof.
intros M B Sites Outer Visit H Buf Bound Base Cap Room Own Run.
apply(Yhcn en s t(fun st=>Y9j st h out(n2w 1)buf low)(path_mapped _ _ _ _ M Outer)Visit);[| | |exact Own|exact Run].
- intros a b E;change(Y9j(Yl a)h out(n2w 1)buf low ->Y9j(Yl b)h out(n2w 1)buf low);now rewrite E.
- intros st z At Graph Ev.
apply(YdIb start en st z h out(n2w 1)buf low Bound Base M B Outer(ProofBatch0064.Qawn.lreach_compose _ _ _ _ _ _ Visit At));[| |exact Cap|exact Room|exact Graph|exact Ev].
+ unfold Ya;rewrite(YiQ _ _ _ _ _(proj1(proj2 ProofBatch0064.Qawn.pass_checked))At);exact H.
+ unfold Ya;rewrite(YiQ _ _ _ _ _(proj1(proj2(proj2 ProofBatch0064.Qawn.pass_checked)))At);exact Buf.
- intros caller z At(hp & root & live & kinds & Fit & Graph & Nodes & Paths & Away)Ev.
destruct(call_none _ _ _ _ Ev)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached QG.entry_call start Yapn caller).
{ eapply Yn;[exact Outer|]. eapply Yn;apply Yac;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "mpt")h).
{ unfold Ya;rewrite(YiQ _ _ _ _ _(proj1(proj2 ProofBatch0064.Qawn.pass_checked))At);exact H. }
destruct(YgXq start caller last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))
body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
low Bound ltac:(lia)M B Sites Reached Enter Exec Handle Graph ltac:(lia)Fit Paths)
as(next & r & more & ks & End & Safe & Grow).
pose proof(YddV caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End Qb2x.

Module QdnK.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QapC QaAy QaL Qo5 QYC QWH QOc QO8 QaIi Qat QwB QZ Qad QzX QyT.
Open Scope N_scope.

Import alignment.
Import lemmas.
Import panLang.
Import panProps.
Import QcD9 Qcg6 Qbjy QaZR QaVY Qayl QJ QlG QpD Qdl QnG Qae.
Import Ast.
Import QT QN QU Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qar5 QbtM QcEd.
Theorem YhBu {F}(s t last:state 64 F)h hp out root sec live kinds a als art val xs body ls rt ret n region:
code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->1<=n<=33 ->
Ya s(strlit "w")(n2w n) ->YlP s h hp out root sec live kinds ->Ygr s(w2n hp)region live kinds ->
QJ.entry_call s(strlit "alloc")[Const(n2w 40)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var(strlit "enc")val(set_locals(locals s)t)in
List.nth_error xs 0=Some(Var Local(strlit "enc")) ->List.nth_error xs 2=Some(Var Local(strlit "w")) ->
QJ.entry_call bound(strlit "memcpy")xs body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
forall w,w2n w+8<=w2n hp ->memory last w=memory s w.
Proof.
intros C Lim Al Width W Graph Zone Alloc Run bound Arg0 Arg2 Copy Copied.
destruct(Ydi s _ _ a als art _ _ _ 0%nat _ _ C Alloc ProofBatch0064.Qbjy.alloc_decl eq_refl eq_refl)
as(size & -> & Eq & Narg).
change(Some(ValWord(n2w 40))=Some(ValWord size))in Eq;injection Eq as <-.
set(en:=set_locals als(dec_clock s))in *.
destruct(Yczy en t h hp out root sec live kinds _ val C Lim Narg Graph Run)
as(Return & Fit & New & _).
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(Ydi bound _ xs body ls rt _ _ _ 0%nat _ _ Cb Copy YaCq eq_refl Arg0)as(dst & B & Dest & Darg).
destruct(Ydi bound _ xs body ls rt _ _ _ 2%nat _ _ Cb Copy YaCq eq_refl Arg2)as(len & _ & Input & Larg).
assert(L:Ya bound(strlit "w")(n2w n))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
change(FLOOKUP(locals bound)(strlit "w")=Some(ValWord len))in Input;rewrite L in Input;injection Input as <-.
change(FLOOKUP(locals s |+ (strlit "enc",val))(strlit "enc")=Some(ValWord dst))in Dest;rewrite FLOOKUP_UPDATE in Dest;cbn in Dest;rewrite Return in Dest;injection Dest as <-.
subst body;set(z:=set_locals ls(dec_clock bound))in *.
assert(Small:n+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Range:w2n hp+n<=dimword 64)by(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
pose proof(YVH z last hp n ret Darg Larg Small Range Copied)as Words.
destruct(YdK en t _ val C Narg Run)as(base & _ & _ & _ & _ & Mem & _).
intros w Old;rewrite(Words w)by(left;exact Old). exact(f_equal(fun m=>m w)Mem).
Qed.
End QdnK.

Module QdnL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QapC QaAy QaL Qo5 QYC QWH QOc QO8 QaIi Qat QwB QZ Qad QzX QyT.
Open Scope N_scope.

Import Ast.
Import QN QT QU Qaf.
Import lemmas.
Import extra.

Import panLang.
Import panProps.
Import QaZR QlG QdP Qa3 Qao QJ QY QaPQ QaVY.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition local_v k:=Var Local(strlit k):exp 64.
Local Definition buf8:=Op asm.Add[local_v "vbuf";Const(n2w 8)]:exp 64.
Local Definition buf40:=Op asm.Add[local_v "vbuf";Const(n2w 8);Const(n2w 32)]:exp 64.
Local Example actual_encoder_args:
allcalls(strlit "u256_to_be_min")replay=[[local_v "v";buf8]] /\
allcalls(strlit "rlp_encode_bytes")replay=[[buf40;buf8;local_v "n"]].
Proof. vm_compute;split;reflexivity. Qed.

Import Qar5 QcWb.
Import QMr QtR.
Theorem YllP {F}(en s t last:state 64 F)q xs a als art val tail ys b bls brt ret
h hp out root sec live kinds(buf:word 64)region:
code en=Yi ->lreach replay en q s ->YJ q(strlit "u256_to_be_min")xs ->
Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->
YlP s h hp out root sec live kinds ->Ygr s(w2n hp)region live kinds ->
YYx s h hp root sec live kinds(Y0h(w2n buf)96) ->
QJ.entry_call s(strlit "u256_to_be_min")xs a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var(strlit "n")val(set_locals(locals s)t)in
lreach replay en tail bound ->YJ tail(strlit "rlp_encode_bytes")ys ->
QJ.entry_call bound(strlit "rlp_encode_bytes")ys b bls brt ->
evaluate(b,set_locals bls(dec_clock bound))=(Some(panSem.Return ret),last) ->
forall w,w2n w+8<=w2n buf ->memory last w=memory s w.
Proof.
intros C At Here Buf Cap Graph Zone Away Enter Run bound Next Called Rlp Enc.
pose proof(YcV _ _ _ _ C At)as Code;pose proof(YcV _ _ _ _ C Next)as Cb.
pose proof(Yfo _ _ _ _ _ _ At Here)as X;rewrite(proj1 actual_encoder_args)in X;destruct X as[<-|[]].
pose proof(Yfo _ _ _ _ _ _ Next Called)as Y;rewrite(proj2 actual_encoder_args)in Y;destruct Y as[<-|[]].
assert(Decl:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
destruct(Ydi s _ _ a als art _ _ _ 1%nat _ _ Code Enter Decl eq_refl eq_refl)
as(dst & -> & E & D).
cbn[buf8 local_v eval OPT_MMAP]in E;rewrite Buf in E.
change(Some(ValWord(buf+(n2w 8+n2w 0))%w)=Some(ValWord dst))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
pose proof(Yq buf 8 ltac:(lia))as Off8.
destruct(YbPi(set_locals als(dec_clock s))t _ val Code D ltac:(lia)Run)as(len & V & Size & G & ScalarWords).
assert(BufB:Ya bound(strlit "vbuf")buf)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(RD:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
destruct(Ydi bound _ _ b bls brt _ _ _ 0%nat _ _ Cb Rlp RD eq_refl eq_refl)
as(dst & B & Dest & Darg).
destruct(Ydi bound _ _ b bls brt _ _ _ 2%nat _ _ Cb Rlp RD eq_refl eq_refl)
as(n & _ & Input & Narg).
change(FLOOKUP(locals bound)(strlit "n")=Some(ValWord n))in Input;rewrite Nb in Input;injection Input as <-.
cbn[buf40 local_v eval OPT_MMAP]in Dest;rewrite BufB in Dest.
change(Some(ValWord(buf+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord dst))in Dest.
rewrite(proj1 WORD_ADD_0),word_add_n2w in Dest;injection Dest as <-.
subst b;pose proof(Yq buf 40 ltac:(lia))as Off40.
destruct(Ya9A(set_locals bls(dec_clock bound))last _ len ret Cb Darg Narg ltac:(lia)ltac:(lia)Enc)as(k & Width & Ret & Gb & Bytes).
intros w Old;rewrite(Bytes w)by(left;lia). apply ScalarWords;left;lia.
Qed.
End QdnL.

Module QcWw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcWa QcEe QaZR Q93 Qa9o Qcr Qa3 Qd9 QJ QgM QU QQ QG QN QT Qaf Qaa QapC Qae Qayl QaVY Qad Qao Qty QiB Qf9 Qjv Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition dst8:=Op asm.Add[loc "vbuf";Const(n2w 8)].
Local Definition dst40:=Op asm.Add[loc "vbuf";Const(n2w 8);Const(n2w 32)].
Local Definition scalar_args:=[loc "v";dst8].
Local Definition string_args:=[dst40;dst8;loc "n"].
Local Definition copy_args:=[loc "enc";Op asm.Add[loc "vbuf";Const(n2w 40)];loc "w"].
Definition storage_insert_site:prog 64:=Call(Some(None,None))(strlit "mpt_set")
[loc "mpt";RField 1(loc "e");Const(n2w 32);loc "enc";loc "w"].
Local Definition copy_site:=Call(Some(None,None))(strlit "memcpy")copy_args.
Local Definition alloc_site:=DecCall(strlit "enc")One(strlit "alloc")[Const(n2w 40)](Seq copy_site storage_insert_site).
Local Definition string_site:=DecCall(strlit "w")One(strlit "rlp_encode_bytes")string_args alloc_site.
Local Definition scalar_site:=DecCall(strlit "n")One(strlit "u256_to_be_min")scalar_args string_site.
Local Definition scalar_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min")|_=>false end.
Local Definition insert_mark(p:prog 64):=match p with
|Call _ f[Var Local key;_;_;Var Local buf;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(key=strlit "mpt") &&bool_decide(buf=strlit "enc")
|_=>false end.
Local Example insert_in_scalar:inside_mark scalar_mark insert_mark replay=true /\
List.filter scalar_mark(subs replay)=[scalar_site].
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma matched_binding {F} root(en s caller:state 64 F)key sh f args tail:
lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s storage_insert_site caller ->
exists a ls rt val t,QJ.entry_call s f args a ls rt /\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
let bound:=set_var key val(set_locals(locals s)t)in lreach root en tail bound /\lreach tail bound storage_insert_site caller.
Proof.
intros At Route;destruct(lreach_first _ _ _ _ Route)as[(Bad & _)|(q & u & Edge & Next)];[discriminate Bad|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.

Local Example alloc40_checked:
forallb(YaE(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)writer_family)(functions guestAst)=true /\
forallb(YaE(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qar5 QyT.
Import QdnK QdnL QaLH.
Theorem YhbW {F}(start en s caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en scalar_site s ->lreach scalar_site s storage_insert_site caller ->
forall h hp out root sec live kinds(buf:word 64)region,
Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->
YlP s h hp out root sec live kinds ->Ygr s(w2n hp)region live kinds ->
YYx s h hp root sec live kinds(Y0h(w2n buf)96) ->
forall w,w2n w+8<=w2n buf ->w2n w+8<=w2n hp ->memory caller w=memory s w.
Proof.
intros Map Base Visit At Route;intros h hp out root sec live kinds buf region Mpt Buf Cap Graph Zone Away.
destruct(matched_binding _ _ _ _ _ _ _ _ _ At Route)as(a & als & art & val & t & Scalar & Run & Bound & Next).
destruct(matched_binding _ _ _ _ _ _ _ _ _ Bound Next)as(b & bls & brt & rv & z & Rlp & Enc & BufAt & Tail).
destruct(matched_binding _ _ _ _ _ _ _ _ _ BufAt Tail)as(c & cls & crt & ptr & u & Alloc & Returns & Pair & ToSet).
destruct(lreach_seq _ _ _ _ _ ToSet)as[(Bad & _)|[Wrong|(v & Copied & Final)]];[discriminate Bad| |].
{ pose proof(lreach_plain _ _ _ _ _ _ Wrong)as Bad;discriminate Bad. }
destruct(call_none _ _ _ _ Copied)as(cb & cs & ct & cv & last & Copy & CopyRun & ->).
destruct(YGB _ _ _ _ _ _ Final)as(_ & ->).
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
pose proof(YllP en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region
Code At(conj eq_refl eq_refl)Buf Cap Graph Zone Away Scalar Run Bound(conj eq_refl eq_refl)Rlp Enc)as Older.
destruct(YgWe en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region
Code At(conj eq_refl eq_refl)Buf Cap Graph Zone Away Scalar Run Bound(conj eq_refl eq_refl)Rlp Enc)as(n & Size & R & New & More & Safe).
set(st:=set_var(strlit "w")rv(set_locals(locals(set_var(strlit "n")val(set_locals(locals s)t)))z))in *.
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ BufAt))as Actual.
destruct alloc40_checked as(W & I).
destruct(YAX _ W I eq_refl eq_refl eq_refl start st alloc_site Map Base eq_refl Actual)
as(real & Ptr & _ & Limit & Align).
pose proof(proj1 New)as Heap;change(Yo st hp)in Heap;unfold Yo in Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Len:Ya st(strlit "w")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,R;reflexivity).
pose proof(YhBu st u last h hp out root sec live kinds c cls crt ptr copy_args cb cs ct cv n region
(YN _ _(proj1 Map)_ _ Actual)Limit Align Size Len New More Alloc Returns eq_refl eq_refl Copy CopyRun)as CopyFrame.
intros w Bbuf Bhp;change(memory last w=memory s w);rewrite(CopyFrame w Bhp);exact(Older w Bbuf).
Qed.
End QcWw.

Module QcWx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbJn QapC Qar5 Qa9p QlG Qayl QJ Qaf QG QQ Qao Qpk QaZ QU QN QT QyT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example setter_decl:FLOOKUP Yi(strlit "mpt_set")=Some(
[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(setter_body,One)).
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Import QbND QO8 Qad.
Theorem YgWY {F}(start caller last:state 64 F)kind m address bytes buf len body ls rt ret
h hp out root sec live kinds vp vn end_:
let args:=[Var Local m;address;panLang.Const bytes;Var Local buf;Var Local len]in
(bytes=n2w 20 \/bytes=n2w 32) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
Ya caller m h ->Ya caller buf vp ->Ya caller len vn ->
vp<>n2w 0 ->vn<>n2w 0 ->Yy0 hp h kinds live vp vn ->
YlP caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
Ygr caller(w2n hp)(OutsideInterval(Ygm out) (w2n h)end_)live kinds ->
exists next,Yo last next /\aligned 3 next /\w2n hp+40<=w2n next /\
forall w,Ygm out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~Yvg live kinds w ->memory last w=memory caller w.
Proof.
intros args Width M B At Enter Run H P L Pnz Lnz Value Graph Gap Fit Paths.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ydi caller _ args body ls rt _ _ _ 0%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(handle & -> & Handle & Hm).
destruct(Ydi caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(ptr & _ & Pointer & Vp).
destruct(Ydi caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(size & _ & Size & Vn).
change(FLOOKUP(locals caller)m=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as <-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as <-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as <-.
destruct(Ydi caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter setter_decl eq_refl eq_refl)as(k & _ & Key & Klen).
injection Key as <-.
refine(YgEB start(set_locals ls(dec_clock caller))last h hp out root sec live kinds vp vn end_ ret bytes Width
M B _ Hm Vp Vn Pnz Lnz Value Graph Gap Fit Paths Klen Run).
exact(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)).
Qed.
End QcWx.

Module QdnM.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaLH Qblf QbCD QapC QaPQ Qayl Qar5 QzX QyT QaVY QaZR Qae QU QJ Qaf Qa3 QQ QG Qaa Qao QN QT.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).

Import Qbwb Q93 Qcr.
Import QcWw QcWx QO8.
Theorem YkOT {F}(start en s caller last:state 64 F)body ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en ProofBatch0064.QaLH.scalar_site s ->lreach ProofBatch0064.QaLH.scalar_site s storage_insert_site caller ->lreach replay en storage_insert_site caller ->
QJ.entry_call caller(strlit "mpt_set")
[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
forall h hp out root sec live kinds(buf:word 64)low,let end_:=w2n buf+96 in
let region:=OutsideInterval low(w2n h)end_ in
Ygm out<=low ->low<=w2n hp ->(forall n,live n ->low<=w2n n) ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->end_<dimword 64 ->
w2n h+16<=w2n buf ->end_<=w2n hp ->
YlP s h hp out root sec live kinds ->Ygr s(w2n hp)region live kinds ->
YYx s h hp root sec live kinds(Y0h(w2n buf)96) ->
forall w,Ygm out<=w2n w ->w2n w+8<=low ->low<=w2n h ->memory last w=memory s w.
Proof.
intros M B Outer Scalar Route At Enter Run h hp out root sec live kinds buf low end_ region Bound Below Nodes H Buf Cap Room Fit Graph Paths Away.
destruct(YdZC start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away)
as(bytes & Width & Ptr & Len & Handle & New & Zone & Payload).
set(top:=Yaa hp(n2w 40))in *.
destruct(Yb6E top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)
as(Pnz & Lnz & Ext).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
assert(Weaker:Ygr caller(w2n top)(OutsideInterval(Ygm out)(w2n h)end_)live kinds).
{ split;[exact(proj1 Zone)|];intros n In K k l Key PathLen a Cell;destruct(proj2 Zone n In K k l Key PathLen a Cell)as(Floor & Outside);split;[lia|exact Outside]. }
destruct(YgWY start caller last(Some(None,None))(strlit "mpt")
(RField 1(Var Local(strlit "e")))(n2w 32)(strlit "enc")(strlit "w")body ls rt ret
h top out root sec live kinds hp(n2w bytes)end_(or_intror eq_refl)M B Site Enter Run Handle Ptr Len Pnz Lnz Payload New
ltac:(unfold end_;lia)ltac:(lia)Weaker)as(next & Heap & Al & Grow & Words).
intros w Base Old Hlow;rewrite(Words w Base ltac:(lia)).
- apply(YhbW start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away);lia.
- intros ->;lia.
- intros(n & In & Offset);specialize(Nodes n In);lia.
Qed.
End QdnM.

Module QcWy.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcWc QaLH QJ Qaf Qa3 QQ QG Qaa Qao QN QT QapC QaPQ Qar5 QyT QaVY QaZR QU QaC QaY QgM Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.QaLH.scalar_site.
Import Q0o.
Import QdnM Qa8b.
Theorem YgsP {F}(start en s t:state 64 F)h out sec buf low:
Ygm out<=low ->low<=w2n h ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en scalar s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->
w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
Y9j s h out sec buf low ->evaluate(scalar,s)=(None,t) ->forall w,Ygm out<=w2n w ->w2n w+8<=low ->memory t w=memory s w.
Proof.
intros Bound Start M B Outer At H Buf Cap Room(hp & root & live & kinds & Fit & Graph & Nodes & Paths & Away)Run.
destruct(Ya6F _ _ _ _ _ _ _ Run)as(u & a & E1 & R1 & ->).
destruct(Ya6F _ _ _ _ _ _ _ R1)as(v & b & E2 & R2 & ->).
destruct(Ya6F _ _ _ _ _ _ _ R2)as(w & c & E3 & R3 & ->).
destruct(Ya3 _ _ _ _ R3)as(caller & Copy & Setter).
destruct(call_none _ _ _ _ Setter)as(body & ls & rt & ret & last & Enter & Exec & ->).
pose proof(l_seqr _ storage_insert_site _ _ Copy)as E4.
assert(Route:lreach scalar s storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|exact E1]|exact E2]|exact E3]|exact E4]).
assert(Site:lreach replay en storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[exact At|exact E1]|exact E2]|exact E3]|exact E4]).
intros addr Lo Hi;exact(YkOT start en s caller last body ls rt ret M B Outer At Route Site Enter Exec
h hp out root sec live kinds buf low Bound ltac:(lia)Nodes H Buf Cap Room Fit Graph Paths Away addr Lo Hi Start).
Qed.
End QcWy.

Module Qchl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa8b QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import Qbo8 QbCD QcB QgM QqR Qawn.
Open Scope N_scope.
Import QbNE Qab Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QcWy QO8.
Theorem YlmZ {F}(start en s t:state 64 F)h out buf low(YgV:word 64):
Ygm out<=w2n YgV ->w2n YgV+8<=low ->
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start replay en ->
lreach replay en YsN s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->
Ygm out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
Y9j s h out(n2w 1)buf low ->evaluate(YsN,s)=(None,t) ->memory t YgV=memory s YgV.
Proof.
intros Lo Hi M B Sites Outer Visit H Buf Bound Base Cap Room Own Run.
assert(Initial:Y9j s h out(n2w 1)buf low /\memory s YgV=memory s YgV)by auto.
refine(proj2(Yhcn en s t(fun st=>Y9j st h out(n2w 1)buf low /\memory st YgV=memory s YgV)(path_mapped _ _ _ _ M Outer)Visit _ _ _ Initial Run)).
- intros a b E;change((Y9j(Yl a)h out(n2w 1)buf low /\memory(Yl a)YgV=memory s YgV) -> (Y9j(Yl b)h out(n2w 1)buf low /\memory(Yl b)YgV=memory s YgV));now rewrite E.
- intros st z At(Graph & Same)Ev.
pose proof(ProofBatch0064.Qawn.lreach_compose _ _ _ _ _ _ Visit At)as Site.
assert(Handle:Ya st(strlit "mpt")h)by(unfold Ya;rewrite(YiQ _ _ _ _ _(proj1(proj2 ProofBatch0064.Qawn.pass_checked))At);exact H).
assert(Buffer:Ya st(strlit "vbuf")buf)by(unfold Ya;rewrite(YiQ _ _ _ _ _(proj1(proj2(proj2 ProofBatch0064.Qawn.pass_checked)))At);exact Buf).
split;[exact(YdIb start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev)|].
rewrite(YgsP start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev YgV Lo Hi);exact Same.
- intros caller z At((hp & root & live & kinds & Fit & Graph & Nodes & Paths & Away) & Same)Ev.
destruct(call_none _ _ _ _ Ev)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached QG.entry_call start Yapn caller).
{ eapply Yn;[exact Outer|]. eapply Yn;apply Yac;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "mpt")h).
{ unfold Ya;rewrite(YiQ _ _ _ _ _(proj1(proj2 ProofBatch0064.Qawn.pass_checked))At);exact H. }
destruct(YdTb start caller last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))
body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
low Bound ltac:(lia)M B Sites Reached Enter Exec Handle Graph ltac:(lia)Fit Paths)
as(next & r & more & ks & End & Safe & Grow & Words).
split;[|change(memory last YgV=memory s YgV);rewrite(Words YgV Lo ltac:(lia));[exact Same|intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia]].
pose proof(YddV caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End Qchl.

Module QdnN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q0o Qa8b QaLH QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP QbN Qcw Qac Qasv QaP QqR Qis Qh2 Qcr Qd9 QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.QaLH.scalar_site.
Import Qawn.
Theorem Ylm0 {F}(en s t:state 64 F)p(P:state 64 F->Prop):
mapped en ->lreach replay en YsN s ->(forall a b,Yl b=Yl a ->P a ->P b) ->
YPw YsN s P scalar ->
YPw YsN s P Yapn ->P s ->lreach YsN s p t ->ProofBatch0064.Qawn.YaaO p=true ->P t.
Proof.
intros M Visit Same Insert Delete Initial At Mut.
assert(Atom:forall q,ProofBatch0064.Qawn.YaLe q=true ->YPw YsN s P q).
{ intros q Leaf st u Reach Own Step;destruct(ProofBatch0064.Qawn.YaaO q)eqn:Mark.
2:{ destruct q;cbn[ProofBatch0064.Qawn.YaLe]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate.
- rewrite evaluate_eqn in Step;injection Step as <-;exact Own.
- destruct v;try discriminate;destruct(YcU _ _ _ _ Step)as(x & _ & ->);apply(Same st _);[reflexivity|exact Own]. }
assert(Hit:List.In q(List.filter ProofBatch0064.Qawn.YaaO(subs YsN)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.Qawn.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];[exact(Insert _ _ Reach Own Step)|exact(Delete _ _ Reach Own Step)]. }
assert(Bind:forall key sh f args tail(st u:state 64 F),Yad7 f=true ->lreach YsN s(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Reader Reach Edge Own;inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _ |- _=>destruct Enter as(vs & _ & Lookup & _)end.
pose proof(YcV _ _ _ _(YcV _ _ _ _(proj1 M)Visit)Reach)as C.
rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qasv.Yate f Reader vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(Same st _);[exact Eq|exact Own]. }

destruct(Yb4A YsN s P ProofBatch0064.Qawn.YaLe Yad7 Same Atom Bind p t(proj1 ProofBatch0064.Qawn.pass_checked)Initial At)as[(_ & Done)|(q & u & Leaf & Reach & Own & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & v & Edge & Route)];[exact Own|].
destruct(ProofBatch0064.Qawn.YaaO q)eqn:Mark.
- assert(Hit:List.In q(List.filter ProofBatch0064.Qawn.YaaO(subs YsN)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.Qawn.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];inversion Edge;subst.
assert(Seen:List.In p(List.filter ProofBatch0064.Qawn.YaaO(subs ProofBatch0064.QaLH.string_site)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|exact Mut]).
rewrite ProofBatch0064.Qawn.scalar_continuation_clear in Seen;contradiction.
- destruct q;cbn[ProofBatch0064.Qawn.YaLe]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;inversion Edge.
Qed.
End QdnN.

Module QcrJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa8b QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import Qbo8 QbCD QcB QgM QqR Qawn.
Open Scope N_scope.
Import QbNE Qab Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QcWy QO8.
Import QdnN.
Theorem YlmN {F}(start en s t:state 64 F)h out buf low p:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->reached QG.entry_call start replay en ->
lreach replay en YsN s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->
Ygm out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
Y9j s h out(n2w 1)buf low ->lreach YsN s p t ->ProofBatch0064.Qawn.YaaO p=true ->Y9j t h out(n2w 1)buf low /\forall YgV,Ygm out<=w2n YgV ->w2n YgV+8<=low ->memory t YgV=memory s YgV.
Proof.
intros M B Sites Outer Visit H Buf Bound Base Cap Room Own Path Mark.
assert(Initial:Y9j s h out(n2w 1)buf low /\forall YgV,Ygm out<=w2n YgV ->w2n YgV+8<=low ->memory s YgV=memory s YgV)by auto.
refine(Ylm0 en s t p(fun st=>Y9j st h out(n2w 1)buf low /\forall YgV,Ygm out<=w2n YgV ->w2n YgV+8<=low ->memory st YgV=memory s YgV)(path_mapped _ _ _ _ M Outer)Visit _ _ _ Initial Path Mark).
- intros a b E;change((Y9j(Yl a)h out(n2w 1)buf low /\forall YgV,Ygm out<=w2n YgV ->w2n YgV+8<=low ->memory(Yl a)YgV=memory s YgV) -> (Y9j(Yl b)h out(n2w 1)buf low /\forall YgV,Ygm out<=w2n YgV ->w2n YgV+8<=low ->memory(Yl b)YgV=memory s YgV));now rewrite E.
- intros st z At(Graph & Same)Ev.
pose proof(ProofBatch0064.Qawn.lreach_compose _ _ _ _ _ _ Visit At)as Site.
assert(Handle:Ya st(strlit "mpt")h)by(unfold Ya;rewrite(YiQ _ _ _ _ _(proj1(proj2 ProofBatch0064.Qawn.pass_checked))At);exact H).
assert(Buffer:Ya st(strlit "vbuf")buf)by(unfold Ya;rewrite(YiQ _ _ _ _ _(proj1(proj2(proj2 ProofBatch0064.Qawn.pass_checked)))At);exact Buf).
split;[exact(YdIb start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev)|].
intros YgV Lo Hi;rewrite(YgsP start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev YgV Lo Hi);exact(Same YgV Lo Hi).
- intros caller z At((hp & root & live & kinds & Fit & Graph & Nodes & Paths & Away) & Same)Ev.
destruct(call_none _ _ _ _ Ev)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached QG.entry_call start Yapn caller).
{ eapply Yn;[exact Outer|]. eapply Yn;apply Yac;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "mpt")h).
{ unfold Ya;rewrite(YiQ _ _ _ _ _(proj1(proj2 ProofBatch0064.Qawn.pass_checked))At);exact H. }
destruct(YdTb start caller last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))
body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
low Bound ltac:(lia)M B Sites Reached Enter Exec Handle Graph ltac:(lia)Fit Paths)
as(next & r & more & ks & End & Safe & Grow & Words).
split;[|intros YgV Lo Hi;change(memory last YgV=memory s YgV);rewrite(Words YgV Lo ltac:(lia));[exact(Same YgV Lo Hi)|intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia]].
pose proof(YddV caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End QcrJ.

Module QcEy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa8b QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import Qbo8 QbCD QcB QgM QqR Qawn.
Open Scope N_scope.
Import QbNE Qab Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbNF Qblj QaZS Qb2x Qbwd QaOy Qan Qad QtX QapX Qa9q.
Import Qchl Qby1 QacU Qam Qaw.
Import QcrJ QaN.
Theorem Yhce {F}(start en before:state 64 F)ws entryhp lo hi p:
ProofBatch0064.Qawn.YaaO p=true ->Yblu p=true ->
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->Ygw start ->reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yy ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
Yp1 start en ws lo hi ->lreach replay en p before ->
(forall st,lreach replay en Y2m st ->clock before<clock st ->Ypl en ws hi st) ->
exists st fence h out buf,lreach replay en Y2m st /\clock before<clock st /\Yo st fence /\w2n fence<=w2n h /\
Ya before(strlit "mpt")h /\Ya before(strlit "vbuf")buf /\w2n buf+96<dimword 64 /\w2n h+16<=w2n buf /\Ygm out<=hi /\Y9j before h out(n2w 1)buf(N.max(Ygm out)(w2n fence)) /\
(forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr).
Proof.
intros Mark Target M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(Yhcl en before p At Target)as(st & pc & ls & rt & val & z & Make & Enter & Run & a & als & art & ptr & t & BufAt & Alloc & Returns & Visit & Done).
assert(Earlier:clock before<clock st).
{ destruct Enter as(vs & _ & _ & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Step;pose proof(evaluate_clock _ _ _ _ Returns)as BufTime;pose proof(YaH _ _ _ _(Yac _ _ _ _ Done))as End.
cbn[clock set_clock set_locals dec_clock set_var]in *;lia. }
pose proof(Prior st Make Earlier)as Interval.
destruct(proj1 Interval)as(fence & Fp & _).
destruct(YdPb start en st z Y2m YbQU pc ls rt val ws entryhp lo hi 0 fence M B P S Outer Floor Space Heap Lim Fit High Ws Layout Interval Fp(Yac _ _ _ _ Make)(N.le_0_l _)(conj eq_refl eq_refl)Enter Run)
as(h & out & root & live & kinds & -> & Hash & Graph & Paths & Rise & Nodes & Slice).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in *.
destruct(YeWk start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp & Ptr & After).
pose proof(proj1 Graph)as Hg;change(Yo u(Yaa h(n2w 16)))in Hg;change(Yo u hp)in Ptr;unfold Yo in Hg,Ptr;rewrite Hg in Ptr;injection Ptr as <-.
set(buf:=Yaa h(n2w 16))in *.
pose proof Graph as(_ & _ & Bound & Work & Live & _ & _ & _ & _ & _ & _ & _ & Above).
set(low:=N.max(Ygm out)(w2n fence)).
assert(Low:low<=w2n h)by(unfold low;lia).
assert(Zone:Ygr u(w2n buf)(OutsideInterval low(w2n h)(w2n buf+96))live kinds).
{ apply(Yc2L u buf h low _ live kinds ltac:(lia)Paths).
intros n I K key len Key Len addr Cell;apply N.max_lub;[exact(Above n I K key len Key Len addr Cell)|exact(Slice n I K key len Key Len addr Cell)]. }
assert(Hm:Ya u(strlit "mpt")h)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H & V & Cap & New & Grown & End & Clear).
set(first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t)))in *.
assert(Hfirst:Ya first(strlit "mpt")h)by(unfold first,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H).
assert(Vfirst:Ya first(strlit "vbuf")buf)by(unfold first,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V).
assert(Own:Y9j first h out(n2w 1)buf low).
{ exists(Yaa buf(n2w 96)),root,live,kinds;split;[exact Grown|split;[exact New|split;[|exact(conj End Clear)]]].
intros n I;exact(N.max_lub _ _ _(Live n I)(Nodes n I)). }
exists st,fence,h,out,buf;split;[exact Make|split;[exact Earlier|split;[exact Fp|split;[exact Rise|split]]]].
- unfold Ya;rewrite(YiQ _ _ _ _ _(proj1(proj2 ProofBatch0064.Qawn.pass_checked))Done);exact Hfirst.
- assert(Vb:Ya before(strlit "vbuf")buf).
{ unfold Ya;rewrite(YiQ _ _ _ _ _(proj1(proj2(proj2 ProofBatch0064.Qawn.pass_checked)))Done);exact Vfirst. }
destruct(YlmN start en first before h out buf low p M B Sites Outer Visit Hfirst Vfirst(N.le_max_l _ _)Low Cap Bound Own Done Mark)as(Gr & Wpass).
split;[exact Vb|split;[exact Cap|split;[exact Bound|split;[destruct Layout as(Sponge & _ & _ & _ & HashRoom & _);specialize(HashRoom out Hash);unfold Ygm;lia|split;[exact Gr|]]]]].
intros addr AfterRegistry Old.
pose proof Layout as(Sponge & _ & _ & _ & HashRoom & _);specialize(HashRoom out Hash).
assert(WorkLo:Ygm out<=w2n addr)by(unfold Ygm;lia).
assert(AddrFloor:88<=w2n addr)by(change(w2n YF)with 2701132496 in Sponge;lia).
rewrite(Wpass addr WorkLo ltac:(unfold low;lia)).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Make))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qa9q.Yb7N start st Y2m YbQU 0 M B P S Actual(N.le_0_l _)(conj eq_refl eq_refl))as(old & fp & sp & Arena & Ord).
unfold Yo in Fp;rewrite(proj1 Arena)in Fp;injection Fp as <-.
destruct Enter as(vs & _ & Lookup & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qa9q.witness_constructor_decl)Lookup)as ->.
pose proof(proj2(Yc6D(set_locals ls(dec_clock st))z old fp sp(ValWord h)Ms Arena Ord Run)addr AddrFloor Old)as Keep.
destruct Alloc as(vs2 & _ & Lookup2 & _).
pose proof(YcV _ _ _ _(YN _ _(proj1 M)_ _ Outer)BufAt)as Cu.
rewrite Cu in Lookup2.
pose proof(Ya16 vs2 a als art(dec_clock u)t ptr Lookup2 Cu Returns)as Mem.
change(memory t addr=memory st addr);rewrite Mem;exact Keep.
Qed.
End QcEy.

Module QdnO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa8b QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import Qbo8 QbCD QcB QgM QqR Qawn.
Open Scope N_scope.
Import QbNE Qab Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbNF Qblj QaZS Qb2x Qbwd QaOy Qan Qad QtX QapX Qa9q.
Import Qchl Qby1 QacU Qam Qaw.
Import QcrJ QaN.
Import QcEy QO8.
Theorem YllD {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->Ygw start ->reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yy ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
Yp1 start en ws lo hi ->lreach replay en Yapn before ->
(forall st,lreach replay en Y2m st ->clock before<clock st ->Ypl en ws hi st) ->
QJ.entry_call before(strlit "mpt_set")[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Const(n2w 0);Const(n2w 0)]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->
exists st fence hp next,lreach replay en Y2m st /\clock before<clock st /\Yo st fence /\Yo before hp /\Yo last next /\w2n fence<=w2n hp /\w2n hp<=w2n next /\
forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr /\memory last addr=memory before addr.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run.
destruct(Yhce start en before ws entryhp lo hi Yapn eq_refl eq_refl M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior)
as(st & fence & h & out & buf & Make & Earlier & HpSt & Rise & Handle & Buf & Cap & Room & Work & (hp & root & live & kinds & End & Graph & Nodes & Paths & Away) & Old).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
destruct(YdTb start before last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(Const(n2w 32))pc ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
(N.max(Ygm out)(w2n fence)) (N.le_max_l _ _)ltac:(pose proof Graph as(_ & _ & _ & G & _);lia)M B Sites Site Enter Run Handle Graph ltac:(lia)End Paths)
as(next & r & more & ks & Updated & Safe & Growth & Words).
exists st,fence,hp,next;split;[exact Make|split;[exact Earlier|split;[exact HpSt|split;[exact(proj1 Graph)|split;[exact(proj1 Updated)|split;[lia|split;[exact(proj1 Growth)|]]]]]]].
intros addr Lo Hi;split;[exact(Old addr Lo Hi)|apply Words;try lia].
- intros ->;lia.
- intros(n & In & Offset);specialize(Nodes n In);lia.
Qed.
End QdnO.

Module QdnP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa8b QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import Qbo8 QbCD QcB QgM QqR Qawn.
Open Scope N_scope.
Import QbNE Qab Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbNF Qblj QaZS Qb2x Qbwd QaOy Qan Qad QtX QapX Qa9q.
Import Qchl Qby1 QacU Qam Qaw.
Import QcrJ.
Import QcEy QO8.
Import QcWw QcWx Qbwb Q93 QaN.
Theorem Ylma {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->Ygw start ->reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yy ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
Yp1 start en ws lo hi ->lreach replay en storage_insert_site before ->
(forall st,lreach replay en Y2m st ->clock before<clock st ->Ypl en ws hi st) ->
QJ.entry_call before(strlit "mpt_set")[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->
exists st fence hp next,lreach replay en Y2m st /\clock before<clock st /\Yo st fence /\Yo before hp /\Yo last next /\w2n fence<=w2n hp /\w2n hp<=w2n next /\
forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr /\memory last addr=memory before addr.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run.
destruct(YZI ProofBatch0064.QaLH.scalar_mark ProofBatch0064.QaLH.insert_mark replay en before storage_insert_site(proj1 ProofBatch0064.QaLH.insert_in_scalar)At eq_refl)as(q & s & Mark & Scalar & Route).
assert(Seen:List.In q(List.filter ProofBatch0064.QaLH.scalar_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scalar)|exact Mark]).
rewrite(proj2 ProofBatch0064.QaLH.insert_in_scalar)in Seen;destruct Seen as[<-|[]].
pose proof(YaH _ _ _ _(Yac _ _ _ _ Route))as Time.
destruct(Yhce start en s ws entryhp lo hi ProofBatch0064.QaLH.scalar_site eq_refl eq_refl M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout Scalar(fun st Mk E=>Prior st Mk ltac:(lia)))
as(st & fence & h & out & buf & Make & Earlier & HpSt & Rise & Handle & Buf & Cap & Room & Work & (hp & root & live & kinds & End & Graph & Nodes & Paths & Away) & Old).
set(region:=OutsideInterval(N.max(Ygm out)(w2n fence))(w2n h)(w2n buf+96))in *.
destruct(YdZC start en s before M B Outer Scalar Route h hp out root(n2w 1)live kinds buf region Handle Buf Cap Graph Paths Away)
as(bytes & Width & Ptr & Len & Hbefore & New & Zone & Payload).
set(top:=Yaa hp(n2w 40))in *.
destruct(Yb6E top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)as(Pnz & Lnz & Ext).
assert(Weaker:Ygr before(w2n top)(OutsideInterval(Ygm out)(w2n h)(w2n buf+96))live kinds).
{ split;[exact(proj1 Zone)|];intros n In K k l Key PathLen a Cell;destruct(proj2 Zone n In K k l Key PathLen a Cell)as(Floor2 & Outside);split;[lia|exact Outside]. }
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ At))as Site.
destruct(YgWY start before last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(n2w 32)(strlit "enc")(strlit "w")pc ls rt ret
h top out root(n2w 1)live kinds hp(n2w bytes)(w2n buf+96)(or_intror eq_refl)M B Site Enter Run Hbefore Ptr Len Pnz Lnz Payload New ltac:(lia)ltac:(lia)Weaker)
as(next & HpNext & Al & Inc & Frame).
exists st,fence,top,next;split;[exact Make|split;[lia|split;[exact HpSt|split;[exact(proj1 New)|split;[exact HpNext|split;[lia|split;[lia|]]]]]]].
intros addr Lo Hi;split.
- rewrite(YhbW start en s before M B Outer Scalar Route h hp out root(n2w 1)live kinds buf region Handle Buf Cap Graph Paths Away addr ltac:(lia)ltac:(lia));exact(Old addr Lo Hi).
- apply Frame;try lia;[intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia].
Qed.
End QdnP.

Module QdnQ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQp Qbo6.
 
Import Qbrb Qcrz QZ Qchj.
Theorem YgnU {F}(prior caller last:state 64 F)old_top fence row old hi:
Ybb prior old_top old ->YaM caller fence row ->Yv row=Yv old ->hi<=w2n(Yv old) ->
memaddrs last=memaddrs caller ->be last=be caller ->
(forall a,hi<=w2n a ->w2n a+8<=w2n old_top ->memory caller a=memory prior a /\memory last a=memory caller a) ->
YaM last fence row.
Proof.
intros O R Addr Low Dom Byte Words.
assert(Head:w2n(Yv old)+88<=w2n old_top).
{ destruct O as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & ll & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);lia. }
assert(Ready:Ybb caller old_top row).
{ apply(YgnT caller prior fence old_top row old(proj1 R)O);[|exact Addr].
intros off Cases;rewrite Addr;assert(E:w2n(Yv old+n2w off)%w=w2n(Yv old)+off)by(apply Yq;pose proof(w2n_lt old_top);destruct Cases;lia).
exact(proj1(Words(Yv old+n2w off)%w ltac:(lia)ltac:(destruct Cases;lia))). }
apply(Yed caller last fence row R Dom Byte).
intros b n a Seg Cell;destruct(YaoK caller old_top row b n a Ready Seg Cell)as(L & H).
exact(proj2(Words a ltac:(rewrite Addr in L;lia)H)).
Qed.
Theorem Ylny {F}(prior caller last:state 64 F)old_top fence cache roots protect args pc ls rt ret hi:
Yo prior old_top ->YyT cache roots protect prior ->
YE9 cache roots protect fence caller ->hi<=w2n cache ->hi<=w2n roots ->
code caller=Yi ->QJ.entry_call caller(strlit "mpt_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall a,hi<=w2n a ->w2n a+8<=w2n old_top ->memory caller a=memory prior a /\memory last a=memory caller a) ->
YE9 cache roots protect fence last.
Proof.
intros Hp(top & x & y & H & _ & X & Y & _ & _ & Rx & Ry & _) (Alloc & r & q & A & B & W & Z & R & Q & Apart & P)L U C Enter Run Words.
unfold Yo in Hp,H;rewrite Hp in H;injection H as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split;[exact(Ye18 caller last args pc ls rt ret _ C Alloc Enter Run)|].
exists r,q;split;[exact A|split;[exact B|split;[exact W|split;[exact Z|split;[|split;[|exact(conj Apart P)]]]]]].
- exact(YgnU prior caller last old_top fence r x hi(proj1 Rx)R ltac:(congruence)ltac:(now rewrite X)D Byte Words).
- exact(YgnU prior caller last old_top fence q y hi(proj1 Ry)Q ltac:(congruence)ltac:(now rewrite Y)D Byte Words).
Qed.
End QdnQ.

Module QcWz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa8b QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import Qbo8 QbCD QcB QgM QqR Qawn.
Open Scope N_scope.
Import QbNE Qab Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbNF Qblj QaZS Qb2x Qbwd QaOy Qan Qad QtX QapX Qa9q.
Import Qchl Qby1 QacU Qam Qaw.
Import QcrJ QaN.
Import QcEy QO8.
Import QdnO QdnP QdnQ QaBi Qbrb Qchj QaS.
Theorem Ylnz {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret p args cache roots protect bound upper:
(p=Yapn \/p=storage_insert_site) ->YJ p(strlit "mpt_set")args ->
w2n ws<=w2n upper ->hi<=w2n cache ->hi<=w2n roots ->
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->Ygw start ->reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yy ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
Yp1 start en ws lo hi ->lreach replay en p before ->
(forall st,lreach replay en Y2m st ->clock before<clock st ->Ypl en upper hi st /\YyT cache roots protect st) ->
QJ.entry_call before(strlit "mpt_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->
YE9 cache roots protect bound before ->Ypl en upper hi before ->
YE9 cache roots protect bound last /\Ypl en upper hi last.
Proof.
intros Choices Here WsUpper Cmin Rmin M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run Tables Reg.
assert(Narrow:forall st,lreach replay en Y2m st ->clock before<clock st ->Ypl en ws hi st).
{ intros st Make Time;destruct(Prior st Make Time)as(((hp & H & R & Cap) & W) & _).
split;[exists hp;split;[exact H|lia]|intros addr L U;exact(W addr L ltac:(lia))]. }
assert(Actual:exists st fence hp next,lreach replay en Y2m st /\clock before<clock st /\Yo st fence /\Yo before hp /\Yo last next /\w2n fence<=w2n hp /\w2n hp<=w2n next /\
forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr /\memory last addr=memory before addr).
{ destruct Choices as[->| ->];destruct Here as(_ & <-).
- exact(YllD start en before last ws entryhp lo hi pc ls rt ret M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Narrow Enter Run).
- exact(Ylma start en before last ws entryhp lo hi pc ls rt ret M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Narrow Enter Run). }
destruct Actual as(st & fence & hp & next & Make & Earlier & Ptr & _ & _ & _ & _ & Words).
destruct(Prior st Make Earlier)as(((top & Top & FitTop & _) & _) & Pair).
unfold Yo in Ptr;rewrite Ptr in Top;injection Top as <-.
pose proof(YcV _ _ _ _(YN _ _(proj1 M)_ _ Outer)At)as C.
split;[exact(Ylny st before last fence bound cache roots protect args pc ls rt ret hi Ptr Pair Tables Cmin Rmin C Enter Run Words)|].
destruct Reg as(Alloc & Old);split;[exact(Ye18 before last args pc ls rt ret _ C Alloc Enter Run)|].
intros addr L U;rewrite(proj2(Words addr L ltac:(lia)));exact(Old addr L U).
Qed.
End QcWz.

Module Qchm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaZS Qa8b QbNx QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import QbW4 Qbo8 QbCD QcB QgM QqR Qawn.
Open Scope N_scope.
Theorem YfCH {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->YdZx start.
Proof.
intros M B Sites en s h out buf Outer Visit H Buf Cap Room caller t At
(hp & root & live & kinds & Fit & Graph & Paths & Away)Run.
destruct(call_none _ _ _ _ Run)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached QG.entry_call start Yapn caller).
{ eapply Yn;[exact Outer|]. eapply Yn;apply Yac;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "mpt")h).
{ unfold Ya;rewrite(YiQ _ _ _ _ _(proj1(proj2 ProofBatch0064.Qawn.pass_checked))At);exact H. }
destruct(YgXp start caller last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))
body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
M B Sites Reached Enter Exec Handle Graph ltac:(lia)Fit Paths)
as(next & r & more & ks & End & Safe & Grow).
pose proof(YddV caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
(Ygm out)Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|exact(conj End(conj Safe Clear))].
Qed.
End Qchm.

Module QcEz.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb2p Qchg Qcrw Qby2 Qb2q Qd9.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qbm5.
Import QcWt QcWv QcWz QtX QaZS QbNF QbfN QaK9 Qbel Qa8b Qchm Qa9o Qbrb QbG Qai Qan Qdj QbK Qs1 QcB QyT.
Import Qawn QaLH.
Local Definition setter_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_set")|_=>false end.
Local Definition account_writes(p:prog 64):Prop:=p=YbBC \/exists addr buf len,p=Qbel.account_insert_site addr buf len.
Local Lemma YeZX {F}(en caller:state 64 F)p args:
lreach replay en p caller ->YJ p(strlit "mpt_set")args ->
(p=Yapn \/p=storage_insert_site) \/account_writes p.
Proof.
intros Path Here;assert(Mark:setter_site p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(In:List.In p(List.filter setter_site(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]).
let ps:=eval vm_compute in(List.filter setter_site(subs replay))in change(List.In p ps)in In.
repeat destruct In as[<-|In];try contradiction;first[left;left;reflexivity|left;right;reflexivity|right;left;reflexivity|right;right;do 3 eexists;reflexivity].
Qed.
Theorem YgS7 {F}(start en copied gate caller last:state 64 F)cache roots upper bs row storage ws lo hi bound p args pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ygw start ->reached QG.entry_call start replay en ->
Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ybb en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yaj en bs 72(Yv row) ->w2n bs+40<=w2n cache ->
Yaj en bs 32(Yv storage) ->w2n upper<=w2n cache ->Ybb en upper storage ->Yas storage=20 ->
Yp1 start en ws lo hi ->hi<=w2n(Yv storage) ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
lchild replay en YDN copied ->lchild YDN copied YoY gate ->
Ya copied(strlit "cache")cache ->Ya gate(strlit "new_roots")roots ->w2n cache<=w2n roots ->
lreach YoY gate p caller ->YJ p(strlit "mpt_set")args ->QJ.entry_call caller(strlit "mpt_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall q st,lreach YoY gate q st ->clock last<clock st ->YbxF en cache roots upper hi st) ->
YE9 cache roots(YEI cache)bound caller ->Ypl en upper hi caller ->
YE9 cache roots(YEI cache)bound last /\Ypl en upper hi last.
Proof.
intros M B Constants P S Sites En Hp Al Lim Row Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws Copy New Cache Roots Order At Here Enter Run History Tables Reg.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First;pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ First(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Second At))as All.
assert(Time:clock last<clock caller)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock set_clock clock]in *;lia).
assert(Prior:forall q st,q<>replay ->q<>YDN ->lreach replay en q st ->clock last<clock st ->YbxF en cache roots upper hi st).
{ intros q st D1 D2 Path T;exact(History q st(YeZY en copied gate st q Copy New D1 D2 Path)T). }
destruct(YeZX en caller p args All Here)as[Storage|Account].
- eapply(Ylnz start en caller last ws cache lo hi pc ls rt ret p args cache roots _ bound upper);try eassumption;try lia.
intros st Make T;destruct(Prior Y2m st ltac:(discriminate)ltac:(discriminate)Make ltac:(lia))as(Pair & I);exact(conj I Pair).
- apply(Yhvs start en caller last cache roots upper hi bound(YEI cache)p args pc ls rt ret Account Here M B Sites En All Order);[|exact Enter|exact Run|exact Tables|exact Reg].
intros q st Path Mut T.
pose proof Layout as(Sp & _ & _ & Nib & Hash & _).
assert(Below:forall out,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->Ygm out<=hi)by(intros out H;specialize(Hash out H);unfold Ygm;lia).
assert(Items:forall x,lreach replay en YapQ x ->clock st<clock x ->exists r,Ya x(strlit "sw")(Yv r) /\Ybb x cache r /\Yas r=20).
{ intros x Item When;destruct(Prior YapQ x ltac:(discriminate)ltac:(discriminate)Item ltac:(lia))as(_ & Words).
destruct(Yc5s en x cache upper bs row storage hi _(path_mapped _ _ _ _ M En)Hp Al Lim Row Bs Slot Fit Sw Upper Ready Floor(or_introl eq_refl)Item Words)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)). }
assert(Constructor:forall x,lreach replay en Y2z x ->clock st<clock x ->Ypl en ws hi x /\YyT cache roots(YEI cache)x).
{ intros x Make When;destruct(Prior Y2z x ltac:(discriminate)ltac:(discriminate)Make ltac:(lia))as(Pair & (top & Htop & Grow & Cap) & Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
destruct(YhuU start en st cache roots upper ws lo hi(YEI cache)q M B Sites Constants P S En Upper Low Sspace Hp Lim Space Hi Ws Layout
(fun s Path=>YcyN copied s cache account_tail Cache(YdvH _ _ _ _ _ en copied s account_tail Copy ltac:(discriminate)Path))
(fun out H=>N.le_trans _ hi(w2n cache) (Below out H)ltac:(lia))Order(fun ptr H=>N.le_trans _ hi(w2n cache) (Nib ptr H)ltac:(lia))Items Constructor Path Mut)as(h & out & Handle & HashOut & Graph).
exists h,out;split;[exact Handle|split;[exact(Below out HashOut)|split;[pose proof(Below out HashOut);lia|exact Graph]]].
Qed.
End QcEz.

Module QcWA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaZS Qawn Qa8b QbNx QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qchm QcB Qasv.
Local Example no_pass_in_mutations:
List.filter ProofBatch0064.Qawn.Ycvi(subs ProofBatch0064.QaLH.scalar_site)=[] /\
List.filter ProofBatch0064.Qawn.Ycvi(subs Yapn)=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YlmW {F}(start en s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->Ygw start ->YbOb start ->
reached QG.entry_call start replay en ->lreach replay en YsN s ->
evaluate(YsN,s)=(None,t) ->
exists h out buf,Ya t(strlit "mpt")h /\Yaex t h out(n2w 1)buf.
Proof.
intros M B P S Sites Registry Outer At Run.
destruct(Registry en Outer)as(ws & hp & lo & hi & Floor & Space & Heap & Lim & Fit & Hi & Ws & Layout & Frames).
destruct(Yga8 start en s ws hp lo hi YsN M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At eq_refl)
as(first & h & out & buf & Visit & Tail & H & Buf & Cap & Room & Init).
pose proof(YfCH start M B Sites en first h out buf Outer Visit H Buf Cap Room)as Delete.
destruct(Yhcm start en first h out(n2w 1)buf M B Outer Visit H Buf Cap Room Delete)as(Atomic & Bind).
pose proof(ProofBatch0064.Qawn.pass_checked)as(Check & MH & VH & Leaves).
pose proof(Yb4A YsN first(fun st=>Yaex st h out(n2w 1)buf)
ProofBatch0064.Qawn.YaLe Yad7(fun a b=>ProofBatch0064.Qawn.YdZz a b h out(n2w 1)buf)Atomic Bind _ _ Check Init Tail)as Status.
assert(Own:Yaex s h out(n2w 1)buf).
{ destruct Status as[(_ & Done)|(q & u & Leaf & Reach & _ & Route)];[exact Done|].
assert(Inside:List.In YsN(List.filter ProofBatch0064.Qawn.Ycvi(subs q)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|reflexivity]).
destruct(ProofBatch0064.Qawn.YaaO q)eqn:Mark.
- assert(Hit:List.In q(List.filter ProofBatch0064.Qawn.YaaO(subs YsN)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite Leaves in Hit;destruct Hit as[<-|[<-|[]]];[rewrite(proj1 no_pass_in_mutations)in Inside|rewrite(proj2 no_pass_in_mutations)in Inside];contradiction.
- destruct q;cbn[ProofBatch0064.Qawn.YaLe]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;
try destruct v;try discriminate;cbn in Inside;contradiction. }
exists h,out,buf;split;[unfold Ya;rewrite(YeV(strlit "mpt") (YsN,s)(proj1(proj1(andb_true_iff _ _)MH))_ _ Run(or_introl eq_refl));cbn[snd];rewrite(YiQ _ _ _ _ _ MH Tail);exact H|].
exact(YdH9 YsN first(fun st=>Yaex st h out(n2w 1)buf)
ProofBatch0064.Qawn.YaLe Yad7(fun a b=>ProofBatch0064.Qawn.YdZz a b h out(n2w 1)buf)Atomic Bind _ Check s t Tail Own Run).
Qed.
End QcWA.

Module Qblk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaZS Qawn Qa8b QbNx QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qchm QcB.
Import QcWA Qblj Q93 Qd9 Qasv Qad QlG Qty QiB Qf9 Qjv Qax.
Local Abbreviation alloc_mark:=Qblj.YaiH.
Local Definition YcfT(p:prog 64):=match p with
|Call _ f[Var Local k;Var Local arg]=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "mpt") &&bool_decide(arg=strlit "root")|_=>false end.
Local Definition digest:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")].
Local Definition following:=match YafH with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Example actual_digest:
inside_mark alloc_mark YcfT replay=true /\List.filter alloc_mark(subs replay)=[YafH] /\
List.filter YcfT(subs following)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example digest_heap_checks:
forallb(YaE alloc_mark writer_family)(functions guestAst)=true /\
forallb(YaE alloc_mark Yjl)(functions guestAst)=true /\
excludes_site alloc_mark Yjl Yf2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QbtM.
Theorem YllI {F}(start en caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en digest caller ->
exists before upper,lreach replay en YafH before /\clock caller<clock before /\Yo before upper /\
forall h out root sec live kinds region,Ya before(strlit "mpt")h ->YlP before h upper out root sec live kinds ->
Ygr before(w2n upper)region live kinds ->
Ya caller(strlit "mpt")h /\YlP caller h(Yaa upper(n2w 32))out root sec live kinds /\
Ygr caller(w2n(Yaa upper(n2w 32)))region live kinds.
Proof.
intros M B Outer At.
destruct actual_digest as(Check & Marks & NoneAfter).
destruct(YZI alloc_mark YcfT replay en caller digest Check At eq_refl)as(q & before & Is & Visit & Path).
assert(In:List.In q(List.filter alloc_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq digest following))before digest caller)in Path.
destruct(Ynb _ _ _ _ _ _ _ _ Path)as[(D & _)|(a & ls & rt & val & t & Enter & Alloc & _ & Tail)];[discriminate D|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(D & _)|[Direct|(mid & _ & Bad)]];[discriminate D| |].
2:{ assert(In:List.In digest(List.filter YcfT(subs following)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Bad)|reflexivity]).
rewrite NoneAfter in In;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(_ & ->)|(p & u & Edge & _)];[|inversion Edge].
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Visit))as Reach.
destruct digest_heap_checks as(W & I & Init).
destruct(YAX alloc_mark W I Init eq_refl eq_refl start before YafH M B eq_refl Reach)as(base & Hp & _ & Lim & _).
pose proof(YN _ _(proj1 M)_ _ Reach)as C.
destruct(Ydi before _ _ a ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.QaXM.alloc_decl eq_refl eq_refl)as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 32))=Some(ValWord n))in Eq;injection Eq as <-.
assert(Earlier:clock t<clock before)by(destruct Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Alloc);cbn[clock set_locals dec_clock set_clock]in *;lia).
exists before,base;split;[exact Visit|split;[exact Earlier|split;[exact Hp|]]].
intros h out root sec live kinds region Handle Graph Paths.
destruct(Yczy(set_locals ls(dec_clock before))t h base out root sec live kinds _ val C Lim Narg Graph Alloc)as(-> & Grow & New & _).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|split;[exact New|]].
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
destruct(YdK(set_locals ls(dec_clock before))t _ _ C Narg Alloc)as(q & _ & _ & _ & _ & Mem & _).
eapply(YaVy before _ h base _ out root sec live kinds region(fun _=>False));[exact Blocks|exact Paths| | |exact New].
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad.
Qed.
Theorem YllJ {F}(start en caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->Ygw start ->YbOb start ->
reached QG.entry_call start replay en ->lreach replay en digest caller ->
exists h hp out root live kinds,Ya caller(strlit "mpt")h /\
YlP caller h hp out root(n2w 1)live kinds.
Proof.
intros M B P S Sites Registry Outer At.
destruct(YllI start en caller M B Outer At)as(before & upper & Path & _ & Hp & After).
destruct(YllE en before Path)as(first & Start & Run).
destruct(YlmW start en first before M B P S Sites Registry Outer Start Run)
as(h & out & buf & Handle & hp & root & live & kinds & _ & Graph & Paths & _).
pose proof(proj1 Graph)as Hg;unfold Yo in Hg,Hp;rewrite Hg in Hp;injection Hp as <-.
destruct(After h out root(n2w 1)live kinds _ Handle Graph Paths)as(H & Updated & _).
do 6 eexists;exact(conj H Updated).
Qed.
End Qblk.

Module QcWB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa8b QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import Qbo8 QbCD QcB QgM QqR Qawn.
Open Scope N_scope.
Import QbNE Qab Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbNF Qblj QaZS Qb2x Qbwd QaOy Qan Qad QtX QapX Qa9q.
Import Qchl Qby1 QacU Qam Qaw.
Theorem YllH {F}(start en before:state 64 F)ws entryhp lo hi:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->Ygw start ->reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yy ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
Yp1 start en ws lo hi ->lreach replay en YafH before ->
(forall st,lreach replay en Y2m st ->clock before<clock st ->Ypl en ws hi st) ->
exists st fence h out buf,lreach replay en Y2m st /\clock before<clock st /\Yo st fence /\w2n fence<=w2n h /\
Ya before(strlit "mpt")h /\Y9j before h out(n2w 1)buf(N.max(Ygm out)(w2n fence)) /\
(forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr).
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(YllG en before At)as(st & pc & ls & rt & val & z & Make & Enter & Run & a & als & art & ptr & t & BufAt & Alloc & Returns & Visit & Done).
assert(Earlier:clock before<clock st).
{ destruct Enter as(vs & _ & _ & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Step;pose proof(evaluate_clock _ _ _ _ Returns)as BufTime;pose proof(evaluate_clock _ _ _ _ Done)as End.
cbn[clock set_clock set_locals dec_clock set_var]in *;lia. }
pose proof(Prior st Make Earlier)as Interval.
destruct(proj1 Interval)as(fence & Fp & _).
destruct(YdPb start en st z Y2m YbQU pc ls rt val ws entryhp lo hi 0 fence M B P S Outer Floor Space Heap Lim Fit High Ws Layout Interval Fp(Yac _ _ _ _ Make)(N.le_0_l _)(conj eq_refl eq_refl)Enter Run)
as(h & out & root & live & kinds & -> & Hash & Graph & Paths & Rise & Nodes & Slice).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in *.
destruct(YeWk start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp & Ptr & After).
pose proof(proj1 Graph)as Hg;change(Yo u(Yaa h(n2w 16)))in Hg;change(Yo u hp)in Ptr;unfold Yo in Hg,Ptr;rewrite Hg in Ptr;injection Ptr as <-.
set(buf:=Yaa h(n2w 16))in *.
pose proof Graph as(_ & _ & Bound & Work & Live & _ & _ & _ & _ & _ & _ & _ & Above).
set(low:=N.max(Ygm out)(w2n fence)).
assert(Low:low<=w2n h)by(unfold low;lia).
assert(Zone:Ygr u(w2n buf)(OutsideInterval low(w2n h)(w2n buf+96))live kinds).
{ apply(Yc2L u buf h low _ live kinds ltac:(lia)Paths).
intros n I K key len Key Len addr Cell;apply N.max_lub;[exact(Above n I K key len Key Len addr Cell)|exact(Slice n I K key len Key Len addr Cell)]. }
assert(Hm:Ya u(strlit "mpt")h)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H & V & Cap & New & Grown & End & Clear).
set(first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t)))in *.
assert(Hfirst:Ya first(strlit "mpt")h)by(unfold first,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H).
assert(Vfirst:Ya first(strlit "vbuf")buf)by(unfold first,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V).
assert(Own:Y9j first h out(n2w 1)buf low).
{ exists(Yaa buf(n2w 96)),root,live,kinds;split;[exact Grown|split;[exact New|split;[|exact(conj End Clear)]]].
intros n I;exact(N.max_lub _ _ _(Live n I)(Nodes n I)). }
exists st,fence,h,out,buf;split;[exact Make|split;[exact Earlier|split;[exact Fp|split;[exact Rise|split]]]].
- unfold Ya;rewrite(YeV(strlit "mpt")(YsN,first)(proj1(proj1(andb_true_iff _ _)(proj1(proj2 ProofBatch0064.Qawn.pass_checked))))_ _ Done(or_introl eq_refl));exact Hfirst.
- split;[exact(YlmY start en first before h out buf low M B Sites Outer Visit Hfirst Vfirst(N.le_max_l _ _)Low Cap Bound Own Done)|].
intros addr AfterRegistry Old.
pose proof Layout as(Sponge & _ & _ & _ & HashRoom & _);specialize(HashRoom out Hash).
assert(WorkLo:Ygm out<=w2n addr)by(unfold Ygm;lia).
assert(AddrFloor:88<=w2n addr)by(change(w2n YF)with 2701132496 in Sponge;lia).
rewrite(YlmZ start en first before h out buf low addr WorkLo ltac:(unfold low;lia)M B Sites Outer Visit Hfirst Vfirst(N.le_max_l _ _)Low Cap Bound Own Done).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Make))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qa9q.Yb7N start st Y2m YbQU 0 M B P S Actual(N.le_0_l _)(conj eq_refl eq_refl))as(old & fp & sp & Arena & Ord).
unfold Yo in Fp;rewrite(proj1 Arena)in Fp;injection Fp as <-.
destruct Enter as(vs & _ & Lookup & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qa9q.witness_constructor_decl)Lookup)as ->.
pose proof(proj2(Yc6D(set_locals ls(dec_clock st))z old fp sp(ValWord h)Ms Arena Ord Run)addr AddrFloor Old)as Keep.
destruct Alloc as(vs2 & _ & Lookup2 & _).
pose proof(YcV _ _ _ _(YN _ _(proj1 M)_ _ Outer)BufAt)as Cu.
rewrite Cu in Lookup2.
pose proof(Ya16 vs2 a als art(dec_clock u)t ptr Lookup2 Cu Returns)as Mem.
change(memory t addr=memory st addr);rewrite Mem;exact Keep.
Qed.
End QcWB.

Module QcWC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qblj QaXM Q0o Qbem QbfO QapC Qar5 QyT QaVY QaZR QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).

Import QcWA Qblj Q93 Qd9 Qasv Qad QlG Qty QiB Qf9 Qjv Qax.
Import Qblk.
Import QbtM.
Theorem YllL {F}(start en caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en Qblk.digest caller ->
exists before upper,lreach replay en YafH before /\clock caller<clock before /\Yo before upper /\memory caller=memory before /\
forall h out root sec live kinds region,Ya before(strlit "mpt")h ->YlP before h upper out root sec live kinds ->
Ygr before(w2n upper)region live kinds ->
Ya caller(strlit "mpt")h /\YlP caller h(Yaa upper(n2w 32))out root sec live kinds /\
Ygr caller(w2n(Yaa upper(n2w 32)))region live kinds.
Proof.
intros M B Outer At.
destruct Qblk.actual_digest as(Check & Marks & NoneAfter).
destruct(YZI Qblj.YaiH Qblk.YcfT replay en caller Qblk.digest Check At eq_refl)as(q & before & Is & Visit & Path).
assert(In:List.In q(List.filter Qblj.YaiH(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq Qblk.digest Qblk.following))before Qblk.digest caller)in Path.
destruct(Ynb _ _ _ _ _ _ _ _ Path)as[(D & _)|(a & ls & rt & val & t & Enter & Alloc & _ & Tail)];[discriminate D|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(D & _)|[Direct|(mid & _ & Bad)]];[discriminate D| |].
2:{ assert(In:List.In Qblk.digest(List.filter Qblk.YcfT(subs Qblk.following)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Bad)|reflexivity]).
rewrite NoneAfter in In;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(_ & ->)|(p & u & Edge & _)];[|inversion Edge].
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Visit))as Reach.
destruct Qblk.digest_heap_checks as(W & I & Init).
destruct(YAX Qblj.YaiH W I Init eq_refl eq_refl start before YafH M B eq_refl Reach)as(base & Hp & _ & Lim & _).
pose proof(YN _ _(proj1 M)_ _ Reach)as C.
destruct(Ydi before _ _ a ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.QaXM.alloc_decl eq_refl eq_refl)as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 32))=Some(ValWord n))in Eq;injection Eq as <-.
assert(Earlier:clock t<clock before)by(destruct Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Alloc);cbn[clock set_locals dec_clock set_clock]in *;lia).
exists before,base;split;[exact Visit|split;[exact Earlier|split;[exact Hp|split;[|]]]].
{ destruct(YdK(set_locals ls(dec_clock before))t _ _ C Narg Alloc)as(q & _ & _ & _ & _ & Mem & _);exact Mem. }
intros h out root sec live kinds region Handle Graph Paths.
destruct(Yczy(set_locals ls(dec_clock before))t h base out root sec live kinds _ val C Lim Narg Graph Alloc)as(-> & Grow & New & _).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|split;[exact New|]].
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
destruct(YdK(set_locals ls(dec_clock before))t _ _ C Narg Alloc)as(q & _ & _ & _ & _ & Mem & _).
eapply(YaVy before _ h base _ out root sec live kinds region(fun _=>False));[exact Blocks|exact Paths| | |exact New].
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad.
Qed.
End QcWC.

Module QdnR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa8b QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import Qbo8 QbCD QcB QgM QqR Qawn.
Open Scope N_scope.
Import QbNE Qab Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbNF Qblj QaZS Qb2x Qbwd QaOy Qan Qad QtX QapX Qa9q.
Import alignment.
Import Qblk Qbrc QaQo QaQq QaG.
Import lemmas.
Import QcWB QcWC Qcrz Qar QZ.
Theorem YllK {F}(start en caller:state 64 F)ws entryhp lo hi:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->Ygw start ->reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yy ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
Yp1 start en ws lo hi ->lreach replay en Qblk.digest caller ->
(forall st,lreach replay en Y2m st ->clock caller<clock st ->Ypl en ws hi st) ->
exists st fence h hp out root live kinds,lreach replay en Y2m st /\clock caller<clock st /\Yo st fence /\
Ya caller(strlit "mpt")h /\YlP caller h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n fence<=w2n n) /\forall row old,Ybb caller hp row ->Ybb st fence old ->
Yv row=Yv old ->hi<=w2n(Yv old) ->
forall a,YAT caller h hp root(n2w 1)live kinds a ->YCs hp row a.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(YllL start en caller M B Outer At)as(before & top & Path & Time & Hp & Mem & After).
destruct(YllH start en before ws entryhp lo hi M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout Path
(fun st Make Earlier=>Prior st Make ltac:(lia)))as(st & fence & h & out & buf & Make & Earlier & Fp & Hfloor & Handle & (hp & root & live & kinds & _ & Graph & Nodes & Paths & _) & Words).
pose proof(proj1 Graph)as Hg;unfold Yo in Hg,Hp;rewrite Hg in Hp;injection Hp as <-.
destruct(After h out root(n2w 1)live kinds _ Handle Graph Paths)as(H & Updated & Zone).
assert(NodesAbove:forall n,live n ->w2n fence<=w2n n)by(intros n Nn;specialize(Nodes n Nn);lia).
destruct(proj1(Prior st Make ltac:(lia)))as(base & Fbase & EarlierHp & Cap).
unfold Yo in Fp;rewrite Fp in Fbase;injection Fbase as <-.
exists st,fence,h,(Yaa hp(n2w 32)),out,root,live,kinds;split;[exact Make|split;[lia|split;[exact Fp|split;[exact H|split;[exact Updated|split;[exact NodesAbove|]]]]]].
intros row old Current Old Addr Above.
assert(Head:w2n(Yv old)+88<=w2n fence).
{ destruct Old as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & ll & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);lia. }
assert(R:Ybb caller fence row).
{ apply(YgnT caller st _ fence row old Current Old);[|exact Addr].
intros off Cases;rewrite Addr,Mem;apply Words;rewrite Yq by(pose proof(w2n_lt fence);destruct Cases;lia);destruct Cases;lia. }
apply(Yf1S caller caller fence row h _ out root(n2w 1)live kinds R ltac:(change(w2n YF)with 2701132496 in Space;lia)Hfloor(aligned_align _ _)Updated NodesAbove).
intros n Nn K key len Key Len addr Cell;pose proof(proj1(proj2 Zone n Nn K key len Key Len addr Cell))as G;exact(N.le_trans _ _ _(N.le_max_r _ _)G).
Qed.
End QdnR.

Module QdnS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa8b QaLH QaXM Q0o Qbem QbfO QbhN QYD QJE QapC Qayl QbfP Qar5 QyT QaVY QaZR QbG Qai QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QU Qcr Qae.
Import Qbo8 QbCD QcB QgM QqR Qawn.
Open Scope N_scope.
Import QbNE Qab Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QbNF Qblj QaZS Qb2x Qbwd QaOy Qan Qad QtX QapX Qa9q.
Import alignment.
Import Qblk Qbrc QaQo QaQq QaG.
Import lemmas.
Import QcWB QcWC Qcrz Qar.
Import QaBi QdnR Qcd.
Theorem YllM {F}(start en caller:state 64 F)ws entryhp lo hi(cache roots upper:word 64)protect:
w2n upper<=w2n cache ->hi<=w2n cache ->hi<=w2n roots ->
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->Ygw start ->reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en entryhp ->w2n entryhp<=w2n Yy ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
Yp1 start en ws lo hi ->lreach replay en Qblk.digest caller ->
(forall st,lreach replay en Y2m st ->clock caller<clock st ->Ypl en ws hi st /\YyT cache roots protect st) ->
exists h hp out root live kinds,Ya caller(strlit "mpt")h /\YlP caller h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,Ybb caller hp row ->(Yv row=cache \/Yv row=roots) ->
forall a,YAT caller h hp root(n2w 1)live kinds a ->YCs hp row a.
Proof.
intros Cbound Cmin Rmin M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(YllK start en caller ws entryhp lo hi M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At
(fun st Make Time=>proj1(Prior st Make Time)))as(st & fence & h & hp & out & root & live & kinds & Make & Time & Fp & Handle & Graph & Nodes & Separated).
destruct(Prior st Make Time)as(_ & base & r & peer & Hp & _ & A & D & _ & _ & R & Q & _).
assert(Bound:w2n upper<=w2n base).
{ destruct(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & ll & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);rewrite <-A in Cbound;lia. }
unfold Yo in Fp,Hp;rewrite Fp in Hp;injection Hp as <-.
exists h,hp,out,root,live,kinds;split;[exact Handle|split;[exact Graph|split;[intros n In;specialize(Nodes n In);lia|]]].
intros row Current[Addr|Addr];[apply(Separated row r Current(proj1 R));congruence || (rewrite A;exact Cmin)|apply(Separated row peer Current(proj1 Q));congruence || (rewrite D;exact Rmin)].
Qed.
End QdnS.

Module QdnT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import QaB QT QU Qcgb Qam Qdl QaJ QEE Qa0 Qee QQ Qaf QJ Qwe Qfk QN QCa Qik.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation Yak9:=(Yh guestFn_mpt_root).
Local Abbreviation YaUU:=(Yh guestFn_node_hash).
Local Example replay_hash_decl:
FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(YaUU,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YkQ1 {F}(s t:state 64 F)dst ret(frame:state 64 F->Prop):
code s=Yi ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
(forall before after, (forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory after a=memory before a) ->
globals after=globals before ->memaddrs after=memaddrs before ->be after=be before ->frame before ->frame after) ->
(forall entry final value handle root,reached Yak9 s YaUU entry ->
Ya s(strlit "m")handle ->memory s handle=Word root ->root<>n2w 0 ->Ya entry(strlit "node")root ->
entry=set_locals(locals entry)(dec_clock(set_var(strlit "root")(ValWord root)s)) ->
evaluate(YaUU,entry)=(Some(panSem.Return value),final) ->frame s ->frame final) ->
frame s ->evaluate(Yak9,s)=(Some(panSem.Return ret),t) ->frame t.
Proof.
intros Code Out Fit Frame Hash Own Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(v & last & Read & _ & Visit & Tail & Outer).
destruct(YaEa s v Read)as(handle & root & Handle & Root & ->).
destruct(decide(root=n2w 0))as[Zero|Nonzero].
- subst root;destruct(empty_index_root_around s t handle dst ret Code Handle Root Out Fit Run)
as(Globals & Keep);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _);exact(Frame s t Keep Globals D Byte Own).
- set(entry:=set_var(strlit "root")(ValWord root)s)in *.
assert(RootWord:Ya entry(strlit "root")root).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(NotZero:bool_decide(root=n2w 0)=false).
{ destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
lazymatch type of Tail with evaluate(Seq ?first ?rest,_)=_=>set(test:=first)in * end.
assert(Test:evaluate(test,entry)=(None,entry)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite RootWord;cbn[ValWord asm.word_cmp];rewrite NotZero;reflexivity. }
assert(Path:reached Yak9 s nonempty_root_hash entry).
{ eapply reached_child;[exact Visit|apply seq_right_run;exact Test]. }
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,Test in Tail.
destruct(Yry _ _ _ _ _ _ _ _ _ _ Path Tail)
as(vs & body & ls & rt & value & z & finish & Args & Found & At & Digest & _ & CopyAt & CopyTail & End).
pose proof(YN _ _ Code _ _ Path)as C.
pose proof(Yai _ _ _ _ _ _ _ _ _ C replay_hash_decl Found)as ->.
cbn[extra.OPT_MMAP eval]in Args;rewrite RootWord in Args;injection Args as <-.
unfold lookup_code in Found;rewrite C,replay_hash_decl in Found;destruct(_ && _)%bool in Found;[injection Found as <- _|discriminate Found].
pose proof(Hash _ _ _ handle root At Handle Root Nonzero ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)eq_refl Digest Own)as Oz.
lazymatch type of CopyTail with evaluate(Seq ?copy ?last,?following)=_=>set(after:=following)in *;
destruct(YaB copy last after finish ret eq_refl CopyTail)as(mid & Copy & Ret)end.
destruct(Yly mid finish(panLang.Const(n2w 0))(n2w 0)ret eq_refl Ret)as(-> & ->).
assert(O:Ya after(strlit "out")dst).
{ unfold after,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out. }
pose proof(YN _ _ Code _ _ CopyAt)as Co.
pose proof(Qee.copy_call_range after mid(Var Local(strlit "out")) (Var Local(strlit "h"))
(panLang.Const(n2w 32))dst 32 Co O eq_refl eq_refl Fit Copy)as Keep.
lazymatch type of Copy with evaluate(?call,_)=_=>
pose proof(Qik.globals_check_sound _ YzT call eq_refl after mid None Co Copy)as Globals end.
rewrite Outer,End.
apply(Frame z).
+ intros a Low;change(memory mid a=memory after a);apply Keep;exact Low.
+ exact Globals.
+ exact(proj1(evaluate_invariants _ _ _ _ Copy)).
+ exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Copy)))).
+ exact Oz.
Qed.
End QdnT.

Module Qb9c.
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
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QboQ QbtA Qcqo QaJG Qak5 QL0 QbY Qaw QlP Qjs Qm1 Qe5 QaGR Qfx QbyK Qh2.
Import QcVA QzX QO8.
Theorem YkRY {F}(s t:state 64 F)hp sp frames live kinds:
mapped s ->Y7 s ->YmP s sp frames ->YJa s hp live kinds ->
Yagc s frames hp live kinds ->
YbY s Yc3 Yc2 YF ->
evaluate(fill_encoding_loop,s)=(None,t) ->forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->~Yvg live kinds a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t hp sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t hp sp frames Same M Arena Pack Pool Frames Layout E.
change(evaluate(While(Cmp asm.NotEqual(Var Local YbF)(panLang.Const(n2w 0)))Yj0,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as <-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(Yj0,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(YfQ Yj0 eq_refl _ _ _ Run)as Bad;destruct r;contradiction || discriminate E. }
destruct frames as[|q rest].
{ destruct Pack as(_ & _ & Top & _);cbn[eval]in G;rewrite Top in G;injection G as <-;contradiction Nz;reflexivity. }
destruct(YfSe(dec_clock s)u hp sp q rest live kinds M Arena Pack Pool Frames Layout Run)
as(after & ptr & next & Pa & Po & Fs & Grow & Old).
assert(Mu:mapped u)by(exact(YP _(dec_clock s)_ _ Run M)).
assert(Au:Y7 u)by(exact(YbSj(dec_clock s)u None M Arena Run Logic.I)).
assert(Lu:YbY u Yc3 Yc2 YF)by(exact(Yhne(dec_clock s)u(proj1 M)Layout Run)).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in *;lia).
intros a Low End Outside;rewrite(IH(clock u)Short u t next ptr after eq_refl Mu Au Pa Po Fs Lu E a Low ltac:(lia)Outside);exact(Old a Low End Outside).
Qed.
End Qb9c.

Module QcWD.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qad Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L QEE.
Import Qam Qmj QcJ QapR Q1f Qc0 Qav QlM.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret:
(forall v,eval s x=Some v ->exists w,v=ValWord w) ->
(forall v,eval s y=Some v ->exists w,v=ValWord w) ->
evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->
exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a & ->);destruct(Y _ eq_refl)as(b & ->);intros[= <- <-];exists a,b;auto.
Qed.
Import Q75.
Theorem Yi05 {F} root(start s t:state 64 F)node ret:
mapped start ->reached root start(Yh guestFn_node_rlp)s ->Ya s(strlit "node")node ->
memory s node=panSem.Word(n2w 0) ->memory s(node+n2w 8)%w=panSem.Word(n2w 0) ->
evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->False.
Proof.
intros M At Nd EmptyTag EmptyCache E;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
pose proof(Yyq s node 8(n2w 0)v Nd EmptyCache Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in *;destruct(Y3u entry last g early later ret eq_refl Run)as(w & G & More)end.
assert(K:Ya entry(strlit "cached")(n2w 0))by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;injection G as <-.

lazymatch type of More with context[evaluate(Seq ?test(Seq ?call ?end_),_)]=>
destruct(YaB test _ entry last ret eq_refl More)as(u & Test & Tail)end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
lazymatch type of Test with context[if is_wf_shape _ _ then ?x else None]=>change(if is_wf_shape(structs entry)One then x else None)with(eval entry(Yle 0))in Test end.
destruct(eval entry(Yle 0))as[val|]eqn:ReadTag;[|discriminate Test].
assert(V:val=ValWord(n2w 0))by(apply(Yyq entry node 0 _ val N);[rewrite(proj1 WORD_ADD_0);exact EmptyTag|exact ReadTag]).
rewrite V in Test.
change(evaluate(Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)],entry)=(None,u))in Test.
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(extra.OPT_MMAP _ _)eqn:A;[|discriminate Test].
change(code entry)with(code s)in Test;rewrite C in Test;unfold lookup_code in Test;rewrite mpt_fail_lookup in Test.
destruct(_ && _)%bool;[|discriminate Test];destruct(clock entry=?0);[discriminate Test|];rewrite fix_clock_evaluate in Test.
lazymatch type of Test with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]z]eqn:B end;[destruct r|];try discriminate Test;eapply Yc3x;exact B.
Qed.
End QcWD.

Module QcWE.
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
Import Qanw Qal2 Qaoz QxL Qx4 QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QbCh QaSo QboP Qak5 QL0 Qad QbY Qaw QlP Qayf QnI QnY QJ Qbl QNI QyT Qaqg QbmV Qan.
Import Parameters.
Import QbCi QaJG QaBh QwB.
Import Qab QzX QO8 Qb9c QbtA QbCf.
Theorem YlPx {F}(s t:state 64 F)hp live kinds node ret:
mapped s ->Y7 s ->YJa s hp live kinds ->live node ->memory s node<>panSem.Word(n2w 0) ->
YbY s Yc3 Yc2 YF ->
Ya s(strlit "node")node ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->~Yvg live kinds a ->memory t a=memory s a.
Proof.
intros M Arena Pool In NonHash Lay Node Run.
pose proof Pool as(Hp & Blocks & Graph & Floor & _).
pose proof Arena as(p & fp & sp & (P & _) & _ & Cap & _);unfold Yo in Hp;rewrite Hp in P;injection P as <-.
pose proof(YdsY s hp live kinds node M Pool Cap In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=YnA(kinds node))in Tag;subst k.
destruct(YgW2 _ s s t node hp live kinds ret Input M Arena Hp Node Blocks In Mem ltac:(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia) (reached_root _ _)Run)
as(fr & head & post & next & At & Loop & Stack & Next & Data & Cur & Child & Old & Exit & Ar & next' & Next' & Grow).
unfold Yo in Next;rewrite Next in Next';injection Next' as <-.
pose proof(YcO2 s head hp next live kinds Pool(proj1 Grow)Next Old)as PH.
assert(Frames:Yagc head[fr]next live kinds).
{ pose proof Stack as(_ & Lo & _ & _ & _ & _ & End);change(w2n fr+48<=scratchEnd)in End.
split;[|intros p I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]]. }
pose proof(YkRY head post next fr[fr]live kinds(path_mapped _ _ _ _ M At)Ar Stack PH Frames
(Yc3M s head _(proj1 M)At Lay)Loop)as Keep.
intros a A B C;rewrite Exit,(Keep a A ltac:(lia)C);exact(Old a B).
Qed.
End QcWE.

Module QcWF.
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
Import Qanw Qal2 Qaoz QxL Qx4 QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QbCh QaSo QboP Qak5 QL0 Qad QbY Qaw QlP Qayf QnI QnY QJ Qbl QNI QyT Qaqg QbmV Qan.
Import Parameters.
Import QbCi QaJG QaBh QwB.
Import Qab QzX QO8 Qb9c QbtA QbCf.
Import QcWD QcWE Qa0S QaS QdK QbP ProtectedGlobal Qa2.
Theorem YlQb {F} root(start s t:state 64 F)hp live kinds node ret:
mapped start ->reached root start(Yh guestFn_node_rlp)s ->Y7 s ->
YJa s hp live kinds ->live node ->
Ya s(strlit "node")node ->YbY s Yc3 Yc2 YF ->
evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\Yo t next /\
w2n hp<=w2n next<=w2n Yy /\YbY t Yc3 Yc2 YF /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->~Yvg live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Layout Run.
pose proof Pool as(Hp & _);pose proof Arena as(h & fp & sp & (H & _) & _ & Cap & _);unfold Yo in Hp;rewrite Hp in H;injection H as <-;change(w2n hp<=w2n Yy)in Cap.
destruct(Yc6B root start s t node ret M At Nd Run)as(ptr & len & -> & Arms).
destruct Arms as[(Mem & G & D)|(en & z & rv & Ent & N & Same & Miss & Fill & Mem & G & D)].
- exists ptr,len,hp;split;[reflexivity|split;[unfold Yo;now rewrite G|split;[lia|split;[unfold YbY in *;now rewrite G|intros;now rewrite Mem]]]].
- pose proof(path_mapped _ _ _ _ M Ent)as Me.
assert(Floor:YaG(w2n hp)(globals en))by(rewrite Same;exists hp;repeat first[assumption|split|lia]).
destruct(Yp8 _(Ytr _)_(Ydu9 _)_ Yeti en z _ Me Floor Fill Logic.I)as(next & Hn & Grow & Bound).
assert(Lay:YbY en Yc3 Yc2 YF)by(now rewrite Same).
assert(Tag:memory s node<>panSem.Word(n2w 0)).
{ intro T;rewrite Same in Miss;exact(Yi05 root start s t node _ M At Nd T Miss Run). }
assert(Keep:forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->~Yvg live kinds a ->memory z a=memory en a).
{ apply(YlPx en z hp live kinds node rv Me);try assumption;rewrite Same;assumption. }
exists ptr,len,next;split;[reflexivity|split;[unfold Yo;now rewrite G|split;[lia|split]]].
+ unfold YbY;rewrite G;destruct Lay as(St & Pad & A & P & H1 & H2).
split;[|split;[|auto]].
* rewrite(YbD _ _(Ybw(strlit "keccak_st")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)en z _(proj1 Me)Fill);exact St.
* rewrite(YbD _ _(Ybw(strlit "keccak_pad")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)en z _(proj1 Me)Fill);exact Pad.
+ intros a A B C;rewrite Mem,(Keep a A B C),Same;reflexivity.
Qed.
End QcWF.

Module QcWG.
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
Import Qanw Qal2 Qaoz QxL Qx4 QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QbCh QaSo QboP Qak5 QL0 Qad QbY Qaw QlP Qayf QnI QnY QJ Qbl QNI QyT Qaqg QbmV Qan.
Import Parameters.
Import QbCi QaJG QaBh QwB.
Import Qab QzX QO8 Qb9c QbtA QbCf.
Import QcgH QaTD Qee Qwe QaM QaXI QbL QaJ QaJA Q3z QaS QaF3 QCa QaF.
Theorem Ykkc {F}(s t:state 64 F)a node dst len ret:
code s=Yi ->YbY s Yc3 Yc2 YF ->
Ya s(strlit "node")node ->Ya s(strlit "h")dst ->
eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->
a<>(node+n2w 24)%w ->w2n YF<=w2n a ->w2n a+8<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros C(St & Pad & As & Ap & Rs & Rp)Node Dst Len AwayNode S Base Fit E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl E)as(u & Hash & Tail)end.
pose proof(Yhv _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Store & Done).
destruct(YbE u v _(Var Local(strlit "h"))_ dst(Ybc u _ _ _ Nu)Du Store)as(_ & W & Away).
destruct(Ybi _ _ _ _ Store)as(Lv & Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(Yly v t _ _ _ Dv Done)as[-> ->].

change(memory v a=memory s a);rewrite Away by exact AwayNode.
exact(Ybts s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.

Theorem YhAT {F}(s t:state 64 F)a node hp ptr len ret:
code s=Yi ->YbY s Yc3 Yc2 YF ->
Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->
FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
a<>(node+n2w 24)%w ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->
evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C(St & Pad & As & Ap & Rs & Rp)Hp Bound Node Pair AwayNode S Base E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(YdK(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p & Gp & Room & Limit & -> & Mem & Glob).
change(Yo s p)in Gp;unfold Yo in Gp,Hp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Scratch:YbY en Yc3 Yc2 YF).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord Yc3));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord Yc2));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
pose proof(Ykkc en fin a node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len AwayNode S Base ltac:(pose proof(w2n_lt Yy);lia)Tail)as K.
change(memory fin a=memory s a);rewrite K;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End QcWG.

Module QdnU.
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
Import Qanw Qal2 Qaoz QxL Qx4 QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QbCh QaSo QboP Qak5 QL0 Qad QbY Qaw QlP Qayf QnI QnY QJ Qbl QNI QyT Qaqg QbmV Qan.
Import Parameters.
Import QbCi QaJG QaBh QwB.
Import Qab QzX QO8 Qb9c QbtA QbCf.
Import QcgH QaTD Qee Qwe QaM QaXI QbL QaJ QaJA Q3z QaS QaF3 QCa QaF.
Import Qaf QEE QcWF QcWG Qakw.
Theorem YlQE {F}(root:prog 64)(start s t:state 64 F)hp live kinds node ret:
mapped start ->reached root start YadD s ->Y7 s ->YJa s hp live kinds ->
live node ->Ya s(strlit "node")node ->YbY s Yc3 Yc2 YF ->
evaluate(YadD,s)=(Some(panSem.Return ret),t) ->
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->~Yvg live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Layout E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YlQb root start en z hp live kinds node val M Enter Arena Pool In N Layout Run)as(ptr & len & next & -> & Hp & Grow & Scratch & First).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).

intros a Lo Hi Apart.
assert(Away:a<>(node+n2w 24)%w).
{ intros ->;apply Apart;exists node;split;[exact In|].
pose proof Pool as(_ & Blocks & _);pose proof(proj1 Blocks node In);pose proof(Yoo(kinds node)).
rewrite Yq;pose proof(w2n_lt hp);lia. }
change(memory last a=memory en a).
rewrite(YhAT after last a node next ptr len ret(YN _ _(proj1 M)_ _ Site)Scratch Hp(proj2 Grow)Na eq_refl Away Lo ltac:(lia)Tail).
exact(First a Lo Hi Apart).
Qed.
End QdnU.

Module QdnV.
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
Import Qanw Qal2 Qaoz QxL Qx4 QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QbCh QaSo QboP Qak5 QL0 Qad QbY Qaw QlP Qayf QnI QnY QJ Qbl QNI QyT Qaqg QbmV Qan.
Import Parameters.
Import QbCi QaJG QaBh QwB.
Import Qab QzX QO8 Qb9c QbtA QbCf.
Import QcgH QaTD Qee Qwe QaM QaXI QbL QaJ QaJA Q3z QaS QaF3 QCa QaF.
Import Qaf QEE QcWF QcWG Qakw.
Import QdnU Qol.
Theorem YlP7 {F}root(start s t:state 64 F)hp live kinds node ret:
mapped start ->reached root start(Yh guestFn_node_hash)s ->Y7 s ->YJa s hp live kinds ->
live node ->Ya s(strlit "node")node ->YbY s Yc3 Yc2 YF ->
evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->~Yvg live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Lay E a A B C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yyq s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity).
assert(Next:reached root start YadD en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YlQE root start en last hp live kinds node ret M Next Arena Pool In
ltac:(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd)Lay Run a A B C).
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;reflexivity.
Qed.
End QdnV.

Module QdnW.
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
Import Qanw Qal2 Qaoz QxL Qx4 QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QbCh QaSo QboP Qak5 QL0 Qad QbY Qaw QlP Qayf QnI QnY QJ Qbl QNI QyT Qaqg QbmV Qan.
Import Parameters.
Import QbCi QaJG QaBh QwB.
Import Qab QzX QO8 Qb9c QbtA QbCf.
Import QcWD QcWE Qa0S QaS QdK QbP ProtectedGlobal Qa2.
Definition Yeow:=Yp4(Yp4 Ydu8(strlit "_node_rlp_fill")) (strlit "node_rlp").
Local Example digest_floor_check:arena_check Yeow(Yh guestFn_node_hash)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkPV {F}(s t:state 64 F)low ret:
mapped s ->YaG low(globals s) ->evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->
YaG low(globals t).
Proof.
intros M A R;assert(Env:@YtB(YaG low)F Yeow).
{ unfold Yeow;apply YCI;[apply Ytr|];apply YCI;[apply Ytr|apply Ydu9]. }
exact(Yp8 _(Ytr low)_ Env _ digest_floor_check s t _ M A R Logic.I).
Qed.
End QdnW.

Module Qb9d.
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
Import QT QN QQ Qab QU QzX QO8 Qaw QbY Qan QaS QdnT QdnV QdnW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yhq3 {F}(s t:state 64 F)h hp node dst live kinds floor(keep:word 64->Prop)ret:
mapped s ->Y7 s ->YJa s hp live kinds ->(node=n2w 0 \/ live node) ->
Ya s(strlit "m")h ->memory s h=Word node ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
YbY s Yc3 Yc2 YF ->
YaG floor(globals s) ->
(forall a,keep a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) /\w2n YF<=w2n a /\w2n a+8<=w2n hp /\~Yvg live kinds a) ->
evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
YaG floor(globals t) /\forall a,keep a ->memory t a=memory s a.
Proof.
intros M Arena Pool Live Handle Root Out Fit Lay Alloc Sep E.
refine(YkQ1 s t dst ret(fun u=>YaG floor(globals u) /\forall a,keep a ->memory u a=memory s a)
(proj1 M)Out Fit _ _(conj Alloc(fun _ _=>eq_refl))E).
- intros before after Words G _ _(A & Old);split;[now rewrite G|intros a K;rewrite Words by exact(proj1(Sep a K));exact(Old a K)].
- intros en fin value handle root At Hm R NZ N Same Run _.
unfold Ya in Handle,Hm;rewrite Handle in Hm;injection Hm as <-;rewrite Root in R;injection R as <-.
destruct Live as[Z|In];[contradiction|].
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ M At)).
split.
+ apply(YkPV en fin floor value Me);[rewrite Same;exact Alloc|exact Run].
+ intros a K;destruct(Sep a K)as(_ & A & B & C).
rewrite(YlP7(Yh guestFn_mpt_root)s en fin hp live kinds node value M At
ltac:(rewrite Same;exact Arena)ltac:(rewrite Same;exact Pool)In N ltac:(rewrite Same;exact Lay)Run a A B C),Same;reflexivity.
Qed.
End Qb9d.

Module QcrK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QU QN QT Qad QzX QO8 Qaw QbY Qan QaS Qb9d Qby4 QaQo QaQp QapC QaAy QaL Qcd QeE QaQq Qar Qaq Qa4 Qat Qakw.
Open Scope N_scope.
Import Qis QapX Qbq9 Qaz2 QlG Qao Qa3 QJ QeV Qd7 Qae Qbz Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation rootbody:=(Yh guestFn_mpt_root).
Local Example root_lookup:FLOOKUP Yi(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\Yeu(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
End QcrK.

Module QcWH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qax Qae QbY Qan QG Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbi Qjr QbY Qau QhQ Qpq Qjv.
Import Qiq QcL Qai Qaw QbG Qct Qf9.
Local Definition YaKr(p:prog 64):=match p with
|Dec k _(panLang.Load _ _) (Seq(If _ _ _) (DecCall _ _ name _ _))=>bool_decide(k=strlit "root" /\name=strlit "node_hash")
|_=>false end.
Example early_root_exclusion:forallb(YaE YaKr YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye8C {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site YaKr YIr a=true ->YaKr p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ early_root_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Ylf1 {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YaKr p=true ->reached QG.entry_call s p u ->
YbY u Yc3 Yc2 YF.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ye8C Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ye8C Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ye8C YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
exact(Yaaj entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Local Example root_arena_exclusions:
forallb(YaE YaKr YlE)(functions guestAst)=true /\
forallb(YaE YaKr Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yktz {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->reached QG.entry_call start(Yh guestFn_mpt_root)s ->
Y7 s /\YbY s Yc3 Yc2 YF.
Proof.
intros M B U P R;split;[|exact(Ylf1 start s(Yh guestFn_mpt_root)M B eq_refl R)].
destruct root_arena_exclusions as(A & I).
refine(YkX YaKr start s(Yh guestFn_mpt_root)0 A I eq_refl eq_refl _ _ _ M B U P eq_refl R(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QcWH.

Module QcWI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QU QN QT Qad QzX QO8 Qaw QbY Qan QaS Qb9d Qby4 QaQo QaQp QapC QaAy QaL Qcd QeE QaQq Qar Qaq Qa4 Qat Qakw.
Open Scope N_scope.
Import Qis QapX Qbq9 Qaz2 QlG Qao Qa3 QJ QeV Qd7 Qae Qbz Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation rootbody:=(Yh guestFn_mpt_root).
Local Example root_lookup:FLOOKUP Yi(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\Yeu(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QcrK QaBz QaCE Qaq8.
End QcWI.

Module QdnX.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QU QN QT Qad QzX QO8 Qaw QbY Qan QaS Qb9d Qby4 QaQo QaQp QapC QaAy QaL Qcd QeE QaQq Qar Qaq Qa4 Qat Qakw.
Open Scope N_scope.
Import Qis QapX Qbq9 Qaz2 QlG Qao Qa3 QJ QeV Qd7 Qae Qbz Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation rootbody:=(Yh guestFn_mpt_root).
Local Example root_lookup:FLOOKUP Yi(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\Yeu(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QcrK QaBz QaCE Qaq8.
Import Parameters.
Import Qc5 QcWH QcWI QG QbG Qai Qaa.
End QdnX.

Module QdnY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa38 Qbel Qa9o Q0o QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QbN Qac Qasv QaY Qd9 Q93 Qcr QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QaK9 QcrD QbF7 QbjB QbJp QcrE QaAN QcrF QgM Qaq8 Qblg QcB QbG Qai Qan Qdj Qs1 QbK QiO QbaI Qavk.
Import QyT.
Import QcrG QcrH QaC1 Qar QaN.
Import QcEx QcrI Qb9b QaBi QapX QtX Qad QaQq QaQo QaQp QapC Qae Qar5 Qcd.
Import QaG.
Import Qab.
Theorem Yhuj {F}(start en caller:state 64 F) (cache roots upper ws:word 64)lo hi protect ls rt:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n upper<=w2n cache ->w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yp1 start en ws lo hi ->
(forall s,lreach replay en account_tail s ->Ya s(strlit "cache")cache) ->Ya caller(strlit "new_roots")roots ->
(forall out,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->Ygm out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(YcA start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en YapQ x ->clock caller<clock x ->exists row,Ya x(strlit "sw")(Yv row) /\Ybb x cache row /\Yas row=20) ->
(forall st,lreach replay en Y2z st ->clock caller<clock st ->Ypl en ws hi st /\YyT cache roots protect st) ->
lreach replay en Ybm1 caller ->QJ.entry_call caller(strlit "mpt_root")[Var Local(strlit "state_mpt");Var Local(strlit "out")](Yh guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
exists h hp out root live kinds,Ya body(strlit "m")h /\YlP body h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,YaM body hp row ->(Yv row=cache \/Ya caller(strlit "new_roots")(Yv row)) ->
forall w,YAT body h hp root(n2w 1)live kinds w ->YCs hp row w.
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History At Enter body.
destruct(YflP en caller At)as(s & Visit & Path & Mark).
pose proof(YaH _ _ _ _(Yac _ _ _ _ Path))as Time.
destruct(Yfmz start en s cache roots upper ws lo hi protect M B P S En U Floor Space Hp Lim Fit Hi Ws Layout Visit
(fun st Make Prior=>History st Make ltac:(lia)))as(h & out & Handle & Hash & Graph).
pose proof(Yfmf start en s caller cache roots upper h out(n2w 1)_ M B Sites Constants P S En Visit Handle(Cache s Visit)(Scratch out Hash)Order ltac:(lia)Nib Items Graph Path Mark)as Done.
assert(H:Ya caller(strlit "state_mpt")h)by(unfold Ya;rewrite(YiQ _ _ _ _ _(proj2 ProofBatch0064.QaK9.account_checked)Path);exact Handle).
destruct(Yhul en caller cache roots upper h out _ ls rt(path_mapped _ _ _ _ M En)At eq_refl Roots H Done Enter)as(hp & root & live & kinds & Arg & G & Ns & Away).
exists h,hp,out,root,live,kinds;exact(conj Arg(conj G(conj Ns Away))).
Qed.
End QdnY.

Module QdnZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa38 Qbel Qa9o Q0o QJ Qaf Qa3 QQ QG Qaa Qao QN QT QdP Qcw QbN Qac Qasv QaY Qd9 Q93 Qcr QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QaK9 QcrD QbF7 QbjB QbJp QcrE QaAN QcrF QgM Qaq8 Qblg QcB QbG Qai Qan Qdj Qs1 QbK QiO QbaI Qavk.
Import QyT.
Import QcrG QcrH QaC1 Qar QaN.
Import QcEx QcrI Qb9b QaBi QapX QtX Qad QaQq QaQo QaQp QapC Qae Qar5 Qcd.
Import QaG.
Import QdnS Qblk QaZS Qawn QbNF QdnX QdnY QlG.
Local Definition root_call(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Example root_sites:List.filter root_call(subs replay)=[Qblk.digest;Ybm1].
Proof. vm_compute;reflexivity. Qed.
Import Qab.
Theorem YkHs {F}(start en caller:state 64 F) (cache roots upper ws:word 64)lo hi protect p args ls rt:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n upper<=w2n cache ->w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yp1 start en ws lo hi ->
(forall s,lreach replay en account_tail s ->Ya s(strlit "cache")cache) ->Ya caller(strlit "new_roots")roots ->
(forall out,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->Ygm out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(YcA start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en YapQ x ->clock caller<clock x ->exists row,Ya x(strlit "sw")(Yv row) /\Ybb x cache row /\Yas row=20) ->
(forall st,lreach replay en Y2z st ->clock caller<clock st ->Ypl en ws hi st /\YyT cache roots protect st) ->
(forall st,lreach replay en Y2m st ->clock caller<clock st ->Ypl en ws hi st /\YyT cache roots protect st) ->
lreach replay en p caller ->YJ p(strlit "mpt_root")args ->QJ.entry_call caller(strlit "mpt_root")args(Yh guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
exists h hp out root sec live kinds,Ya body(strlit "m")h /\YlP body h hp out root sec live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,YaM body hp row ->(Yv row=cache \/Ya caller(strlit "new_roots")(Yv row)) ->
forall w,YAT body h hp root sec live kinds w ->YCs hp row w.
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History Storage At Here Enter body.
assert(Mark:root_call p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(In:List.In p(List.filter root_call(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite root_sites in In;destruct In as[<-|[<-|[]]];destruct Here as(_ & <-).
- destruct(YllM start en caller ws cache lo hi cache roots upper protect U ltac:(lia)ltac:(lia)M B P S Sites En Floor Space Hp Lim Fit Hi Ws Layout At Storage)
as(h & hp & out & root & live & kinds & H & G & Ns & Away).
pose proof(YcV _ _ _ _(proj1(path_mapped _ _ _ _ M En))At)as C.
destruct(Ydi caller _ _ _ ls rt _ _ _ 0%nat _ _ C Enter Qb9b.root_decl eq_refl eq_refl)as(w & _ & Ev & Arg).
change(Ya caller(strlit "mpt")w)in Ev;unfold Ya in Ev,H;rewrite H in Ev;injection Ev as <-.
exists h,hp,out,root,(n2w 1),live,kinds;split;[exact Arg|split;[exact G|split;[exact Ns|]]].
intros row Row Cases x In;apply(Away row(proj1(YhL body caller hp row eq_refl Row)));[destruct Cases as[Eq|Local];[auto|right;unfold Ya in Local,Roots;rewrite Roots in Local;now injection Local]|exact In].
- destruct(Yhuj start en caller cache roots upper ws lo hi protect ls rt M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History At Enter)
as(h & hp & out & root & live & kinds & Arg & G & Ns & Away);exists h,hp,out,root,(n2w 1),live,kinds;exact(conj Arg(conj G(conj Ns Away))).
Qed.
End QdnZ.

Module Qdn0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QU QN QT Qad QzX QO8 Qaw QbY Qan QaS Qb9d Qby4 QaQo QaQp QapC QaAy QaL Qcd QeE QaQq Qar Qaq Qa4 Qat Qakw.
Open Scope N_scope.
Theorem YlQo {F}(s t:state 64 F)h hp out root sec live kinds row fence dst ret:
mapped s ->Y7 s ->YlP s h hp out root sec live kinds ->
Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
YbY s Yc3 Yc2 YF ->
YaG(w2n fence)(globals s) ->YaM s fence row ->
w2n YF<=w2n(Yv row) ->
(forall x,YAT s h hp root sec live kinds x ->YCs hp row x) ->
(forall b n a,YV row b n ->YA b n a ->w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->
evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
YaG(w2n fence)(globals t) /\YaM t fence row.
Proof.
intros M Arena Graph H Out Fit Lay Alloc Row Low Apart Outside E.
destruct Graph as(Hp & _ & _ & _ & _ & _ & Blocks & Floor & (Data & _) & (Root & _) & Live & _).
assert(Pool:YJa s hp live kinds)by(apply Yep0;exact(conj Hp(conj Blocks(conj Floor Data)))).
pose proof Alloc as(top & Top & Bound & _);unfold Yo in Hp;rewrite Hp in Top;injection Top as <-.
set(keep:=fun a=>exists b n,YV row b n /\YA b n a).
destruct(Yhq3 s t h hp root dst live kinds(w2n fence)keep ret M Arena Pool Live H Root Out Fit Lay Alloc
ltac:(intros a(b & n & Seg & Cell);destruct(YaoK s fence row b n a(proj1 Row)Seg Cell);split;[exact(Outside b n a Seg Cell)|split;[lia|split;[lia|exact(Ydlt s h hp root sec live kinds row b n a Blocks Apart Seg Cell)]]])E)as(Final & Words).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
split;[exact Final|apply(Yed s t fence row Row D Byte)].
intros b n a Seg Cell;apply Words;exists b,n;auto.
Qed.
End Qdn0.

Module Qdn1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QU QN QT Qad QzX QO8 Qaw QbY Qan QaS Qb9d Qby4 QaQo QaQp QapC QaAy QaL Qcd QeE QaQq Qar Qaq Qa4 Qat Qakw.
Open Scope N_scope.
Import Qdn0 QaBi Qby2 QaBz QcEv Qa3 Qao QJ Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qbrb QaDJ Qbo6 Qaq8.
Import QcrK Qbq9 QaCE QcWI QlG Qaz2 QapX Qbm5.
Import Qae.
Theorem YkHt {F}(en gate caller t:state 64 F)cache roots upper external hi bound p args ls rt ret:
mapped en ->Ya en(strlit "out")external ->w2n external+32<=w2n cache ->w2n cache<=w2n roots ->
YMy en(strlit "out")32(w2n upper) ->YaG(w2n upper)(globals en) ->w2n YF<=hi ->hi<=w2n cache ->
lreach replay en YoY gate ->Ya gate(strlit "new_roots")roots ->lreach YoY gate p caller ->YJ p(strlit "mpt_root")args ->
QJ.entry_call caller(strlit "mpt_root")args(Yh guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
evaluate(Yh guestFn_mpt_root,body)=(Some(panSem.Return ret),t) ->
(forall q st,lreach YoY gate q st ->clock t<clock st ->YyT cache roots(YEI cache)st) ->
Y7 body ->YbY body Yc3 Yc2 YF ->
(exists h hp scratch root sec live kinds,Ya body(strlit "m")h /\YlP body h hp scratch root sec live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,YaM body hp row ->(Yv row=cache \/Ya caller(strlit "new_roots")(Yv row)) ->
forall x,YAT body h hp root sec live kinds x ->YCs hp row x) ->
YE9 cache roots(YEI cache)bound caller ->Ypl en upper hi caller ->
YE9 cache roots(YEI cache)bound t /\Ypl en upper hi t.
Proof.
intros M External Gap Order Placed Init Low Floor Begin Roots At Here Enter body Run Prior Arena Layout(h & hp & scratch & root & sec & live & kinds & Handle & Graph & Nodes & Cells) (Alloc & a & b & A & B & X & Y & R & Q & Apart & P) (Reg & Old).
pose proof(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Begin At)as Full.
assert(Ms:mapped body)by exact(path_mapped _ _ _ _ M(Yac _ _ _ _ Full)).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock caller-1)in Time.
destruct(YkHS en gate caller cache roots external(YEI cache)(clock t)p args(Yh guestFn_mpt_root)ls rt M External Gap Order Begin At Here Enter ltac:(lia)Prior)as(dst & _ & Out & Fit & Away).
destruct Alloc as(top & Pt & Grow & Cap);pose proof(proj1 Graph)as Hg;unfold Yo in Hg;change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord hp))in Hg;rewrite Hg in Pt;injection Pt as <-.
split.
- assert(Keep:forall row,YaM caller bound row ->(Yv row=cache \/Yv row=roots) ->YaG(w2n bound)(globals t) /\YaM t bound row).
{ intros row Row Tag;pose proof(YhL caller body bound row eq_refl Row)as Rb.
eapply(YlQo body t h hp scratch root sec live kinds row bound dst ret Ms Arena Graph Handle Out Fit Layout ltac:(exists hp;exact(conj Hg(conj Grow Cap)))Rb ltac:(destruct Tag as[->| ->];lia)).
- apply(Cells _(Ya2H body bound hp row Rb Grow));destruct Tag as[E|E];[auto|right;rewrite E;exact(YbOQ gate caller roots p Roots At)].
- exact(fun base n w=>Away bound row base n w(proj1 Row)Tag).
- exact Run. }
destruct(Keep a R(or_introl A))as(Next & First);pose proof(proj2(Keep b Q(or_intror B)))as Second.
split;[exact Next|exists a,b;repeat first[assumption|split]].
- destruct(YkHR en caller(w2n upper)p args(proj1 M)Init Placed Full Here)as(addr & ex & Field & Addr & Fresh & Extent).
destruct(Ydi caller _ _ _ ls rt _ _ _ 1%nat _ ex(proj1 Ms)Enter(proj1 QcrK.root_lookup)eq_refl Field)as(actual & _ & Ev & Local).
rewrite Addr in Ev;injection Ev as <-;unfold Ya in Out,Local;rewrite Out in Local;injection Local as <-.
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & Fd & (Data & _) & (Root & _) & Live & _).
assert(Pool:YJa body hp live kinds)by(apply Yep0;exact(conj Hg(conj Blocks(conj Fd Data)))).
pose proof Reg as(top & Hreg & Bound & _);rewrite Hg in Hreg;injection Hreg as <-.
destruct(Yhq3 body t h hp root dst live kinds(w2n upper)(fun a=>hi<=w2n a /\w2n a+8<=w2n upper)ret Ms Arena Pool Live Handle Root Out ltac:(pose proof(w2n_lt Yy);lia)
Layout Reg ltac:(intros w(L & U);split;[left;lia|split;[lia|split;[lia|intros(n & In & Offset);specialize(Nodes n In);lia]]])Run)as(Next & W).
split;[exact Next|intros w L U;rewrite(W w(conj L U));exact(Old w L U)].
Qed.
End Qdn1.

Module QcEA.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb2p Qchg Qcrw Qby2 Qb2q Qd9.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qbm5.
Import QcWt QcWv QcWz QtX QaZS QbNF QbfN QaK9 Qbel Qa8b Qchm Qa9o Qbrb QbG Qai Qan Qdj QbK Qs1 QcB QyT.
Import QdnZ Qdn1 QcEv QcWH Qaz2 QlG Qb9b QbaI Qam.
Import Qc5.
Theorem YgSH {F}(start en copied gate caller last:state 64 F)cache roots upper bs row storage ws lo hi bound external p args pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ygw start ->reached QG.entry_call start replay en ->
Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ybb en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yaj en bs 72(Yv row) ->w2n bs+40<=w2n cache ->
Yaj en bs 32(Yv storage) ->w2n upper<=w2n cache ->Ybb en upper storage ->Yas storage=20 ->
Yp1 start en ws lo hi ->hi<=w2n(Yv storage) ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
lchild replay en YDN copied ->lchild YDN copied YoY gate ->
Ya copied(strlit "cache")cache ->Ya gate(strlit "new_roots")roots ->w2n cache<=w2n roots ->
Ya en(strlit "out")external ->w2n external+32<=w2n cache ->YMy en(strlit "out")32(w2n upper) ->
lreach YoY gate p caller ->YJ p(strlit "mpt_root")args ->QJ.entry_call caller(strlit "mpt_root")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall q st,lreach YoY gate q st ->clock last<clock st ->YbxF en cache roots upper hi st) ->
YE9 cache roots(YEI cache)bound caller ->Ypl en upper hi caller ->
YE9 cache roots(YEI cache)bound last /\Ypl en upper hi last.
Proof.
intros M B Constants P S Sites En Hp Al Lim Row Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws Copy New Cache Roots Order External Gap Placed At Here Enter Run History Tables Reg.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First;pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ First(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Second At))as All.
assert(Time:clock last<clock caller)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock set_clock clock]in *;lia).
assert(Prior:forall q st,q<>replay ->q<>YDN ->lreach replay en q st ->clock last<clock st ->YbxF en cache roots upper hi st).
{ intros q st D1 D2 Path T;exact(History q st(YeZY en copied gate st q Copy New D1 D2 Path)T). }
pose proof Layout as(Sp & _ & _ & Nib & Hash & _).
assert(Below:forall out,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->Ygm out<=hi)by(intros out H;specialize(Hash out H);unfold Ygm;lia).
assert(Items:forall x,lreach replay en YapQ x ->clock caller<clock x ->exists r,Ya x(strlit "sw")(Yv r) /\Ybb x cache r /\Yas r=20).
{ intros x Item When;destruct(Prior YapQ x ltac:(discriminate)ltac:(discriminate)Item ltac:(lia))as(_ & Words).
destruct(Yc5s en x cache upper bs row storage hi _(path_mapped _ _ _ _ M En)Hp Al Lim Row Bs Slot Fit Sw Upper Ready Floor(or_introl eq_refl)Item Words)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)). }
assert(Constructor:forall x,lreach replay en Y2z x ->clock caller<clock x ->Ypl en ws hi x /\YyT cache roots(YEI cache)x).
{ intros x Make When;destruct(Prior Y2z x ltac:(discriminate)ltac:(discriminate)Make ltac:(lia))as(Pair & (top & Htop & Grow & Cap) & Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
assert(Storage:forall x,lreach replay en Y2m x ->clock caller<clock x ->Ypl en ws hi x /\YyT cache roots(YEI cache)x).
{ intros x Make When;destruct(Prior Y2m x ltac:(discriminate)ltac:(discriminate)Make ltac:(lia))as(Pair & (top & Htop & Grow & Cap) & Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _ All))as Actual.
pose proof(YN _ _(proj1 M)_ _ Actual)as C;pose proof Enter as(vs & _ & Lookup & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Qb9b.root_decl Lookup)as ->.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Actual Here Enter)as Act.
destruct(Yktz start _ M B P S Act)as(Arena & Lay).
pose proof(YkHs start en caller cache roots upper ws lo hi(YEI cache)p args ls rt M B Sites Constants P S En Upper Low Sspace Hp Lim Space Hi Ws Layout
(fun s Path=>YcyN copied s cache account_tail Cache(YdvH _ _ _ _ _ en copied s account_tail Copy ltac:(discriminate)Path))
(YbOQ gate caller roots p Roots At) (fun out H=>N.le_trans _ hi(w2n cache) (Below out H)ltac:(lia))Order(fun ptr H=>N.le_trans _ hi(w2n cache) (Nib ptr H)ltac:(lia))
Items Constructor Storage All Here Enter)as Graph.
exact(YkHt en gate caller last cache roots upper external hi bound p args ls rt ret(path_mapped _ _ _ _ M En)External Gap Order Placed
ltac:(exists cache;exact(conj Hp(conj Upper Lim)))Sp ltac:(lia)(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ First Second)Roots At Here Enter Run(fun q st R T=>proj1(History q st R T))Arena Lay Graph Tables Reg).
Qed.
End QcEA.

Module Qdn2.
Import QdP.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbW6 Qawn Qbrb QcWn.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qcry Qb2q.
Theorem YlnI {F}(en u:state 64 F)cache roots protect buf cut:
mapped en ->lreach replay en YsN u ->Ya u(strlit "vbuf")buf ->w2n buf+96<=w2n Yy ->
YE9 cache roots protect buf u ->
(forall p args,YJ p(strlit "mpt_set")args ->forall st pc ls rt ret t,lreach YsN u p st ->YE9 cache roots protect buf st ->QJ.entry_call st(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return ret),t) ->cut<=clock t ->YE9 cache roots protect buf t) ->
forall q caller,lreach YsN u q caller ->cut<=clock caller ->YE9 cache roots protect buf caller.
Proof.
intros M Loop Buf Room Init Trie.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Loop))as Mu.
set(P:=fun st:state 64 F=>cut<=clock st ->YE9 cache roots protect buf st).
apply(Ygqe YsN u P YcCF ProofBatch0065.Qcry.checked_storage_calls);[intros a b E Time Before Active;exact(YcJF _ _ _ _ a b E(Before ltac:(lia)))| |intros _;exact Init].
intros p f args Family Here s pc ls rt ret t At Before Enter Run Time;pose proof(evaluate_clock _ _ _ _ Run)as Le;cbn[set_locals dec_clock clock set_clock]in Le;pose proof(Before ltac:(lia))as Own.
pose proof(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Loop At)as Route.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Ms.
destruct(Yad7 f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup;apply(YcJF _ _ _ _ s t);
[exact(ProofBatch0063.Qasv.Yate f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Run)|exact Own]. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(Ybln f)eqn:Encoder.
{ assert(HereBuf:Ya s(strlit "vbuf")buf).
{ unfold Ya;rewrite(YiQ(strlit "vbuf")YsN u p s(proj1(proj2(proj2 ProofBatch0064.Qawn.pass_checked)))At);exact Buf. }
destruct(YdZt en s t buf p f args pc ls rt ret M Route Encoder Here HereBuf Room Enter Run)as(G & Old).
apply(Ya2x _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old]. }
unfold YcCF in Family;rewrite Read,Encoder in Family;cbn in Family.
repeat rewrite orb_true_iff in Family.
destruct Family as[[A|C]|T];apply bool_decide_spec in A||apply bool_decide_spec in C||apply bool_decide_spec in T;subst f.
- destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
destruct(proj1 Own)as(hp & H & Bound & Lim).
destruct(Yb9p s t(strlit "alloc")vs pc ls rt hp ret ltac:(vm_compute;reflexivity)Ms H Lim Lookup Run)
as((top & Ptr & Grow & Limit) & Words).
apply(Ya2x _ _ _ _ s t Own);[exists top;split;[exact Ptr|split;lia]|exact D|exact Byte|intros a Fit;apply Words;lia].
- destruct(YhbB u s t buf p args pc ls rt ret Mu(proj1 Init)At Here Enter Run)as(G & Old).
apply(Ya2x _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old].
- exact(Trie p args Here s pc ls rt ret t At Own Enter Run Time).
Qed.
End Qdn2.

Module QcWJ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbW6 Qbrb Qcry Qawn QaZS QcWo Qbjy QaN QbNy Qdy QdP.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qdn2.
Theorem YllO {F}(en u caller t:state 64 F)cache roots protect p f args pc ls rt ret:
mapped en ->lreach replay en YoY u ->lreach YoY u p caller ->
Ybln f=true ->YJ p f args ->QJ.entry_call caller f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach YoY u q prior ->clock t<clock prior ->YyT cache roots protect prior) ->
(forall fence q args,YJ q(strlit "mpt_set")args ->
forall st callee vars result val last,lreach YoY u q st ->YE9 cache roots protect fence st ->QJ.entry_call st(strlit "mpt_set")args callee vars result ->evaluate(callee,set_locals vars(dec_clock st))=(Some(panSem.Return val),last) ->clock caller<=clock last ->YE9 cache roots protect fence last) ->
YyT cache roots protect t.
Proof.
intros M Begin At Encoder Here Enter Run History Trie.
pose proof(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Begin At)as Route.
assert(Mark:YaQ7 p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact Encoder. }
destruct(YhbI u caller p At Mark)as(s & a & als & art & val & mid & Parent & Alloc & Returns & Visit & Tail).
pose proof(YN _ _(proj1 M)_ _(Yac _ _ _ _(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Begin Parent)))as Cs.
pose proof Alloc as(_ & _ & _ & Nz).
assert(Lt:clock t<clock s).
{ pose proof(YaH _ _ _ _(Yac _ _ _ _ Tail));pose proof(evaluate_clock _ _ _ _ Returns);
pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in *;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(Ydi s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.Qbjy.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(YdK(set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp & Ptr & Grow & Limit & -> & Mem & Glob).
change(Yo s hp)in Ptr.
set(beg:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")(ValWord hp)(set_locals(locals s)mid)))in *.
pose proof(YcgP cache roots protect hp s Ptr Own)as Before.
destruct(proj1 Before)as(old & H & _ & Lim);unfold Yo in Ptr;rewrite Ptr in H;injection H as <-.
pose proof(Grow Lim)as Room;change(w2n(n2w 96:word 64))with 96 in Room.
assert(Hp:YaG(w2n hp)(globals beg)).
{ exists(Yaa hp(n2w 96));split;[change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 96))));rewrite Glob,FLOOKUP_UPDATE;reflexivity|split;lia]. }
destruct(evaluate_invariants _ _ _ _ Returns)as(D & _ & Byte & _).
assert(Init:YE9 cache roots protect hp beg)
by(exact(Ya2x _ _ _ _ s beg Before Hp D Byte(fun w _=>f_equal(fun m=>m w)Mem))).
assert(Buf:Ya beg(strlit "vbuf")hp)by(unfold beg,Ya;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Tables:YE9 cache roots protect hp caller).
{ eapply(YlnI en beg cache roots protect hp(clock caller)M(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Begin Visit)Buf ltac:(lia)Init);[|exact Tail|apply N.le_refl].
intros q as0 Call st b ls0 rt0 r z Path Current In Exec Time;exact(Trie hp q as0 Call st b ls0 rt0 r z(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Visit Path)Current In Exec Time). }
assert(Local:Ya caller(strlit "vbuf")hp)by(unfold Ya;rewrite(YiQ(strlit "vbuf")YsN beg p caller(proj1(proj2(proj2 ProofBatch0064.Qawn.pass_checked)))Tail);exact Buf).
destruct(YdZt en caller t hp p f args pc ls rt ret M Route Encoder Here Local ltac:(lia)Enter Run)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & B2 & _).
apply(YcJG _ _ _ hp).
apply(Ya2x _ _ _ _ caller t Tables);[rewrite G;exact(proj1 Tables)|exact D2|exact B2|exact W].
Qed.
End QcWJ.

Module Qbwe.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qbm5 Qb2p QcWp Qb2r Qb2t Qchf Qby2 QcEt Qb2s Qb2n QtX Qs1 QbK QbG Qai Qan Qdj Qis Qb2q Qag Qb87.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdP QcEu QbW6 Qbrb.
Import QcEz QcEA QcWJ QcB Qaz2.
Theorem YdRJ {F}(start en fin caller:state 64 F)cache upper bs row storage ws lo hi q outcome external:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start replay en ->evaluate(replay,en)=(outcome,fin) ->
Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->YaM en cache row ->Yas row=20 ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yaj en bs 72(Yv row) ->w2n bs+40<=w2n cache ->
Yaj en bs 32(Yv storage) ->w2n upper<=w2n cache ->Ybb en upper storage ->Yas storage=20 ->
Yp1 start en ws lo hi ->hi<=w2n(Yv storage) ->hi<=w2n upper ->
Ygw start ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
Ya en(strlit "out")external ->w2n external+32<=w2n cache ->YMy en(strlit "out")32(w2n upper) ->
q<>replay ->q<>YDN ->lreach replay en q caller ->
exists roots,Ya caller(strlit "new_roots")roots /\YbxF en cache roots upper hi caller.
Proof.
intros M B Constants P S En Whole H Al Lim Row Size Bs Slot Fit Sw Upper Ready Width Layout Floor Early Sites Hi Older Space Low Sspace Ws External Gap Placed D1 D2 At.
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(YeAV en caller cache row bs q Me H Al Lim Row Size Bs Slot D1 D2 At)
as(copied & gate & roots & Copy & New & Cache & Roots & Order & Mg & Init & Tail).
destruct(YgSZ en copied gate Copy New)as(E1 & E2).
pose proof(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Copy New)as Begin.
pose proof Layout as(Sponge & _ & _ & Nibble & _).
assert(Enough:112<=hi)by(change(w2n YF)with 2701132496 in Sponge;lia).
assert(Alloc:YaG(w2n upper)(globals en))by(exists cache;exact(conj H(conj Upper Lim))).
pose proof(YcAG false start en fin upper hi 0 outcome M B Constants P S En Whole
(N.le_0_l _)Sponge Nibble Early Alloc)as Opt.
exists roots;split.
{ unfold Ya;rewrite(YiQ(strlit "new_roots")YoY gate q caller ltac:(vm_compute;reflexivity)Tail);exact Roots. }
refine(YgWw YoY gate(YbxF en cache roots upper hi)YaY8(proj1 ProofBatch0065.Qby2.pair_sites_checked)_ _ _ q caller Tail).
- intros a b Frame(Tables & Old);split;[exact(YbN9 _ _ _ a b Frame Tables)|].
exact(YcyS en a b upper hi(f_equal(@Yx F)Frame)Old).
- intros p f args Family Here s pc ls rt ret t Site Own Enter Run History.
destruct(bool_decide(f=strlit "htab_set"))eqn:IsSet.
{ apply bool_decide_spec in IsSet;subst f.
exact(YkH6 start en copied gate cache roots upper bs row storage hi p args M B En H Al Lim(proj1 Row)
Bs Slot Fit Sw Upper Ready Width ltac:(lia)ltac:(lia)Floor E1 E2 Cache Roots Order Here s pc ls rt ret t Site Own Enter Run History). }
pose proof(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Begin Site)as All.
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _ All))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
assert(StepTime:clock t<clock s)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock clock set_clock]in *;lia).
assert(Setter:forall x final fence q operands callee vars result val,lreach YoY gate q x ->YJ q(strlit "mpt_set")operands ->
QJ.entry_call x(strlit "mpt_set")operands callee vars result ->evaluate(callee,set_locals vars(dec_clock x))=(Some(panSem.Return val),final) ->
clock t<=clock final ->YE9 cache roots(YEI cache)fence x ->Ypl en upper hi x ->
YE9 cache roots(YEI cache)fence final /\Ypl en upper hi final).
{ intros x final fence q0 operands callee vars result val Visit Call In Body Time Cur I.
exact(YgS7 start en copied gate x final cache roots upper bs row storage ws lo hi fence q0 operands callee vars result val M B Constants P S Sites En H Al Lim(proj1 Row)Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws E1 E2 Cache Roots ltac:(lia)Visit Call In Body(fun v z V T=>History v z V ltac:(lia))Cur I). }
destruct Own as(Tables & Old).
destruct(bool_decide(f=strlit "mpt_set"))eqn:IsTrie.
{ apply bool_decide_spec in IsTrie;subst f;pose proof Tables as(hp & a & b & Ptr & _).
destruct(Setter s t hp p args pc ls rt ret Site Here Enter Run(N.le_refl _) (YcgP _ _ _ hp s Ptr Tables)Old)as(Updated & I).
exact(conj(YcJG _ _ _ hp t Updated)I). }
destruct(bool_decide(f=strlit "mpt_root"))eqn:IsRoot.
{ apply bool_decide_spec in IsRoot;subst f;pose proof Tables as(hp & a & b & Ptr & _).
destruct(YgSH start en copied gate s t cache roots upper bs row storage ws lo hi hp external p args pc ls rt ret M B Constants P S Sites En H Al Lim(proj1 Row)Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws E1 E2 Cache Roots ltac:(lia)External Gap Placed Site Here Enter Run History(YcgP _ _ _ hp s Ptr Tables)Old)as(Updated & I).
exact(conj(YcJG _ _ _ hp t Updated)I). }
split.
+ destruct(Ybln f)eqn:Enc.
{ apply(YllO en gate s t cache roots(YEI cache)p f args pc ls rt ret Me Begin Site Enc Here Enter Run(fun q x V Time=>proj1(History q x V Time))).
intros fence q0 operands Call x callee vars result val final Visit Cur In Body Bound.
assert(Time:clock t<clock x)by(pose proof(evaluate_clock _ _ _ _ Body);cbn[set_locals dec_clock clock set_clock]in *;lia).
exact(proj1(Setter x final fence q0 operands callee vars result val Visit Call In Body ltac:(lia)Cur(proj2(History q0 x Visit Time)))). }
destruct(Yad7 f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
exact(YbN9 _ _ _ s t(ProofBatch0063.Qasv.Yate f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Run)Tables). }
destruct(YaY7 f)eqn:Allocates;[exact(YgSU s t cache roots _ f args pc ls rt ret Ms Allocates Tables Enter Run)|].
refine(YgST start en gate cache roots ws lo hi M B Constants P S En Layout ltac:(lia)Begin Order p f args _ _ Here s pc ls rt ret t Site Tables Enter Run(fun q x V Lt=>proj1(History q x V Lt))).
{ unfold YbN5,Ybln in *;cbn[List.map existsb]in *;repeat rewrite Bool.orb_false_iff in *;intuition congruence. }
unfold YbN1;rewrite Family,Read,Allocates,IsSet;reflexivity.
+ refine(YgSO start en fin ws lo hi upper 0 outcome p f args M B P S En Whole(N.le_0_l _)ltac:(lia)Layout Early Alloc Opt Family Here _ s pc ls rt _ t All Old Enter Run Logic.I).
intro Writer;exfalso.
unfold Yc5w in Writer;apply existsb_exists in Writer as(n & In & E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
destruct In as[<-|[<-|[<-|[]]]];[discriminate IsSet|discriminate IsTrie|discriminate IsRoot].
- split;[exact Init|].
destruct(YkH4 en copied gate cache hi Me H Lim E1 E2)as((top & Ptr & Grow & Cap) & Words).
split;[exists top;split;[exact Ptr|lia]|intros w Lower End;apply Words;lia].
Qed.
End Qbwe.

Module QcWK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qbm5 Qchg Qg6 Qb2t Qs1 QbK QbG Qai Qan QtX Qis.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qby2 Qbrb QaCE.
Import Qaz2.
Import QaD6.
Import Qbwe QcEz QcEA Qb2p Qby3 QcB QeV Qd7.
Theorem Yke8 {F}(start en:state 64 F)cache upper bs storage ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ygw start ->
reached QG.entry_call start replay en ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->
Ya en(strlit "out")upper ->YMy en(strlit "out")32(w2n upper) ->w2n upper+32<=w2n cache ->Y0J start en upper ws lo hi bs storage ->
Yc5x en cache /\Yc5y en cache /\
forall p f args,Ycc2 f ->YJ p f args ->Yha replay en(Ypl en ws hi)p f args.
Proof.
intros M B Constants P S Sites En H Al Cap External Placed Gap(_ & Low & Sp & Hi & Older & Ws & Layout & Bs & BsFit & (top & row & Hp & Slot & Row & Size) & Sw & Ready & Width & Floor).
unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-.
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
pose proof(path_mapped _ _ _ _ M En)as Me.
assert(All:forall q caller,q<>replay ->q<>YDN ->lreach replay en q caller ->exists r,Ya caller(strlit "new_roots")r /\YbxF en cache r upper hi caller).
{ intros q caller D E Path;exact(YdRJ start en fin caller cache upper bs row storage ws lo hi q res upper M B Constants P S En Whole H Al Cap Row Size Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor ltac:(lia)Sites Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws External Gap Placed D E Path). }
split.
- exists bs,row;split;[exact Row|split;[exact Size|split;[exact Bs|split;[exact Slot|]]]].
intros p x Item At;destruct(All p x ltac:(destruct Item as[->| ->];discriminate)ltac:(destruct Item as[->| ->];discriminate)At)as(r & _ & _ & Interval).
destruct(Yc5s en x cache upper bs row storage hi p Me H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Floor Item At Interval)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)).
- assert(Call:forall p f args caller pc ls rt ret t fence,Ycc2 f ->YJ p f args ->lreach replay en p caller ->
QJ.entry_call caller f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
exists roots,Ya caller(strlit "new_roots")roots /\
(YE9 cache roots(YEI cache)fence caller -> YE9 cache roots(YEI cache)fence t) /\Ypl en upper hi t).
{ intros p f args caller pc ls rt ret t fence Name Here At Enter Run.
assert(D1:p<>replay)by(intros ->;destruct Name as[->| ->];discriminate(proj1 Here)).
assert(D2:p<>YDN)by(intros ->;destruct Name as[->| ->];discriminate(proj1 Here)).
destruct(YeAV en caller cache row bs p Me H Al Cap Row Size Bs Slot D1 D2 At)as(copied & gate & roots & Copy & New & Cache & Roots & Order & _ & _ & Tail).
destruct(YgSZ en copied gate Copy New)as(E1 & E2);pose proof(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Copy New)as Begin.
assert(Every:forall q st,lreach YoY gate q st ->YbxF en cache roots upper hi st).
{ intros q st V;destruct(YkH3 gate st q V)as(D & E).
destruct(All q st D E(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Begin V))as(r & Actual & Own).
pose proof(YbOQ gate st roots q Roots V)as R;unfold Ya in R,Actual;rewrite R in Actual;injection Actual as <-;exact Own. }
destruct(Every _ _ Tail)as(Pair & Reg).
assert(Keep:forall b,YE9 cache roots(YEI cache)b caller ->YE9 cache roots(YEI cache)b t /\Ypl en upper hi t).
{ intros b Tables;destruct Name as[->| ->].
- exact(YgS7 start en copied gate caller t cache roots upper bs row storage ws lo hi b p args pc ls rt ret M B Constants P S Sites En H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws E1 E2 Cache Roots ltac:(lia)Tail Here Enter Run(fun q st V _=>Every q st V)Tables Reg).
- exact(YgSH start en copied gate caller t cache roots upper bs row storage ws lo hi b upper p args pc ls rt ret M B Constants P S Sites En H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws E1 E2 Cache Roots ltac:(lia)External Gap Placed Tail Here Enter Run(fun q st V _=>Every q st V)Tables Reg). }
exists roots;split;[exact(YbOQ gate caller roots p Roots Tail)|split;[intro Tables;exact(proj1(Keep fence Tables))|]].
pose proof Pair as(hp & a & b & Ptr & _);exact(proj2(Keep hp(YcgP _ _ _ hp caller Ptr Pair))). }
split.
+ intros gate roots p f args Begin Roots Name Here b caller pc ls rt ret t At Tables Enter Run.
destruct(Call p f args caller pc ls rt ret t b Name Here(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Begin At)Enter Run)as(r & Actual & Keep & _).
pose proof(YbOQ gate caller roots p Roots At)as R;unfold Ya in R,Actual;rewrite R in Actual;injection Actual as <-;exact(Keep Tables).
+ intros p f args Name Here caller pc ls rt status t At Reg Enter Run Flow.
assert(Quiet:Yeu f=true)by(destruct Name as[->| ->];vm_compute;reflexivity).
destruct(YcG caller t f args pc ls rt status(YcV _ _ _ _(proj1 Me)At)Quiet Enter Run Flow)as(ret & ->).
destruct(Call p f args caller pc ls rt ret t upper Name Here At Enter Run)as(r & _ & _ & (hp & Pt & Grow & Limit) & Words).
split;[exists hp;split;[exact Pt|lia]|intros w L U;exact(Words w L ltac:(lia))].
Qed.
End QcWK.

Module QcEB.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QcWs Qayl QcrB QbjA Qa6J Qa38 Qbel QbW8 QaK9 QbfN Qa9o QdP Qcw QbG Qai Qan Qdj QaOy Qar5 QOc QapC QaQo QaQq Qcd QyT Qty QiB Qf9 Qjv Qd9.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem YjOX {F}(start en s t:state 64 F)cache h out sec addr buf len xs:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en(Ybm2 addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->
Ygm out<=w2n cache ->YadH s cache h out sec(OutsideInterval(Ygm out)(w2n h)(w2n h+16)) ->
Ya s(strlit "state_mpt")h ->buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->
evaluate(Ybm2 addr buf len xs,s)=(None,t) ->YadH t cache h out sec(OutsideInterval(Ygm out)(w2n h)(w2n h+16)).
Proof.
intros M B En At Operand Early(hp & row & root & live & kinds & Addr & Size & Row & G & Paths & Apart)Handle Diff Bh Lh Run.
destruct(ProofBatch0064.Qa38.Ycgx _ _ _ _ _ _ _ Run)as(a & als & art & ptr & mid & last & Alloc & Returns & E1 & EncRun & ->).
destruct(ProofBatch0064.Qa38.Ycgx _ _ _ _ _ _ _ EncRun)as(b & bls & brt & rv & z & endstate & Encode & Enc & E2 & SetRun & ->).
pose proof(Yn _ _ _ _ _ _ En(Yac _ _ _ _ At))as Actual.
destruct account_alloc_checked as(W & I & Init).
destruct(YAX Y2y W I Init eq_refl eq_refl start s(Ybm2 addr buf len xs)M B eq_refl Actual)
as(top & Ptr & _ & Lim & Al).
pose proof(proj1 G)as Hp;unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as <-.
set(region:=OutsideInterval(Ygm out)(w2n h)(w2n h+16)).
destruct(Yeaf s mid z cache h hp out root sec row live kinds region buf a als art ptr xs b bls brt rv
(YN _ _(proj1 M)_ _ Actual)Lim Al Addr Size Row G Paths Apart ltac:(unfold Ygm in Early;lia)Alloc Returns Operand Encode Enc)
as(PtrVal & Ready & Graph & Zone & Sep & bytes & Width & Ret & Value).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in * end.
assert(Args:Ya caller(strlit "state_mpt")h /\Ya caller buf hp /\Ya caller len(n2w bytes)).
{ unfold caller,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite PtrVal,Ret;repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah & Ap & An).
apply(Ycul endstate);[reflexivity|].
exact(YhuC start caller endstate cache h(Yaa hp(n2w 128))out root sec row live kinds addr buf len hp bytes
M B(Yn _ _ _ _ _ _ En(Yac _ _ _ _ Site))Ah Ap An Width Value Addr Size
(YhL z caller _ _ eq_refl Ready)Graph Zone Sep Early SetRun).
Qed.


Theorem YiL4 {F}(start en u:state 64 F)cache h out sec:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en Y4Q u ->Ygm out<=w2n cache ->
Ya u(strlit "state_mpt")h ->
forall p,Y2y p=true ->YPw Y4Q u(fun st=>YadH st cache h out sec(OutsideInterval(Ygm out)(w2n h)(w2n h+16)))p.
Proof.
intros M B En Loop Early Handle p Alloc s t At Prior Run.
assert(In:List.In p(List.filter Y2y(subs Y4Q)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
let one:=eval vm_compute in(List.filter Y2y(subs Y4Q))in change(List.In p one)in In.
destruct In as[<-|[]].
assert(H:Ya s(strlit "state_mpt")h)by(unfold Ya;rewrite(YiQ(strlit "state_mpt")Y4Q u _ s ltac:(vm_compute;reflexivity)At);exact Handle).
eapply(YjOX start en s t);[exact M|exact B|exact En|exact(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Loop At)|reflexivity|exact Early|exact Prior|exact H|discriminate|discriminate|discriminate|exact Run].
Qed.
End QcEB.

Module QcrL.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qchk QbjA QaK9 QbfN Qa6J QbfQ QtX QbNz Qbwd Qan Qdj QbG Qai QaOy Qar5 QyT Qam.
Import Qis Qb2t Qb2r Qchh Qs1 QbK.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem YfmA {F}(start en s:state 64 F)cache ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yp1 start en ws lo hi ->
Yc5x en cache ->Yc5y en cache ->
(forall p f args,Ycc2 f ->YJ p f args ->Yha replay en(Ypl en ws hi)p f args) ->
lreach replay en account_tail s ->
exists h out,Ya s(strlit "state_mpt")h /\Ya s(strlit "cache")cache /\
FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
YadH s cache h out(n2w 1)(OutsideInterval(Ygm out)(w2n h)(w2n h+16)).
Proof.
intros M B Constants P S Outer Floor Space H Al Lim Fit Hi Ws Layout Source Tables Trie Visit.
destruct(YfmB en s Visit)as(caller & Earlier & Edge).
pose proof(YgS3 start en ws cache lo hi M B Constants P S Outer H Al Lim Hi ltac:(lia)Layout Source Tables Trie)as Writers.
assert(A:YaG(w2n ws)(globals en))by(exists cache;unfold Yo in H;split;[exact H|lia]).
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
pose proof(proj1 Layout)as Room;change(w2n YF)with 2701132496 in Room.
pose proof(YgS2 start en fin ws lo hi 0 res M B Constants P S Outer Whole(N.le_0_l _)ltac:(lia)Layout Hi A Writers)as Calls.
let args:=eval vm_compute in(match Y2z with DecCall _ _ _ a _=>a|_=>[]end)in
pose proof(YgS1 en caller ws hi Y2z args(YN _ _(proj1 M)_ _ Outer)A Calls(Yac _ _ _ _ Earlier)(conj eq_refl eq_refl))as Reg.
destruct Source as(bs & row & Row & Size & Bs & Slot & Items).
destruct(YgSW start en caller cache row bs ws lo hi Y2z M B Constants P S Outer H Al Lim Row Size Bs Slot Layout ltac:(lia)Items Tables ltac:(discriminate)ltac:(discriminate)Earlier)
as(roots & Cache & Roots & Wide & Pair).
let args:=eval vm_compute in(match Y2z with DecCall _ _ _ a _=>a|_=>[]end)in
change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)caller account_tail s)in Edge;
inversion Edge;subst;
match goal with Enter:QJ.entry_call caller _ _ ?pc ?ls ?rt,Run:evaluate(_,_)=(Some(panSem.Return ?ret),?t) |- _=>
destruct(Yh8l start en caller t cache roots(YEI cache)Y2z args pc ls rt ret ws cache lo hi
M B P S Outer Floor Space H Lim Fit Hi Ws Layout Reg Pair(Yac _ _ _ _ Earlier)(conj eq_refl eq_refl)Enter Run)as(h & out & -> & Hash & Own)end.
exists h,out;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split];
[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cache|split;[exact Hash|apply(Ycul u);[reflexivity|exact Own]]].
Qed.
End QcrL.

Module QcWL.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qchk QbjA QaK9 QbfN QbfQ QtX QbNz Qbwd Qan Qdj QbG Qai QaOy Qar5 QyT Qam.
Import Qis Qb2t Qb2r Qchh Qs1 QbK.
Import QcEB QcrA Qb89 Qa38 QbW8 QaQo QaQq Qa6J QdP Qcw Qayl QcrL.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QapC QOc.
Theorem YkrD {F}(start en s caller:state 64 F)cache ws lo hi h out:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n YF<=lo ->w2n YF+16<=w2n ws ->Yo en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yp1 start en ws lo hi ->
Yc5x en cache ->Yc5y en cache ->
(forall p f args,Ycc2 f ->YJ p f args ->Yha replay en(Ypl en ws hi)p f args) ->
lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->
lreach account_tail s YVr caller ->YMN caller h out(n2w 1) ->
exists hp root live kinds row,Ya caller(strlit "cache")(Yv row) /\
YlP caller h hp out root(n2w 1)live kinds /\
Ygr caller(w2n hp)(OutsideInterval(Ygm out)(w2n h)(w2n h+16))live kinds /\
Ybb caller hp row /\forall a,YAT caller h hp root(n2w 1)live kinds a ->YCs hp row a.
Proof.
intros M B Constants P S En Floor Space Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail H Site Prev.
destruct(YfmA start en s cache ws lo hi M B Constants P S En Floor Space Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail)
as(handle & buf & Handle & Cache & Hash & Init).
unfold Ya in Handle;rewrite H in Handle;injection Handle as <-.
destruct Layout as(Low & _ & _ & Nibs & HashRoom & _).
assert(Early:Ygm buf<=w2n cache)by(specialize(HashRoom buf Hash);unfold Ygm;lia).
destruct Source as(bs & table & Ready & Size & Bsp & Slot & Items).
assert(Block:forall u,lreach account_tail s Y4Q u ->forall p,Qa9o.Y2y p=true ->YPw Y4Q u(fun st=>YadH st cache h buf(n2w 1)(OutsideInterval(Ygm buf)(w2n h)(w2n h+16)))p).
{ intros u Loop;apply(YiL4 start en u cache h buf(n2w 1)M B En(ProofBatch0065.Qaq8.YKI _ _ _ _ _ _ Tail Loop)Early).
unfold Ya;rewrite(YiQ(strlit "state_mpt")account_tail s Y4Q u ltac:(vm_compute;reflexivity)Loop);exact H. }
destruct(YhSS start en s caller cache h buf(n2w 1)M B Constants P S En Tail Cache ltac:(lia)
ltac:(intros ptr Found;pose proof(Nibs ptr Found);lia)Items Init Block Site)
as(top & root & live & kinds & row & Tab & G & Paths & Row & Apart).
destruct Prev as(prior & r & ns & ks & Prev & _).
pose proof(proj1(proj2 G))as Hash1;pose proof(proj1(proj2 Prev))as Hash2;rewrite Hash2 in Hash1;injection Hash1 as <-.
exists top,root,live,kinds,row;exact(conj Tab(conj G(conj Paths(conj Row Apart)))).
Qed.
End QcWL.

Module QcrM.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qchk QbjA QaK9 QbfN QbfQ QtX QbNz Qbwd Qan Qdj QbG Qai QaOy Qar5 QyT Qam.
Import Qis Qb2t Qb2r Qchh Qs1 QbK.
Import QcEB QcrA Qb89 Qa38 QbW8 QaQo QaQq Qa6J QdP Qcw Qayl QcrL.
Import QcWL Qb2m Qbem Qb2s.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YdRK {F}(start:state 64 F):Prop:=forall en,reached QG.entry_call start replay en ->
exists ws cache lo hi,w2n YF<=lo /\w2n YF+16<=hi /\Yo en cache /\aligned 3 cache /\w2n cache<=w2n Yy /\
w2n ws+8<=w2n cache /\hi<=w2n ws /\FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\Yp1 start en ws lo hi /\
Yc5x en cache /\Yc5y en cache /\
forall p f args,Ycc2 f ->YJ p f args ->Yha replay en(Ypl en ws hi)p f args.
Theorem Yfmm {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
YdRK start ->YgSK start /\YgSB start.
Proof.
intros M B Constants P S Facts;split.
- intros en At;destruct(Facts en At)as(ws & cache & lo & hi & Floor & Room & Hp & Al & Lim & Fit & Hi & Ws & Layout & Source & Tables & Trie).
exists ws,cache,lo,hi;split;[exact Floor|split;[exact Room|split;[exact Hp|split;[exact Lim|split;[exact Fit|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]].
exact(YgS3 start en ws cache lo hi M B Constants P S At Hp Al Lim Hi ltac:(lia)Layout Source Tables Trie).
- intros en s caller h out At Tail H Site Prev;destruct(Facts en At)as(ws & cache & lo & hi & Floor & Room & Hp & Al & Lim & Fit & Hi & Ws & Layout & Source & Tables & Trie).
exact(YkrD start en s caller cache ws lo hi h out M B Constants P S At Floor ltac:(lia)Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail H Site Prev).
Qed.
End QcrM.

Module QbtQ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qbq9 Q93 Qaz2 Qd9 QdP QnU Qcw QaXM QbO QQ QnD QbL.
Import Qdy.
Import Qtr QaKb Qa5k Qb2 QQc Qblh QNy QaM QeP Ql7 Qbc9.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation system:=(Yh guestFn_process_unchecked_system_transaction).
Import QcEk Qbra QaD6 QaGu.
Import SourceSemantics.
Import Qaj QtE QkF QaEZ Qaqn Qlz Qam Qau QeC QbG Qai.
Local Opaque guestAst.
Theorem YjT9 {F}(start entry:state 64 F):
mapped start ->reached QG.entry_call start replay entry ->
(forall b sys,reached QG.entry_call start YaW b ->reached YaW b system sys ->YiJ start b) ->
(forall b,reached QG.entry_call start YaW b ->YlA YaW b(YiJ start)YbxD) ->
exists ws lo hi bs storage upper cache,Yo entry cache /\aligned 3 cache /\w2n cache<=w2n Yy /\
Ya entry(strlit "out")upper /\YMy entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache /\Y0J start entry upper ws lo hi bs storage.
Proof.
intros M Visit Seed Calls.
assert(Assign:forall b,reached QG.entry_call start YaW b ->forall p,YcI7 p=true ->
Yadq YaW b(YiJ start)p).
{ intros b _ p;destruct p;try discriminate;destruct v;try discriminate;cbn[YcI7];intro Key;apply bool_decide_spec in Key;subst.
intros s t r _ E _ Own.
apply(YsW start t(Yl t)eq_refl).
exact(YhFP start s t _ r E(YsW start(Yl s)s eq_refl Own)). }
destruct(Ykts start entry(YiJ start)M Visit
(fun b sys At Path=>YsW start b(Yl b)eq_refl(Seed b sys At Path))Assign Calls)
as(before & upper & Layout & H & Out & Hp & Mem & D & B & G & Grow & Cap).
destruct(proj1(YsW start(Yl before)before eq_refl Layout))as(top & ws & lo & hi & bs & storage & Old & Fields).
unfold Yo in H,Old;rewrite H in Old;injection Old as <-.
exact(YgFO start before entry upper H Out Hp Mem D B G Grow Cap(ex_intro _ ws(ex_intro _ lo(ex_intro _ hi(ex_intro _ bs(ex_intro _ storage Fields)))))).
Qed.

Theorem YdAN input ctxt s0 k entry:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_compute_state_root)entry ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
(forall b,reached QG.entry_call start YaW b ->YlA YaW b(YiJ start)YagU) ->
exists ws lo hi bs storage upper cache,Yo entry cache /\aligned 3 cache /\w2n cache<=w2n Yy /\
Ya entry(strlit "out")upper /\YMy entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache /\Y0J start entry upper ws lo hi bs storage.
Proof.
intros D start Visit U P Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Seed:forall b sys,reached QG.entry_call start YaW b ->reached YaW b system sys ->YiJ start b).
{ intros b sys At First;destruct(YcUf input ctxt s0 k sys 0 D(Yn _ _ _ _ _ _ At First)(N.le_0_l _)U P)
as(b' & hp & ws & lo & hi & bs & storage & At' & _ & H & Layout & O).
pose proof(YfZ start b b'(proj1 M)At At')as ->.
exact(YeM4 start b' hp ws lo hi bs storage H Layout O). }
apply(YjT9 start entry M Visit Seed).
exact(fun b At=>YjTG start b M(Yad _ _ _ D)U P At(Calls b At)).
Qed.
End QbtQ.

Module Qdn3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qchk QbjA QaK9 QbfN QbfQ QtX QbNz Qbwd Qan Qdj QbG Qai QaOy Qar5 QyT Qam.
Import Qis Qb2t Qb2r Qchh Qs1 QbK.
Import QcEB QcrA Qb89 Qa38 QbW8 QaQo QaQq Qa6J QdP Qcw Qayl QcrL.
Import QcWL Qb2m Qbem Qb2s.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QcrM QcrI QbF7 Qblk QzX QaZS QapC Qae Qb9d Qcrt Qb89 Qa6J QcrL QaK9 Qa38 QcB Qavu.
Import QaAy.
Local Definition root_call(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Example root_sites:List.filter root_call(subs replay)=[Qblk.digest;Ybm1].
Proof. vm_compute;reflexivity. Qed.

Theorem YkHz {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
Ygw start ->YdRK start ->
forall node h en site caller args,reached QG.entry_call start replay en ->
lreach replay en site caller ->YJ site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) ->
memory caller h=panSem.Word node ->node<>n2w 0 ->exists hp live kinds,YJa caller hp live kinds /\live node.
Proof.
intros M B Constants P S Sites Entry node h en site caller args Outer At Here Case Cell NZ.
destruct(Yfmm start M B Constants P S Entry)as(Writers & Packets).
pose proof(YgS4 start M B Constants P S Writers)as Registry.
assert(In:List.In site(List.filter root_call(subs replay))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(Graph:YhqZ caller h).
{ rewrite root_sites in In;destruct In as[<-|[<-|[]]];destruct Here as(_ & <-).
- destruct Case as[(_ & Local)|(Bad & _)];[|discriminate Bad].
destruct(YllJ start en caller M B P S Sites Registry Outer At)as(g & hp & out & root & live & kinds & H & G).
unfold Ya in Local,H;rewrite H in Local;injection Local as <-.
exists hp,out,root,(n2w 1),live,kinds;exact G.
- destruct Case as[(Bad & _)|(_ & Local)];[discriminate Bad|].
destruct(YflP en caller At)as(s & Visit & Path & Mark).
destruct(Entry en Outer)as(ws & cache & lo & hi & Floor & Space & Hp & Al & Lim & Fit & Hi & Ws & Layout & Source & Tables & Trie).
destruct(YfmA start en s cache ws lo hi M B Constants P S Outer Floor ltac:(lia)Hp Al Lim Fit Hi Ws Layout Source Tables Trie Visit)
as(g & out & H & _ & _ & hp & row & root & live & kinds & _ & _ & _ & G & Paths & _).
assert(Id:g=h)by(unfold Ya in Local,H;rewrite(YiQ _ _ _ _ _(proj2 ProofBatch0064.QaK9.account_checked)Path),H in Local;now injection Local);subst g.
destruct(YflX start M B Constants P S Sites Packets en s h out Outer Visit H)as(Plain & Opt).
destruct(YfmC start en s h out(n2w 1)M B Outer Visit H Plain Opt)as(Atomic & Bind).
assert(Same:forall a b:state 64 F,Yl b=Yl a ->YMN a h out(n2w 1) ->YMN b h out(n2w 1)).
{ intros a b E;change(YMN(Yl a)h out(n2w 1) ->YMN(Yl b)h out(n2w 1));now rewrite E. }
assert(Init:YMN s h out(n2w 1))by(exists hp,root,live,kinds;auto).
destruct(Yhvf s caller _ _ Same Atomic Bind Init Path Mark)as(endhp & r & l & k & Graph & _).
exists endhp,out,r,(n2w 1),l,k;exact Graph. }
destruct Graph as(hp & out & root & sec & live & kinds & H & _ & _ & _ & _ & _ & Blocks & Fd & (Data & _) & (Root & _) & Valid & _).
rewrite Cell in Root;injection Root as <-.
exists hp,live,kinds;split;[apply Yep0;exact(conj H(conj Blocks(conj Fd Data)))|destruct Valid;congruence].
Qed.
End Qdn3.

Module Qdn4.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QcrM Qb89 QbNz Qs1 QbK QbG Qai Qcrt QbW4 Qchm QG QQ QcB QYD QdC.
Open Scope N_scope.
Theorem YkHX {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YyV ->Yhq start key) ->
Ygw start ->YdRK start ->Ycd2 start.
Proof.
intros M B Constants Driver Data.
destruct(YhG start M B(YhK _(proj1 M)Driver))as(P & S).
destruct(Yfmm start M B Constants P S Data)as(Entry & Packets).
pose proof(YgS4 start M B Constants P S Entry)as Registry.
pose proof(YflX start M B Constants P S Driver Packets)as Accounts.
exact(YkHY start M B P S Registry(YfCH start M B Driver)
(Yhu4 start M B P S Registry Accounts)).
Qed.
End Qdn4.

Module Qdn5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qbq9 Q93 Qaz2 Qd9 QdP QnU Qcw QaXM QbO QQ QnD QbL.
Import Qdy.
Import Qtr QaKb Qa5k Qb2 QQc Qblh QNy QaM QeP Ql7 Qbc9.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation system:=(Yh guestFn_process_unchecked_system_transaction).
Import QcEk Qbra QaD6 QaGu.
Import SourceSemantics.
Import Qaj QtE QkF QaEZ Qaqn Qlz Qam Qau QeC QbG Qai.
Local Opaque guestAst.
Import QcWK QcrM QbtQ QcB QbK Qs1 QdC.
Theorem YjdQ input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->
(forall b,reached QG.entry_call start YaW b ->YlA YaW b(YiJ start)YagU) ->
YdRK start.
Proof.
intros D start Sites Writers en En.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(P & S).
destruct(YdAN input ctxt s0 k en D En P S Writers)as(ws & lo & hi & bs & storage & upper & cache & Hp & Al & Cap & Out & Buf & Gap & Prepared).
pose proof Prepared as(_ & Low & Sp & Hi & Older & Ws & Layout & _).
exists ws,cache,lo,hi;split;[exact Low|split;[exact Sp|split;[exact Hp|split;[exact Al|split;[exact Cap|split;[lia|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]]].
exact(Yke8 start en cache upper bs storage ws lo hi M B(YZB input ctxt s0 k D)P S Sites En Hp Al Cap Out Buf Gap Prepared).
Qed.
End Qdn5.

Module Q7l.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Parameters.
Import QaDI Qavk QaD5 QaC1 Qasv QaBy QapX QaAN Qavu QaDJ Q0o Qcd QwO Qaq Qar QaG QlG Qab Qaa QG Qao QJ Qa3 Qcr Qax.
Open Scope N_scope.
Import QaBi QaCE QaBz Qaq8 Qty QaS Qbf QeE.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qbq9 Q93 Qaz2 Qd9 QdP QnU Qcw QaXM QbO QQ QnD QbL.
Import Qdy.
Import Qtr QaKb Qa5k Qb2 QQc Qblh QNy QaM QeP Ql7 Qbc9.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation system:=(Yh guestFn_process_unchecked_system_transaction).
Import QcEk Qbra QaD6 QaGu.
Import SourceSemantics.
Import Qaj QtE QkF QaEZ Qaqn Qlz Qam Qau QeC QbG Qai.
Local Opaque guestAst.
Import QcWK QcrM QbtQ QcB QbK Qs1 QdC.
Import Qdn3 Qdn4 QYD QzX Qdn5.
Theorem YcUg input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->
(forall b,reached QG.entry_call start YaW b ->YlA YaW b(YiJ start)YagU) ->
Ycd2 start /\forall node h en site caller args,reached QG.entry_call start replay en ->
lreach replay en site caller ->YJ site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) ->
memory caller h=panSem.Word node ->node<>n2w 0 ->exists hp live kinds,YJa caller hp live kinds /\live node.
Proof.
intros D start Sites Writers.
pose proof(YjdQ input ctxt s0 k D Sites Writers)as Entry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(P & S).
split;[exact(YkHX start M B(YZB input ctxt s0 k D)Sites Entry)|
exact(YkHz start M B(YZB input ctxt s0 k D)P S Sites Entry)].
Qed.
End Q7l.

Module Qajp.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qah Qce Qbv Qd1 Qabg Qax QaV Qbr Qag Qac QJ Qaf QG QQ QN QT Qaa Qao Qc5 Qam Qbp QU Qab QaK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.






Definition Ydoa:=keeps_key(strlit "cur_cont")Yme.
Fixpoint open_callee(fuel:nat)f:bool:=
if bool_decide(f=strlit "frame_open")then true else if Yme f then true else
match fuel with O=>false|S d=>match FLOOKUP Yi f with
|Some(_, (b,_))=>YeM Ydoa(open_callee d)b|None=>false end end.




Definition YjRV {F} root(start:state 64 F)rec:=exists en t v,
reached root start(Yh guestFn_frame_open)en /\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return v),t) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).

Section Origins.
Context {F:Type}(root:prog 64)(start:state 64 F)(rec:word 64).
Hypothesis Code:code start=Yi.
Let P(s:state 64 F):=FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YjRV root start rec.


Local Lemma stable_origin q:Ydoa q=true ->YdX root start P q.
Proof. intros Stable s r t At Prior Run Flow Cur;apply Prior;exact(eq_trans(eq_sym(Yao _ _(proj2 active_writer_table)(q,s)(YN _ _ Code _ _ At)Stable r t Run))Cur). Qed.









End Origins.

Import extra.
Import QahA.
End Qajp.

Module Qdn6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q7B QahA Qah Qce QaK Qek Qbjh Qdi Qca Qa1 QN QT QJ Qaf Qac Qbp Qay QaH QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.




Lemma YjUO {F}(s z:state 64 F)(b:word 8)result:
code s=Yi ->Ya s(strlit "op")(w2w b:word 64) ->Y9D(w2n b)=false ->
evaluate(dispatcher,s)=(result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C Arg Ordinary Run.
destruct(YfQL s(w2n b)(w2n_lt b)Arg)as(n & leaf & Route & Same & [Bad|(Keeps & _)]).
- congruence.
- rewrite Same in Run;exact(Yao _ _(proj2 active_writer_table)(leaf,s)C Keeps result z Run).
Qed.
End Qdn6.

Module Qxa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qhj Qav Qam QdH QaK5 QaB QcE QU QQ QaJ QaF QZ Qaa QaE Qit Q4i Qre Qfc QdE.
Open Scope N_scope.
Import Parameters.
Import QG Qi3 QaCC QAE Qj8 QaC Qdu Qbt QhJ Qaq5 QhL QaJH QaGt Qaj Qai QbG Qab QA5 Qaw Qjm QQ.
Import lemmas.
Local Opaque evaluate Yi.
Import Qak6 Qoq Qep Qat QaX Qak.
Lemma YiAI {F}(s t:state 64 F)ret:
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->
evaluate(YbOo,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros Sync Run;change(evaluate(Seq YEQ(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
unfold YEQ in Run;rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
change(Cmp Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard in *.
assert(Never:forall w,eval s journal_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;destruct(decide(w=n2w 0));[assumption|].
destruct(Yaj1 s w G n)as(snap & size & L & Q & Less).
unfold Ya in L;change(FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord size))in Q.
rewrite Sync in Q;injection Q as <-;rewrite w2n_n2w in Less;lia. }
destruct(eval s journal_guard)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
rewrite(Never w G)in Run;change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return ret),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma YiAJ {F}(s t:state 64 F)arg:
code s=Yi ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->
evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->Yl t=Yl s.
Proof.
intros C Size Call;destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).

assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(YbOo,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(YiAI en z rv);[exact(Size)|exact Body])end.
subst z;reflexivity.
Qed.
Lemma Ydtq {F}(s t:state 64 F):
code s=Yi ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->
evaluate(Qep.epilogue_call,s)=(None,t) ->Yl t=Yl s.
Proof.
intros C Size Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
cbv[Yh guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(Ydl _ _ _ _ _(fun x y v H=>Yih p eq_refl x y _ H)Body)as(mid & Choose & End)end.
assert(Same:Yl mid=Yl en).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- exact(YiAJ en mid(Ya7(strlit "cur_cont")24)C Size Choose).
- rewrite evaluate_eqn in Choose;injection Choose as <-;reflexivity. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;exact Same.
Qed.
End Qxa.

Module Qsd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Lemma Ydvt {F}(iter site mid:state 64 F):
follows_route Yvv YU iter Ylz site ->
evaluate(Ygf,Ya2 iter)=(None,mid) ->
reached YU iter Qep.epilogue_call mid.
Proof.
intros(q1 & s1 & [= <-] & E1 & q2 & u & [= <-] & E2 & q3 & s3 & [= <-] & E3 & q4 & p & [= <-] & E4 & _)Step.
assert(S1:s1=Ya2 iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as <-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad & _)|(_ & Eval)];[discriminate Bad|].
change(evaluate(Ygf,Ya2 iter)=(None,u))in Eval;assert(Eq:u=mid)by(congruence);subst u.
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,p))in Skip;rewrite evaluate_eqn in Skip;injection Skip as <-.
eapply reached_child;[|apply seq_left_run];eapply reached_child;[|exact E4];eapply reached_child;[|exact E3];eapply reached_child;[|exact E2];eapply reached_child;[apply reached_root|exact E1].
Qed.
End Qsd.

Module QbS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcz QY Qak QQ Qap QcW QML Qkc Qbh Qbq Qcc QKb QuS QyE Qhz.
Open Scope N_scope.

Import QAB Qq7 QjL QcCk.
Inductive nested_frames : word 64 ->list(word 64) ->list(word 64*word 64) ->Prop:=
| single_frame ev root:YG ev ->w2n root+104<=w2n ev ->nested_frames root[] [(ev,root)]
| allocated_child root stack parent prev tail child rec:
nested_frames root stack((parent,prev)::tail) ->YG child ->w2n child+280<=w2n prev ->
w2n rec+104<=w2n child ->nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail).

Lemma YaJ root stack fs:nested_frames root stack fs ->
match fs with[]=>False |(ev,rec)::tail=>Yi9 ev rec tail /\ YkzT ev rec root stack end.
Proof.
intro Frames;induction Frames as[ev root Frame Gap|root stack parent prev tail child rec Old IH Frame Below Gap].
- split;[split;[exact Frame|split;[exact Gap|intros f I;contradiction]]|split;[now left|intros r I;contradiction]].
- destruct IH as(Geo & Root & Older).
pose proof(YadK parent prev tail(w2n prev)Geo(N.le_refl _))as Above.
split.
+ split;[exact Frame|split;[exact Gap|]].
refine(YbeT _ _ _ _ Above);intros a Bound;split;[right|];lia.
+ destruct Geo as((Lo & End & Al) & ParentGap & _).
change(w2n parent+280<=2965299200)in End.
assert(Room:w2n parent+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Extend:forall p,Ybxc parent prev p ->Ybxc child rec p).
{ intros p[->|(Upper & Space)];right;lia. }
split;[exact(Extend _ Root)|intros p[->|I];[now left|exact(Extend _(Older _ I))]].
Qed.




Import QT QN QU Qaw QZ Qmn.
Theorem YjRC {F}(s t:state 64 F)root stack parent prev tail kind msg sp ret:
mapped s ->Y7 s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n prev ->
nested_frames root stack((parent,prev)::tail) ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail).
Proof.
intros M(hp & fp & scratch & (_ & Fp & Sp) & _ & _ & Floor & Order & _)Ev Cur K Msg S Below Stack Run.
rewrite S in Sp;injection Sp as <-.
destruct(YaJ _ _ _ Stack)as((Parent & Gap & _) & _).
destruct(Y3q s t parent fp sp ret(proj1 M)Ev Fp S Floor Order ltac:(lia)Parent Run)
as(child & Ret & Kid & Place & _).
destruct(YiQa s t parent kind msg ret M Ev(ex_intro _ prev Cur)K Msg Run)
as(actual & rec & A & EvT & RecT & End);rewrite Ret in A;injection A as <-.
exists child,rec;split;[exact Ret|split;[exact EvT|split;[exact RecT|]]].
apply allocated_child;try assumption;lia.
Qed.
End QbS.

Module Qakb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qah Qce Qbv Qd1 Qabg Qax QaV Qbr Qag Qac QJ Qaf QG QQ QN QT Qaa Qao Qc5 Qam Qbp QU Qab QaK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qajp Qs6 Qcz Qh8 Qa1.
Local Abbreviation previous_operand:=(panLang.Load One(increment(strlit "rec")(n2w 8)) :exp 64).
Definition pop_origin {F} root(start:state 64 F)rec:=exists en,
reached root start YUy en /\eval en previous_operand=Some(ValWord rec).
Import asm.
Import QhG.
Definition Ykbe(p:prog 64):=match p with
|Assign Global k(panLang.Load One(Op asm.Add[Var Local r;panLang.Const c]))=>
bool_decide(k=strlit "cur_cont") && bool_decide(r=strlit "rec") && bool_decide(c=n2w 8)
|_=>false end.


Definition pop_leaf p:=Ydoa p || Ykbe p.
End Qakb.

Module Qhn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Fixpoint callees(p:prog 64):list funname:=match p with
| Dec _ _ _ b|While _ b=>callees b
| Seq a b|If _ a b=>callees a++callees b
| DecCall _ _ g _ b=>g::callees b
| panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>callees h |_=>[]end
| _=>[]end.
Fixpoint rawstores(p:prog 64):nat:=match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>rawstores b
| Seq a b|If _ a b=>rawstores a+rawstores b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>rawstores h
| panLang.Store de _=>match Yi5 de with Some _=>0 |None=>1 end
| StoreByte _ _=>1 |_=>0 end.
Definition bodyof f:=match FLOOKUP Yi f with Some(_,(b,_))=>b |None=>panLang.Skip end.
Fixpoint reach(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with[]=>seen
| f::rest=>if memb f seen then reach n seen rest else if isW1 f then reach n seen rest else reach n(f::seen)(callees(bodyof f)++rest)end end.
Definition rootS r:=filter(fun f=>negb(isW1 f))(reach 5000[] [r]).
 
Fixpoint alook(al:list(varname*option(varname*N)))(x:varname):option(varname*N):=match al with[]=>None |(y,o)::r=>if bool_decide(y=x)then o else alook r x end.
Definition resolve al e:=match pform e with Some(x,c)=>match alook al x with Some(p,o)=>Some(p,o+c) |None=>None end |None=>None end.
Fixpoint ilook(ix:list(varname*N))(i:varname):option N:=match ix with[]=>None |(j,b)::r=>if bool_decide(j=i)then Some b else ilook r i end.
Definition one al e n:=match resolve al e with Some(x,o)=>[(x,o+n)] |None=>[]end.
Definition onei al(ix:list(varname*N))e n:=match resolve al e with Some(x,o)=>[(x,o+n)]
|None=>match ipat e with Some(x,i,k,_)=>match alook al x,ilook ix i with Some(p,o),Some b=>[(p,o+b*w2n k)] |_,_=>[]end |None=>[]end end.
Section Inf.
Variable sp:funname->list(nat*N).
Definition callreq al ix f args:=if isW1 f then match wreq1 f args with Some rs=>flat_map(fun r=>onei al ix(fst r)(snd r))rs |None=>[]end
else flat_map(fun jr=>match nth_error args(fst jr)with Some e=>onei al ix e(snd jr) |None=>[]end)(sp f).
Fixpoint ireq al ix(se:senv)(p:prog 64):list(varname*N):=match p with
| Seq a b|If _ a b=>ireq al ix se a++ireq al ix se b
| While g b=>ireq al(ixadd g ix)se b
| Dec y sh e b=>ireq((y,resolve al e)::al)ix((y,sh)::se)b
| DecCall y sh f args b=>callreq al ix f args++ireq((y,None)::al)ix((y,sh)::se)b
| panLang.Call o f args=>callreq al ix f args++match o with Some(_,Some(_,(key,h)))=>ireq((key,None)::al)ix se h |_=>[]end
| panLang.Store de dv=>match Yi5 de with Some _=>[] |None=>match vsize se dv with Some n=>onei al ix de(8*n) |None=>[]end end
| StoreByte de _=>onei al ix de 1
| _=>[]end.
End Inf.
Definition maxreq(rs:list(varname*N))(x:varname):N:=fold_left(fun m r=>if bool_decide(fst r=x)then N.max m(snd r)else m)rs 0.
Fixpoint idx {A}(l:list A)(n:nat):list(nat*A):=match l with[]=>[] |a::r=>(n,a)::idx r(S n)end.
Definition YaEl(sp:funname->list(nat*N))(f:funname):list(nat*N):=
let ps:=params f in let rs:=ireq sp(map(fun p=>(fst p,Some(fst p,0)))ps)[]ps(bodyof f)in
filter(fun jr=>negb(N.eqb(snd jr)0))(map(fun jp=>(fst jp,maxreq rs(fst(snd jp))))(idx ps 0)).
Fixpoint tlook(t:list(funname*list(nat*N)))(f:funname):list(nat*N):=match t with[]=>[] |(g,s)::r=>if bool_decide(g=f)then s else tlook r f end.
Fixpoint iter(n:nat)(fs:list funname)(t:list(funname*list(nat*N))):list(funname*list(nat*N)):=match n with O=>t |S n=>iter n fs(map(fun f=>(f,YaEl(tlook t)f))fs)end.
Definition roots:=map strlit["pre_ecrecover";"pre_sha256";"pre_ripemd160";"pre_identity";"pre_modexp";"pre_alt_bn128_add";"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";"pre_blake2f";"pre_kzg_point_evaluation";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";
"pre_bls_pairing";"pre_bls_map_fp_to_g1";"pre_bls_map_fp2_to_g2";"pre_p256verify"].
Definition allS:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootS r))roots[].
Definition T:=iter 30 allS[].
Definition spT:=tlook T.
Definition rootok(r:funname):bool:=
let calleesHere:=rootS r in
chk isW1 wreq1 spT(fun g=>memb g calleesHere)[] [] [] [] (bodyof r) &&
forallb(fcheck isW1 wreq1 spT(fun g=>memb g calleesHere)[])calleesHere.
Definition closed:=map strlit["pre_identity";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";"pre_bls_pairing";"pre_bls_map_fp2_to_g2";"pre_bls_map_fp_to_g1"].
Example closed_ok:forallb rootok closed=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma YfEL:rootok r=true.
Proof. pose proof closed_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma Ya21 f:memb f(rootS r)=true ->fcheck isW1 wreq1 spT(fun g=>memb g(rootS r))[]f=true.
Proof. intro M;pose proof YfEL as A;apply andb_true_iff in A as(_ & A);rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.
Lemma Ya20:chk isW1 wreq1 spT(fun g=>memb g(rootS r))[] [] [] [] (bodyof r)=true.
Proof. pose proof YfEL as A;apply andb_true_iff in A;tauto. Qed.
Lemma okH0:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok0:sok[]start.
Proof. intros x sh G;discriminate G. Qed.
Lemma okG0 q(u:state 64 F):reached(bodyof r)start q u ->okG H[]u.
Proof. intros _ g c p I;destruct I. Qed.




Theorem Yciy b0 e0 de dv(s:state 64 F)dst:act isW1(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(YbTm isW1 wreq1 spT _[]H(bodyof r)start[] []C Hd HS HAall Ya20 okG0 okH0 sok0 Ya21 b0 e0 de dv s dst). Qed.
Theorem YciA b0 e0 q(s:state 64 F)f args:act isW1(bodyof r)start b0 e0 q s ->YJ q f args ->isW1 f=true ->
exists rs,wreq1 f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(YcGF isW1 wreq1 spT _[]H(bodyof r)start[] []C Hd HS HAall Ya20 okG0 okH0 sok0 Ya21 b0 e0 q s f args). Qed.
End Closed.
End Qhn.

Module QH3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN Qpj Qr5 QdP QHh Qa3 Qcr Qbw QbU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition YepI:renv:=[(strlit "u256_ws",216)].
Example dk_checked:itrk dv_rl YepI[]dv_env dv_ie YXp=true /\
forallb(fun q=>match q with panLang.Store de _=>match Yi5 de with None=>true |_=>false end |StoreByte _ _=>false |_=>true end)(subs YXp)=true /\
YoO YXp=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YixW {F}(en out:state 64 F)rv(q r m n ws addr:word 64):code en=Yi ->
Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->
1<=w2n n ->w2n n<=w2n m ->w2n n<=8 ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+216<=w2n addr ->
evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr.
Proof.
intros C Hq Hr Hm Hn N1 Nm N8 M16 Bq Br Gw Bw E.
pose proof(w2n_lt addr)as Ha;set(H:=w2n addr).
destruct dk_checked as(A & Syn & Chk).
destruct dv_checked as(_ & Kmn & Rk).
repeat rewrite andb_true_iff in Kmn;destruct Kmn as(((Km & Nm') & Kn) & Nn').
assert(O:okH H dv_env en).
{ intros x c p[Eq|[Eq|[]]]L;injection Eq as <- <-;[unfold Ya in Hq;rewrite Hq in L|unfold Ya in Hr;rewrite Hr in L];injection L as <-;unfold H;lia. }
assert(Oi:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists m;split;[exact Hm|lia]|exists n;split;[exact Hn|lia]]. }
assert(R:rok dv_rl en).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as <- <-;unfold Ya in Hm,Hn;rewrite Hm in La;rewrite Hn in Lb;injection La as <-;injection Lb as <-;exact Nm. }
assert(Kw:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))YXp=true).
{ unfold root_keeps in Rk;rewrite forallb_forall in Rk;exact(Rk(strlit "u256_ws",640)(or_introl eq_refl)). }
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(YFC _ 640(or_introl eq_refl)).
assert(HG:forall p(x:state 64 F),lreach YXp en p x ->okG H YepI x).
{ intros p x Rx g c p0[Eq|[]]L;injection Eq as <- <-.
rewrite(proj2(Yam _ _ Cl YXp en p x C Kw(Yac _ _ _ _ Rx)))in L;rewrite Gw in L;injection L as <-;unfold H;lia. }
assert(RK:forall p(x:state 64 F),lreach YXp en p x ->rok dv_rl x).
{ intros p x Rx a b wa wb I La Lb;destruct I as[Eq|[]];injection Eq as <- <-.
rewrite(YiQ _ _ en p x(proj2(andb_true_iff _ _)(conj Km Nm'))Rx)in La.
rewrite(YiQ _ _ en p x(proj2(andb_true_iff _ _)(conj Kn Nn'))Rx)in Lb.
exact(R _ _ wa wb(or_introl eq_refl)La Lb). }
assert(So:sok[]en)by(intros x sh G;discriminate G).
destruct dvC_ok as(A1 & A2 & A3).
assert(Split:forall q0(u:state 64 F),reached YXp en q0 u ->lreach YXp en q0 u \/exists g,In g dvC /\In q0(subs(bodyof g))).
{ intros q0 u Ru;exact(YaDn YXp en dvC C
(fun f I=>YqT f dvC(proj1(forallb_forall _ _)A1 f I))
(fun g f Ig If=>YqT f dvC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))q0 u Ru). }
assert(Lay:YeI YXp en addr).
{ split.
- intros de dv0 s dst v Rs D V;destruct(Split _ _ Rs)as[L|(g & Ig & Iq)].
+ pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;cbn in K.
destruct(Yi5 de)eqn:Ko;[discriminate K|].
pose proof(YeCq dv_rl YepI H YXp en ltac:(unfold H;change(dimword 64)with 18446744073709551616 in Ha|-*;lia)HG RK[]dv_env dv_ie de dv0 s dst v A O Oi So L Ko D V)as Bd.
apply YWe;unfold H in Bd;lia.
+ exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
- intros de dv0 s dst Rs D;exfalso;destruct(Split _ _ Rs)as[L|(g & Ig & Iq)].
+ pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;discriminate K.
+ pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS. }
exact(YgH YXp en addr C Lay(YXp,en)(reached_root _ _)Chk _ out E).
Qed.
End QH3.

Module QcrN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN Qpj Qr5 QdP QHh Qa3 Qcr Qbw QbU QH3 QbtD QAq QbqU QEL Qab.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Example scan_keeps_ws:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))scan_suffix=true.
Proof. vm_compute;reflexivity. Qed.


 
Example body_keeps_ws:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))scan_body=true.
Proof. vm_compute;reflexivity. Qed.
End QcrN.

Module QI1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN Qpj Qr5 QdP QHh Qa3 Qcr Qbw QbU QH3 QbtD QAq QbqU QEL Qab.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QcrN Qav QaB Qx7 QAq QEG QbCm QbCn QfI QQ QaX QbqU QbtD.
Import extra.
Local Opaque Yi guestAst evaluate dispatcher.
 
Theorem Yixp {F}(s t:state 64 F)q r m n addr:
code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "mm")m ->Ya s(strlit "n")n ->
0<w2n n<=w2n m ->w2n m<=16 ->w2n q+8*w2n m<=w2n addr ->r<>addr ->
(forall en out ret,reached YVP s(Yh guestFn_divmnu)en ->
Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->
evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->
evaluate(YVP,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & ret & mid & Args & L & Body & _ & ->).
assert(Clock:clock s<>0)by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn YVP)in Bad;cbn[YVP evaluate_body]in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn[division_args List.map local_arg OPT_MMAP eval]in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u"))as[inp|]eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v"))as[den|]eqn:V;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "divmnu")=Some(Yajt,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
assert(E:QJ.entry_call s(strlit "divmnu")division_args pc ls rt)by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn[division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(Y8x _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:Ya en(strlit "q")q /\Ya en(strlit "r")r /\Ya en(strlit "m")m /\Ya en(strlit "n")n)
by(unfold en,Ya;cbn[Yajt set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe & Re & Me & Ne).
destruct(N.eq_dec(w2n n)1)as[One|Many].
- assert(Eq:n=n2w 1)by(rewrite <-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(Ye8b en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.
Theorem YlRu {F}(s t:state 64 F)q r m n addr ret:
mapped s ->YTi s q r m n ->0<w2n n<=w2n m ->w2n m<=16 ->
w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached division_tail s(Yh guestFn_divmnu)en ->
Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->
evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(YaB YaKd _ s t ret eq_refl Run)as(a & Reset & Rest).
assert(L1:YTi a q r m n)by(eapply(YbAx YaKd s a q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(YRz _(YsA 4)YaKd eq_refl s a _(proj1 M)Reset)as Ga.
assert(Ma:mapped a)by exact(YP _ _ _ _ Reset M).
destruct(Yczs(strlit "r")8 _ a t r addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1(proj2 L1))Rroom Rest)as(b & Clear & Body & W).
assert(L2:YTi b q r m n)by(eapply(YbAx YbEb a b q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2)as(Qb & Rb & Mb & Nb);pose proof(YP _ _ _ _ Clear Ma)as MapB.
destruct(YaB YVP YbGN b t ret eq_refl Body)as(v & Divide & Finish).
assert(Reach:reached division_tail s YVP b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(Yixp b v q r m n addr(proj1 MapB)Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia)
(fun en out rv R=>Multi en out rv(Yn _ _ _ _ _ _ Reach R))Divide)as D.
pose proof(YRz _(YsA 4)YbGN ltac:(vm_compute;reflexivity)v t _(eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB))Finish)as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.
Theorem Yk25 {F}(s t:state 64 F)q r m n addr ret:
mapped s ->YTi s q r m n ->0<w2n n ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached scan_suffix s(Yh guestFn_divmnu)en ->
Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->
2<=w2n n<=w2n m ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite QEG.Yald in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in * end.
assert(Lh:YTi h q r m n)by(unfold h,YTi,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(Yczs(strlit "q")16 _ h last q addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1 Lh)Qroom Body)as(g & Clear & GE & ClearMem).
assert(Lg:YTi g q r m n)by(eapply(YbAx YbEa h g q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(YP _ h g _ Clear M)as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last))in GE.
rewrite(evaluate_eqn(Seq _ _))in GE;cbn[evaluate_body]in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g))as[[exit|]u]eqn:Guard.
- injection GE as -> ->;pose proof(YRz _(YsA 4)shorter ltac:(vm_compute;reflexivity)g last _(proj1 Mg)Guard)as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(Yc9C g u m n(conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg)))))Guard)as(-> & Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite QEG.Yald;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(YlRu g last q r m n addr ret Mg Lg(conj Pos Le)Cap ltac:(lia)Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv(Yn _ _ _ _ _ _ Reach R)Q Rem Mm Nn);lia || assumption.
Qed.
 
Theorem Yk26 {F}(s t:state 64 F)q r m n ws addr ret:
mapped s ->YTi s q r m n ->0<w2n n ->w2n n<=8 ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+216<=w2n addr ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M L Pn N8 Mm Bq Br Gw Bw E.
refine(Yk25 s t q r m n addr ret M L Pn Mm Bq Br _ E).
intros en out rv Re Hq Hr Hm Hn Nm Ev.
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(YFC _ 640(or_introl eq_refl)).
pose proof(proj2(Yam _ _ Cl scan_suffix s _ en(proj1 M)scan_keeps_ws Re))as Gen.
rewrite Gw in Gen.
exact(YixW en out rv q r m n ws addr(YN _ _(proj1 M)_ _ Re)Hq Hr Hm Hn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Bq Br Gen Bw Ev).
Qed.
End QI1.

Module QFF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN Qpj Qr5 QdP QHh Qa3 Qcr Qbw QbU QH3 QbtD QAq QbqU QEL Qab.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QcrN Qav QaB Qx7 QAq QEG QbCm QbCn QfI QQ QaX QbqU QbtD.
Import extra.
Import QI1 QGX QGe QaZ QaP Qbz QcCe QG QDe Qafr Qab QaC QaY.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition YaWy(key:mlstring)i:exp 64:=RField i(Var Local key).
Definition zero_guard(key:mlstring)(ret:exp 64):prog 64:=
If(Cmp asm.Equal(Op asm.Or[YaWy key 0;YaWy key 1;YaWy key 2;YaWy key 3])(panLang.Const(n2w 0)))
(panLang.Return ret)panLang.Skip.
Lemma YlT6 {F}key ret(s t:state 64 F):evaluate(zero_guard key ret,s)=(None,t) ->YNW s key.
Proof.
unfold zero_guard;intro E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
destruct(eval s(YaWy key 0))as[a|]eqn:A;[|discriminate E].
destruct(eval s(YaWy key 1))as[b|]eqn:B;[|discriminate E].
destruct(eval s(YaWy key 2))as[c|]eqn:C;[|discriminate E].
destruct(eval s(YaWy key 3))as[d|]eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0))as[->|X];[|exists 0,x;split;[lia|unfold YaWy in A;auto]].
destruct(decide(y=n2w 0))as[->|Y];[|exists 1,y;split;[lia|unfold YaWy in B;auto]].
destruct(decide(z=n2w 0))as[->|Z];[|exists 2,z;split;[lia|unfold YaWy in C;auto]].
destruct(decide(w=n2w 0))as[->|W];[|exists 3,w;split;[lia|unfold YaWy in D;auto]].
change(evaluate(panLang.Return ret,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s ret);[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
 
Fixpoint never_normal(p:prog 64):bool:=match p with
|Call None _ _|panLang.Return _=>true |Seq _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>never_normal b |_=>false end.
Lemma YcYL {F} p:never_normal p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Ck st fin E.
- destruct(YdH _ _ _ _ _ _ E)as(val & u & _ & Body & _);exact(IHp Ck _ _ Body).
- destruct(Ya3 _ _ _ _ E)as(u & _ & Body);exact(IHp2 Ck _ _ Body).
- destruct o;[discriminate Ck|exact(YayW _ _ _ _ E)].
- destruct(Ybu3 _ _ _ _ _ _ _ E)as(en & last & _ & Body & _);exact(IHp Ck _ _ Body).
- exact(YdtH(panLang.Return e)eq_refl st fin E).
Qed.
Fixpoint framed_t key(p:prog 64):bool:=never_normal p ||framed key p ||match p with
|If _ a b|Seq a b=>framed_t key a &&framed_t key b |_=>false end.
Lemma YiQ6 key p:framed_t key p=(never_normal p ||framed key p ||match p with
|If _ a b|Seq a b=>framed_t key a &&framed_t key b |_=>false end).
Proof. destruct p;reflexivity. Qed.
Lemma Yf0Y {F} key p:framed_t key p=true ->forall s t:state 64 F,evaluate(p,s)=(None,t) ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intros Ck st fin E;rewrite YiQ6 in Ck;
(destruct(never_normal _)eqn:Nn;[destruct(YcYL _ Nn _ _ E)|]);
(destruct(framed key _)eqn:Fr;[exact(Ybl key _ Fr st fin None E Logic.I)|]);
cbn[orb]in Ck;try discriminate Ck;apply andb_true_iff in Ck as(A & B).
- destruct(Ya3 _ _ _ _ E)as(u & Ea & Eb);rewrite(IHp2 B _ _ Eb);exact(IHp1 A _ _ Ea).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval st e)as[[[w]| |]|];try discriminate E;
lazymatch type of E with context[if ?c then _ else _]=>destruct c end;[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
Qed.
Fixpoint slot_t(key:mlstring)ds(p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>framed_t key a &&slot_t key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&slot_t key rest b
|conditional_yes::rest,If _ a _=>slot_t key rest a
|conditional_no::rest,If _ _ b=>slot_t key rest b
|seq_first::rest,Seq a b=>framed_t key b &&slot_t key rest a
|_,_=>false end.
Theorem Yle3 {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
slot_t key ds p=true ->code s=Yi ->follows_route ds p s goal t ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(Ye5 _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;first[apply andb_true_iff in Frame as(Safe & Next)|rename Frame into Next];
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];exact(Yf0Y _ _ Safe _ _ ltac:(eassumption)).
+ inversion Edge;subst;[reflexivity|];exact(Yf0Y _ _ Safe _ _ ltac:(eassumption)).
+ inversion Edge;subst;reflexivity.
+ inversion Edge;subst;reflexivity.
+ inversion Edge;subst;cbn[set_var set_locals locals];apply Y0p;exact Safe.
+ destruct(YoS _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc & ls & rt & val & z & _ & _ & ->).
cbn[set_var set_locals locals];apply Y0p;exact Safe.
Qed.
Definition YbuQ:=Yh guestFn_u256_mulmod.
Example mulmod_guard_shape:exists x sh e rest,YbuQ=Seq(zero_guard(strlit "m")(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))(Dec x sh e rest).
Proof. do 4 eexists;vm_compute;reflexivity. Qed.
Definition Ya3M(k:word 64):prog 64:=TailCall(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const k;Var Local(strlit "m")].
Definition Ybqv k(p:prog 64):=match p with Call None f[Var Local u;panLang.Const w;Var Local b]=>
bool_decide(f=strlit "digits_divmod") &&bool_decide(u=strlit "u") &&bool_decide(b=strlit "m") &&bool_decide(w=k)|_=>false end.
Definition YdX6:=[seq_second;declaration_tail;seq_first;conditional_yes;binding_tail;seq_second;seq_second].
Definition Ydxd:=[seq_second;declaration_tail;seq_second;binding_tail;seq_second;seq_second].
Example small_site_route:unique_route YdX6(Ybqv(n2w 4))YbuQ(Ya3M(n2w 4)) /\
slot_t(strlit "m")YdX6 YbuQ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example full_site_route:unique_route Ydxd(Ybqv(n2w 16))YbuQ(Ya3M(n2w 16)) /\
slot_t(strlit "m")Ydxd YbuQ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.






 
Lemma YbFG {F}(call:state 64 F)key k pc ls sh:code call=Yi ->YNW call key ->
QJ.entry_call call(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const k;Var Local key]pc ls sh ->
pc=scan_body /\Ya(set_locals ls(dec_clock call))(strlit "m")k /\YNW(set_locals ls(dec_clock call))(strlit "d").
Proof.
intros Cc(j & limb & J & Read & Nz)(vs & Args & Lookup & Cl).
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals call)(strlit "u"))as[inp|]eqn:Inp;[|discriminate Args].
destruct(FLOOKUP(locals call)key)as[b|]eqn:B;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Cc in Lookup;destruct(Y8x _ _ _ _ Fn _ _ _ _ Lookup)as(-> & ->).
split;[reflexivity|split].
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- exists j,limb;split;[exact J|split;[|exact Nz]];cbn[eval]in Read;rewrite B in Read.
cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read.
Qed.
 


 
End QFF.

Module QJj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN Qpj Qr5 QdP QHh Qa3 Qcr Qbw QbU QH3 QbtD QAq QbqU QEL Qab.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QcrN Qav QaB Qx7 QAq QEG QbCm QbCn QfI QQ QaX QbqU QbtD.
Import extra.
Import QI1 QIt QKy QEL QFS Qa0 Qaa QaM QGX QGe QG QFF.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma YemC {F} k sh e p root(start s t:state 64 F)ret:
reached root start(Dec k sh e p)s ->evaluate(Dec k sh e p,s)=(Some(panSem.Return ret),t) ->
exists v last,eval s e=Some v /\reached root start p(set_var k v s) /\evaluate(p,set_var k v s)=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros Site Run;destruct(YES _ _ _ _ _ _ _ _ _ Site Run)as(v & last & Read & _ & At & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final);rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
exists v,last;split;[exact Read|split;[exact At|split;[exact Tail|rewrite Final;reflexivity]]].
Qed.
Theorem Yiue {F}(s t:state 64 F)ws m up addr ret:mapped s ->Ya s(strlit "u")up ->
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->Ya s(strlit "m")m ->w2n m<=16 ->YNW s(strlit "d") ->
w2n ws+640<=dimword 64 ->w2n ws+624<=w2n addr ->evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Hu Ws Hm Mb Nz Room Above E.
destruct(YemC _ _ _ _ _ _ _ _ _(reached_root scan_body s)E)as(q & z1 & Q & R1 & T1 & F1).
change(eval s(Yab1 216)=Some q)in Q;rewrite(Yaiq s ws 216 Ws)in Q;injection Q as <-.
destruct(YemC _ _ _ _ _ _ _ _ _ R1 T1)as(r & z2 & Rr & R2 & T2 & F2).
lazymatch type of Rr with eval ?st _=_=>change(eval st(Yab1 352)=Some r)in Rr;rewrite(Yaiq st ws 352 Ws)in Rr end;injection Rr as <-.
destruct(YemC _ _ _ _ _ _ _ _ _ R2 T2)as(v & z3 & Pv & R3 & T3 & F3).
lazymatch type of Pv with eval ?st _=_=>change(eval st(Yab1 560)=Some v)in Pv;rewrite(Yaiq st ws 560 Ws)in Pv end;injection Pv as <-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(head:=st)in * end.
assert(Lh:Ya head(strlit "v")(ws+n2w 560)%w /\Ya head(strlit "m")m /\Ya head(strlit "q")(ws+n2w 216)%w /\
Ya head(strlit "r")(ws+n2w 352)%w /\FLOOKUP(locals head)(strlit "d")=FLOOKUP(locals s)(strlit "d")).
{ unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Lh as(Vh & Mh & Qh & Rh & Dh).
assert(Nh:YNW head(strlit "d"))by(destruct Nz as(j & limb & J & Read & Nz);exists j,limb;split;[exact J|split;[cbn[eval]in Read |- *;rewrite Dh;exact Read|exact Nz]]).
assert(Memh:memory head=memory s)by reflexivity.
assert(Ch:code head=Yi)by exact(proj1 M).
assert(W560:w2n(ws+n2w 560)%w=w2n ws+560)by(apply Yq;lia).
destruct(YaB Ybvz _ head z3 ret eq_refl T3)as(a & Pack & Pair).
destruct(YdKr head a _ addr Ch Vh Nh ltac:(rewrite W560;lia)Pack)as(Ka & i & dg & I & Dom & Cell & Dnz).
pose proof(Yhv _ _ _ _ Pack)as La.
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pack)Ch).
assert(Ra:reached scan_body s YbkC a)by(eapply Yn;[exact R3|eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]]).
assert(Va:Ya a(strlit "v")(ws+n2w 560)%w)by(unfold Ya;rewrite La;exact Vh).
destruct(YcAB a z3 "n" "v" (panLang.Const(n2w 8))_ _(n2w 8)ret Ca Va eq_refl Pair)as(n & mid & last & Nb & MG & Clause & Rb & Eb & Mt).
pose proof(Clause i dg eq_refl I Dom Cell Dnz)as Npos.
lazymatch type of Eb with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Cb:code b=Yi)by(rewrite<-(YN _ _ Ca _ _ Rb);reflexivity).
assert(Mmb:eval b(local_arg "m")=Some(ValWord m))by(unfold b;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE,La,Mh;reflexivity).
assert(Ub:Ya b(strlit "u")up)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La;
unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Hu).
destruct(YcAB b last "mm" "u" (local_arg "m")scan_suffix up m ret Cb Ub Mmb Eb)as(mm & mid2 & last2 & Mb2 & MG2 & _ & Ru & Eu & Mt2).
lazymatch type of Eu with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Ru':reached scan_body s scan_suffix u)by(eapply Yn;[eapply Yn;[exact Ra|exact Rb]|exact Ru]).
assert(Lu:YTi u(ws+n2w 216)%w(ws+n2w 352)%w mm n).
{ unfold YTi;repeat split;unfold Ya,u,b;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE,?La;
try reflexivity;first[exact Qh|exact Rh]. }
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Ru').
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(YFC _ 640(or_introl eq_refl)).
pose proof(proj2(Yam _ _ Cl scan_body s scan_suffix u(proj1 M)body_keeps_ws Ru'))as Gu;rewrite Ws in Gu.
assert(Wq:w2n(ws+n2w 216)%w=w2n ws+216)by(apply Yq;lia).
assert(Wr:w2n(ws+n2w 352)%w=w2n ws+352)by(apply Yq;lia).
change(w2n(n2w 8:word 64))with 8 in Nb.
pose proof(Yk26 u last2 _ _ mm n ws addr ret Mu Lu ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(rewrite Wq;lia)ltac:(rewrite Wr;lia)Gu ltac:(lia)Eu)as K.
rewrite F1,F2,F3,Mt,Mt2,K.
change(memory u)with(memory mid2);rewrite(f_equal fst MG2:memory mid2=memory b).
change(memory b)with(memory mid);rewrite(f_equal fst MG:memory mid=memory a);exact Ka.
Qed.
 
End QJj.

Module Qyq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition rootok2(r:funname):bool:=
let calleesHere:=rootS r in
chk isW1 wreq1 spT(fun g=>memb g calleesHere)statT[] [] [] (bodyof r) &&
forallb(fcheck isW1 wreq1 spT(fun g=>memb g calleesHere)statT)calleesHere && root_keeps(bodyof r).
Definition closed2:=map strlit["pre_ecrecover";"pre_p256verify"].
Example closed2_ok:forallb rootok2 closed2=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed2.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
 
Hypothesis Start:okG H statT start.
Lemma Yee9:rootok2 r=true.
Proof. pose proof closed2_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma YbDp f:memb f(rootS r)=true ->fcheck isW1 wreq1 spT(fun g=>memb g(rootS r))statT f=true.
Proof. intro M;pose proof Yee9 as A;apply andb_true_iff in A as(A & _);apply andb_true_iff in A as(_ & A);rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.
Lemma c2_chk:chk isW1 wreq1 spT(fun g=>memb g(rootS r))statT[] [] [] (bodyof r)=true.
Proof. pose proof Yee9 as A;apply andb_true_iff in A as(A & _);apply andb_true_iff in A;tauto. Qed.
Lemma YcKe:root_keeps(bodyof r)=true.
Proof. pose proof Yee9 as A;apply andb_true_iff in A;tauto. Qed.
Lemma c2_HG q(u:state 64 F):reached(bodyof r)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof r)start C YcKe Start q u). Qed.
Lemma okH2:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok2:sok[]start.
Proof. intros x sh G;discriminate G. Qed.


Theorem Ycip b0 e0 de dv(s:state 64 F)dst:act isW1(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(YbTm isW1 wreq1 spT _ statT H(bodyof r)start[] []C Hd HS HAall c2_chk c2_HG okH2 sok2 YbDp b0 e0 de dv s dst). Qed.
Theorem YbEf b0 e0 q(s:state 64 F)f args:act isW1(bodyof r)start b0 e0 q s ->YJ q f args ->isW1 f=true ->
exists rs,wreq1 f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(YcGF isW1 wreq1 spT _ statT H(bodyof r)start[] []C Hd HS HAall c2_chk c2_HG okH2 sok2 YbDp b0 e0 q s f args). Qed.


End Closed2.
End Qyq.

Module QtW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QFF QJj QGX QGe QaZ Qbz Qch QaU Qax QbB QcR QG Qyq QEL QAq QEG QI1 QFS QIt QGd QFD Qa0 QQ QGq QaP Qx7 Qab Qr5 QHh Qcr.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition root_ok(root:prog 64)(mark:prog 64->bool):bool:=
match collect_sites(Yi6 mark)root with[]=>true|_=>false end &&
excludes_site(YhI mark(Yi6 mark))(fun _=>true)root &&negb(mark root).
Lemma recover_sole_parent_at {F} root mark parent(start s:state 64 F)q:
Ypz mark parent ->root_ok root mark=true ->code start=Yi ->reached root start q s ->mark q=true ->
exists x,reached root start parent x /\child_run parent x q s.
Proof.
intros((D & P) & Only & _ & _)Ro C At M.
unfold root_ok in Ro;apply andb_true_iff in Ro as(Ro & Off);apply andb_true_iff in Ro as(Cs & Initial);apply negb_true_iff in Off.
destruct(Ygb mark _ _ D P root start s q C Initial Off At M)as(p & x & R & Edge & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _ C R Matched)as I.
assert(G:YeS(Yi6 mark)root=[parent]).
{ unfold YeS in *;destruct(collect_sites _ root);[exact Only|discriminate Cs]. }
rewrite G in I;destruct I as[<-|[]];exists x;auto.
Qed.
Fixpoint route_root_ok(root:prog 64)(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with
|[]=>true|d::rest=>match descend d p with Some q=>root_ok root(path_mark rest mark) &&route_root_ok root rest mark q|None=>false end end.
Theorem recover_route_at {F} root ds mark body goal(start last:state 64 F):
unique_route ds mark body goal ->route_root_ok root ds mark body=true ->code start=Yi ->reached root start goal last ->
exists entry,reached root start body entry /\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H Ro C R.
- destruct H as[-> _];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route route_root_ok]in H,Ro;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(Parents & Tail);apply andb_true_iff in Ro as(Ro1 & Ro2).
destruct(IH b Tail Ro2 C R)as(u & At & Steps).
destruct(recover_sole_parent_at _ _ _ _ _ _ Parents Ro1 C At(Ybmh _ _ _ _ Tail))as(s & Site & Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
Lemma entry_sok {F}(s:state 64 F)f args bd ls rt:code s=Yi ->QJ.entry_call s f args bd ls rt ->sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs & Av & L & _);unfold lookup_code in L;rewrite C in L;unfold params.
destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YNu _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YaST;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x sh G;destruct(Yby3 ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
- exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YaxX _ _ j _ _ Rel Nj Nv))].
- apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YNu _ _ Rel);lia.
Qed.
 
Definition is_if(p:prog 64):bool:=match p with If _ _ _=>true|_=>false end.
Lemma Yk7W {F} a b(s u:state 64 F):child_run(Seq a b)s b u ->is_if a=true ->is_if b=false ->evaluate(a,s)=(None,u).
Proof. intros E Ia Nb;inversion E;subst;[congruence|assumption]. Qed.
Lemma Ydx3 {F} root body key ret rest ds mark goal(start s:state 64 F):code start=Yi ->
body=Seq(zero_guard key ret)rest ->is_if rest=false ->unique_route ds mark body goal ->route_root_ok root ds mark body=true ->
slot_t key ds body=true ->hd_error ds=Some seq_second ->reached root start goal s ->YNW s key.
Proof.
intros C Shape NI U Ro Slot Hd At.
destruct(recover_route_at _ _ _ _ _ _ _ U Ro C At)as(v & V & Path).
pose proof(Yle3 _ _ _ _ _ _ _ U Slot(YN _ _ C _ _ V)Path)as Same.
destruct ds as[|d ds];[discriminate Hd|injection Hd as ->].
destruct Path as(q & u & Desc & Edge & _).
rewrite Shape in Edge,Desc;injection Desc as <-.
pose proof(Yk7W _ _ _ _ Edge eq_refl NI)as Selected.
destruct(YlT6 _ _ _ _ Selected)as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn[eval]in D |- *;rewrite Same;exact D|exact X]].
Qed.
Definition YcG0:=Yh guestFn_u256_addmod.
Definition YdgV:=[seq_second;binding_tail;declaration_tail;seq_second;declaration_tail;seq_second;seq_second;seq_second].
Example addmod_site_route:unique_route YdgV(Ybqv(n2w 10))YcG0(Ya3M(n2w 10)) /\
slot_t(strlit "m")YdgV YcG0=true /\slot_t(strlit "b")Ytt YbFV=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example Yfkt:exists x sh f a t,YbFV=Seq(zero_guard(strlit "b")(panLang.RStruct(repeat(panLang.Const(n2w 0))8)))(DecCall x sh f a t).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.
Example addmod_shape:exists x sh f a t,YcG0=Seq(zero_guard(strlit "m")(panLang.RStruct(repeat(panLang.Const(n2w 0))4)))(DecCall x sh f a t).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.
Example sites_root_ok:forallb(fun r=>route_root_ok(bodyof r)Ytt YaXF YbFV &&
route_root_ok(bodyof r)YdgV(Ybqv(n2w 10))YcG0 &&
route_root_ok(bodyof r)YdX6(Ybqv(n2w 4))YbuQ &&route_root_ok(bodyof r)Ydxd(Ybqv(n2w 16))YbuQ)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Section Sites.
Context {F:Type}(r:funname)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=Yi.
Lemma YdXz:route_root_ok(bodyof r)Ytt YaXF YbFV=true /\
route_root_ok(bodyof r)YdgV(Ybqv(n2w 10))YcG0=true /\
route_root_ok(bodyof r)YdX6(Ybqv(n2w 4))YbuQ=true /\route_root_ok(bodyof r)Ydxd(Ybqv(n2w 16))YbuQ=true.
Proof. pose proof sites_root_ok as A;rewrite forallb_forall in A;pose proof(A r Ir)as B;repeat rewrite andb_true_iff in B;tauto. Qed.
Lemma YixY s:reached(bodyof r)start YaXG s ->YNW s(strlit "b").
Proof.
destruct Yfkt as(x & sh & f & a & t & Sh).
exact(Ydx3 _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 reached_pack_route)(proj1 YdXz)(proj2(proj2 addmod_site_route))eq_refl).
Qed.
Lemma Yhxz s:reached(bodyof r)start(Ya3M(n2w 10))s ->YNW s(strlit "m").
Proof.
destruct addmod_shape as(x & sh & f & a & t & Sh).
exact(Ydx3 _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 addmod_site_route)(proj1(proj2 YdXz))(proj1(proj2 addmod_site_route))eq_refl).
Qed.
Lemma YgqO k s:(k=n2w 4 \/k=n2w 16) ->reached(bodyof r)start(Ya3M k)s ->YNW s(strlit "m").
Proof.
destruct mulmod_guard_shape as(x & sh & e & t & Sh).
intros[->| ->].
- exact(Ydx3 _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 small_site_route)(proj1(proj2(proj2 YdXz)))(proj2 small_site_route)eq_refl).
- exact(Ydx3 _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 full_site_route)(proj2(proj2(proj2 YdXz)))(proj2 full_site_route)eq_refl).
Qed.
End Sites.
 
Definition YbXh(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")|_=>false end.
Definition YfMc(f:funname):bool:=bool_decide(f=strlit "digits_divmod").
Definition sb_mark(p:prog 64):bool:=match p with Dec k _(Op asm.Add[Var Global g;panLang.Const c])_=>
bool_decide(k=strlit "q") &&bool_decide(g=strlit "u256_ws") &&bool_decide(c=n2w 216)|_=>false end.
Example sb_origin:forallb(YqF sb_mark YfMc)(functions guestAst)=true /\
forallb(YaE(YhI sb_mark Yl2)(fun _=>true))(functions guestAst)=true /\sb_mark QAq.scan_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sb_roots:forallb(fun r=>excludes_site(YhI sb_mark Yl2)(fun _=>true)(bodyof r) &&negb(sb_mark(bodyof r)) &&
match collect_sites YbXh(bodyof r)with[]=>true|_=>false end)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Example dd_sites_eq:List.flat_map(Ya23 YbXh)(functions guestAst)=[YaXG;Ya3M(n2w 10);Ya3M(n2w 4);Ya3M(n2w 16)].
Proof. vm_compute;reflexivity. Qed.
Example pcs_shape:exists t,YaXG=DecCall(strlit "r")(Comb[One;One;One;One])(strlit "digits_divmod")
[Var Local(strlit "u");panLang.Const(n2w 8);Var Local(strlit "b")]t.
Proof. eexists;vm_compute;reflexivity. Qed.
Theorem YfMd {F} r(start en:state 64 F):In r closed2 ->code start=Yi ->reached(bodyof r)start QAq.scan_body en ->
exists k,(k=n2w 8 \/k=n2w 10 \/k=n2w 4 \/k=n2w 16) /\Ya en(strlit "m")k /\YNW en(strlit "d").
Proof.
intros Ir C R.
destruct sb_origin as(D & P & Mk).
pose proof sb_roots as A;rewrite forallb_forall in A;pose proof(A r Ir)as B;repeat rewrite andb_true_iff in B;destruct B as((Initial & Off) & Cs);apply negb_true_iff in Off.
destruct(Ygb sb_mark Yl2 YfMc D P(bodyof r)start en _ C Initial Off R Mk)
as(p & u & Rp & Edge & [Bad|(f & args & ls & rt & Al & Here & En & ->)]);[discriminate Bad|].
apply bool_decide_spec in Al;subst f.
assert(Sel:YbXh p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[YbXh];apply bool_decide_spec;reflexivity).
pose proof(Yc9 YbXh _ _ _ _ C Rp Sel)as I.
assert(G:YeS YbXh(bodyof r)=[YaXG;Ya3M(n2w 10);Ya3M(n2w 4);Ya3M(n2w 16)]).
{ unfold YeS;destruct(collect_sites YbXh(bodyof r));[exact dd_sites_eq|discriminate Cs]. }
pose proof(YN _ _ C _ _ Rp)as Cu.
rewrite G in I;destruct I as[<-|[<-|[<-|[<-|[]]]]].
- pose proof(YixY r start Ir C u Rp)as Nz.
destruct pcs_shape as(t & Sh);rewrite Sh in Here;destruct Here as(_ & <-).
destruct(YbFG u(strlit "b")(n2w 8)_ ls rt Cu Nz En)as(_ & Hm & Dn);exists(n2w 8);auto.
- pose proof(Yhxz r start Ir C u Rp)as Nz.
destruct Here as(_ & <-);destruct(YbFG u(strlit "m")(n2w 10)_ ls rt Cu Nz En)as(_ & Hm & Dn);exists(n2w 10);auto.
- pose proof(YgqO r start Ir C(n2w 4)u(or_introl eq_refl)Rp)as Nz.
destruct Here as(_ & <-);destruct(YbFG u(strlit "m")(n2w 4)_ ls rt Cu Nz En)as(_ & Hm & Dn);exists(n2w 4);auto 6.
- pose proof(YgqO r start Ir C(n2w 16)u(or_intror eq_refl)Rp)as Nz.
destruct Here as(_ & <-);destruct(YbFG u(strlit "m")(n2w 16)_ ls rt Cu Nz En)as(_ & Hm & Dn);exists(n2w 16);auto 6.
Qed.
 
Definition YcOP:=[declaration_tail;declaration_tail;declaration_tail;seq_second;binding_tail;binding_tail;declaration_tail;
seq_second;seq_second;seq_second;seq_second;seq_first].
Definition YaGR(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "divmnu")|_=>false end.
Example div_route_ok:unique_route YcOP YaGR QAq.scan_body YVP /\
forallb(fun r=>route_root_ok(bodyof r)YcOP YaGR QAq.scan_body)closed2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sb_shape:QAq.scan_body=Dec(strlit "q")One(Yab1 216)(Dec(strlit "r")One(Yab1 352)
(Dec(strlit "v")One(Yab1 560)(Seq Ybvz YbkC))).
Proof. vm_compute;reflexivity. Qed.


Definition ptag(p:prog 64):nat:=match p with Seq _ _=>1|If _ _ _=>2|While _ _=>3|Call _ _ _=>4|DecCall _ _ _ _ _=>5|Dec _ _ _ _=>6|_=>0 end.
Lemma Yc83 {F} a b(s u:state 64 F):child_run(Seq a b)s b u ->ptag a<>ptag b ->evaluate(a,s)=(None,u).
Proof. intros E N;inversion E;subst;[exfalso;apply N;reflexivity|assumption]. Qed.
Definition pargs(p:prog 64):nat:=match p with Call _ _ a=>length a|_=>0 end.
Lemma Yk7R {F} a b(s u:state 64 F):child_run(Seq a b)s a u ->pargs a<>pargs b ->u=s.
Proof. intros E N;inversion E;subst;[reflexivity|exfalso;apply N;reflexivity]. Qed.
Lemma dec_child {F} x sh e p(s u:state 64 F):child_run(Dec x sh e p)s p u ->exists v,eval s e=Some v /\u=set_var x v s.
Proof. intro E;inversion E;subst;eauto. Qed.
Lemma hw_other {F}(s:state 64 F)k x v w:Ya s k w ->x<>k ->Ya(set_var x v s)k w.
Proof. unfold Ya;intros H N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k))as[E|_];[contradiction|exact H]. Qed.
Lemma hw_same {F}(s:state 64 F)x w:Ya(set_var x(ValWord w)s)x w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x))as[_|E];[reflexivity|contradiction E;reflexivity]. Qed.
Lemma YdFC {F}(s:state 64 F)x v:mapped s ->mapped(set_var x v s).
Proof. intros(Cm & Dm);split;[exact Cm|exact Dm]. Qed.
Lemma YlTp {F}(s:state 64 F)off v:eval s(Yab1 off)=Some v ->
exists ws,FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) /\v=ValWord(ws+n2w off)%w.
Proof.
intro E;destruct(FLOOKUP(globals s)(strlit "u256_ws"))as[g|]eqn:G.
- destruct g as[[w]|vs|nm fs].
+ exists w;split;[reflexivity|];rewrite(Yaiq s w off G)in E;injection E as <-;reflexivity.
+ cbn[Yab1 eval extra.OPT_MMAP]in E;rewrite G in E;discriminate E.
+ cbn[Yab1 eval extra.OPT_MMAP]in E;rewrite G in E;discriminate E.
- cbn[Yab1 eval extra.OPT_MMAP]in E;rewrite G in E;discriminate E.
Qed.
Theorem YfRH {F} root(start en s:state 64 F)k:code start=Yi ->mapped en ->
reached root start QAq.scan_body en ->(forall ws,FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=dimword 64) ->
Ya en(strlit "m")k ->w2n k<=16 ->YNW en(strlit "d") ->follows_route YcOP QAq.scan_body en YVP s ->
exists mm n,Ya s(strlit "mm")mm /\Ya s(strlit "n")n /\1<=w2n n<=8 /\w2n n<=w2n mm /\w2n mm<=16.
Proof.
intros C M R Room Hm K16 Nz Fol.
pose proof(proj1 div_route_ok)as U.
rewrite sb_shape in Fol,U.
unfold YbkC,YbgD in Fol,U.
rewrite QEG.Yald in Fol.
rewrite QEG.Yald in U.
cbn[follows_route descend YcOP]in Fol.
destruct Fol as(b1 & u1 & D1 & E1 & b2 & u2 & D2 & E2 & b3 & u3 & D3 & E3 & b4 & u4 & D4 & E4 & b5 & u5 & D5 & E5 &
b6 & u6 & D6 & E6 & b7 & u7 & D7 & E7 & b8 & u8 & D8 & E8 & b9 & u9 & D9 & E9 & b10 & u10 & D10 & E10 & b11 & u11 & D11 & E11 &
b12 & u12 & D12 & E12 & -> & ->).
injection D1 as <-;injection D2 as <-;injection D3 as <-;injection D4 as <-;injection D5 as <-;injection D6 as <-;
injection D7 as <-;injection D8 as <-;injection D9 as <-;injection D10 as <-;injection D11 as <-;clear D12.
 
destruct(dec_child _ _ _ _ _ _ E1)as(v1 & V1 & ->);destruct(YlTp _ _ _ V1)as(ws & Ws & ->).
destruct(dec_child _ _ _ _ _ _ E2)as(v2 & V2 & ->).
destruct(dec_child _ _ _ _ _ _ E3)as(v3 & V3 & ->).
pose proof(Room ws Ws)as Rws.
lazymatch type of V3 with eval ?st _=_=>rewrite(Yaiq st ws 560 Ws)in V3 end;injection V3 as <-.
lazymatch type of E4 with child_run _ ?st _ _=>set(h:=st)in * end.
assert(Mh:mapped h)by(unfold h;repeat apply YdFC;exact M).
assert(Vh:Ya h(strlit "v")(ws+n2w 560)%w)by exact(hw_same _ _ _).
assert(Dh:FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals en)(strlit "d")).
{ unfold h;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _)as[E|_];[discriminate E|]);reflexivity. }
assert(Mmh:Ya h(strlit "m")k)by(unfold h;repeat apply hw_other;first[exact Hm|discriminate]).
assert(Nh:YNW h(strlit "d"))by(destruct Nz as(j & limb & J & Read & Nz);exists j,limb;split;[exact J|split;[cbn[eval]in Read |- *;rewrite Dh;exact Read|exact Nz]]).
 
pose proof(Yc83 _ _ _ _ E4 ltac:(discriminate))as Pack.
assert(W624:w2n(ws+n2w 624)%w=w2n ws+624)by(apply Yq;lia).
assert(W560:w2n(ws+n2w 560)%w=w2n ws+560)by(apply Yq;lia).
destruct(YdKr h u4 _(ws+n2w 624)%w(proj1 Mh)Vh Nh ltac:(rewrite W560,W624;lia)Pack)as(_ & i & dg & I & Dom & Cell & Dnz).
pose proof(Yhv _ _ _ _ Pack)as L4.
assert(M4:mapped u4)by exact(YP _ _ _ _ Pack Mh).
 
destruct U as(_ & _ & _ & _ & U5).
destruct(YoS _ _ _ _ _ _ _ _ _ _ U5(proj1 M4)E5)as(bd5 & ls5 & rt5 & val5 & z5 & En5 & Run5 & ->).
destruct En5 as(vs5 & Args5 & L5 & _).
unfold QAq.local_arg in Args5;cbn[extra.OPT_MMAP eval]in Args5;rewrite L4 in Args5;unfold Ya in Vh;rewrite Vh in Args5;injection Args5 as <-.
assert(Dl:FLOOKUP Yi(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_digits_len,One)))by(vm_compute;reflexivity).
rewrite(proj1 M4)in L5;destruct(Y8x _ _ _ _ Dl _ _ _ _ L5)as(-> & ->).
lazymatch type of Run5 with evaluate(_,?st)=_=>set(c5:=st)in * end.
assert(P5:Ya c5(strlit "p")(ws+n2w 560)%w /\Ya c5(strlit "n")(n2w 8))by
(split;unfold c5,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct P5 as(P5 & N5).
destruct(Ygsw c5 z5 _ i dg val5(proj1 M4)I P5 N5 Dom Cell Dnz Run5)as(n & -> & Npos & N8).
assert(Mz5:mapped z5)by exact(YP _ _ _ _ Run5(conj(proj1 M4)(proj2 M4))).
 
destruct U5 as(_ & U6).
lazymatch type of E6 with child_run _ ?st _ _=>set(h6:=st)in * end.
assert(M6:mapped h6)by(unfold h6;apply YdFC;destruct Mz5 as(Cz & Dz);split;[exact Cz|exact Dz]).
assert(Hm6:Ya h6(strlit "m")k)by(unfold h6;apply hw_other;[unfold Ya;cbn[set_locals locals];rewrite L4;exact Mmh|discriminate]).
assert(Hn6:Ya h6(strlit "n")n)by exact(hw_same _ _ _).
destruct(YoS _ _ _ _ _ _ _ _ _ _ U6(proj1 M6)E6)as(bd6 & ls6 & rt6 & val6 & z6 & En6 & Run6 & ->).
destruct En6 as(vs6 & Args6 & L6 & _).
unfold QAq.local_arg in Args6;cbn[extra.OPT_MMAP eval]in Args6;unfold Ya in Hm6;rewrite Hm6 in Args6.
destruct(FLOOKUP(locals h6)(strlit "u"))as[uv|];[injection Args6 as <-|discriminate Args6].
rewrite(proj1 M6)in L6;destruct(Y8x _ _ _ _ Dl _ _ _ _ L6)as(-> & ->).
lazymatch type of Run6 with evaluate(_,?st)=_=>set(c6:=st)in * end.
assert(N6:Ya c6(strlit "n")k)by(unfold c6,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ydr7 c6 z6 k val6 N6 Run6)as(mm & -> & Mmk).
assert(Mz6:mapped z6)by exact(YP _ _ _ _ Run6(conj(proj1 M6)(proj2 M6))).
 
destruct(dec_child _ _ _ _ _ _ E7)as(v7 & _ & ->).
assert(Fq1:framed(strlit "mm")YbEa=true)by(vm_compute;reflexivity).
assert(Fq2:framed(strlit "n")YbEa=true)by(vm_compute;reflexivity).
assert(Fi1:framed(strlit "mm")YaKd=true)by(vm_compute;reflexivity).
assert(Fi2:framed(strlit "n")YaKd=true)by(vm_compute;reflexivity).
assert(Fr1:framed(strlit "mm")YbEb=true)by(vm_compute;reflexivity).
assert(Fr2:framed(strlit "n")YbEb=true)by(vm_compute;reflexivity).
lazymatch type of E8 with child_run _ ?st _ _=>set(h8:=st)in * end.
assert(CL8:YbWt h8 mm n).
{ split;[unfold h8;apply YdFC;apply YdFC;destruct Mz6 as(Cz & Dz);split;[exact Cz|exact Dz]|split].
- unfold h8;apply hw_other;[exact(hw_same _ _ _)|discriminate].
- unfold h8;apply hw_other;[|discriminate];apply hw_other;[|discriminate];unfold Ya;cbn[set_locals locals];exact Hn6. }
pose proof(Yc83 _ _ _ _ E8 ltac:(discriminate))as Q8.
pose proof(YcAd _ _ _ _ _ Fq1 Fq2 CL8 Q8)as CL9.
pose proof(Yc83 _ _ _ _ E9 ltac:(discriminate))as Q9.
destruct(Yc9C _ _ _ _ CL9 Q9)as(-> & Le).
pose proof(Yc83 _ _ _ _ E10 ltac:(discriminate))as Q10.
pose proof(YcAd _ _ _ _ _ Fi1 Fi2 CL9 Q10)as CL10.
pose proof(Yc83 _ _ _ _ E11 ltac:(discriminate))as Q11.
pose proof(YcAd _ _ _ _ _ Fr1 Fr2 CL10 Q11)as CL11.
pose proof(Yk7R _ _ _ _ E12 ltac:(vm_compute;discriminate))as ->.
destruct CL11 as(_ & Hmm & Hnn).
exists mm,n;repeat split;try assumption;lia.
Qed.
 
Example dv_sites_eq:List.flat_map(Ya23 YaGR)(functions guestAst)=[YVP] /\
forallb(fun r=>match collect_sites YaGR(bodyof r)with[]=>true|_=>false end)closed2=true.
Proof. vm_compute;split;reflexivity. Qed.
Example divmnu_req:wreq1(strlit "divmnu")division_args=Some[(local_arg "q",128);(local_arg "r",64)].
Proof. vm_compute;reflexivity. Qed.
Section Closed2Divmnu.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Hypothesis Mst:mapped start.
Lemma YixT b0 e0 p(s:state 64 F)args:act isW1(bodyof r)start b0 e0 p s ->YJ p(strlit "divmnu")args ->
p=YVP /\args=division_args /\exists mm n,Ya s(strlit "mm")mm /\Ya s(strlit "n")n /\1<=w2n n<=8 /\w2n n<=w2n mm /\w2n mm<=16.
Proof.
intros A Here.
pose proof(Yjv isW1 _ _ _ _ _ _ A)as Rp.
assert(Sel:YaGR p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[YaGR];apply bool_decide_spec;reflexivity).
pose proof(Yc9 YaGR _ _ _ _ C Rp Sel)as I.
destruct dv_sites_eq as(Sites & Roots);rewrite forallb_forall in Roots;pose proof(Roots r Ir)as Cs.
assert(G:YeS YaGR(bodyof r)=[YVP])by(unfold YeS;destruct(collect_sites YaGR(bodyof r));[exact Sites|discriminate Cs]).
rewrite G in I;destruct I as[<-|[]].
split;[reflexivity|split;[destruct Here as(_ & <-);reflexivity|]].
destruct div_route_ok as(U & RO);rewrite forallb_forall in RO.
destruct(recover_route_at _ _ _ _ _ _ _ U(RO r Ir)C Rp)as(en & Ren & Fol).
destruct(YfMd r start en Ir C Ren)as(k & Ks & Hm & Nz).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Mst Ren).
assert(Room:forall ws,FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=dimword 64).
{ intros ws W;pose proof(okG_reached H(bodyof r)start C(YcKe r Ir)Start _ _ Ren(strlit "u256_ws")640 ws(or_introl eq_refl)W);lia. }
assert(K16:w2n k<=16)by(destruct Ks as[->|[->|[->| ->]]];vm_compute;discriminate).
exact(YfRH _ start en s k C Men Ren Room Hm K16 Nz Fol).
Qed.
Theorem Yciq b0 e0 p(s:state 64 F)args bd ls rt de dv(u:state 64 F)dst v:
act isW1(bodyof r)start b0 e0 p s ->YJ p(strlit "divmnu")args ->QJ.entry_call s(strlit "divmnu")args bd ls rt ->
reached bd(set_locals ls(dec_clock s))(panLang.Store de dv)u ->Yi5 de=None ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A Here En Rs K D V.
destruct(YixT _ _ _ _ _ A Here)as(-> & -> & mm & n & Hmm & Hn & N18 & Nm & M16).
pose proof(Yjv isW1 _ _ _ _ _ _ A)as Rp.
pose proof(YN _ _ C _ _ Rp)as Cs.
destruct(YbEf r H start Ir C Hd HS HAall Start _ _ _ _ _ _ A Here eq_refl)as(rs & Req & Rooms).
rewrite divmnu_req in Req;injection Req as <-.
pose proof(entry_sok _ _ _ _ _ _ Cs En)as So.
destruct En as(vs & Args & L & Cl).
unfold division_args in Args;cbn[List.map QAq.local_arg extra.OPT_MMAP eval]in Args.
unfold Ya in Hmm,Hn;rewrite Hmm,Hn in Args.
destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Q;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "r"))as[vr|]eqn:Rr;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "u"))as[vu|]eqn:Uu;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "v"))as[vv|]eqn:Vv;[|discriminate Args].
injection Args as <-.
assert(Dd:FLOOKUP Yi(strlit "divmnu")=Some(Yajt,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite Cs in L;destruct(Y8x _ _ _ _ Dd _ _ _ _ L)as(-> & ->).
lazymatch type of Rs with reached _ ?st _ _=>set(e:=st)in * end.
assert(Le:forall x,FLOOKUP(locals e)x=FLOOKUP(FEMPTY |++ ZIP(MAP fst Yajt,[vq;vr;vu;ValWord mm;vv;ValWord n]))x)by reflexivity.
assert(O:okH H dv_env e).
{ intros x c p0[Eq|[Eq|[]]]Lx;injection Eq as <- <-;rewrite Le in Lx;cbn[Yajt List.map list.MAP list.ZIP]in Lx;rewrite FLOOKUP_FUPDATE_LIST in Lx;cbn in Lx.
- injection Lx as ->;exact(Rooms _ _ _(or_introl eq_refl)Q).
- injection Lx as ->;exact(Rooms _ _ _(or_intror(or_introl eq_refl))Rr). }
assert(Lm:FLOOKUP(locals e)(strlit "m")=Some(ValWord mm))by(rewrite Le;cbn[Yajt List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals e)(strlit "n")=Some(ValWord n))by(rewrite Le;cbn[Yajt List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Oi:iok dv_ie e).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists mm;split;[exact Lm|lia]|exists n;split;[exact Ln|lia]]. }
assert(Rl:rok dv_rl e).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as <- <-;rewrite Lm in La;rewrite Ln in Lb;injection La as <-;injection Lb as <-;exact Nm. }
assert(G:okG H statT e)by exact(okG_reached H(bodyof r)start C(YcKe r Ir)Start _ _ Rp).
exact(YfRF e u H de dv dst v Cs Hd O Oi Rl So G Rs K D V).
Qed.
 


End Closed2Divmnu.
End QtW.

Module QJq.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qah Qce Qbv Qd1 Qabg Qax QaV Qbr Qag Qac QJ Qaf QG QQ QN QT Qaa Qao Qc5 Qam Qbp QU Qab QaK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qajp Qs6 Qcz Qh8 Qa1.
Import Qakb Qagf QaiM Qjq QaZ QtW Qow QbG QY QaC Qbl Qoj QaK Qca Qak.













Import Qep QLA QagB Qbi Qdu Qek Qbj QaE.
Lemma YaHd {F}(s fin:state 64 F)key:
(key=strlit "ev" \/key=strlit "cur_cont") ->
code s=Yi ->reached YU s Qcz.finish_body fin ->
FLOOKUP(globals fin)key=FLOOKUP(globals s)key.
Proof.
intros Key C Inside.
change(reached(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Ygf Ybv))s Qcz.finish_body fin)in Inside.
destruct(Ya5 _ _ _ _ Inside)as[(Bad & _)|(q & en & Edge & More)];[discriminate Bad|];inversion Edge;subst.
match goal with R:eval s(panLang.Const _) =Some _ |- _=>injection R as <- end.
change(reached(Seq Ygf Ybv)(Ya2 s)Qcz.finish_body fin)in More.
destruct(Ya5 _ _ _ _ More)as[(Bad & _)|(q & v & Next & Tail)];[discriminate Bad|];inversion Next;subst.
- exact(False_rect _(Yf0G(Ya2 s)fin C Tail)).
- match type of Tail with reached _ ?m _ _=>rename m into mid end.
match goal with P:evaluate(_,_)=(None,mid) |- _=>rename P into Selected end.
pose proof(Yg3F _ _ _ C Selected Tail)as Frame.
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Selected)C).
destruct(YfDS mid fin Cm Tail)as(ep & Run & Child).
pose proof(f_equal snd(YfDs ep fin(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cm)Child))as Eq.
change(globals fin=globals ep)in Eq;rewrite Eq.
assert(Same:FLOOKUP(globals ep)key=FLOOKUP(globals mid)key).
{ destruct Key as[->| ->];[exact(Yao _ _(proj1 active_writer_table)(epilogue_call,mid)Cm eq_refl _ _ Run)|exact(Yao _ _(proj2 active_writer_table)(epilogue_call,mid)Cm eq_refl _ _ Run)]. }
rewrite Same.
change(FLOOKUP(globals(Yl mid))key=FLOOKUP(globals s)key);now rewrite Frame.
Qed.
Lemma Yetw {F}(s fin:state 64 F):
code s=Yi ->reached YU s Qcz.finish_body fin ->
FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof. apply YaHd;auto. Qed.

Import Qld Qbw QbU.
End QJq.

Module Qj7.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qqq QSA QJ Qap Qeq Qat QN QT QY QU.

Open Scope N_scope.
Local Opaque evaluate.

Definition YgE {F}(s:state 64 F)ev(a:word 64):Prop:=
exists l data,
w2n a<w2n data /\w2n data+32<=w2n l /\w2n l+24<=w2n ev /\
Yj s ev 88=panSem.Word l /\Yj s l 0=panSem.Word data /\
Yj s l 8=panSem.Word(n2w 0) /\Yj s l 16=panSem.Word(n2w 4).

Lemma YcnB {F}(s:state 64 F)ev a:
Ycny s ev ->
(forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->w2n a<w2n data) ->
YgE s ev a.
Proof.
intros(l & data & _ & Buf & Header & List & Data & Count & Capacity)Earlier.
exists l,data;exact(conj(Earlier l data List Data)(conj Buf(conj Header(conj List(conj Data(conj Count Capacity)))))).
Qed.

Local Example append_decl:
FLOOKUP Yi(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Theorem YiMV {F}(s t:state 64 F)args body ls rt ev a ret:
code s=Yi ->QJ.entry_call s(strlit "log_append")args body ls rt ->
(exists owner value,args=[owner;value] /\eval s owner=Some(ValWord ev)) ->
YG ev ->YgE s ev a ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code Entry(owner & value & -> & Owner)Record
(l & data & Below & Buffer & Header & List & Data & Count & Capacity)Run.
destruct Entry as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP]in Args;rewrite Owner in Args.
destruct(eval s value)as[val|]eqn:Read;[|discriminate Args].
injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,append_decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shapes);apply bool_decide_spec in Shapes.
assert(Scalar:One=shape_of val).
{ inversion Shapes as[|? ? ? ? ? Tail];subst.
inversion Tail;subst;assumption. }
destruct val as[[log]|fields|name fields];cbn[shape_of]in Scalar;try discriminate Scalar.
lazymatch type of Run with evaluate(_,?en)=_=>set(callee:=en)in Run end.
assert(E:Ya callee(strlit "e")ev).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Log:Ya callee(strlit "log")log).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Spare:w2n(n2w 0:word 64)<w2n(n2w 4:word 64))by(change(0<4);lia).
refine(YcfH callee t ev log l data(n2w 0)(n2w 4)ret
Code E Log List Data Count Capacity Spare Run a _ _).
- intro Eq;apply(f_equal w2n)in Eq.
rewrite YvO in Eq by(destruct Record as(_ & Room & _);
unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
lia.
- change((n2w 0*n2w 8:word 64)%w)with(n2w 0:word 64).
rewrite(proj1 WORD_ADD_0);intro Eq;subst a;lia.
Qed.
End Qj7.

Module Qko.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qj7 QSA QhL Qcl Qap Qeq QY Qat QN QT.

Open Scope N_scope.




Lemma YtZ {F}(s t:state 64 F)ev a:
YG ev ->YgE s ev a ->
(forall cell,w2n a < w2n cell ->memory t cell=memory s cell) ->
YgE t ev a.
Proof.
intros Record(l & data & Below & Buffer & Header & List & Data & Count & Capacity)Keep.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
exists l,data;split;[exact Below|split;[exact Buffer|split;[exact Header|]]].
unfold Yj in *;repeat rewrite Keep by(rewrite YvO by lia;lia);auto.
Qed.

Definition YbZx(ev cell:word 64):Prop:=
w2n cell<w2n ev \/cell=(ev+n2w 88)%w.

Lemma Yevp {F}(s t:state 64 F)ev a:
YG ev ->YgE s ev a ->
(forall cell,w2n a < w2n cell ->YbZx ev cell ->memory t cell=memory s cell) ->
YgE t ev a.
Proof.
intros Record(l & data & Below & Buffer & Header & List & Data & Count & Capacity)Keep.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
exists l,data;split;[exact Below|split;[exact Buffer|split;[exact Header|]]].
unfold Yj in *;repeat rewrite Keep by
first[rewrite YvO by lia;lia|right;reflexivity|left;rewrite YvO by lia;lia];auto.
Qed.
End Qko.

Module QaxR.
Import Base.
Import words.
Import panSem.
Import QdH QatU Qj7 Qko Qap QJ QQ Qag Qay QaH QaQ QN QT.

Open Scope N_scope.

Theorem YkQL {F}(u s:state 64 F)ev a:
code u=Yi ->YG ev ->YgE u ev a ->
(forall en z value,reached preparation u YaX en ->
Yx en=Yx u ->evaluate(YaX,en)=(Some(panSem.Return value),z) ->
forall cell,w2n a<w2n cell ->YbZx ev cell ->memory z cell=memory en cell) ->
evaluate(preparation,u)=(None,s) ->YgE s ev a.
Proof.
intros Code Record Logs Depth Run.
destruct(QaH.YaQ YI preparation u)as(cost & Work).
destruct(YCh u s cost Code Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & _ & Visit)].
- exact(YtZ u s ev a Record Logs
(fun cell _=>f_equal(fun m=>m cell)(f_equal fst Same))).
- apply(Yevp u s ev a Record Logs).
intros cell Later Region.
rewrite(f_equal fst Out:memory s=memory z),<-(f_equal fst In:memory en=memory u).
exact(Depth en z value Visit In Call cell Later Region).
Qed.
End QaxR.

Module QaoX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Open Scope N_scope.
Local Opaque evaluate.

Local Example gas_used_decl:
FLOOKUP Yi(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.




Definition Ya3L {F}(en:state 64 F)a:Prop:=
forall site f args s body ls rt result z,
YDU f=true ->YJ site f args ->
reached YaX en site s ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(result,z) ->Yaf result ->
memory z a=memory s a.




Local Lemma Yfnj {F}(s t:state 64 F)ev a off value:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YdJ ev ->off<=216 ->w2n a<w2n ev+off ->
evaluate(Store(Yfl(strlit "ev")off)value,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Map Current(Room & Cells)Off Below Run.
assert(Later:w2n ev+off<=w2n(ev+n2w off)%w)by(rewrite YvO by lia;lia).
exact(Ysh s t _ _ _(w2n ev+off)Map(Ydy s _ ev off Current)Later Run a Below).
Qed.

Theorem YcOa {F}(en t:state 64 F)ev msg ret a:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
Yj en ev 112=panSem.Word msg ->YdJ ev ->
w2n msg+176<=scratchStart ->scratchStart<=w2n a ->w2n a<w2n ev+192 ->
Ya3L en a ->
evaluate(YaX,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros Map Active Message Cells MsgFit Above Below Calls Run.
set(P:=@Yl7 F a(memory en a)).
assert(Plan:YdX YaX en P YaX).
{ refine(YxF YaX en P(Yws a(memory en a))
YXo YaYj _ _ YaX direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold YXo in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+ apply(Yws _ _ s z);[|exact Prior].
exact(Ydf no_reads YgZ p Pure s z outcome(proj1 Ms)Eval).
+ apply YaC4 in Stores;unfold P,Yl7 in *.
pose proof(proj2(Yam _ _(proj1 active_writer_table)YaX en p s
(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YKN _ _ _ _ _ Eval Flow)as ->.
* rewrite(Yfnj s z ev a 200 _ Ms Current Cells ltac:(lia)ltac:(lia)Eval);exact Prior.
* rewrite(Yfnj s z ev a 192 _ Ms Current Cells ltac:(lia)ltac:(lia)Eval);exact Prior.
* assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YaQ9 en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yj s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YeC s ev 72 w Current Slot Read)as Value.
destruct(YbE s z _ _ _ _(Ybc s _ msg(n2w 48)LocalMsg)Value Eval)as(_ & _ & Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YvO in Eq by
(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+ unfold P,Yl7 in *.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+ apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(Yai s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(Yws _ _ s z);[|exact Prior].
exact(Ydf _ YgZ(Yh guestFn_frame_state_gas_used)
eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.




Import Qko Qj7.
End QaoX.

Module QkD.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import Qmn Qb1 QLG.
Import QND QdH QaJ QaF QaH.
Import Parameters.
Import Qaa Q2J Qvm QatK QawI Q6n QAf QdC Qai QcL Qau Qaw QcB.
Import QatU Qj4 Qft.
Import Qmc Qdd QiZ QLw QSA Qj7 Qko QaxR QaoX QY Qap Qeq.







Local Example depth_prepare_keeps_active_pair:
keeps_key(strlit "ev")Yme YaX=true /\
keeps_key(strlit "cur_cont")Yme YaX=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma Ybwf {F}(u s:state 64 F)key:
code u=Yi ->
forallb(Qah.entry_ok key Yme)(functions guestAst)=true ->
keeps_key key Yme YaX=true ->
evaluate(preparation,u)=(None,s) ->FLOOKUP(globals s)key=FLOOKUP(globals u)key.
Proof.
intros Code Closed Keep Run.
destruct(QaH.YaQ YI preparation u)as(cost & Work).
destruct(YCh u s cost Code Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & _ & Visit)].
- rewrite(f_equal snd Same:globals s=globals u);reflexivity.
- rewrite(f_equal snd Out:globals s=globals z).
rewrite(Yao key Yme Closed(YaX,en)Ce Keep _ _ Call).
change(FLOOKUP(globals en)key=FLOOKUP(globals u)key).
rewrite(f_equal snd In:globals en=globals u);reflexivity.
Qed.










Import QVl QU4 Qj5.

Local Lemma YkPU {F}(en z:state 64 F)value cap:
code en=Yi ->YdS cap(globals en) ->
evaluate(YaX,en)=(Some(panSem.Return value),z) ->YdS cap(globals z).
Proof.
intros Code Order Run.
assert(Marks:YbnW en cap 0).
{ intros s sh tail Path _;exact(YaGC en s cap _ Code Order Path eq_refl). }
exact(YcN9 en cap 0 Code Marks(YaX,en)(reached_root _ _)
depth_locally_safe _ _ Run Logic.I(N.le_0_l _)Order).
Qed.

Local Lemma YkQM {F}(s t:state 64 F)cap:
code s=Yi ->YdS cap(globals s) ->
evaluate(preparation,s)=(None,t) ->YdS cap(globals t).
Proof.
intros Code Order Run.
destruct(QaH.YaQ YI preparation s)as(cost & Work).
destruct(YCh s t cost Code Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & _ & Visit)].
- rewrite(f_equal snd Same:globals t=globals s);exact Order.
- rewrite(f_equal snd Out:globals t=globals z).
apply(YkPU en z value cap Ce);[rewrite(f_equal snd In:globals en=globals s);exact Order|exact Call].
Qed.

Theorem Ybau {F}(start x:state 64 F):
code start=Yi ->reached QG.entry_call start Ycq x ->
exists rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
YdS(w2n rec)(globals x).
Proof.
intros Code At.
destruct(YccK start x Code At)as(s & z & Clock & Site & Store & Same & w & Snapshot).
destruct(Yauc start s Code Site)
as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & Msg & InData & OutData & Path & Prep).
pose proof(YN _ _ Code _ _ Enter)as Cf.
destruct(YamZ frame done_ ret Cf Run)as(_ & rec & Cur & Cap).
pose proof(YN _ _ Code _ _ Path)as Cu.
assert(U:globals u=globals done_)by exact(f_equal snd OutData).
assert(P:YdS(w2n rec)(globals s)).
{ exact(YkQM u s _ Cu ltac:(rewrite U;exact Cap)Prep). }
pose proof(Ybwf u s(strlit "cur_cont")Cu
(proj2 active_writer_table)(proj2 depth_prepare_keeps_active_pair)Prep)as Current.
assert(G:globals x=globals s).
{ destruct(Ybi _ _ _ _ Store)as(_ & SameStore).
exact(eq_trans SameStore(f_equal snd Same)). }
exists rec;rewrite G;split;[rewrite Current,U;exact Cur|exact P].
Qed.
End QkD.

Module Qu9.
Import QaW.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxa QoX Qjy Qcz Qep QmV QG QaZ QJ Qaf Qab QQ QN QT Qa1 Qca QU QY Qae Qac Qdu QaK QZ Qdy QbH QbE Qcy Qa5 Qbj QaE QbK Qaj QbF QrO Qsd Qah Qce Qld Qaa QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbS Qcc QQK QA3 Qbh Qadt QjL QaE Qbq.
Import QJq Qky QaN Qai QFR QjZ QcW Qji QfO QbU Qjq.

Import QagB QLA Qbi Qao Qh8 Qajp Qow Qakb Qep QjC Qax Qj5 QLN Qmc Qdd QlF Qdc Qca Qak Qan Qcy QJ QKR QkD QoE Qcl Qap QaX Qa2.
Local Example root_start_cap:
excludes_site YB3 neutral Qcl.start_call=true /\check_live false Qcl.start_call=true /\YpF Qcl.start_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example epilogue_cursor_keys:
forallb(fun k=>call_global_check k(preserves_key k 18)Qep.epilogue_call)
[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YepR {F}(start head:state 64 F):
code start=Yi ->reached QG.entry_call start driver head ->Yasg(globals head).
Proof.
intros C At;destruct(Ybat _ _ C At)as(x & y & _ & _ & Xt & Run & End).
destruct(Ybau start x C Xt)as(rec & Cur & Order).
pose proof(YN _ _ C _ _ Xt)as Cx;destruct root_start_cap as(Ex & Live & Safe).
rewrite(f_equal snd End:globals head=globals y);exists rec;split.
- rewrite(Yao _ _(proj2 active_writer_table)(Qcl.start_call,x)Cx eq_refl _ _ Run);exact Cur.
- exact(YXc Qcl.start_call x y(w2n rec)None Cx Ex Live Safe Order Run I).
Qed.

Lemma YafU {F}(s fin:state 64 F)key:
List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont"] ->
code s=Yi ->reached YU s Qcz.finish_body fin ->
FLOOKUP(globals fin)key=FLOOKUP(globals s)key.
Proof.
intros Key C Inside.
change(reached(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Ygf Ybv))s Qcz.finish_body fin)in Inside.
destruct(Ya5 _ _ _ _ Inside)as[(Bad & _)|(q & en & Edge & More)];[discriminate Bad|];inversion Edge;subst.
match goal with R:eval s(panLang.Const _) =Some _ |- _=>injection R as <- end.
change(reached(Seq Ygf Ybv)(Ya2 s)Qcz.finish_body fin)in More.
destruct(Ya5 _ _ _ _ More)as[(Bad & _)|(q & v & Next & Tail)];[discriminate Bad|];inversion Next;subst.
- exact(False_rect _(Yf0G(Ya2 s)fin C Tail)).
- match type of Tail with reached _ ?m _ _=>rename m into mid end.
match goal with P:evaluate(_,_)=(None,mid) |- _=>rename P into Selected end.
pose proof(Yg3F _ _ _ C Selected Tail)as Frame.
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Selected)C).
destruct(YfDS mid fin Cm Tail)as(ep & Run & Child).
pose proof(f_equal snd(YfDs ep fin(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cm)Child))as Eq.
change(globals fin=globals ep)in Eq;rewrite Eq.
assert(Same:FLOOKUP(globals ep)key=FLOOKUP(globals mid)key).
{ pose proof epilogue_cursor_keys as All;rewrite forallb_forall in All.
exact(YbD key _(Ybw key 18)Qep.epilogue_call(All key Key)mid ep None Cm Run). }
rewrite Same.
change(FLOOKUP(globals(Yl mid))key=FLOOKUP(globals s)key);now rewrite Frame.
Qed.
End Qu9.

Module QcWM.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q7B QahA Qah Qce QaK Qek Qbjh Qdi Qca Qa1 QN QT QJ Qaf Qac Qbp Qay QaH QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qdd Qmc QqB QjC QlF Qdc Qcu QqC Qj5 Qax Qbp QnT QbO Qdn6.
Definition Ydqp n:=match YfR(n2w(N.of_nat n))dispatcher with
|Some(_,Some p)=>excludes_site YB3 neutral p &&check_live false p &&forallb(fun key=>keeps_key key(fun _=>true)p)YHv
|_=>false end.
Example classified_cursor_routes:
forallb(fun n=>Y9D(N.of_nat n)||Ydqp n)YyO=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YjUN {F}(s t:state 64 F)(b:word 8)r:
code s=Yi ->Ya s(strlit "op")(w2w b:word 64) ->Y9D(w2n b)=false ->
Yasg(globals s) ->evaluate(dispatcher,s)=(r,t) ->Y5D r ->Yasg(globals t).
Proof.
intros C Op Ordinary(rec & Cur & Order)Run Res.
assert(Lim:w2n b<256)by exact(w2n_lt b).
assert(Ok:Ydqp(N.to_nat(w2n b))=true).
{ assert(In:List.In(N.to_nat(w2n b))YyO)by(apply List.in_seq;lia).
pose proof((proj1(forallb_forall _ _))classified_cursor_routes _ In)as Q;change(Y9D(N.of_nat(N.to_nat(w2n b)))||Ydqp(N.to_nat(w2n b))=true)in Q;now rewrite N2Nat.id,Ordinary in Q. }
unfold Ydqp in Ok;rewrite N2Nat.id in Ok.
destruct(YfQL s(w2n b)Lim Op)as(n & body & Path & Same & _);rewrite Path in Ok.
apply andb_true_iff in Ok as[Both Keys];apply andb_true_iff in Both as[Ex Live].
exists rec;split;[rewrite(YjUO s t b r C Op Ordinary Run);exact Cur|].
rewrite Same in Run;exact(YXc body s t(w2n rec)r C Ex Live((proj1(forallb_forall _ _))Keys)Order Run Res).
Qed.

Import Qa5 Qbj Qao Qaa Qu9 QbE Qcy QKR QaQ.
End QcWM.

Module QcWN.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qah Qce Qbv Qd1 Qabg Qax QaV Qbr Qag Qac QJ Qaf QG QQ QN QT Qaa Qao Qc5 Qam Qbp QU Qab QaK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qajp Qmc Qdd QqC QjC QqB Qdc QlF Qj5 Qcu Qa2.
Definition cursor_leaf p:=Ydoa p &&excludes_site YB3 neutral p &&check_live false p &&forallb(fun key=>keeps_key key(fun _=>true)p)YHv.
Fixpoint cursor_callee fuel f:bool:=if bool_decide(f=strlit "frame_open" \/ f=strlit "alloc")then true else
match FLOOKUP Yi f with Some(_,(p,_))=>
match fuel with O=>cursor_leaf p |S d=>YeM cursor_leaf(cursor_callee d)p end|None=>false end.



Section Activation.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=Yi.
Let P(s:state 64 F):=Yasg(globals s).










End Activation.

Import Qa1 Qek QcWM Qu9 Qdi Qbjh QaK Qca Qay QaH Qbj Qa5 Qcy QKR Qao QbE QaQ.
End QcWN.

Module Qdn7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcWN Qce Qaf Qoq Qu9 Qmc QaW Qh8 QiV Qa5 Qbj Qcy Qa1 Qac QN QJ Qao QbE QKR QaQ QG Qcz QqB QjC QlF Qah Qdc Qax Qj5 QU QqC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QT QAF Qs6 Qbv Qbr QaV QvJ QlA Qah QaW QCP Qcw QeV Qmc Qdd Qcu Qa2 QaC Qak Qat Qag QaX QZ.
Import lemmas.



Local Definition frame_call:=Y0g(strlit "frame_mem_release")(YajJ continuation_pair).



Section Writes.
Context {F:Type}(en:state 64 F).
Let P(s:state 64 F):=Yasg(globals s).
Let keeps:=YdX finish_body en P.
Hypothesis C:code en=Yi.








Definition Ykbu:=forall s old v,
reached finish_body en YUy s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord old) ->
eval s(panLang.Load One(increment(strlit "rec")(n2w 8)))=Some v ->
exists prev,v=ValWord prev /\w2n old<=w2n prev.



Local Lemma ordered_pop:Ykbu ->keeps YUy.
Proof.
intros Pop s r t At(old & Cur & fp & sp & Fp & Sp & Range)Run Flow.
rewrite evaluate_eqn in Run;cbn[YUy evaluate_body]in Run.
destruct(eval s _)as[v|]eqn:V in Run;[|injection Run as <- <-;contradiction].
destruct(Pop s old v At Cur V)as(prev & -> & Bound).
destruct(is_valid_value _ _ _ _)in Run;[|injection Run as <- <-;contradiction];injection Run as <- <-;exists prev;split.
- cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exists fp,sp;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact Fp|split;[exact Sp|lia]].
Qed.









End Writes.

Import Qai Qjm QKR QfO QbE Qcy Qaa QaQ.
End Qdn7.

Module Qxx.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.
Open Scope N_scope.

Import QaA1.
Import QaUp Qau QdC QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS.

Import Q4C QaXL Qji Qlg QA3 Qai Qaa QaQ QbK.
Import Qjw Qcc Qek Qbh.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.

Local Opaque YaTK baselineSubmission YT6.
Import QcWN Qdn7.
Import QXt QcY.
Definition YcDK {F}(start:state 64 F)credit:=forall lower,
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall h,lower<=clock h+1 ->reached QG.entry_call start driver h ->
exists n,Yys 1 h=Some n /\n<=credit.

Lemma Ylp2 {F}(start:state 64 F):YlyB start ->YcDK start YSQ.
Proof.
intros Roots lower U P h Time Head;pose proof(Roots lower U P h Time Head)as Root.
destruct(YkUQ h Root)as(n & Pot & Max);exists n;split;[|exact Max].
destruct Root as(ev & rec & E & R & K).
assert(Chain:spill_chain h ev rec[(ev,rec)])by(now constructor).
assert(Eq:Ygp h[(ev,rec)]=n).
{ apply(YJn h);[exists ev,rec,[(ev,rec)];auto 8|exact Pot]. }
unfold Yys,YaS2;rewrite E,R;cbn[ValWord].
rewrite(Yc3W _ _ _ _ Chain 1 ltac:(reflexivity));cbn[option_map];now rewrite YcYd,Eq.
Qed.
End Qxx.

Module QaYH.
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
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Import QPq Qcs QiO QhV.
Import Qjk QcF Qan.
Import Qcp.
Local Definition YfjY(p:prog 64):bool:=match p with
|DecCall k _ f _(panLang.Return(Var Local x))=>bool_decide(k=strlit "a" /\f=strlit "ws_get_account_optional" /\x=k)
|_=>false end.
Definition YecO:=outside_names(map strlit["get_pre_tx_account";"idx_start_account";"incorporate_tx_into_block";"update_builder_from_tx";"account_deployable";"account_exists";"account_exists_and_is_empty";"calculate_delegation_cost";"check_transaction";"clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"execute_block";"ext_code_of";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"get_account";"get_account_optional";"get_pre_state_account";"get_pre_state_account_optional";"increment_nonce";"is_account_alive";"move_ether";"op_balance";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"op_selfbalance";"op_selfdestruct";"op_sstore";"op_staticcall";"prepare_dispatch";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_frames";"set_account_balance";"set_code";"set_delegation";"set_storage";"start_child";"validate_authorization_checks"]).
Example witness_after_init_checked:
forallb(cut_entry Yd6 YfjY YecO)(functions guestAst)=true /\
Ye0 Yd6 YfjY YecO QG.entry_call=true /\
Ye0 Yd6 YfjY YecO after_block_read=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ygbm input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read sys ->
reached after_block_read sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)YaD=Some(ValWord ptr) /\w2n ptr+64<=w2n bs /\w2n YF<=w2n bs.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct witness_after_init_checked as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YaBP input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
destruct(YaBQ input ctxt s0 k st D Visit)as(hp & H & Hi & owner & tab & B' & Slot & Floor & _);rewrite B in B';injection B' as <-.
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact(conj Fit Floor)]].
Qed.
End QaYH.

Module QaLa.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5.
Import Qaop QcT QfT Qtl Qas6 Qa8 Qbl QajP Qs1 Qavr QiN Qau7.
Import Qcs QfW QfN Qcp Qaiz QaL.
Import QbG Qfs QaM QvL QaI8 Qax.
Section BeforeTarget.
Variable key:mlstring.
Variables(allow:funname->bool)(mark:prog 64->bool).
Hypothesis Closed:forallb(Qah.entry_ok key allow)(functions guestAst)=true.
Fixpoint YBn(p:prog 64):bool:=if mark p then true else match p with
|Dec _ _ _ q=>YBn q
|Seq a q=>keeps_key key allow a &&YBn q
|DecCall _ _ f _ q=>allow f &&YBn q
|_=>false end.
Lemma YefR {F} goal(u:state 64 F)p s:
caller_path mark goal u p s ->code s=Yi ->YBn p=true ->
FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros Path;induction Path;intros C Safe;[reflexivity| | |].
- cbn[YBn]in Safe;rewrite H in Safe;exact(IHPath C Safe).
- cbn[YBn]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H0);exact C).
rewrite(IHPath Cm B);exact(Yao key allow Closed(a,s)C A _ _ H0).
- cbn[YBn]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Cm B);change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
exact(Yao key allow Closed(pc,set_locals ls(dec_clock s))C(Yzm key allow Closed _ _ _ _ _ _ C H0 A)_ _ H1).
Qed.
End BeforeTarget.
Definition Ykdm:=Eval vm_compute in grow_preparation 14[strlit "ws_account_leaf";strlit "alloc"].
Definition YgE7 f:=existsb(fun g=>bool_decide(f=g))Ykdm.
Definition YaLW:=Yh guestFn_ws_get_account_optional.
Example predecode_key_checks:
forallb(Qah.entry_ok(strlit "scratch_ptr")YgE7)(functions guestAst)=true /\
YBn(strlit "scratch_ptr")YgE7 Ybqc YaLW=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YfuQ f:=Yq1 f &&negb(bool_decide(f=strlit "ws_get_account_optional")).
Example decoder_spine_checks:
forallb(YaE Ybqc YfuQ)(functions guestAst)=true /\
checked_spine Ybqc YfuQ YaLW=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YhqA {F}(s u:state 64 F):
code s=Yi ->reached after_block_read s Yvd u ->
FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof.
intros C At.
destruct(YfjU YGl YbdD s u Yvd(proj1 decode_sources)eq_refl eq_refl eq_refl C At eq_refl)as(m & Visit & Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(Ya5 _ _ _ _ Visit)as[(Bad & _)|(q & v & Edge & Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))))s q v)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & _)end.
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YaLW,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
exact(YefR _ _ _(proj1 predecode_key_checks)_ _ _ _(YSE _ _(proj1 decoder_spine_checks)_(proj2 decoder_spine_checks) (set_locals ls(dec_clock s))m YbdD C Tail eq_refl)C(proj2 predecode_key_checks)).
- destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(q & z & Bad & _)];[discriminate Bad|inversion Bad].
Qed.
End QaLa.

Module QaMh.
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
Import Qxk Qcp Qtg Qax QaL QaV Qa0 Qee Qff QQ Qat QfU Qaf Qao QJ Qj6 QN QG Qw3 Qan Qaa.

Open Scope N_scope.

Example only_witness_hash:excludes_site YaIT YnV after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yi ->reached after_block_read en p s ->
YJ p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(YaT _ _(proj1 only_dispatch_hash)_ _ _ _ C only_witness_hash At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with YaIT ?p=false=>change(negb(hash_site p)=false)in Good end;
exact(proj1(Bool.negb_false_iff _)Good).
Qed.

Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YlPG {F}(start en s t:state 64 F)p args b ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read en ->
reached after_block_read en p s ->YJ p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YN _ _(proj1 M)_ _ All)as C.
pose proof(witness_hash_site en s p args(YN _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Y5Z _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YmM 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Yd7k start s M Base All)as(out & Out & Fit).
destruct(YbQs start s YI0 M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n YF<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YalT=Some vs)in A;cbn[YalT extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Yazs entry t Yc3 Yc2 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YxZ,Yh8,YnM;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End QaMh.

Module QV8.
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
Import QvL Qcp Qah QajP Qtg Qau Qaj QaL Qavr Qs1 QQ QN5 Qcs Qai QaLa Qaf QfO Qao QJ Qaa QN Qad QaV Qau7 QG Qam QfN QaI9 QaMh Qae QfW.

Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Theorem YadZ input ctxt s0 k st last rv nib addr base sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read st ->
scratchStart<=w2n addr ->Yo st base ->w2n base<=w2n Yy ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)YaD=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
apply(YjH st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold YbSN in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof At as Visit.
+ refine(YlPG start st u t site xs b ls rt r M Base Root Visit Here Enter E Flow(Yij addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(Yn _ _ _ _ _ _ Root Visit)as All;assert(Lane:=Yb1o start u site xs _ ls rt M Base All Here Enter).
assert(Mark:YGl site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Y5Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mark)as ->.
pose proof(YwH _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Yfjz start st u base lower M Base U Saved Root Hp Fit At ltac:(lia))as(hp & fp & sc & Ptr & Ord & _).
assert(Arenas:YbdF(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_ & S);rewrite(YhqA st u C At),Sp in S;injection S as <-;exact Cap. }
assert(Fields:YbXp(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yi)by exact(YN _ _(proj1 M)_ _ All).
pose proof Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YbIn start u field_state Yvd xs _ ls rt i e val(proj1 M)
(YZB input ctxt s0 k D)All Here Enter Seen Read). }
unfold Yl7 in *;rewrite(YckE start u t Yvd xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yam YaD Yq1(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as G.
apply(Yd5S st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End QV8.

Module QcrO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QjC Qcp QT Qdd QcA Qax Qiq QbO QiB Qbi Qj5 QcS QQ Qdc Qat Qf9 QdW Qaf QJ QN QlF QLN QG Qjv Qae.

Open Scope N_scope.

Local Definition observe_account_witness(p:prog 64):bool:=
match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Local Example witness_observer_checked:
forallb(YaE observe_account_witness YlE)(functions guestAst)=true /\
forallb(YaE observe_account_witness QiB.writer_family)(functions guestAst)=true /\
forallb(YaE observe_account_witness Yjl)(functions guestAst)=true /\
excludes_site observe_account_witness Yjl Yf2=true /\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example prologue_scratch_checker:
excludes_site YB3 neutral prologue=true /\
check_live false prologue=true /\YpF prologue.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi.

Theorem YgHp {F}(en st:state 64 F)cap:
code en=Yi ->YdS cap(globals en) ->
reached prologue en after_block_read st ->YdS cap(globals st).
Proof.
intros Code Order Visit.
destruct witness_observer_checked as(Closed & _ & _ & _ & Mark).
destruct prologue_scratch_checker as(Stable & Live & Safe).
exact(YdlV prologue en st cap after_block_read observe_account_witness
Closed Code Stable Live Safe Order Visit Mark).
Qed.

Theorem YgLd {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start after_block_read st ->Yf4 st.
Proof.
intros Map Base Visit;destruct witness_observer_checked as(_ & Writers & Init & First & Mark).
exact(Ya0j start st observe_account_witness after_block_read Map Base Writers Init
eq_refl eq_refl First Mark Visit).
Qed.
End QcrO.

Module QZz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QjC Qcp QT Qdd QcA Qax Qiq QbO QiB Qbi Qj5 QcS QQ Qdc Qat Qf9 QdW Qaf QJ QN QlF QLN QG Qjv Qae.

Open Scope N_scope.

Local Definition observe_account_witness(p:prog 64):bool:=
match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Local Example witness_observer_checked:
forallb(YaE observe_account_witness YlE)(functions guestAst)=true /\
forallb(YaE observe_account_witness QiB.writer_family)(functions guestAst)=true /\
forallb(YaE observe_account_witness Yjl)(functions guestAst)=true /\
excludes_site observe_account_witness Yjl Yf2=true /\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qc8 Qah QaYH QV8 QcrO Qai QbG QaG Qaj Qau QfE QG QbO Qan QN Qaa.
Local Definition deposit:=Yh guestFn_create_finish.
End QZz.

Module Qp2.
Import QcB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QFR QA3 Qji QMl QdC QJ Qaf Qaa Qaw Qaj Qau Qbj Qa1 Qcy QbE QiV Qjy Qcz QoX Qky Qep QmV Qup Qoq Qdy QbH QbG QlA Qkc Qok Qac QQ Qab QN QT QaZ Qce QjZ QaQ QaN QCC QY QU Qak QaE Qa5 Qag Qah QEy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import alignment.
Import Qah7 Qjm Qap QbA QZ QbF Qae QJq QZz QfO QbK Qu9 QjD QoE Qcl QjZ QMl QkD Qm3.
 
Definition YWP(sp fp:word 64):=(w2n sp<=?scratchEnd)&&aligned 3 sp&&YcRf sp fp.
Definition YZm {F}(s:state 64 F):=exists ev rec,
YD s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
YG ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\
(Yj s rec 16=Word(n2w 0) \/YWP(Y8(memory s)rec 48)(Y8(memory s)rec 56)=true).
Definition Ycmp {F}(start:state 64 F):=forall lower,
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
forall head pre,reached QG.entry_call start driver head ->QbE.driver_prefix head pre ->
Yal Yap pre=true ->lower+1<=clock pre ->YZm pre.
Lemma Yg02 sp fp:YWP sp fp=true ->
w2n sp<=scratchEnd /\aligned 3 sp /\YU8 sp fp.
Proof. unfold YWP;rewrite !andb_true_iff,N.leb_le,Ydwr;tauto. Qed.
End Qp2.

Module QzD.
Import QY.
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
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qp2 Qji QcY Qa5 QbE QKR.
Theorem YfR6 input ctxt s0 k lower head ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Yavm head ->lower<=clock head+1 ->
YD head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev.
Proof.
intros D start U P At Time Ev Cur.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ybat _ _ C At)as(x & y & Cl & _ & Xt & Call & End).
assert(Cx:=YN _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold YD in Ev;rewrite Eq in Ev,Cur.
rewrite(Yao _ _(proj1 active_writer_table)(Qcl.start_call,x)Cx eq_refl _ _ Call)in Ev.
rewrite(Yao _ _(proj2 active_writer_table)(Qcl.start_call,x)Cx eq_refl _ _ Call)in Cur.
destruct(YUF input ctxt s0 k lower x ev D U P Xt ltac:(lia)Ev)as(r & Fr & Ptr & Low & Gap).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Cur in Ptr;injection Ptr as <-;auto.
Qed.

Lemma YerJ {F}(s t:state 64 F):
memory t=memory s ->globals t=globals s ->YZm s ->YZm t.
Proof.
intros M G(ev & rec & E & R & Fr & Lo & Gap & Valid);exists ev,rec;unfold YD,Yj in *;now rewrite M,G.
Qed.

Theorem YfVq input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->lower<=clock head+1 ->YmQ head ->YZm(YcY head).
Proof.
intros D start U P At Time(ev & rec & Ev & Cur & Tag).
destruct(YfR6 input ctxt s0 k lower head ev rec D U P At Time Ev Cur)as(Fr & Lo & Gap).
apply(YerJ head _ eq_refl eq_refl).
exists ev,rec;exact(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(or_introl Tag)))))).
Qed.

Definition Yduo {F}(start:state 64 F)lower:=forall head x y,
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<=clock y ->YZm x ->YZm y.

Theorem YaZZ input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YaEJ start ->
(forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Yduo start(lower+1)) ->Ycmp start.
Proof.
intros D start Roots Next lower U P head pre At Prefix;induction Prefix as[|x y Past IH On Step];intros Active Time.
- assert(T:lower+1<=clock head+1)by(change(lower+1<=clock head)in Time;lia).
destruct(Roots(lower+1)U P head T At)as(n & Credit).
exact(YfVq input ctxt s0 k lower head D U P At ltac:(lia)(YaRO head n Credit)).
- apply(Next lower U P head x y At Past On Step Active Time).
apply IH;[exact On|];pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T;lia.
Qed.
End QzD.

Module Qbwf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qac Qa1 QaK Qbj Qa5 QaQ QbE Qcy QrO QaZ Qdy QbG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition dispatch_edges:=[declaration_tail;seq_first;conditional_no;conditional_no;declaration_tail;conditional_no;declaration_tail].
Example dispatch_iteration_route:unique_route dispatch_edges(invokes_name(strlit "op_dispatch"))YU Yz.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma first_frame_edge {F} p q(s u:state 64 F):
p<>q ->child_run(Seq p q)s p u ->Yl u=Yl s.
Proof. intros Ne Run;destruct(seq_child_cases _ _ _ _ _ Run)as[(_ & ->)|[Bad _]];[reflexivity|contradiction]. Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):
child_run(Dec k sh e p)s p u ->Yl u=Yl s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):
child_run(If g p q)s t u ->Yl u=Yl s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):
follows_route dispatch_edges YU s Yz t ->Yl t=Yl s.
Proof.
intros R.
repeat lazymatch type of R with
| _ => first[
lazymatch type of R with follows_route _ _ ?src _ _ => let q:=fresh "q" in let u:=fresh "u" in let Child:=fresh "Child" in let Edge:=fresh "Edge" in let E:=fresh "E" in
destruct R as(q & u & Child & Edge & R);injection Child as <-;
assert(E:Yl u=Yl src)by(first[eapply first_frame_edge;[|exact Edge];discriminate|eapply decl_frame_edge;exact Edge|eapply if_frame_edge;exact Edge])
end |fail 1]
end.
destruct R as(_ & ->);congruence.
Qed.
End Qbwf.

Module Qc6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import QbE QBE QoH QQl Qak.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import QcL Qai QaW Qaw.
Lemma Ycf {F}(s x:state 64 F):driver_prefix s x ->reached driver s Ycc x.
Proof.
intro P;induction P as[|u v Past Inside On Iter];[apply YasN|].
destruct(YeF u On)as(w & Guard & NZ & Cl);eapply reached_child;[exact Inside|exact(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))].
Qed.
End Qc6.

Module QT2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY Qjt QjE QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QyW QVD QcW QdS Qaw Qkw QZ.
Import Qag Qgb QUN QGC QGr QAC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import QdX Qvk QoL.
Import Qpf Qi6 QoK Q8F Qma.
Lemma Yfck(parent child rec addr:word 64):YG parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104.
Proof.
intros(_ & Roof & _)Gap Above[(i & [<-|[<-|[]]] & ->)|(i & [<-|[<-|[<-|[]]]] & ->)];
change(w2n parent+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YlrB {F}(s t:state 64 F)child rec parent r:
mapped s ->YG child ->YG parent ->YD s child ->Yge s child ->
w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->YtW s child rec ->
holds(suspended_output parent rec)(memory s) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
YtW t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros M Fc Fp Ev(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)
Rec Parent(base' & cap' & top' & B' & C' & Hi' & Below & Apart)Packet Width Run Flow.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hi in Hi';injection Hi' as <-.
assert(Loc:forall addr,cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104)by(intros addr;exact(Yfck parent child rec addr Fp Rec Parent)).
assert(SeparatedRanges:forall addr,cells(suspended_output parent rec)addr ->YaTn child addr).
{ intros addr In i I Eq;pose proof(Loc addr In)as Range;apply(f_equal w2n)in Eq;rewrite Yq in Eq.
- destruct I as[<-|[<-|[<-|[]]]];lia.
- pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[]]]];lia. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ destruct(YczK s t child base sp cap fp top rv M Fc Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl & Bt & Ct).
split;[exists base,cap,top;rewrite Gl;auto 8|apply(holds_local _(memory s)(memory t));[|exact Packet]].
intros addr In;apply(YWG s t child base cap sp rv M Fc Ev B S C Room(proj2 Limit)ltac:(pose proof(w2n_lt child);lia)Width Run).
* specialize(Loc addr In);unfold Ylg;lia.
* exact(SeparatedRanges addr In 16 ltac:(cbn;auto)).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(YaBr s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)as(Keep & New).
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
assert(Sz:w2n(n2w(Yyn cap):word 64)=Yyn cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yyn;change(dimword 64)with 18446744073709551616;lia]).
split;[exists ns,(n2w(Yyn cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]]|].
apply(holds_local _(memory s)(memory t));[|exact Packet];intros addr In;apply Keep;[specialize(Loc addr In);lia|exact(SeparatedRanges addr In)].
* destruct(Yaap s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YNP s t child sp cap ex M Fc Ev S C Size(proj2 Limit)Run)as(_ & _ & Eq).
split;[apply(Yal6 s t child rec Eq);exists base,cap,top;auto 8|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End QT2.

Module QUi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY Qjt QjE QY.
Import QgR Qer QeL Qam Qbv Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QyW QVD QcW QdS Qaw Qkw QZ.
Import Qag Qgb QUN QGC QGr QAC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import QdX Qvk QoL.
Import Qpf Qi6 QoK Q8F Qma.
Import QT2 QjP QjF Qao Qa7.
Lemma YheD {F}(s t:state 64 F)child parent rec offsets:
YG child ->YG parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
(forall i,List.In i offsets ->i<280 /\i<>8 /\i<>232) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->
(forall addr,(forall i,List.In i offsets ->addr<>(child+n2w i)%w) ->memory t addr=memory s addr) ->
YtW s child rec ->holds(suspended_output parent rec)(memory s) ->
YtW t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros Fc Fp Gap Above Fields Keys Keep(base & cap & top & Base & Cap & Top & Order)Packet.
assert(Header:forall j,List.In j[8;232] ->Yj t child j=Yj s child j).
{ intros j J;unfold Yj;apply Keep;intros i I Eq;destruct(Fields i I)as(B & I8 & I232).
apply Ydg in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in *;lia. }
split;[exists base,cap,top;rewrite !Header by(cbn;auto);now rewrite Keys|].
apply(holds_local _(memory s)(memory t));[|exact Packet];intros addr Own;apply Keep;intros i I Eq.
pose proof(Yfck parent child rec addr Fp Gap Above Own)as Loc;pose proof(proj1(Fields i I))as Small;pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ylry {F}(s t:state 64 F)f args p ls rt child rec parent r:
Ydv Y5Y f=true ->mapped s ->YD s child ->YG child ->YG parent ->
w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
YtW s child rec ->holds(suspended_output parent rec)(memory s) ->
YtW t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros Name M Ev Fc Fp Gap Above Enter Run;apply(YheD s t child parent rec Y3P Fc Fp Gap Above).
- intros i[<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys(strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(Ybw _ 5 f((proj1(forallb_forall _ _))K f(Ymf _ _ Name))vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)Run).
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof(YvH _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in *.
pose proof(YAI p en child _ _ addr(proj1 M)Ev(Yyb _ _ Globals)(YvH _ _ Calls)Check Away)as Foot.
exact(YgH p en addr(proj1 M)Foot(_,_) (reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Lemma suspended_pop {F}(s t:state 64 F)child rec parent r:
mapped s ->YD s child ->YG child ->YG parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->
YtW s child rec ->holds(suspended_output parent rec)(memory s) ->
YtW t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros M Ev Fc Fp Gap Above Run Flow Bank Packet;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(YBw s child 16 M Fc Ev ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF s t child sp rv Ev Read Run)as(G & H & W).
apply(YheD s t child parent rec[16]Fc Fp Gap Above);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply W;apply Away;cbn;auto|exact Bank|exact Packet].
- pose proof(YNo s t tag ex(proj1 M)Run)as Eq.
split;[exact(Yal6 s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End QUi.

Module QFU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qma Qeg.
Import Qvk Qpf QT2 QUi.
Lemma YbRf {F}stmt(s t:state 64 F)ev rec parent fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->YG parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya0 s ev rec ->YtW s ev rec ->holds(suspended_output parent rec)(memory s) ->
evaluate(stmt,s)=(r,t) ->YaU r ->Ya0 t ev rec /\YtW t ev rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros Static M Fr Fp Gap Above Live Bank Packet Run Flow;set(P:=fun x:state 64 F=>Ya0 x ev rec /\YtW x ev rec /\holds(suspended_output parent rec)(memory x)).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S & Bankx & Px);split;[exact(YhF x y ev rec E S)|split;[exact(Yal6 x y ev rec E Bankx)|now rewrite(f_equal fst E:memory y=memory x)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Packet))).
refine(YtX stmt s P Transport _(Yoq stmt s P Transport YcE _ M fuel)M stmt Static s r t(reached_root _ _)Init Run Flow).
intros site f args Check Here x p ls rt o z Visit((Ex & Cur & Empty & St) & Bx & Px)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybw k 7 f((proj1(forallb_forall _ _))Ks f(YAd f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YD;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(YaK4 x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YatR(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width);exact(Ya0r(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(Ylry x z f args p ls rt ev rec parent o Slot Mx Ex Fr Fp Gap Above Enter Body Bx Px).
- apply bool_decide_spec in Pop;subst f;assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->;exact(suspended_pop(set_locals ls(dec_clock x))z ev rec parent o Mx Ex Fr Fp Gap Above Body Good Bx Px).
- apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width);exact(YlrB(set_locals ls(dec_clock x))z ev rec parent o Mx Fr Fp Ex St Gap Above Bx Px Width Body Good).
Qed.
End QFU.

Module QLO.
Import QN.
Import QbA.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qp2 Qeq QBM Qek QZ Qap QaE QY Qab QQ.
Open Scope N_scope.

Lemma YfVp {F}(s t:state 64 F):
YZm s ->(forall ev,YD s ev ->YG ev ->YcUy s t ev) ->
YZm t.
Proof.
intros(ev & rec & E & R & Fr & Lo & Gap & Valid)Eff.
destruct(Eff ev E Fr)as(Ev & Cur & Cells).
assert(K:forall off,off<104 ->Yj t rec off=Yj s rec off).
{ intros off Bound;apply Cells;left;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold YD in *;rewrite Ev,Cur.
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold Y8 in *;change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true).
now rewrite !K by lia.
Qed.




Import Classical.
Import panProps.
Import QhH QzD QeO QbF Qel QfF QU Qbjh QFP Qa1 Qca QaK Qac.
Local Opaque evaluate Yi guestAst.
Lemma YiFh {F}(s t:state 64 F)err rv:
mapped s ->Ybd s ->YZm s ->Ya s(strlit "err")err ->
evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->YZm t.
Proof.
intros M Empty(ev & rec & E & R & Fr & Lo & Gap & Valid)Err Run.
destruct(Ynl s t ev rec err rv[strlit "ev";strlit "cur_cont"]eq_refl
M Empty E R Fr Gap Err Run)as(Keys & Cells).
assert(K:forall off,off<104 ->off<>32 ->Yj t rec off=Yj s rec off).
{ intros off Bound Other;apply Cells;split.
- intros i I Eq;assert(Small:i<280)by(cbn[List.In]in I;intuition lia).
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold YD in *;rewrite !Keys by(cbn;auto).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold Y8 in *;change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true).
now rewrite !K by lia.
Qed.





Import QG QbE QKR QJ Qaf Qaa Qa5 QbK Qbj Qcy QaQ Qaj QaH Qay.
End QLO.

Module QRN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qah Qjq.
Open Scope N_scope.
Definition Ykfh(f:funname):=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "evm_init")).
Example empty_key_call_graph:List.forallb(entry_ok(strlit "evm_empty")Ykfh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YihN {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yco,s)=(r,t) ->
FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty").
Proof. intros Code Run;exact(Yao _ _ empty_key_call_graph(Yco,s)Code eq_refl r t Run). Qed.
End QRN.

Module QAj.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qah Qce Qbv Qd1 Qabg Qax QaV Qbr Qag Qac QJ Qaf QG QQ QN QT Qaa Qao Qc5 Qam Qbp QU Qab QaK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qajp Qmc Qdd QqC QjC QqB Qdc QlF Qj5 Qcu Qa2.
Import QLO QzD Qp2 QbV Qbw ProtectedGlobal Qeq QBM Qap QaE.
Definition YeXV:list N:=[0;8;16;24;32;40;48;56;64;72;80;88;96;104;112;120;128;136;144;152;160;168;176;184;192;200;208;216;224;232;240;248;256;264;272].
Definition YdQp p:=frame_writes(fun _=>false)YeXV p &&Qbw.YoO p &&
globals_check(strlit "cur_cont")(fun _=>false)p.
Fixpoint Yc4F fuel f:bool:=if bool_decide(f=strlit "stack_pop")then true else match FLOOKUP Yi f with Some(_,(p,_))=>
match fuel with O=>YdQp p |S d=>YeM YdQp(Yc4F d)p end|None=>false end.


Import QB3 QeN QiY Qbq QcZ QY.
Local Opaque dispatcher.
Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Let Code:=proj1 Map.
Local Lemma Ya85(x y:state 64 F):Yx y=Yx x ->@YZm F x ->YZm y.
Proof. intro Eq;exact(YerJ x y(f_equal fst Eq)(f_equal snd Eq)). Qed.
Local Lemma YgO7 p:YdQp p=true ->YdX root start YZm p.
Proof.
intros Check s r t At Rec Run Flow;unfold YdQp in Check;rewrite !andb_true_iff in Check;destruct Check as((Wr & Valid) & Cur).
pose proof(YN _ _ Code _ _ At)as C.
assert(NoG:forall key,@global_env key F(fun _=>false))by(intros key f H;discriminate H).
apply(YfVp s t Rec);intros ev Active Fr;split.
- exact(globals_check_sound _ _(NoG _)p(YfkI _ _ _ Wr)s t r C Run).
- split;[exact(globals_check_sound _ _(NoG _)p Cur s t r C Run)|].
intros a Out;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
assert(Sep:forall i,List.In i YeXV ->a<>(ev+n2w i)%w).
{ intros i I;apply YSA;[exact Out|change(dimword 64)with 18446744073709551616;lia|].
cbv[YeXV List.In]in I;intuition lia. }
pose proof(YAI p s ev _ _ a C Active(NoG _)ltac:(intros f vs b ls rt H;discriminate H)Wr Sep)as Safe.
exact(YgH p s a C Safe(p,s)(reached_root _ _)Valid r t Run).
Qed.
Local Lemma YkbB site args:YcC root start YZm site(strlit "stack_pop")args.
Proof.
intros s b ls rt r z At Rec Enter Run Flow;pose proof(path_mapped _ _ _ _ Map At)as M.
destruct Enter as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YEh L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Re:YZm en)by(exact(YerJ s en eq_refl eq_refl Rec)).
destruct r as[[| | | |v|tag exn|evt]|];try contradiction.
- apply(YfVp en z Re);intros ev E Fr.
destruct(Yj en ev 16)as[sp]eqn:S.
pose proof(Yca en ev 16 M Fr ltac:(vm_compute;reflexivity)eq_refl)as D.
destruct(YDF en z ev sp v E(YeC en ev 16 sp E D S)Run)as(G & _ & Mem).
split;[now rewrite G|split;[now rewrite G|]];intros a Out;apply Mem;apply YSA;[exact Out| |lia].
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- exact(Ya85 en z(YNo en z tag exn(proj1 M)Run)Re).
Qed.
Local Lemma record_call fuel site f args:Yc4F fuel f=true ->YJ site f args ->
YcC root start YZm site f args.
Proof.
revert site f args;induction fuel as[|fuel IH];intros site f args Good Here;cbn[Yc4F]in Good;
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop in Good.
1,3:apply bool_decide_spec in Pop;subst f;apply YkbB.
all:destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good];
intros s b ls rt r z At Prior Enter Run Flow;pose proof(YN _ _ Code _ _ At)as C;
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Inside;
destruct Enter as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
- exact(YgO7 body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow || contradiction)).
- exact(YxF root start YZm Ya85 _ _ YgO7 IH body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow || contradiction)).
Qed.
End Sound.





Import QRN Qek Qa1 Qca Qbjh QeO QbF.
End QAj.

Module QQY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY QaV Qjt QjE QdS QY QZ.
Import QAC QGr QgR Qgb.
Import Q8F QoK QdN QdX Qap Qa7.
Import Qbq QO3 Qamn QFg Qel Qb1 Qm3.
Import Qahd Qp2 QzD QbA QaE Qeq Qce.
Local Opaque evaluate Yi guestAst.
Theorem YgIB {F}(s t:state 64 F)ev rec r:
mapped s ->YG ev ->YD s ev ->w2n rec+104<=w2n ev ->Yge s ev ->
YdYQ s ev rec ->
(forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall off,off<64 ->Yj t rec off=Yj s rec off.
Proof.
intros M Fr Ev Gap(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & High & Hptr & Bottom & Floor & Ordered & Top)
(b & c & B' & C' & Side)Cursor Width Run Flow off Small.
rewrite B in B';injection B' as <-;rewrite Cap in C';injection C' as <-.
assert(Ceiling:=Cursor top Hptr).
set(a:=(rec+n2w off)%w).
assert(A:w2n a=w2n rec+off)by(apply Yq;pose proof(w2n_lt ev);lia).
destruct Fr as(Lo & Hi & Al);assert(Fr:YG ev)by(exact(conj Lo(conj Hi Al))).
change(w2n ev+280<=2965299200)in Hi.
assert(Free:YaTn ev a).
{ intros i I Eq;assert(Sm:i<280)by(cbn[List.In]in I;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(memory t a=memory s a).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run a).
* unfold Ylg;destruct Side;[right|left];lia.
* apply Free;cbn;auto.
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(YaBr s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Theorem Ykk8 {F}(s t:state 64 F)r:
mapped s ->YZm s ->
(forall ev rec,YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yge s ev /\YdYQ s ev rec /\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->YZm t.
Proof.
intros M(ev & rec & E & R & Fr & Lo & Gap & Valid)Sites Width Run Flow.
destruct(Sites ev rec E R)as(Stack & Beside & Cursor).
pose proof(YgIB s t ev rec r M Fr E Gap Stack Beside Cursor Width Run Flow)as K.
destruct active_writer_table as(EvKeys & CurKeys).
exists ev,rec;unfold YD in *.
rewrite(Yao _ _ EvKeys(Yh guestFn_stack_push,s)(proj1 M)eq_refl _ _ Run),
(Yao _ _ CurKeys(Yh guestFn_stack_push,s)(proj1 M)eq_refl _ _ Run).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right].
unfold Y8 in *;change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true).
now rewrite !K by lia.
Qed.
End QQY.

Module QQ4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY Qjt QjE QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QyW QVD QcW QdS Qaw Qkw QZ.
Import Qag Qgb QUN QGC QGr QAC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import QdX Qvk QoL.
Import Qpf Qi6 QoK Q8F Qma.
Import Qahd QQY Qp2 QzD.
Lemma Yklm {F}(s t:state 64 F)child rec r:
mapped s ->YG child ->YD s child ->Yge s child ->YtW s child rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->YtW t child rec.
Proof.
intros M Fc Ev(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)
(base' & cap' & top' & B' & C' & Hi' & Below & Apart)Width Run Flow.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hi in Hi';injection Hi' as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ destruct(YczK s t child base sp cap fp top rv M Fc Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl & Bt & Ct).
exists base,cap,top;rewrite Gl;auto 8.
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(YaBr s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)as(_ & New).
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
assert(Sz:w2n(n2w(Yyn cap):word 64)=Yyn cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yyn;change(dimword 64)with 18446744073709551616;lia]).
exists ns,(n2w(Yyn cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]].
* destruct(Yaap s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YNP s t child sp cap ex M Fc Ev S C Size(proj2 Limit)Run)as(_ & _ & Eq).
apply(Yal6 s t child rec Eq);exists base,cap,top;auto 8.
Qed.

Lemma Yftb {F}(s:state 64 F)ev rec:YtW s ev rec ->
YdYQ s ev rec /\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec.
Proof.
intros(base & cap & top & B & C & T & Cursor & Side);split.
- exists base,cap;split;[exact B|split;[exact C|lia]].
- intros actual A;rewrite T in A;now injection A as <-.
Qed.
End QQ4.

Module QUr.
Import Qa7 Qb1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qma Qeg.
Import Qvk Qpf QT2 QUi.
Import QQ4 QQY Qp2 QzD QAj.
Local Lemma Yg1a {F}(s t:state 64 F)ev rec offsets:
(forall i,List.In i offsets ->i<280 /\i<>8 /\i<>232) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->
(forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
YtW s ev rec ->YtW t ev rec.
Proof.
intros Off Key Cells(base & cap & top & B & C & T & Rest).
assert(H:forall j,List.In j[8;232] ->Yj t ev j=Yj s ev j).
{ intros j J;unfold Yj;apply Cells;intros i I Eq;destruct(Off i I)as(L & I8 & I232).
apply Ydg in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in *;lia. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Lemma Ylez {F}(s t:state 64 F)f args p ls rt ev rec r:
Ydv Y5Y f=true ->mapped s ->YD s ev ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->YtW s ev rec ->YtW t ev rec.
Proof.
intros Name M Ev Enter Run;apply(Yg1a s t ev rec Y3P).
- intros i[<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys(strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(Ybw _ 5 f((proj1(forallb_forall _ _))K f(Ymf _ _ Name))vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)Run).
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof(YvH _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in *.
pose proof(YAI p en ev _ _ addr(proj1 M)Ev(Yyb _ _ Globals)(YvH _ _ Calls)Check Away)as Foot.
exact(YgH p en addr(proj1 M)Foot(_,_) (reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Lemma YgD1 {F}(s t:state 64 F)ev rec r:
mapped s ->YD s ev ->YG ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->
Yaf r ->YtW s ev rec ->YtW t ev rec.
Proof.
intros M E Fr Run Flow B;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(YBw s ev 16 M Fr E ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF s t ev sp rv E Read Run)as(G & _ & Cells).
apply(Yg1a s t ev rec[16]);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply Cells;apply Away;cbn;auto|exact B].
- exact(Yal6 s t ev rec(YNo s t tag ex(proj1 M)Run)B).
Qed.
End QUr.

Module QsG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qma Qeg.
Import Qvk Qpf QT2 QUi.
Import QQ4 QUr QQY Qp2 QzD QAj.
Local Example scalar_helpers_checked:forallb(Yc4F 4)Y5Y=true.
Proof. vm_compute;reflexivity. Qed.
Definition YZn {F}(s:state 64 F)ev rec:=Ya0 s ev rec /\YtW s ev rec /\YZm s.
Lemma Ybri {F} stmt(s:state 64 F)ev rec:
mapped s ->YG ev ->forall site f args,YcE f=true ->YJ site f args ->
YcC stmt s(fun x=>YZn x ev rec)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex & Cur & Empty & St) & Bx & Px)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybw k 7 f((proj1(forallb_forall _ _))Ks f(YAd f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YD;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(YaK4 x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YatR(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width);exact(Ya0r(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- split;[exact(Ylez x z f args p ls rt ev rec o Slot Mx Ex Enter Body Bx)|].
exact(QAj.record_call stmt s M 4 site f args
((proj1(forallb_forall _ _))scalar_helpers_checked f(Ymf _ _ Slot))Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Pop;subst f;split.
+ assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YgD1(set_locals ls(dec_clock x))z ev rec o Mx Ex Fr Body Good Bx).
+ exact(QAj.record_call stmt s M 0 site(strlit "stack_pop")args eq_refl Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *;split.
+ exact(Yklm en z ev rec o Mx Fr Ex St Bx Width Body Good).
+ refine(Ykk8 en z o Mx(QAj.Ya85 x en eq_refl Px)_ Width Body Good). intros child used E' R';change(YD x child)in E';unfold YD in Ex,E';rewrite Ex in E';injection E' as <-.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord used))in R';rewrite Cur in R';injection R' as <-.
exact(conj St(Yftb en ev rec Bx)).
Qed.

Theorem YXv {F}stmt(s t:state 64 F)ev rec fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->
Ya0 s ev rec ->YtW s ev rec ->YZm s ->
evaluate(stmt,s)=(r,t) ->YaU r ->Ya0 t ev rec /\YtW t ev rec /\YZm t.
Proof.
intros Static M Fr Live Bank Record Run Flow;set(P:=fun x:state 64 F=>Ya0 x ev rec /\YtW x ev rec /\YZm x).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S & Bankx & Px);split;[exact(YhF x y ev rec E S)|split;[exact(Yal6 x y ev rec E Bankx)|exact(QAj.Ya85 x y E Px)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Record))).
exact(YtX stmt s P Transport _(Yoq stmt s P Transport YcE
(Ybri stmt s ev rec M Fr)M fuel)M stmt Static s r t(reached_root _ _)Init Run Flow).
Qed.
End QsG.

Module QpG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qma Qeg.
Import Qvk Qpf QT2 QUi.
Import QQ4 QUr QQY Qp2 QzD QAj.
Import QsG Qjp QjL QbS Qq7 Qbh Qeq Qbq.
Definition Yb8l(ev rec a:word 64):=(exists off,off<64 /\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma Y8i ev rec a:w2n rec+104<=w2n ev ->Yb8l ev rec a ->Yasi ev a.
Proof.
intros Gap[(off & L & ->)|Hi];[left;rewrite Yq by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma YdYT {F} stmt(s:state 64 F)ev rec a value:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yb8l ev rec a ->
forall site f args,YcE f=true ->YJ site f args ->
YcC stmt s(fun x=>YZn x ev rec /\memory x a=value)site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At(Words & Old)Enter Body Good.
split;[exact(Ybri stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite <-Old;destruct Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply YSA;[exact(Y8i ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
pose proof(YvH _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(YAI p en ev _ _ a(proj1 Mx)Ex(Yyb _ _ Globals)
(YvH _ _ Calls)Foot ltac:(intros i I;apply Away;destruct I as[<-|[<-|[<-|[<-|[]]]]];lia))as Safe.
exact(YgH p en a(proj1 Mx)Safe(p,en)(reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QB3.YEh L)as ->.
set(en:=set_locals ls(dec_clock x))in *;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(YBw en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en z ev sp rv Ex Read Body)as(_ & _ & K);exact(K a(Away 16 ltac:(lia))).
+ exact(f_equal(fun d=>fst d a)(YNo en z tag ex(proj1 Mx)Body)).
- apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *;destruct Watch as[(off & Small & ->)|High].
+ destruct(Yftb en ev rec Bank)as(Beside & Cursor).
exact(YgIB en z ev rec o Mx Fr Ex Gap St Beside Cursor Width Body Good off Small).
+ exact(YgIr en z ev o Mx Fr Ex St Width Body Good a High).
Qed.

Theorem YcbD {F}stmt(s t:state 64 F)ev rec fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
YZn s ev rec ->evaluate(stmt,s)=(r,t) ->YaU r ->
forall a,Yb8l ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>YZn x ev rec /\memory x a=memory s a).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack & Bank & Record) & Old);split;[split;[exact(YhF x y ev rec Eq Stack)|split;[exact(Yal6 x y ev rec Eq Bank)|exact(QAj.Ya85 x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(YtX stmt s P Transfer _(Yoq stmt s P Transfer YcE
(YdYT stmt s ev rec a(memory s a)M Fr Gap Watch)M fuel)M stmt Check s r t(reached_root _ _) (conj Live eq_refl)Run Flow)).
Qed.
End QpG.

Module Qia.
Import Qa7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qma Qeg.
Import Qvk Qpf QT2 QUi.
Import QQ4 QUr QQY Qp2 QzD QAj.
Import QsG Qjp QjL QbS Qq7 Qbh Qeq Qbq.
Import QpG QAB Qkc Qbj.
Definition YMr ev rec a:=Yb8l ev rec a /\a<>(rec+n2w 32)%w.
Lemma Y2L ev rec p off:
w2n rec+104<=w2n ev ->Ybxc ev rec p ->off<64 ->off<>32 ->YMr ev rec(p+n2w off)%w.
Proof.
intros Gap[->|(High & Roof)]Small Diff;split.
- left;exists off;auto.
- intros Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia.
- right;rewrite Yq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma Ypi root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->
(forall f,List.In f((ev,rec)::tail) ->Ybwq(snd f)YaWI(YMr ev rec)) /\
YdCX root stack(YMr ev rec).
Proof.
intro Nest;destruct(YaJ _ _ _ Nest)as((Fr & Gap & Rest) & Root & Older).
split.
- intros f[<-|In]i I.
+ apply Y2L;[exact Gap|left;reflexivity| |];cbv[YaWI List.In]in I;intuition lia.
+ assert(H:YUg tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _ =>
destruct(YaJ _ _ _ Old)as(G & _);
exact(YadK parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(High:w2n ev+280<=w2n(snd f+n2w i)%w).
{ apply(proj2(H f In));cbv[YasX List.In YaWI]in *;tauto. }
split;[now right|];intro Eq;rewrite Eq in High;rewrite Yq in High by(pose proof(w2n_lt ev);lia);lia.
- split;[apply Y2L;try assumption;lia|].
intros p In off I;apply Y2L;[exact Gap|exact(Older p In)| |];cbn[List.In]in I;intuition lia.
Qed.

Theorem YTB {F}(start s t:state 64 F)root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->spill_chain s ev rec((ev,rec)::tail) ->launch_chain start s root rec stack ->
clock t<=clock s ->(forall a,YMr ev rec a ->memory t a=memory s a) ->
spill_chain t ev rec((ev,rec)::tail) /\launch_chain start t root rec stack.
Proof.
intros Nest Spill Launch Time Mem;destruct(Ypi _ _ _ _ _ Nest)as(Links & Root & Others);split.
- exact(Yo4 s t ev rec _ _ Spill Links Mem).
- apply(Yd2G start s t root rec stack Launch Time);split;[exact(Mem _ Root)|].
intros p In i I;exact(Mem _(Others p In i I)).
Qed.
End Qia.

Module Qb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj QsG Qp2.
Definition Yaw {F}(s:state 64 F)child rec:=
Ya0 s child rec /\YtW s child rec /\YZm s.
Lemma Yei {F}(s t:state 64 F)child rec:
Yx t=Yx s ->Yaw s child rec ->Yaw t child rec.
Proof.
intros Eq(Stack & Bank & P);split;[exact(YhF s t child rec Eq Stack)|split;[exact(Yal6 s t child rec Eq Bank)|exact(QAj.Ya85 s t Eq P)]].
Qed.
Lemma Y5s {F}(s t:state 64 F)child rec err rv:
mapped s ->YG child ->w2n rec+104<=w2n child ->
Yaw s child rec ->Ya s(strlit "err")err ->
evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->Yaw t child rec.
Proof.
intros M Fc Gap((Ev & Cur & Empty & Pl) & (base & cap & top & B & C & T & Geo) & P)Err Run.
assert(Cells:YdJ child)by(apply YkS;rewrite <-(proj2 M);apply(Yca s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,Yen child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(YaPj s t child rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
split;[exact(YUx s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(YiFh s t err rv M Empty P Err Run)]].
assert(H:forall i,List.In i[8;232] ->Yj t child i=Yj s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply Ydg in Eq;destruct I as[<-|[<-|[]]],J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !Yq in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt"))_(Ymd,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem YiFl {F}(s t:state 64 F)child rec op fuel:
YvU YcE fuel op=true ->eval s Yan=Some(ValWord op) ->
mapped s ->YG child ->w2n rec+104<=w2n child ->
Yaw s child rec ->evaluate(Yz,s)=(None,t) ->Yaw t child rec.
Proof.
intros Check Fetch M Fc Gap(Stack & Bank & P)Call;set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Yaw z child rec).
{ intros z r Run Flow;unfold YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(YkK _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(YXv leaf en z child rec fuel r Check M Fc Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(Yei u t child rec(f_equal(@Yx _)End)).
exact(Y5s entry u child rec err v Mz Fc Gap Live Arg Body).
Qed.
End Qb8.

Module QHv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbS QcS9 Qbq QjL Qq7 Qap QbA Qadt QxF QuE QY Qbh QQ QU QT QbF QyW Qaw Qmo Qkw.
Open Scope N_scope.

Lemma YjQE root stack ev rec tail :
nested_frames root stack((ev,rec)::tail) ->YUg tail(fun a=>w2n ev<=w2n a).
Proof.
intros Fm;inversion Fm;subst.
- intros f I;contradiction.
- match goal with H:nested_frames _ _((?parent,?prev)::?older) |- _ =>
destruct(YaJ _ _ _ H)as(Geo & _);
refine(YbeT _ _ _ _(YadK parent prev older(w2n prev)Geo(N.le_refl _)))
end;intros a High;lia.
Qed.

Theorem Yd8k {F}(s:state 64 F)root stack ev rec tail base height cap scratch :
nested_frames root stack((ev,rec)::tail) ->Yj s ev 8=panSem.Word base ->
Yj s ev 16=panSem.Word height ->Yj s ev 232=panSem.Word cap ->
w2n base+32*w2n cap<=w2n ev ->
(w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base) ->
w2n height<=w2n cap ->0<w2n cap<=1024 ->w2n scratch<=w2n rec ->
Yb5W s ev rec tail /\Ydat(memory s)scratch ev rec tail=true /\
(w2n height<w2n cap ->YdbU(memory s)ev rec tail=true).
Proof.
intros Frames B H C High Side Sp Limit Order.
destruct(YaJ _ _ _ Frames)as(Geo & _).
pose proof(YjSb ev rec tail base(w2n cap)Geo(YjQE _ _ _ _ _ Frames)High Side)as Region.
assert(Bank:Yb5W s ev rec tail)by(exists base,height,cap;auto 8).
split;[exact Bank|split].
- assert(Read:forall i,Yj s ev i=panSem.Word(Y8(memory s)ev i))by(intros;apply loaded_word).
rewrite Read in B,H,C;injection B as B;injection H as H;injection C as C.
unfold Ydat;rewrite B,H,C,!Bool.andb_true_iff,Ye96,!N.leb_le,N.ltb_lt;intuition.
- intro Room;apply Ya99;split;[exact Bank|unfold Yh3,Ybh;rewrite H,C;cbn;lia].
Qed.
End QHv.

Module QcEC.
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
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz.
Import Qalo.
Import QaID QaHP Q8c QaIE.
Import QB3 QeN QWu QaHi Qayg QwK QaFd QrR Qcv QgZ QcZ.
Import QaI6 QQK Qek Qa1 Qca QaK QiV Qbj QFm Qrd QjL Qq1 QJ.
Import Qa2I Qb8d QJ5 QbK QeO Qbjh.
Import Qay Qdi QKR QSU QFP Qbq QY9 QkS.
Import SourceSemantics.
Import QEv Q8Z.
Import QEA QbIW QcfS QcpN QcTm.
Import QDH Qcc QjL.
Lemma Ygkr {F}(s t:state 64 F)n:
mapped s ->Ybd s ->YaN2 s ->
(forall e,Ysm(dec_clock s)t e ->YSm e=true ->YbBQ s) ->
(forall e,Ysm(dec_clock s)t e ->YR0 e=true ->YbBQ s /\Qaw.Y7 s) ->
(forall e,Ysm(dec_clock s)t e ->YSd e ->YSm e=false ->YR0 e=false ->
Yfv s n ->exists m,Yfv t m /\m<n) ->
evaluate(YU,dec_clock s)=(None,t) ->Yfv s n ->exists m,Yfv t m /\m<n.
Proof.
intros M Em Geo Operands Immediate Other Run Pot.
destruct(QaH.YaQ YI YU(dec_clock s))as(j & W).
assert(Cleanup:YbM(dec_clock s)t j ->exists m,Yfv t m /\m<n).
{ intro Step;apply(Other(frame_cleanup j)Step);[split;exact Logic.I|reflexivity|reflexivity|exact Pot]. }
destruct(YHh(dec_clock s)t j Run W)as[Clean|Live];[exact(Cleanup Clean)|].
destruct(YfPE(dec_clock s)t j(proj1 M)Run W)as[Clean|[(b & z & Ret)|(b & z & h & Failed & Path)]];[exact(Cleanup Clean)| |].
- destruct(Yb6D b)eqn:Quoted.
+ unfold Yb6D in Quoted;destruct(YbLH b)as[w|]eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
destruct(Yj4q s t b w z n M Geo Q Pot Ret)as(m & P & B);exists m;split;[exact P|lia].
+ destruct(YbMJ b)eqn:Push.
{ pose proof(Operands _ Ret Push)as Layout;unfold YbMJ in Push;destruct(YbNI b)as[w|]eqn:Q;[apply N.ltb_lt in Push|discriminate].
destruct(Ykln s t b w z n M Geo Layout Q Pot Ret)as(m & P & B);exists m;split;[exact P|lia]. }
destruct(YbH8 b)eqn:Imm.
{ destruct(Immediate _ Ret Imm)as(Lay & Ar).
destruct(Yi7Z s t b z n M Geo Lay Ar(Yf8B b Imm)Pot Ret)as(m & P & B);exists m;split;[exact P|unfold Yc23 in B;destruct(_=?_)in B;lia]. }
destruct(classical_dec(b=n2w 0 \/b=n2w 91))as[Known|No].
* apply(Yftf s t b z n(proj1 M)Known(Yftg s Live(fun ev rec tail Ch=>Yag3 _ _ _(Geo ev rec tail Ch)))Pot Ret).
* apply(Other(opcode_returned b z)Ret);[split;[exact Quoted|split;[exact(YgVK(dec_clock s)t b z Ret)|tauto]]|exact Push|exact Imm|exact Pot].
- destruct(Yb6D b)eqn:Quoted.
+ unfold Yb6D in Quoted;destruct(YbLH b)as[w|]eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
exact(YhXH s t b w n M Em Geo Live Q Quoted Pot Path).
+ destruct(YbMJ b)eqn:Push.
{ pose proof(Operands _ Failed Push)as Layout;unfold YbMJ in Push;destruct(YbNI b)as[w|]eqn:Q;[apply N.ltb_lt in Push|discriminate].
exact(YhXI s t b w n M Em Geo Layout Live Q Push Pot Path). }
destruct(YbH8 b)eqn:Imm.
{ destruct(Immediate _ Failed Imm)as(Lay & Ar).
exact(YhXC s t b n M Em Geo Lay Live Ar(Yf8B b Imm)Pot Path). }
destruct(YaDl b)eqn:B.
* assert(G:YaN2(Yl s)).
{ intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(YrG(Yl s)s _ _ _ eq_refl Ch)). }
exact(YgcL(dec_clock s)t b n(proj1 M) (YfVb(Yl s)Live(YgDo(Yl s)M Em G)) (YOs s(dec_clock s)n eq_refl eq_refl Pot)B Path).
* exact(Other(opcode_failed b z h)Failed(conj Quoted B)Push Imm Pot).
Qed.
End QcEC.

Module QJR.
Import QEv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QcL QFR QA3 Q8Z Qek QDH Qlg Qbh QkS QiV Qbj Qa1 Qcc Qbq Qaw QcEC QbK QEA QQ Qaj Qau QJ Qaf Qaa QN QT QU QKR Qac Qcy QbE Qa5 QbF QdX QaQ Qab Qadt QY9 Qq1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcB QdC QcfS.
Import Qb8 Qp2 QHv Qpf QbS QaE Qcf QY QxF.
Definition YerH {F}(s:state 64 F):=exists ev rec tail root stack,
Yaw s ev rec /\spill_chain s ev rec((ev,rec)::tail) /\nested_frames root stack((ev,rec)::tail).
Theorem Ydun {F}(s:state 64 F)d ev rec tail:
YerH s ->YeuC s d ev rec tail ->
YeGB ev rec tail=true /\forall hp fp scratch,YaL s hp fp scratch ->
Yb5W s ev rec tail /\Ydat(memory s)scratch ev rec tail=true.
Proof.
intros(child & cur & rest & root & stack & ((E & R & Empty & Placed) & Bank & Record) & Chain & Nest) (Active & Cur & Read).
unfold YD in E;unfold YaS2 in Active,Cur;rewrite E in Active;injection Active as <-;rewrite R in Cur;injection Cur as <-.
pose proof(Ylb s _ _ _ Chain _(YgMA d s _ _ _ Read))as Eq;injection Eq as <-.
split;[apply YeGC;exact(proj1(YaJ _ _ _ Nest))|].
intros hp fp scratch(_ & _ & S).
destruct Bank as(base & cap & top & B & C & T & Order & Side).
destruct Placed as(b & h & c & f & sp & B' & H & C' & Size & Limit & Low & Gap & Rest).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite S in T;injection T as <-.
destruct(Yd8k s root stack child cur rest base h cap scratch Nest B H C Gap Side Size Limit Order)
as(P & Check & _);exact(conj P Check).
Qed.
End QJR.

Module Qgw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Definition YdV {F}(s t:state 64 F)ev rec:=forall a,YMr ev rec a ->memory t a=memory s a.
Lemma YbDN {F}(s t:state 64 F)ev rec err rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->Ya s(strlit "err")err ->
evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->YdV s t ev rec.
Proof.
intros M Fr Gap(Ev & R & Empty & _)Err Run a(Watch & Done).
destruct(Ynl s t ev rec err rv[]eq_refl M Empty Ev R Fr Gap Err Run)as(_ & Keep).
apply Keep;split;[|exact Done]. intros i I;apply YSA;[exact(Y8i ev rec a Gap Watch)| |].
- destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;intuition lia.
Qed.

Lemma YhZM {F}(s t:state 64 F)ev rec op fuel:
YvU YcE fuel op=true ->eval s Yan=Some(ValWord op) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(Yz,s)=(None,t) ->YdV s t ev rec.
Proof.
intros Check Fetch M Fr Gap Live Call;set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->
Yaw z ev rec /\YdV s z ev rec).
{ intros z r Run Good;unfold YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(YkK _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
assert(Flow:YaU r)by(destruct r;exact Good ||contradiction).
destruct Live as(Stack & Bank & Record);split.
- exact(YXv leaf en z ev rec fuel r Check M Fr Stack Bank Record Run Flow).
- intros a(Observe & _);exact(YcbD leaf en z ev rec fuel r Check M Fr Gap(conj Stack(conj Bank Record))Run Flow a Observe). }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Before);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(YbDN entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Before a Watch)).
Qed.

Definition YcHn {F}(start s:state 64 F):=exists ev rec tail root stack,
Yaw s ev rec /\nested_frames root stack((ev,rec)::tail) /\
spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack.
End Qgw.

Module Qk7.
Import QY.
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
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qp2 Qji QcY Qa5 QbE QKR.
Import QzD Qb8 Qgw QdX Qpf Qcf QbF QbS Qkc Qbh.

Definition Y15 {F}(s:state 64 F):=forall ev rec,
YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yge s ev /\YtW s ev rec.

Lemma YbTM input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->lower<=clock head+1 ->YmQ head ->
Y15 head ->YcHn start(YcY head).
Proof.
intros D start U P At Time Root Place;pose proof(YfVq input ctxt s0 k lower head D U P At Time Root)as Record.
destruct Root as(ev & rec & E & C & Tag).
destruct(YfR6 input ctxt s0 k lower head ev rec D U P At Time E C)as(Fr & Floor & Gap).
destruct(Place ev rec E C)as(Stack & Bank).
pose proof(YeD input ctxt s0 k QG.entry_call driver head(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
exists ev,rec,[],rec,[];split.
- split;[exact(conj E(conj C(conj Empty Stack)))|exact(conj Bank Record)].
- split;[now constructor|split;constructor;exact Tag].
Qed.




Definition YfpM {F}(start:state 64 F):=forall lower,
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
forall head x,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->lower+1<=clock x ->YcHn start x.




Lemma YfpR {F}(start:state 64 F):YfpM start ->
forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Yduo start(lower+1).
Proof.
intros All lower U P head x y At Past On Step Active Time _.
destruct(All lower U P head y At(prefix_next head x y Past On Step)Active Time)
as(ev & rec & tail & root & stack & (_ & _ & Record) & _);exact Record.
Qed.
End Qk7.

Module Qaaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Definition YJB {F}(s:state 64 F)child rec parent:=
Ya0 s child rec /\YtW s child rec /\holds(suspended_output parent rec)(memory s).
Lemma Ybzs {F}(s t:state 64 F)child rec parent:
Yx t=Yx s ->YJB s child rec parent ->YJB t child rec parent.
Proof.
intros Eq(Stack & Bank & P);split;[exact(YhF s t child rec Eq Stack)|split;[exact(Yal6 s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)]].
Qed.
Lemma Yfcj {F}(s t:state 64 F)child rec parent err rv:
mapped s ->YG child ->YG parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
YJB s child rec parent ->Ya s(strlit "err")err ->
evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->YJB t child rec parent.
Proof.
intros M Fc Fp Gap Above((Ev & Cur & Empty & Pl) & (base & cap & top & B & C & T & Geo) & P)Err Run.
assert(Cells:YdJ child)by(apply YkS;rewrite <-(proj2 M);apply(Yca s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,Yen child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(YaPj s t child rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
split;[exact(YUx s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(Ylrs s t child parent rec Fp Fc Gap Above Keep P)]].
assert(H:forall i,List.In i[8;232] ->Yj t child i=Yj s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply Ydg in Eq;destruct I as[<-|[<-|[]]],J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !Yq in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt"))_(Ymd,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem Ylrz {F}(s t:state 64 F)child rec parent op fuel:
YvU YcE fuel op=true ->eval s Yan=Some(ValWord op) ->
mapped s ->YG child ->YG parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
YJB s child rec parent ->evaluate(Yz,s)=(None,t) ->YJB t child rec parent.
Proof.
intros Check Fetch M Fc Fp Gap Above(Stack & Bank & P)Call;set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YJB z child rec parent).
{ intros z r Run Flow;unfold YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(YkK _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(YbRf leaf en z child rec parent fuel r Check M Fc Fp Gap Above Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(Ybzs u t child rec parent(f_equal(@Yx _)End)).
exact(Yfcj entry u child rec parent err v Mz Fc Fp Gap Above Live Arg Body).
Qed.
End Qaaw.

Module Qav6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qaaw QFU Qvk Qcf Qpf.
Lemma YlrA {F}(s t:state 64 F)ev rec parent:
YG ev ->YG parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
YJB s ev rec parent ->YJB t ev rec parent.
Proof.
intros(Lo & Roof & _) (_ & RoofP & _)Gap Above Gl Mem((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof;change(w2n parent+280<=2965299200)in RoofP.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- eapply holds_local;[|exact Packet].
intros addr[(i & I & ->)|(i & I & ->)];apply Mem;destruct I as[<-|[<-|I]];try destruct I as[<-|[]];try contradiction;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Ylrq {F}(s t:state 64 F)ev rec parent hp nbytes r:
mapped s ->YG ev ->YG parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
YJB s ev rec parent ->evaluate(YOc,s)=(r,t) ->Yaf r ->
YJB t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOC s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)(w2n nbytes) /\evaluate(YPi,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOF x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOE x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:YJB u ev rec parent).
{ apply(YlrA s u ev rec parent Fr Fp Gap Above Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
destruct Lu as(Stack & Bank & Packet);apply(Ybzs z t ev rec parent(eq_trans End Last)).
apply(YbRf YPi u z ev rec parent 2 r immediate_tail_checked Mu Fr Fp Gap Above Stack Bank Packet Tail).
destruct r;exact Good ||exact Logic.I.
Qed.
End Qav6.
