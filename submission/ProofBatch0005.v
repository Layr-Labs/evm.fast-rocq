From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0001.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend Require wordLang.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.

Module Qac.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import QN.
Open Scope N_scope.

Fixpoint Ylk allow(p:prog 64) : bool :=
match p with
| Skip | Assign Local _ _ | panLang.Return _ | Raise _ _ =>true
| Seq p q | If _ p q=>Ylk allow p && Ylk allow q
| While _ p | Dec _ _ _ p=>Ylk allow p
| Call(Some(None,None))f _=>allow f
| DecCall _ _ f _ p=>allow f && Ylk allow p
| _=>false end.

Definition Yl {F} (s:state 64 F) := set_clock 0(set_locals FEMPTY s).
Section Observation.
Context {F Obs:Type} (observe:state 64 F->Obs).
Definition Yb6R p := forall(s t:state 64 F)r,code s=Yi ->
evaluate(p,s)=(r,t) -> observe(Yl t)=observe(Yl s).
Definition Yctv f := forall(vs:list(v 64))p ls sh,
lookup_code Yi f vs=Some(p,(ls,sh)) -> Yb6R p.
Definition Ybu6(allow:mlstring->bool) := forall f,allow f=true -> Yctv f.
Lemma YcdL g body : Yb6R body -> Yb6R(While g body).
Proof.
intros P s;remember(clock s)as fuel eqn:rank;revert s rank.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s rank t r C E;subst fuel.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|fs|n fs]|];[|injection E as <- <-;reflexivity|injection E as <- <-;reflexivity|injection E as <- <-;reflexivity].
destruct(negb _);[|injection E as <- <-;reflexivity].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;reflexivity|apply N.eqb_neq in Z].
destruct(evaluate(body,dec_clock s))as[o u]eqn:B.
pose proof(P(dec_clock s)_ _ C B)as Data.
assert(Sm:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B)as T;cbn[clock dec_clock set_clock]in T;lia).
pose proof(evaluate_code_invariant _ _ _ _ B)as CU.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;exact Data].
all:rewrite(IH _ Sm u eq_refl t r(eq_trans CU C)E);exact Data.
Qed.
Ltac readonly_exit E := injection E as <- <-;reflexivity.
Local Opaque Yi evaluate.
Theorem YBX allow(env:Ybu6 allow)p : Ylk allow p=true -> Yb6R p.
Proof.
induction p.
all: cbn[Ylk].
all: try solve[match goal with |- false=true -> _ => intros bad;discriminate bad end].
- intros _ start final result0 C E;rewrite evaluate_eqn in E;readonly_exit E.
- intros A start final result0 C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e);[destruct(bool_decide _)|];try solve[readonly_exit E].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;exact(IHp A(set_locals _ start)_ _ C B).
- destruct v;[|intro bad;discriminate bad];intros _ start final result0 C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e);[destruct(is_valid_value _ _ _ _)|];readonly_exit E.
- intros A start final result0 C E;apply andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,start))as[o u]eqn:B;pose proof(IHp1 P _ _ _ C B)as D;destruct o;[injection E as <- <-;exact D|].
rewrite(IHp2 Q _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E);exact D.
- intros A start final result0 C E;apply andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e)as[[[w]|fs|n fs]|];try solve[readonly_exit E].
destruct(negb _);[exact(IHp1 P _ _ _ C E)|exact(IHp2 Q _ _ _ C E)].
- intro A;apply YcdL,IHp,A.
- destruct o as[[[dest|] [handler|]]|];try solve[intro bad;discriminate bad].
intros A start final result0 C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|readonly_exit E].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|readonly_exit E].
destruct(clock start=?0);[readonly_exit E|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ A _ _ _ _ L(set_locals ls(dec_clock start))_ _ C B)as D.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;exact D].
destruct(negb _);injection E as <- <-;exact D.
- intros A start final result0 C E;apply andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|readonly_exit E].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|readonly_exit E].
destruct(clock start=?0);[readonly_exit E|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ P _ _ _ _ L(set_locals ls(dec_clock start))_ _ C B)as D.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool;[|injection E as <- <-;exact D].
destruct(evaluate(p,_))as[z y]eqn:Y;injection E as <- <-.
pose proof(IHp Q(set_var m v(set_locals(locals start)u))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Y)as D2.
exact(eq_trans D2 D).
- intros _ start final result0 C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP(eshapes start)_),(eval start e);try solve[readonly_exit E];destruct(_ && _)%bool;readonly_exit E.
- intros _ start final result0 C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e);[destruct(_<=?_)|];readonly_exit E.
Qed.
End Observation.
End Qac.

Module Qag.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import QN.
Open Scope N_scope.


Definition Ylk := Qac.Ylk.
Definition Yx {F} (s:state 64 F) := (memory s,globals s).
Definition Y1L {F} p := forall(s t:state 64 F)r,code s=Yi ->
evaluate(p,s)=(r,t) -> Yx t=Yx s.
Definition Y8A {F} f := forall(vs:list(v 64))p ls sh,
lookup_code Yi f vs=Some(p,(ls,sh)) -> @Y1L F p.
Definition read_env {F} (allow:mlstring->bool) := forall f,allow f=true -> @Y8A F f.


Lemma Yho4 {F} g body : @Y1L F body -> @Y1L F(While g body).
Proof. exact(@Qac.YcdL F _ Yx g body). Qed.
Theorem Yf6 {F} allow(env:@read_env F allow)p : Ylk allow p=true -> @Y1L F p.
Proof. exact(@Qac.YBX F _ Yx allow env p). Qed.
End Qag.

Module Qcv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qu8 Qa2E QaUW QaOr QaaY.
Open Scope N_scope.
Import Qag Q75 QnN.
Local Opaque Yi evaluate.
Lemma YaxJ {F} allow f args b shape :
FLOOKUP Yi f=Some(args,(b,shape)) -> @read_env F allow ->
Ylk allow b=true -> @Y8A F f.
Proof. intros L Env Price vs p ls sh Look. unfold lookup_code in Look;rewrite L in Look.
destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(Yf6 _ Env _ Price).
Qed.
Definition grant f(allow:mlstring->bool)g := if decide(f=g)then true else allow g.
Lemma YaBn {F} allow f : @read_env F allow -> @Y8A F f -> @read_env F(grant f allow).
Proof. intros A B g;unfold grant;destruct(decide _)as[<-|];auto. Qed.
Definition no_reads(_:mlstring):=false.
Lemma YgZ {F} : @read_env F no_reads.
Proof. intros f bad;discriminate bad. Qed.
Definition Ye2p := grant(strlit "rlp_fail")no_reads.
Lemma YgXG {F} : @read_env F Ye2p.
Proof. apply YaBn;[apply YgZ|]. eapply(YaxJ no_reads);[exact YgXE|apply YgZ|reflexivity]. Qed.
Lemma YdPn : FLOOKUP Yi(strlit "rlp_read_length")=
Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Yc6R:=grant(strlit "rlp_read_length")Ye2p.
Lemma Yc6S {F} : @read_env F Yc6R.
Proof. apply YaBn;[apply YgXG|]. eapply(YaxJ Ye2p);[exact YdPn|apply YgXG|vm_compute;reflexivity]. Qed.
Theorem YczJ {F} : @Y8A F(strlit "rlp_item_header").
Proof. eapply(YaxJ Yc6R);[exact header_lookup|apply Yc6S|vm_compute;reflexivity]. Qed.
End Qcv.

Module Qb1j.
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
Definition Ycjc := match snd YtU with If _ _ p=>p | _=>panLang.Skip end.
Definition YdLs := Op Add[local_word "pos";RField 0(local_word "h")].
Definition Ydhi := Op Add[local_word "payload";RField 1(local_word "h")].
Lemma YcL6 : Ycjc=DecCall(strlit "h") (Comb[One;One;One]) (strlit "rlp_item_header")
[local_word "pos";Op Sub[local_word "end";local_word "pos"]]
(Dec(strlit "payload")One YdLs(Dec(strlit "after")One Ydhi YaU8)).
Proof. reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem Yh8t {F} (s t:state 64 F)base limit pos finish top floor ends :
mapped s -> YAq s base limit pos finish top floor ends ->
evaluate(Ycjc,s)=(None,t) ->
exists n,n<YaaF base limit pos ends /\ YaXR base limit t n.
Proof.
intros M(Pos & End & Top & ord & chain & Floor)E;rewrite YcL6 in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & b & ls & sh & ret & z & u & Args & Look & B & U & ->).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as <-.
rewrite(proj1 M)in Look.
destruct(YcSd _ _ _ _ _(dec_clock s)_ _ M Look B)as(h & len & flag & -> & fit & tagged).
pose proof(YczJ _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yx in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YP;[exact B|exact M]).
set(s1:=set_var(strlit "h") (Yac1 h len flag) (set_locals(locals s)z))in *.
destruct(YdH _ _ _ _ _ _ U)as(pval & v & Vp & V & ->).
cbn[s1 YdLs local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as <-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in *.
destruct(YdH _ _ _ _ _ _ V)as(aval & y & Va & Y & ->).
cbn[s2 s1 Ydhi local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as <-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in *.
assert(I:YAq s3 base limit pos finish top floor ends).
{ unfold YAq,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ybzr in *;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(Yil4 s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)
as(pos' & end' & top' & floor' & ends' & post & decrease).
exists(YaaF base limit pos' ends');split;[exact decrease|right].
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply YdDq;[repeat split;discriminate|]);exact post.
Qed.
End Qb1j.

Module Qb7P.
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
Fixpoint falls_without_continue(p:prog 64) : bool :=
match p with
| Dec _ _ _ q | DecCall _ _ _ _ q=>falls_without_continue q
| Seq a b | If _ a b=>falls_without_continue a && falls_without_continue b
| Assign _ _ _ | Store _ _=>true
| _=>false end.
Lemma YcP4 {F} p : falls_without_continue p=true ->
forall(s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;intros ok st t E;try discriminate ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:B;injection E as -> _;exact(IHp ok _ _ B).
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];discriminate E.
- destruct(eval st e)as[[[w]|fs|nm fs]|], (eval st e0);try discriminate E;destruct(mem_stores _ _ _ _);discriminate E.
- apply Bool.andb_true_iff in ok as[A B];destruct(evaluate(p1,st))as[[r|]u]eqn:U.
+ injection E as -> ->;exact(IHp1 A _ _ U).
+ exact(IHp2 B _ _ E).
- apply Bool.andb_true_iff in ok as[A B];destruct(eval st e)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:U;injection E as -> _;exact(IHp ok _ _ U).
Qed.
Lemma Ycds : snd YtU =
If(Cmp Equal(local_word "pos") (local_word "end"))YbcO Ycjc.
Proof. reflexivity. Qed.
Lemma YeF5 {F} (s t:state 64 F)base limit pos finish top floor ends :
mapped s -> YAq s base limit pos finish top floor ends -> evaluate(snd YtU,s)=(None,t) ->
exists n,n<YaaF base limit pos ends /\ YaXR base limit t n.
Proof.
intros M I E;rewrite Ycds,evaluate_eqn in E;cbn[evaluate_body eval local_word]in E.
destruct I as[P[End rest]];rewrite P,End in E;cbn[ValWord word_cmp]in E.
destruct(bool_decide(pos=finish))eqn:Z.
- apply bool_decide_spec in Z;apply(YiLm s t base limit pos finish top floor ends);auto.
unfold YAq;auto.
- apply(Yh8t s t base limit pos finish top floor ends);auto. unfold YAq;auto.
Qed.

Definition Ydd1 := 1+Yd3R.
Lemma Ydd3 : fst YtU=Cmp NotEqual(local_word "go") (Const(n2w 0)).
Proof. reflexivity. Qed.
Theorem YlHv {F} base limit n(s t:state 64 F)r :
mapped s -> YaXR base limit s n ->
evaluate(While(fst YtU) (snd YtU),s)=(r,t) ->
r<>Some TimeOut -> clock s<=Ydd1*n+clock t.
Proof.
intros M Inv E good. eapply(YbiZ _ _(fun s n=>mapped s /\ YaXR base limit s n)Ydd1);
[|split;assumption|exact E|exact good].
intros st k w res u[Map I]G nz clk B nt.
pose proof(YlHu(dec_clock st)res u Map B nt)as spent.
split;[cbn[dec_clock set_clock clock]in spent;unfold Ydd1;lia|].
destruct I as[[Go _]|(pos & finish & top & floor & ends & Run & ->)].
- rewrite Ydd3 in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord w))in G;injection G as <-;contradiction.
- destruct res as[res|];[destruct res|];try solve[unfold YaaF,YaP3;lia].
+ exfalso;exact(YcP4(snd YtU)eq_refl _ _ B).
+ destruct(YeF5(dec_clock st)u base limit pos finish top floor ends Map Run B)as(m & lt & post).
exists m;split;[exact lt|split;[eapply YP;[exact B|exact Map]|exact post]].
Qed.
End Qb7P.

Module QcSA.
Import Base.
Import finite_map.
Import panLang.
Import QN QhQ QU Qwm Qdt.
Open Scope N_scope.

Definition present {A} (v:option A) := match v with Some _=>true|None=>false end.
Definition Yb9X(m t:Yoa) := forall f,present(FLOOKUP m f)=present(FLOOKUP t f).
Lemma Yeed op l r : present(YCC op l r)=andb(present l) (present r).
Proof. destruct l,r;reflexivity. Qed.
Lemma YkfC i limit body b b' : present(Yai9 i limit body b)=present(Yai9 i limit body b').
Proof. unfold Yai9;destruct(counter_effect i body);[destruct(_ && _)%bool|];reflexivity. Qed.
Lemma YjBr f(v:option N) : present(option_map(N.add f)v)=present v.
Proof. destruct v;reflexivity. Qed.
Lemma Yjzm i lim body x y : present x=present y ->
present(match x with Some b=>Yai9 i lim body b|None=>None end)=
present(match y with Some b=>Yai9 i lim body b|None=>None end).
Proof. destruct x,y;try discriminate;intro;[apply YkfC|reflexivity]. Qed.
Local Opaque Yagd source_cost.
Theorem Ylq0 m t : Yb9X m t -> forall p,present(summarize m p)=present(summarize t p).
Proof.
intros eq;fix IH 1;intro p;destruct p;cbn[summarize];
match goal with |- context[Yagd ?x] => destruct(Yagd x);[reflexivity|]end;
try reflexivity;try apply IH;try solve[rewrite !Yeed,!IH;reflexivity].
- destruct e;try reflexivity;destruct c;try reflexivity;destruct e1;try reflexivity;destruct v;try reflexivity;apply Yjzm,IH.
- destruct o as[[dest[[tag[slot h]]|]]|];try solve[rewrite !YjBr;apply eq].
rewrite !Yeed,(IH h),eq;reflexivity.
- rewrite !Yeed,(IH p),eq;reflexivity.
Qed.
Lemma YfgU m t key a b : Yb9X m t -> Yb9X(m |+ (key,a)) (t |+ (key,b)).
Proof. intros eq f;rewrite !FLOOKUP_UPDATE;destruct(decide _);[reflexivity|apply eq]. Qed.
Lemma Yhxi f m t : Yb9X m t -> Yb9X(YalW m f) (YalW t f).
Proof.
intros eq;unfold YalW. pose proof(eq f)as E;destruct(FLOOKUP m f),(FLOOKUP t f);try discriminate;try exact eq.
destruct(FLOOKUP Yi f)as[[ps[p sh]]|];[|exact eq].
pose proof(Ylq0 _ _ eq p)as H;destruct(summarize m p),(summarize t p);try discriminate;[apply YfgU|];exact eq.
Qed.
Lemma YfZB fs m t : Yb9X m t -> Yb9X(fold_left YalW fs m) (fold_left YalW fs t).
Proof. revert m t;induction fs;intros m t E;[exact E|apply IHfs,Yhxi,E]. Qed.
End QcSA.

Module Qcpf.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Qp0 Q2H QbIJ QaJx.
Import QZn QDq QbMv Qex.
Import QaoU Qwi.
Local Transparent Yi guestAst.
Import QtV.
Import QcSA.
Definition Yfg8 := List.map strlit["trap_with";"alloc";"rlp_fail";"rlp_read_length";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"hdr_bytes_field";"hdr_uint_field";"bswap64";"u256_from_be";"hdr_u256_field";"hdr_word_field";"hdr_raw_field";"decode_header";"memzero";"keccak_f1600";"keccak_absorb_block";"memcpy";"keccak256";"memeq";"validate_headers"].
Definition Ydd0 list_count := fold_left YalW Yfg8(YaOm |+ (strlit "rlp_list_count",list_count)).
Lemma Yhmu {F} list_count : @Y2s F(strlit "rlp_list_count")list_count -> @YK0 F(Ydd0 list_count).
Proof.
intro C;unfold Ydd0. assert(seed:@YK0 F(YaOm |+ (strlit "rlp_list_count",list_count)))by(apply YasG;[exact Ycoy|exact C]).
generalize seed;generalize(YaOm |+ (strlit "rlp_list_count",list_count)).
induction Yfg8 as[|f fs IH];intros m sound;cbn[fold_left];[exact sound|apply IH,Ybaq,sound].
Qed.
Definition YcoD list_count := FLOOKUP(Ydd0 list_count) (strlit "validate_headers").
Lemma YlHi list_count : exists n,YcoD list_count=Some n.
Proof.
assert(Q:present(YcoD list_count)=true).
{ transitivity(present(YcoD 0)).
- exact(YfZB Yfg8 _ _(YfgU YaOm YaOm(strlit "rlp_list_count")list_count 0(fun f=>eq_refl)) (strlit "validate_headers")).
- vm_compute;reflexivity. }
destruct(YcoD list_count);[eauto|discriminate].
Qed.
Local Opaque Ydd0.
Theorem Yi2O {F} list_count :
@Y2s F(strlit "rlp_list_count")list_count ->
exists n,YcoD list_count=Some n /\ @Y2s F(strlit "validate_headers")n.
Proof.
intro C;destruct(YlHi list_count)as[n E];exists n;split;[exact E|exact(Yhmu list_count C(strlit "validate_headers")n E)].
Qed.
End Qcpf.

Module QbRj.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qdt QfX Qp0 Qcpf QcSA QcSz QaOr QnN.
Open Scope N_scope.
Open Scope hol_string_scope.

Definition Ye2t := List.map strlit["scratch_mark";"scratch_release";"rlp_validate_items";"rlp_item_total"].
Definition Ybx5 body_ticks := fold_left YalW Ye2t
(Yb9v |+ (strlit "_rlp_validate_items_body",body_ticks)).
Lemma Ye2r {F} body_ticks :
@Y2s F(strlit "_rlp_validate_items_body")body_ticks ->
@YK0 F(Ybx5 body_ticks).
Proof. intro C;unfold Ybx5,Ye2t;cbn[List.map fold_left].
apply Ybaq,Ybaq,Ybaq,Ybaq,YasG;[apply YgXI|exact C]. Qed.
Lemma YeCe body_ticks : exists YcUW,FLOOKUP(Ybx5 body_ticks) (strlit "rlp_item_total")=Some YcUW.
Proof.
assert(P:present(FLOOKUP(Ybx5 body_ticks) (strlit "rlp_item_total"))=true).
{ transitivity(present(FLOOKUP(Ybx5 0) (strlit "rlp_item_total"))).
- exact(YfZB Ye2t _ _(YfgU Yb9v Yb9v _ body_ticks 0(fun f=>eq_refl)) (strlit "rlp_item_total")).
- vm_compute;reflexivity. }
destruct(FLOOKUP _ _);[eauto|discriminate].
Qed.
Definition Yfg4 body_ticks :=
match FLOOKUP(Ybx5 body_ticks) (strlit "rlp_item_total")with
| Some i=>YcoD((2+i)*18446744073709551616)
| None=>None end.
Local Opaque Ybx5.
Theorem YlG7 {F} body_ticks :
@Y2s F(strlit "_rlp_validate_items_body")body_ticks ->
exists n,Yfg4 body_ticks=Some n /\ @Y2s F(strlit "validate_headers")n.
Proof.
intro Body;destruct(YeCe body_ticks)as[i E].
pose proof(Ye2r body_ticks Body _ _ E)as Item.
pose proof(Ye2o i Item Ydx4)as Count.
unfold Yfg4;rewrite E;apply Yi2O,Count.
Qed.
End QbRj.

Module Qfb.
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
Definition YaWX := 18446744073709551615.
Definition YbaN := Ydd1*(1+2*YaWX).
Lemma YdqM {F} name sh e p(s t:state 64 F)r n :
(forall v,eval s e=Some v -> forall u o,evaluate(p,set_var name v s)=(o,u) ->
o<>Some TimeOut -> clock s<=n+clock u) ->
evaluate(Dec name sh e p,s)=(r,t) -> r<>Some TimeOut -> clock s<=n+clock t.
Proof.
intros Next E good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as <- <-;lia].
destruct(bool_decide _);[|injection E as <- <-;lia]. destruct(evaluate(p,_))as[o u]eqn:L.
injection E as <- <-;exact(Next v eq_refl _ _ L good).
Qed.
Lemma YDM {F} (s:state 64 F)x y val : eval s(Op Add[x;y])=Some val ->
exists a b,eval s x=Some(ValWord a) /\ eval s y=Some(ValWord b) /\ val=ValWord(a+b)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|],(eval s y)as[[[b]|ys|nm' ys]|];try discriminate.
intro H;change(Some(ValWord(a+(b+n2w 0))%w)=Some val)in H;rewrite(proj1 WORD_ADD_0)in H.
injection H as <-;exists a,b;auto.
Qed.
Lemma Ydd2 : Yh guestFn__rlp_validate_items_body=
Dec(strlit "top")One(Const(n2w 0)) (Dec(strlit "pos")One(local_word "p")
(Dec(strlit "end")One(Op Add[local_word "p";local_word "len"])
(Dec(strlit "go")One(Const(n2w 1)) (Seq(While(fst YtU) (snd YtU)) (panLang.Return(Const(n2w 0))))))).
Proof. reflexivity. Qed.
Lemma YlHq {F} : @Ysi F(Yh guestFn__rlp_validate_items_body)YbaN.
Proof.
intros s r t M E nt;rewrite Ydd2 in E.
eapply YdqM;[|exact E|exact nt];intros top T u o U good;injection T as <-.
refine(YdqM _ _ _ _ _ _ _ _ _ U good);intros pos P v r' V good'.
refine(YdqM _ _ _ _ _ _ _ _ _ V good');intros finish End y ry Y gy.
destruct(YDM _ _ _ _ End)as(base & len & Base & Len & ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as <-.
refine(YdqM _ _ _ _ _ _ _ _ _ Y gy);intros go Go z rz Z gz;injection Go as <-.
match type of Z with evaluate(_,?st)=_ => set(entry:=st)in * end.
set(limit:=Yrd base(base+len)%w).
assert(off:Yrd base base=0)by(unfold Yrd;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:YaXR base limit entry(YaaF base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold YAq,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Z;cbn[evaluate_body]in Z;rewrite fix_clock_evaluate in Z.
destruct(evaluate(While(fst YtU) (snd YtU),entry))as[res st]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Z as <- _;contradiction).
pose proof(YlHv base limit _ entry st res M ranked L ng)as spent.
assert(upper:YaaF base limit base[]<=1+2*YaWX).
{ unfold YaaF,YaP3;rewrite off;unfold limit,Yrd,YaWX.
pose proof(w2n_lt((base+len)-base)%w)as lt;change(w2n((base+len)-base)%w<18446744073709551616)in lt;cbn[List.length];lia. }
assert(budget:clock entry<=YbaN+clock st).
{ unfold YbaN;pose proof(N.mul_le_mono_l _ _ Ydd1 upper);lia. }
destruct res;[injection Z as <- <-;exact budget|].
rewrite evaluate_eqn in Z;cbn[evaluate_body eval]in Z;destruct(_<=?_)in Z;injection Z as <- <-;exact budget.
Qed.

Lemma Yfha {F} : @Y2s F(strlit "_rlp_validate_items_body")YbaN.
Proof.
eapply(YayY _[(strlit "p",One);(strlit "len",One)] (Yh guestFn__rlp_validate_items_body)One);
[vm_compute;reflexivity|apply YlHq].
Qed.

Definition Yfg5 := 26400596346108092567320582752962840457653267407799792201514281607723417508589781.
Lemma YlG8 : Yfg4 YbaN=Some Yfg5.
Proof. vm_compute;reflexivity. Qed.
Theorem YlG6 {F} : @Y2s F(strlit "validate_headers")Yfg5.
Proof.
destruct(YlG7 YbaN(@Yfha F))as(n & price & cost).
rewrite YlG8 in price;injection price as <-;exact cost.
Qed.
End Qfb.

Module Qb1k.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qfb QbRj QnN QaOr Qdt QfX Qp0.
Open Scope N_scope.
Definition YcK1 := Ybx5 YbaN.
Definition lookup_ticks m(f:mlstring) := match FLOOKUP m f with Some n=>n|None=>0:N end.
Definition YcUW := lookup_ticks YcK1(strlit "rlp_item_total").
Definition YibP := (2+YcUW)*18446744073709551616.
Lemma YhYg : FLOOKUP YcK1(strlit "rlp_item_total")=Some YcUW.
Proof. unfold YcUW,lookup_ticks,YcK1;destruct(YeCe YbaN)as[n E];rewrite E;reflexivity. Qed.
Lemma YfBl {F} : @YK0 F YcK1.
Proof. exact(Ye2r YbaN Yfha). Qed.
Definition YcK0 := YcK1 |+ (strlit "rlp_list_count",YibP).
Lemma YhYf {F} : @YK0 F YcK0.
Proof. apply YasG;[apply YfBl|]. apply Ye2o;[exact(YfBl _ _ YhYg)|apply Ydx4]. Qed.
Definition YhiT := List.map strlit["rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"tx_scalar_item";"tx_scalar_word";"bswap64";"u256_from_be";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item";"tx_list_item";"memcpy";"decode_blob_hashes";"tx_is_blob";"memeq"].
Definition Yfga := fold_left YalW YhiT YcK0.
End Qb1k.

Module QRB.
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

Definition Yb0j(p:prog 64) := match p with
| Dec _ _(LoadByte a)_ | DecCall _ _ _(LoadByte a::_)_=>Some(true,a)
| Dec _ _(panLang.Load One a)_ | DecCall _ _ _((panLang.Load One a)::_)_=>Some(false,a)
| _=>None end.
Lemma Ya4K {F} p a byte(s t:state 64 F)r : Yb0j p=Some(byte,a) ->
evaluate(p,s)=(r,t) -> (r=None \/ r=Some panSem.Continue) -> exists v,eval s(Yba0 byte a)=Some v.
Proof.
destruct p;try discriminate.
- destruct e;try discriminate;try(destruct s1;try discriminate);intros[= <- <-]E active;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
all: match type of E with context[eval ?st ?e]=>destruct(eval st e)eqn:V;
[eexists;exact V|destruct active as[->| ->];discriminate E]end.
- destruct l as[|e es];[discriminate|];destruct e;try discriminate;try(destruct s1;try discriminate);
intros[= <- <-]E active;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
all: match type of E with context[eval ?st ?e]=>destruct(eval st e)eqn:V;
[eexists;exact V|destruct active as[->| ->];discriminate E]end.
Qed.

Definition YZx {F} base key scale stride(s:state 64 F) :=
match eval s(indexed_address base key scale)with Some(Val(Word w))=>Ywx w(stride*scale)|_=>0 end.
Lemma Yans p i scale stride :
Ygh p(i+n2w stride)%w scale = (Ygh p i scale+n2w(stride*scale))%w.
Proof. unfold Ygh;rewrite <- word_mul_n2w;stack_removeProof.wring. Qed.

Lemma Yez9 {F} guard body base key scale stride byte b :
Yb0j body=Some(byte,indexed_address base key scale) ->
nested_stride base body=Some 0 -> nested_stride key body=Some stride ->
0<stride*scale<=32 -> @Ysi F body b ->
@Ysi F(While guard body) ((1+b)*Yj2(stride*scale)).
Proof.
intros read base_fixed step range price s r t M E good.
set(rank:=fun st:state 64 F=>1+YZx base key scale stride st).
assert(bound:clock s<=(1+b)*rank s+clock t).
{ eapply(YbiZ _ _(fun st k=>mapped st /\ k=rank st) (1+b));
[|split;[exact M|reflexivity]|exact E|exact good].
intros st k v res u[Map ->]G nz clk B nt.
pose proof(price(dec_clock st)res u Map B nt)as spent.
split;[cbn[clock dec_clock set_clock]in spent;lia|].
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
unfold rank,YZx in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_r,N.mul_le_mono_l.
unfold Yj2;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Ywx;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
End QRB.

Module QaKt.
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
Import QRB QN QT QhQ.
Import Ast.

Definition Ycs7 := (1+0)*Yj2 4+((1+0)*Yj2 1+0).
Lemma Ygfz {F} : @Y2s F(strlit "key_to_nibbles")Ycs7.
Proof.
eapply(YayY _[(strlit "key",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_key_to_nibbles)One).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_key_to_nibbles body];unfold Ycs7.
apply Yapv,YayZ;[|apply YayZ].
+ apply(Yez9 _ _(strlit "key") (strlit "i")1 4 true 0);try reflexivity;
try solve[split;reflexivity || discriminate].
intros st r t M E _;match type of E with evaluate(?p,_)=_=>pose proof(YCX p 0 eq_refl st)as bound end;rewrite E in bound;exact bound.
+ apply(Yez9 _ _(strlit "key") (strlit "i")1 1 true 0);try reflexivity;
try solve[split;reflexivity || discriminate].
intros st r t M E _;match type of E with evaluate(?p,_)=_=>pose proof(YCX p 0 eq_refl st)as bound end;rewrite E in bound;exact bound.
+ intros st r t M E _;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as <- <-;apply N.le_refl.
Qed.
End QaKt.

Module Q8D.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qfb QbRj QnN QaOr Qdt QfX Qp0.
Open Scope N_scope.
Import QqF Qb1k.
Import QaKt.
Definition Yhrb:=List.map strlit["trap_with";"alloc";"memeq";"htab_find_leaf";"htab_get";"nodedb_lookup";"mpt_fail";"scratch_mark";"scratch_release";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_alloc";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"compact_to_nibbles";"node_new_leaf";"memzero";"node_new_branch";"_decode_step";"node_new_hashed";"_resolve_step";"node_new_ext";"memcpy";"htab_new"].
Definition YbSM:=fold_left YaFd Yhrb(YcK0 |+ (strlit "key_to_nibbles",Ycs7)).
Lemma YfjX {F} : @YK0 F YbSM.
Proof. unfold YbSM;assert(S:@YK0 F(YcK0 |+ (strlit "key_to_nibbles",Ycs7)))by
(apply YasG;[apply YhYf|apply Ygfz]).
generalize S;generalize(YcK0 |+ (strlit "key_to_nibbles",Ycs7)).
induction Yhrb as[|f fs IH];intros m A;cbn[fold_left];[exact A|apply IH,YcGV,A].
Qed.

Import QN QT.
Import Ast.
Import panLang.
Definition YmS := match Yh guestFn__decode_witness_node_body with
| Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While g b)_)))))))=>(g,b)
| _=>(Const(words.n2w 0),panLang.Skip)end.

Definition Ydfa := 175758848590827061469069871910839890882610813806793795304902.
Lemma YlPN : nested_quote YbSM(snd YmS)=Some Ydfa.
Proof. vm_compute;reflexivity. Qed.
Theorem YlPM {F} : @Ysi F(snd YmS)Ydfa.
Proof. exact(Ybhu YbSM(@YfjX F)_ _ YlPN). Qed.
End Q8D.

Module Qaix.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import panSem panProps.
Import QQ.
Import Q8D Qxv QfX Qp0 QqF QT QN.
Open Scope N_scope.
Definition witness_scan := While(fst YmS) (snd YmS).


Definition YcJQ {F} (s:state 64 F)p b := forall r t,
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> clock s<=b+clock t.

Fixpoint after_declarations {F} (s:state 64 F) (p:prog 64) (at_body:state 64 F->Prop) : Prop :=
match p with
| Dec key _ e q=>forall v,eval s e=Some v -> after_declarations(set_var key v s)q at_body
| _=>at_body s end.
Fixpoint drop_declarations(p:prog 64) := match p with Dec _ _ _ q=>drop_declarations q|_=>p end.
Lemma Yil8 {F} p(s:state 64 F)b :
after_declarations s p(fun u=>YcJQ u(drop_declarations p)b) -> YcJQ s p b.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations];intros H r t E nt;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;lia];destruct(bool_decide _);[|injection E as <- <-;lia].
destruct(evaluate(p,_))as[o u]eqn:L;injection E as <- <-;exact(IH p _(H v eq_refl)_ _ L nt).
Qed.
Lemma Ydhg {F} p(s:state 64 F) (P Q:state 64 F->Prop) :
(forall u,P u -> Q u) -> after_declarations s p P -> after_declarations s p Q.
Proof. revert p s;fix IH 1;intros p s mono;destruct p;try exact(mono s).
cbn[after_declarations];intros H v V;exact(IH p _ mono(H v V)).
Qed.




Definition Yja0 := List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"state_init"].
End Qaix.

Module Q51.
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
Import Qaix Q8D QhP QZ.
Inductive witness_frame := ExtensionFrame | BranchFrame(slot:N).
Definition Ybe2 f := match f with ExtensionFrame=>1 | BranchFrame i=>3*(15-i)+1 end.
Fixpoint chain_work(fs:list witness_frame) := match fs with[]=>0|f::rest=>Ybe2 f+chain_work rest end.
Definition YLn(mem:word 64->word_lab 64) (p:word 64)f :=
match f with
| ExtensionFrame=>mem(p+n2w 8)%w=panSem.Word(n2w 1)
| BranchFrame i=>i<16 /\ mem(p+n2w 8)%w=panSem.Word(n2w 2) /\ mem(p+n2w 32)%w=panSem.Word(n2w i)
end.
Fixpoint witness_chain(mem:word 64->word_lab 64)lo hi(top:word 64)fs : Prop :=
match fs with
| []=>top=n2w 0
| f::rest=>top<>n2w 0 /\ lo<=w2n top /\ w2n top+88<=hi /\ YLn mem top f /\
exists prev,mem top=panSem.Word prev /\ witness_chain mem(w2n top+88)hi prev rest
end.


Lemma YIZ fs mem mem' lo lo' hi top :
lo'<=lo -> hi<=dimword 64 ->
(forall a,lo<=w2n a<hi -> mem' a=mem a) ->
witness_chain mem lo hi top fs -> witness_chain mem' lo' hi top fs.
Proof.
revert top lo lo';induction fs as[|f fs IH];intros top lo lo' lower limit same chain;[exact chain|].
destruct chain as(nz & L & U & fields & prev & link & rest).
assert(off:forall i,i<88 -> w2n(top+n2w i)%w=w2n top+i)by(intros i lt;apply Yq;lia).
cbn[witness_chain];split;[exact nz|split;[lia|split;[exact U|split]]].
- destruct f;cbn[YLn]in *;rewrite(same(top+n2w 8)%w)by(rewrite off by lia;lia);[exact fields|].
rewrite(same(top+n2w 32)%w)by(rewrite off by lia;lia);exact fields.
- exists prev;split;[rewrite same by lia;exact link|].
apply(IH prev(w2n top+88));try assumption;try lia;intros a bounds;apply same;lia.
Qed.
Definition Ynk free fs mode := free+chain_work fs+mode+1.
Lemma YinF p q floor fs f :
floor<=q -> q+88<=p ->
Ynk(q-floor) (f::fs)2 < Ynk(p-floor)fs 1.
Proof. unfold Ynk;cbn[chain_work];destruct f;cbn[Ybe2];lia. Qed.
Lemma Yine free fs i : i<15 ->
Ynk free(BranchFrame(i+1)::fs)2 < Ynk free(BranchFrame i::fs)0.
Proof. unfold Ynk;cbn[chain_work Ybe2];lia. Qed.
Lemma YfM2 free fs f :
Ynk free fs 0<Ynk free(f::fs)0.
Proof. unfold Ynk;cbn[chain_work];destruct f;cbn[Ybe2];lia. Qed.
End Q51.

Module Qaw.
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
Import QhP Qae Q51.
Definition YaL {F} (s:state 64 F) (hp fp sp:word 64) :=
FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord hp) /\
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp).
Definition YbK(hp fp sp:word 64) :=
sourceBase<=w2n hp /\ w2n hp<=scratchStart /\ scratchStart<=w2n fp /\ w2n fp<=w2n sp /\ w2n sp<=scratchEnd /\
aligned 3 hp /\ aligned 3 fp /\ aligned 3 sp.
Definition Y7 {F} (s:state 64 F) := exists hp fp sp,YaL s hp fp sp /\ YbK hp fp sp.
Lemma YeAe {F} (s t:state 64 F)value : base_addr s=n2w sourceBase ->
evaluate(Yh guestFn_mem_init,s)=(Some(panSem.Return value),t) -> Y7 t.
Proof.
intros base E;unfold Yh in E;cbn[guestFn_mem_init body]in E.
do 3(rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;
match type of E with context[if ?c then _ else _]=>destruct c end;[|discriminate]).
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[injection E as _ <-|discriminate].
exists(base_addr s),(n2w scratchStart),(n2w scratchEnd);split.
- unfold YaL;cbn[empty_locals set_kvar set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity.
- rewrite base;unfold YbK;vm_compute;repeat split;discriminate || reflexivity.
Qed.
Lemma Yi3s {F} (s t:state 64 F)n value :
Y7 s -> code s=Yi -> Ya s(strlit "n")n ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return value),t) -> Y7 t.
Proof.
intros(hp & fp & sp & [Hp[Fp Sp]] & low & cap & floor & order & endsp & Ah & Af & As0)C arg E.
destruct(YdK s t n value C arg E)as(p & Hp' & room & ceiling & ret & mem & G);rewrite Hp in Hp';injection Hp' as <-.
exists(Yaa hp n),fp,sp;split.
- unfold YaL;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- specialize(room cap);unfold YbK;change(w2n Yy)with scratchStart in ceiling;repeat split;try assumption;try lia;apply aligned_align.
Qed.
Lemma YbyL {F} (s t:state 64 F)n value :
Y7 s -> code s=Yi -> Ya s(strlit "n")n ->
evaluate(Yh guestFn_scratch_alloc,s)=(Some(panSem.Return value),t) -> Y7 t.
Proof.
intros(hp & fp & sp & [Hp[Fp Sp]] & low & cap & floor & order & endsp & Ah & Af & As0)C arg E.
destruct(Yya n s t value C arg E)as(p & f & Sp' & Fp' & above & room & ret & mem & G);rewrite Sp in Sp';rewrite Fp in Fp';injection Sp' as <-;injection Fp' as <-.
exists hp,fp,(Ypx n sp);split.
- unfold YaL;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- specialize(room order);unfold YbK;repeat split;try assumption;try lia.
unfold Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64) << 3)%w;rewrite <- align_bitwise_and;apply aligned_align.
Qed.
End Qaw.

Module Qat.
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
Import Qae QZ.
Definition scalar_field(names:list decname) (e:exp 64) :=
match e with Const _=>true | Var Local x=>List.existsb(fun k=>bool_decide(k=x))names | _=>false end.
Definition YBo {F} names(s:state 64 F) := forall k,List.In k names -> exists w,FLOOKUP(locals s)k=Some(Val w).
Lemma Yc7S {F} names e(s:state 64 F) :
scalar_field names e=true -> YBo names s -> exists w,eval s e=Some(Val w).
Proof.
destruct e;cbn[scalar_field];try discriminate.
- intros;exists(panSem.Word w);reflexivity.
- destruct v;[|discriminate];intros M V;apply List.existsb_exists in M as[k[inside eq]].
apply bool_decide_spec in eq;subst;eapply V;exact inside.
Qed.
Fixpoint init_fields key names size(p:prog 64) :=
match p with
| Seq(Store(Op Add[Var Local k;Const off])e)tail=>
bool_decide(k=key) && (w2n off+8<=?size) && scalar_field names e && init_fields key names size tail
| panLang.Return(Var Local k)=>bool_decide(k=key)
| _=>false end.
Lemma YdXv {F} a e tail(s t:state 64 F)addr w value :
eval s a=Some(ValWord addr) -> eval s e=Some(Val w) ->
evaluate(Seq(Store a e)tail,s)=(Some(panSem.Return value),t) ->
exists u,locals u=locals s /\ globals u=globals s /\
(forall x,x<>addr -> memory u x=memory s x) /\ evaluate(tail,u)=(Some(panSem.Return value),t).
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Store _ _))in E;cbn[evaluate_body]in E;rewrite A,V in E.
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec(pred_set.IN addr(memaddrs s)))eqn:B;[|discriminate].
exists(set_memory(combin.UPDATE addr w(memory s))s);split;[reflexivity|split;[reflexivity|split;[|exact E]]];intros x X;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Definition YwE(base:word 64)size(addr:word 64) := w2n addr<w2n base \/ w2n base+size<=w2n addr.
Lemma YeAh {F} key names size p :
init_fields key names size p=true -> forall(s t:state 64 F)base value,
Ya s key base -> YBo names s -> w2n base+size<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return value),t) ->
value=ValWord base /\ globals t=globals s /\ (forall x,YwE base size x -> memory t x=memory s x).
Proof.
revert p;fix IH 1;intros p check s t base value W S room E;destruct p;cbn[init_fields]in check;try discriminate.
- destruct p1;try discriminate;destruct e;try discriminate;destruct b;try discriminate.
destruct l as[|ea[|eb[|ec rest]]];try discriminate;destruct ea;try discriminate;destruct v;try discriminate;destruct eb;try discriminate.
repeat rewrite Bool.andb_true_iff in check;destruct check as[[[name offset]scalar]more];apply bool_decide_spec in name;subst.
apply N.leb_le in offset;destruct(Yc7S _ _ _ scalar S)as(v & V).
assert(addr:eval s(Op Add[Var Local key;Const w])=Some(ValWord(base+w)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite W;change(Some(ValWord(base+(w+n2w 0))%w)=Some(ValWord(base+w)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YdXv _ _ _ _ _ _ _ _ addr V E)as(u & Lu & Gu & mem & R).
assert(Wu:Ya u key base)by(unfold Ya;rewrite Lu;exact W).
assert(Su:YBo names u)by(intros k K;rewrite Lu;apply S,K).
destruct(IH _ more u t base value Wu Su room R)as(-> & G & M);split;[reflexivity|split;[congruence|]].
intros x O;rewrite(M _ O);apply mem;intros ->;unfold YwE in O.
assert(P:w2n(base+w)%w=w2n base+w2n w)by(unfold word_add;rewrite w2n_n2w,N.mod_small;lia);lia.
- destruct e;try discriminate;destruct v;try discriminate;apply bool_decide_spec in check;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite W in E;destruct(_<=?_);[injection E as <- <-;repeat split|discriminate].
Qed.

Lemma Ya8 {F} name sh f es p(s t:state 64 F)out :
evaluate(DecCall name sh f es p,s)=(Some(panSem.Return out),t) ->
exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs /\
lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val(set_locals(locals s)z))=(Some(panSem.Return out),u) /\ t=YcP s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_ && _)%bool;[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists vs,b,ls,rt,v,z,u;repeat split;assumption || reflexivity.
Qed.

Lemma Yet : FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition YZs {F} (s t:state 64 F)base size value :=
value=ValWord base /\ w2n base+size<=w2n(Yaa base(n2w size)) /\
w2n(Yaa base(n2w size))<=w2n Yy /\
globals t=globals s |+ (strlit "heap_ptr",ValWord(Yaa base(n2w size))) /\
forall x,YwE base size x -> memory t x=memory s x.
Lemma YdwO {F} key names size p :
~List.In key names -> size<dimword 64 -> init_fields key names size p=true ->
forall(s t:state 64 F)base value,code s=Yi ->
FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) -> w2n base<=w2n Yy ->
YBo names s ->
evaluate(DecCall key One(strlit "alloc") [Const(n2w size)]p,s)=(Some(panSem.Return value),t) ->
YZs s t base size value.
Proof.
intros new small checks s t base value C H safe S E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ptr & u & v & args & L & init & fields & ->).
cbn[extra.OPT_MMAP eval]in args;injection args as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
apply(YdK _ _(n2w size)_)in init;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w size:word 64))) (strlit "n")=Some(ValWord(n2w size)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct init as(p0 & start & room & ceiling & -> & mem & glob).
change(FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord p0))in start;rewrite H in start;injection start as <-.
specialize(room safe);rewrite w2n_n2w,N.mod_small in room by exact small.
set(entry:=set_var key(ValWord base) (set_locals(locals s)u))in fields.
assert(W:Ya entry key base)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(V:YBo names entry).
{ intros k K;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[eq|];[subst;contradiction|exact(S _ K)]. }
pose proof(w2n_lt Yy)as cap.
destruct(YeAh _ _ _ _ checks entry v base value W V ltac:(lia)fields)as(-> & G & M).
unfold YZs;repeat split;try assumption.
- change(globals v=globals s |+ (strlit "heap_ptr",ValWord(Yaa base(n2w size))));rewrite G;exact glob.
- intros x outside;change(memory v x=memory s x);rewrite(M x outside);change(memory u x=memory s x);rewrite mem;reflexivity.
Qed.
Definition Yan4(d:decl 64) := match Yh d with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma Yi03 {F} (s t:state 64 F)base value : code s=Yi ->
FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) -> w2n base<=w2n Yy ->
YBo[strlit "hash"]s -> evaluate(Yh guestFn_node_new_hashed,s)=(Some(panSem.Return value),t) ->
YZs s t base 32 value.
Proof. apply(YdwO(strlit "nd") [strlit "hash"]32(Yan4 guestFn_node_new_hashed));[intros[bad|bad];discriminate || contradiction|vm_compute;reflexivity|reflexivity]. Qed.
Lemma Yado {F} (s t:state 64 F)base value : code s=Yi ->
FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) -> w2n base<=w2n Yy ->
YBo(List.map strlit["nib";"nlen";"vptr";"vlen"])s ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return value),t) -> YZs s t base 64 value.
Proof. apply(YdwO(strlit "nd")_ 64(Yan4 guestFn_node_new_leaf));[cbn;intuition discriminate|vm_compute;reflexivity|reflexivity]. Qed.
Lemma YaNP {F} (s t:state 64 F)base value : code s=Yi ->
FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) -> w2n base<=w2n Yy ->
YBo(List.map strlit["nib";"nlen";"child"])s ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return value),t) -> YZs s t base 56 value.
Proof. apply(YdwO(strlit "nd")_ 56(Yan4 guestFn_node_new_ext));[cbn;intuition discriminate|vm_compute;reflexivity|reflexivity]. Qed.


Import Q51.
Theorem Yf1G {F} (s t:state 64 F)base size value lo hi top fs :
YZs s t base size value -> w2n Yy<=lo -> hi<=dimword 64 ->
witness_chain(memory s)lo hi top fs -> witness_chain(memory t)lo hi top fs.
Proof.
intros(_ & allocated & ceiling & _ & outside)floor limit chain.
apply(YIZ fs(memory s) (memory t)lo lo hi top);try assumption;try lia.
intros a range;apply outside;right;lia.
Qed.
End Qat.

Module QbN.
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
Definition aga := strlit "again".
Definition qhat := strlit "qhat".
Definition Yd9L : exp 64 := Cmp Equal(Var Local aga) (Const(n2w 1)).
Definition Ydhv(outer lhs:exp 64)rhs change_r :=
Seq(Assign Local aga(Const(n2w 0)))
(If outer(If(Cmp Lower lhs(Panop Mul[Var Local qhat;Var Local rhs]))
(Seq(Ywp qhat) (Seq(Assign Local(strlit "rhat")change_r) (Assign Local aga(Const(n2w 1)))))panLang.Skip)panLang.Skip).
Definition Ya1Y {F} (s:state 64 F) :=
if bool_decide(FLOOKUP(locals s)aga=Some(ValWord(n2w 1)))then 1+Yuf w2n s qhat else 0.
Lemma YcU {F} dst e(s t:state 64 F) :
evaluate(Assign Local dst e,s)=(None,t) -> exists v,eval s e=Some v /\ t=set_var dst v s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(is_valid_value _ _ _ _);[intros[= <-];eauto|discriminate]. Qed.
Lemma YpI {F} g p(s t:state 64 F) : evaluate(If g p panLang.Skip,s)=(None,t) ->
(exists w,eval s g=Some(ValWord w) /\ w<>n2w 0 /\ evaluate(p,s)=(None,t)) \/ t=s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]|xs|nm xs]|];try discriminate.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb];[rewrite evaluate_eqn;intros[= <-];auto|].
intro E;left;exists w;split;[reflexivity|split;[intros ->;pose proof(proj2(bool_decide_spec _) (eq_refl(n2w 0:word 64)));congruence|exact E]].
Qed.
Lemma YklR {F} lhs rhs(s:state 64 F)out :
eval s(Cmp Lower lhs(Panop Mul[Var Local qhat;Var Local rhs]))=Some(ValWord out) ->
out<>n2w 0 -> exists w,Ya s qhat w /\ 0<w2n w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s lhs)as[[[l]|xs|nm xs]|],
(FLOOKUP(locals s)qhat)as[[[q]|qs|nm' qs]|]eqn:Q,
(FLOOKUP(locals s)rhs)as[[[v]|vs|n vs]|];try discriminate.
intros H nz;change(Some(ValWord(if word_cmp Lower l(q*v)%w then n2w 1 else n2w 0))=Some(ValWord out))in H.
cbn[word_cmp]in H;rewrite word_lo_w2n in H;destruct(N.ltb_spec(w2n l) (w2n(q*v)%w));[|injection H as <-;contradiction].
exists q;split;[exact Q|]. destruct(N.eqb_spec(w2n q)0);[|lia].
assert(q=n2w 0)by(apply word_eq_w2n;assumption);subst q;rewrite(proj1(WORD_MULT_CLAUSES v v))in *;change(w2n(n2w 0:word 64))with 0 in *;lia.
Qed.

Lemma YhzG {F} (s:state 64 F)v :
eval s Yd9L=Some(ValWord v) -> v<>n2w 0 -> Ya s aga(n2w 1).
Proof.
cbn[Yd9L eval];destruct(FLOOKUP(locals s)aga)as[[[w]|xs|nm xs]|]eqn:W;try discriminate.
change(Some(ValWord(if word_cmp Equal w(n2w 1)then n2w 1 else n2w 0))=Some(ValWord v) -> v<>n2w 0 -> Ya s aga(n2w 1)).
cbn[word_cmp];destruct(bool_decide(w=n2w 1))eqn:E;[apply bool_decide_spec in E;subst w;auto|intros[= <-]H;contradiction].
Qed.
Lemma YhzF {F} outer lhs rhs ch(s t:state 64 F):
Ya s aga(n2w 1) -> evaluate(Ydhv outer lhs rhs ch,s)=(None,t) ->
Ya1Y t<Ya1Y s.
Proof.
intros active B;unfold Ya1Y;rewrite(proj2(bool_decide_spec _)active).
destruct(Ya3 _ _ _ _ B)as(m & first & rest).
destruct(YcU _ _ _ _ first)as(v & [= <-] & ->).
set(u:=set_var aga(ValWord(n2w 0))s)in *.
assert(off:bool_decide(FLOOKUP(locals u)aga=Some(ValWord(n2w 1)))=false).
{ apply Bool.not_true_is_false;rewrite bool_decide_spec;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|bad];[intros[= H];apply(f_equal(@w2n 64))in H;discriminate|contradiction]. }
destruct(YpI _ _ _ _ rest)as[(v & _ & _ & inner)| ->];[|rewrite off;lia].
destruct(YpI _ _ _ _ inner)as[(v' & cmp & nz & sub)| ->];[|rewrite off;lia].
destruct(YklR _ _ _ _ cmp nz)as(w & W & pos).
assert(W0:Ya s qhat w).
{ unfold Ya,u in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;destruct(decide _)in W;[discriminate|exact W]. }
pose proof(YcMD qhat(Seq(Assign Local(strlit "rhat")ch) (Assign Local aga(Const(n2w 1))))u t w None eq_refl W sub(or_introl eq_refl))as post.
rewrite(YvB _ _ _ _ post),(YvB _ _ _ _ W0),word_sub_w2n;
[change(w2n(n2w 1:word 64))with 1;destruct(bool_decide(FLOOKUP(locals t)aga=Some(ValWord(n2w 1))));lia|apply WORD_LS;change(1<=w2n w);lia].
Qed.

Lemma YiaM {F} outer lhs rhs ch(s t:state 64 F)r :
mapped s -> evaluate(While Yd9L(Ydhv outer lhs rhs ch),s)=(r,t) -> r<>Some TimeOut ->
clock s<=1*Ya1Y s+clock t.
Proof.
intros M E good;eapply(YbiZ _ _(fun st k=>mapped st /\ k=Ya1Y st)1);
[|split;[exact M|reflexivity]|exact E|exact good].
intros st k v res u[Map ->]G nz clk B nt.
pose proof(YhzG _ _ G nz)as active.
assert(cost:@Ysi F(Ydhv outer lhs rhs ch)0).
{ apply(YblU Yc9I Ye8a);reflexivity. }
pose proof(cost(dec_clock st)_ _ Map B nt)as spent.
split;[cbn[clock dec_clock set_clock]in spent;lia|].
assert(pos:0<Ya1Y st)by(unfold Ya1Y;rewrite(proj2(bool_decide_spec _)active);lia).
destruct res as[res|];[destruct res|];try exact pos.
- exfalso;exact(Ya6A(Ydhv outer lhs rhs ch)eq_refl _ _ B).
- exists(Ya1Y u);split;[exact(YhzF _ _ _ _(dec_clock st)_ active B)|split;[exact(YP _ _ _ _ B Map)|reflexivity]].
Qed.

Fixpoint correction_site(p:prog 64) : option(prog 64) :=
match p with
| While(Cmp Equal(Var Local name) (Const w))b =>
if bool_decide(name=aga)then Some p else correction_site b
| While _ b | Dec _ _ _ b | DecCall _ _ _ _ b => correction_site b
| Seq a b | If _ a b => match correction_site a with Some q=>Some q|None=>correction_site b end
| _ => None end.
Definition YbFW := match correction_site(Yh guestFn_divmnu)with
|Some p=>p|None=>panLang.Skip end.
Lemma YfRG {F} (s t:state 64 F)r :
mapped s -> evaluate(YbFW,s)=(r,t) -> r<>Some TimeOut ->
clock s<=1*Ya1Y s+clock t.
Proof.
apply(YiaM
(Cmp Lower(Var Local(strlit "rhat")) (Const(n2w 4294967296)))
(Op Or[panLang.Shift ast.Lsl(Var Local(strlit "rhat")) (Const(n2w 32));Var Local(strlit "ujn2")])
(strlit "vsec") (Op Add[Var Local(strlit "rhat");Var Local(strlit "vtop")])).
Qed.
End QbN.

Module Qfx.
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
Import Q51 Q8D Qaix QbN.
Definition Yhp := strlit "mode".
Definition YbF := strlit "top".
Definition go_key := strlit "go".
Lemma branch_guard {F} (s:state 64 F)k w v :
Ya s k w -> eval s(Cmp Equal(Var Local k) (Const v)) =
Some(ValWord(if bool_decide(w=v)then n2w 1 else n2w 0)).
Proof. intros H;cbn[eval];rewrite H;reflexivity. Qed.
Lemma Yn1 {F} g p q(s:state 64 F) :
eval s g=Some(ValWord(n2w 0)) -> evaluate(If g p q,s)=evaluate(q,s).
Proof. intros G;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;reflexivity. Qed.
Lemma Yrz {F} g p q(s:state 64 F) :
eval s g=Some(ValWord(n2w 1)) -> evaluate(If g p q,s)=evaluate(p,s).
Proof. intros G;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;reflexivity. Qed.
Lemma Ybei {F} (s:state 64 F) :
Ya s Yhp(n2w 0) -> Ya s YbF(n2w 0) ->
evaluate(snd YmS,s)=evaluate(Assign Local go_key(Const(n2w 0)),s).
Proof.
intros M T;cbv[YmS snd Yh guestFn__decode_witness_node_body body].
etransitivity;[apply Yn1;rewrite(branch_guard _ _ _ _ M);reflexivity|].
etransitivity;[apply Yn1;rewrite(branch_guard _ _ _ _ M);reflexivity|].
apply Yrz;rewrite(branch_guard _ _ _ _ T);reflexivity.
Qed.
Lemma YcCu {F} (s:state 64 F) : Ya s go_key(n2w 0) ->
evaluate(witness_scan,s)=(None,s).
Proof.
intros H;unfold witness_scan;rewrite evaluate_eqn;cbn[evaluate_body].
change(eval s(fst YmS))with(eval s(Cmp NotEqual(Var Local go_key) (Const(n2w 0)))).
cbn[eval];rewrite H;reflexivity.
Qed.
End Qfx.

Module QaBQ.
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
Import Q8D Q51 QZ QaF QaJ Qfx QbN.
Definition YaYt : exp 64 := RField 1(Var Local(strlit "d")).
Definition Ybs9 := match snd YmS with
| If _(DecCall _ _ _ _(If _ _ p))_=>p|_=>panLang.Skip end.
Lemma YgiL {F} (s t:state 64 F)addr rhs q top lo hi fs f :
eval s addr=Some(ValWord q) -> eval s rhs=Some(ValWord top) -> q<>n2w 0 ->
w2n q+88<=lo -> lo<=hi -> hi<=dimword 64 ->
YLn(memory s)q f -> witness_chain(memory s)lo hi top fs ->
evaluate(Store addr rhs,s)=(None,t) -> witness_chain(memory t) (w2n q)hi q(f::fs).
Proof.
intros A V nz before valid bound fields chain E.
destruct(YbE _ _ _ _ _ _ A V E)as(_ & link & other).
assert(sep:forall i,0<i<88 -> (q+n2w i)%w<>q).
{ intros i range eq;apply(f_equal w2n)in eq;rewrite Yq in eq by lia;lia. }
cbn[witness_chain];split;[exact nz|split;[lia|split;[lia|split]]].
- destruct f;cbn[YLn]in *;rewrite other by(apply sep;lia);[exact fields|].
rewrite(other(q+n2w 32)%w)by(apply sep;lia);exact fields.
- exists top;split;[exact link|];apply(YIZ fs(memory s) (memory t)lo);try assumption.
intros a range;apply other;intros ->;lia.
Qed.
Definition YaNY f : word 64 := match f with ExtensionFrame=>n2w 1|BranchFrame _=>n2w 0 end.
Lemma Yc8z {F} (s t:state 64 F)q f : Ya s YbF q -> YLn(memory s)q f ->
evaluate(If(Cmp Equal(panLang.Load One(increment YbF(n2w 8))) (Const(n2w 1)))
(Assign Local(strlit "slot") (Const(n2w 1))) (Assign Local(strlit "slot") (Const(n2w 0))),s)=(None,t) ->
t=set_var(strlit "slot") (ValWord(YaNY f))s.
Proof.
intros W K E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
change(eval s(increment YbF(n2w 8)))with(eval s(increment YbF(n2w 8)))in E.
rewrite(Ybc _ _ _ _ W)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec(pred_set.IN(q+n2w 8)%w(memaddrs s)));[|discriminate E].
destruct f;cbn[YLn]in K;[rewrite K in E|destruct K as(_ & kind & _);rewrite kind in E].
change(evaluate(Assign Local(strlit "slot") (Const(n2w 1)),s)=(None,t))in E.
2:change(evaluate(Assign Local(strlit "slot") (Const(n2w 0)),s)=(None,t))in E.
all:
destruct(YcU _ _ _ _ E)as(v & [= <-] & ->);reflexivity.
Qed.

Theorem Ybge {F} (s t:state 64 F)tag q top floor lo hi fs f :
FLOOKUP(locals s) (strlit "d")=Some(panSem.RStruct[tag;ValWord q]) ->
Ya s YbF top -> q<>n2w 0 -> floor<=w2n q -> w2n q+88<=lo -> lo<=hi -> hi<=dimword 64 ->
YLn(memory s)q f -> witness_chain(memory s)lo hi top fs ->
evaluate(Ybs9,s)=(None,t) ->
witness_chain(memory t) (w2n q)hi q(f::fs) /\
Ya t YbF q /\ Ya t Yhp(n2w 2) /\ Ya t(strlit "slot") (YaNY f) /\
globals t=globals s /\ Ynk(w2n q-floor) (f::fs)2 < Ynk(lo-floor)fs 1.
Proof.
intros D T nz floor_le before valid limit fields chain E.
destruct(Ya3 _ _ _ _ E)as(u & link & U);destruct(Ya3 _ _ _ _ U)as(v & top_set & V);
destruct(Ya3 _ _ _ _ V)as(z & choose & mode_set).
assert(A:eval s(Op Add[YaYt;Const(n2w 0)])=Some(ValWord q)).
{ cbn[YaYt eval extra.OPT_MMAP];rewrite D;change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(YgiL s u _(Var Local YbF)q top lo hi fs f A T nz before valid limit fields chain link)as extended.
destruct(Ybi _ _ _ _ link)as(L & G).
destruct(YcU _ _ _ _ top_set)as(p & P & ->).
cbn[eval]in P;rewrite L,D in P;injection P as <-.
set(entry:=set_var _ _ u)in choose.
assert(new_top:Ya entry YbF q)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(new_fields:YLn(memory entry)q f)by exact(proj1(proj2(proj2(proj2 extended)))).
pose proof(Yc8z entry z q f new_top new_fields choose)as ->.
destruct(YcU _ _ _ _ mode_set)as(v & [= <-] & ->).
split;[exact extended|];unfold Ya,entry,Yhp,YbF;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;repeat split;try reflexivity;try exact G;apply YinF;assumption.
Qed.
End QaBQ.

Module Qa7.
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
Import Q8D Q51 QaF QaJ Qat QZ.
Fixpoint allocation_tail(key:decname) (p:prog 64) : option(prog 64) :=
match p with
| DecCall dst _ fn _ tail=>if bool_decide(dst=key /\ fn=strlit "scratch_alloc")then Some tail else allocation_tail key tail
| Dec _ _ _ q=>allocation_tail key q
| Seq a b|If _ a b=>match allocation_tail key a with Some q=>Some q|None=>allocation_tail key b end
| _=>None end.
Definition Y3p key := match allocation_tail key(Yh guestFn__decode_step)with Some p=>p|None=>panLang.Skip end.
Definition YavD := list(N*word 64).
Fixpoint store_trace {F} (s:state 64 F)base result(writes:YavD) (p:prog 64) : Prop :=
match writes,p with
| [],panLang.Return e=>forall u:state 64 F,locals u=locals s -> eval u e=Some result
| (i,w)::rest,Seq(Store a e)tail=>
(forall u:state 64 F,locals u=locals s -> eval u a=Some(ValWord(base+n2w i)%w) /\ eval u e=Some(ValWord w)) /\
store_trace s base result rest tail
| _,_=>False end.
Fixpoint written_value base(writes:YavD) (a:word 64) (old:word_lab 64) :=
match writes with
| []=>old
| (i,w)::rest=>written_value base rest a(if decide(a=(base+n2w i)%w)then panSem.Word w else old)
end.
Lemma Yah4 {F} (orig s t:state 64 F)base result writes p v :
locals s=locals orig -> store_trace orig base result writes p ->
evaluate(p,s)=(Some(panSem.Return v),t) ->
v=result /\ globals t=globals s /\ forall a,memory t a=written_value base writes a(memory s a).
Proof.
revert p s;induction writes as[|[i w]rest IH];intros p s L;destruct p;cbn[store_trace];try contradiction.
- intros V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(V _ L)in E;destruct(_<=?_)in E;[injection E as <- <-;auto|discriminate].
- destruct p1;try contradiction;intros[values trace]E;destruct(values _ L)as[addr value].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Store _ _))in E;cbn[evaluate_body]in E;rewrite addr,value in E.
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec(pred_set.IN(base+n2w i)%w(memaddrs s)));[|discriminate].
destruct(IH p2(set_memory(combin.UPDATE(base+n2w i)%w(panSem.Word w) (memory s))s)L trace E)as(-> & G & M);split;[reflexivity|split;[exact G|]].
intro a;rewrite(M a);cbn[written_value set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _), (decide _);congruence.
Qed.
Lemma Ydg(base:word 64)x y : x<dimword 64 -> y<dimword 64 ->
(base+n2w x)%w=(base+n2w y)%w <-> x=y.
Proof.
intros X Y;split;[intro E|intros ->;reflexivity].
assert(n2w x=n2w y:>word 64)by(replace(n2w x:word 64)with((base+n2w x)-base)%w by stack_removeProof.wring;
rewrite E;stack_removeProof.wring).
apply(f_equal w2n)in H;rewrite !w2n_n2w,!N.mod_small in H by assumption;exact H.
Qed.
Fixpoint offset_value(writes:YavD)i(old:word_lab 64) :=
match writes with[]=>old | (j,w)::rest=>offset_value rest i(if i=?j then panSem.Word w else old)end.
Lemma YSp writes base i old : i<dimword 64 -> List.Forall(fun x:N*word 64=>fst x<dimword 64)writes ->
written_value base writes(base+n2w i)%w old=offset_value writes i old.
Proof.
intros I H;revert old;induction H as[|[j w]rest J R IH];intros old;[reflexivity|].
cbn[written_value offset_value];rewrite IH;destruct(decide _)as[eq|ne],(N.eqb_spec i j);try reflexivity.
- apply Ydg in eq;assumption || contradiction.
- subst;contradiction.
Qed.

Definition Yvq(q:word 64) : panSem.v 64 := panSem.RStruct[ValWord(n2w 1);ValWord q].
Definition YcJP br arr p n : YavD := [(8,n2w 2);(16,br);(24,arr);(32,n2w 0);(40,n2w 0);(48,p);(56,n)].
Definition YbeC arr p n np nl : YavD := [(8,n2w 1);(24,arr);(48,p);(56,n);(64,np);(72,nl)].
Ltac trace_field :=
intros u L;cbn[eval extra.OPT_MMAP];rewrite L;
repeat match goal with H:FLOOKUP _ _=Some _ |- context[FLOOKUP ?ls ?k]=>progress rewrite H end;
try split;reflexivity.
Lemma YcJO {F} (s:state 64 F)q br arr p n :
Ya s(strlit "rec2")q -> Ya s(strlit "br")br -> Ya s(strlit "arr")arr ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
store_trace s q(Yvq q) (YcJP br arr p n) (Y3p(strlit "rec2")).
Proof.
unfold Ya;intros Q B A P Narg;
cbv[Y3p allocation_tail Yh guestFn__decode_step body YcJP store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.
Lemma Ybru {F} (s:state 64 F)q arr p n np nl flag :
Ya s(strlit "rec")q -> Ya s(strlit "arr")arr -> Ya s(strlit "p")p ->
Ya s(strlit "n")n -> FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->
store_trace s q(Yvq q) (YbeC arr p n np nl) (Y3p(strlit "rec")).
Proof.
unfold Ya;intros Q A P Narg CN;
cbv[Y3p allocation_tail Yh guestFn__decode_step body YbeC store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.

Lemma Yhsx ws q a old :
List.Forall(fun x:N*word 64=>fst x<88)ws -> w2n q+88<=dimword 64 -> YwE q 88 a ->
written_value q ws a old=old.
Proof.
intros fields room O;revert old;induction fields as[|[i w]rest bound next IH];intros old;[reflexivity|].
cbn[written_value];rewrite IH;destruct(decide _)as[->|];[|reflexivity].
unfold YwE in O;cbn[fst]in bound;rewrite Yq in O by lia;lia.
Qed.
Definition Yb8m {F} (s t:state 64 F)q value f :=
value=Yvq q /\ globals t=globals s /\ YLn(memory t)q f /\
forall a,YwE q 88 a -> memory t a=memory s a.
Lemma Yhiz {F} (s t:state 64 F)q value f ws program :
store_trace s q(Yvq q)ws program -> List.Forall(fun x:N*word 64=>fst x<88)ws ->
(forall old,offset_value ws 8 old=panSem.Word(match f with ExtensionFrame=>n2w 1|BranchFrame _=>n2w 2 end)) ->
(match f with ExtensionFrame=>True|BranchFrame i=>i<16 /\ forall old,offset_value ws 32 old=panSem.Word(n2w i)end) ->
w2n q+88<=dimword 64 -> evaluate(program,s)=(Some(panSem.Return value),t) -> Yb8m s t q value f.
Proof.
intros trace small kind index room E;destruct(Yah4 _ _ _ _ _ _ _ _ eq_refl trace E)as(-> & G & M).
assert(fit:List.Forall(fun x:N*word 64=>fst x<dimword 64)ws).
{ eapply List.Forall_impl;[|exact small];intros x H;exact(N.lt_trans(fst x)88(dimword 64)H ltac:(vm_compute;reflexivity)). }
assert(K:memory t(q+n2w 8)%w=panSem.Word(match f with ExtensionFrame=>n2w 1|BranchFrame _=>n2w 2 end)).
{ rewrite M,YSp;[apply kind|vm_compute;reflexivity|exact fit]. }
split;[reflexivity|split;[exact G|split]].
- destruct f;[exact K|];destruct index as[bound index];split;[exact bound|split;[exact K|]].
rewrite M,YSp;[apply index|vm_compute;reflexivity|exact fit].
- intros a O;rewrite M;apply Yhsx;assumption.
Qed.
Theorem Yb1h {F} (s t:state 64 F)q br arr p n v :
Ya s(strlit "rec2")q -> Ya s(strlit "br")br -> Ya s(strlit "arr")arr ->
Ya s(strlit "p")p -> Ya s(strlit "n")n -> w2n q+88<=dimword 64 ->
evaluate(Y3p(strlit "rec2"),s)=(Some(panSem.Return v),t) -> Yb8m s t q v(BranchFrame 0).
Proof.
intros Q B A P Narg;apply(Yhiz _ _ _ _ _ _ _(YcJO _ _ _ _ _ _ Q B A P Narg));
[repeat constructor|reflexivity|split;[vm_compute;reflexivity|reflexivity]].
Qed.
Theorem Yb1l {F} (s t:state 64 F)q arr p n np nl flag v :
Ya s(strlit "rec")q -> Ya s(strlit "arr")arr -> Ya s(strlit "p")p ->
Ya s(strlit "n")n -> FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->
w2n q+88<=dimword 64 -> evaluate(Y3p(strlit "rec"),s)=(Some(panSem.Return v),t) -> Yb8m s t q v ExtensionFrame.
Proof.
intros Q A P Narg CN;apply(Yhiz _ _ _ _ _ _ _(Ybru _ _ _ _ _ _ _ _ Q A P Narg CN));
[repeat constructor|reflexivity|exact Logic.I].
Qed.
End Qa7.

Module Quu.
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
Definition YcBJ :=
match Yh guestFn_rlp_list_to_slices with
| DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _(DecCall _ _ _ _ p))_))))=>p
| _=>panLang.Skip end.
Definition Yom(arr i:word 64) := Ygh arr i 16.
Definition descriptor {F} (s:state 64 F)arr i start len :=
memory s(Yom arr i)=panSem.Word start /\ memory s(Yom arr i+n2w 8)%w=panSem.Word len.
Lemma Ye8M {F} (s t:state 64 F)arr i p off len :
Ya s(strlit "arr")arr -> Ya s(strlit "i")i ->
Ya s(strlit "p")p -> Ya s(strlit "off")off -> Ya s(strlit "total")len ->
evaluate(YcBJ,s)=(None,t) ->
descriptor t arr i(p+off)%w len /\
Ya t(strlit "off") (off+len)%w /\ Ya t(strlit "i") (i+n2w 1)%w /\ globals t=globals s /\
forall a,a<>Yom arr i -> a<>(Yom arr i+n2w 8)%w -> memory t a=memory s a.
Proof.
intros Arr I P O Len E.
destruct(Ya3 _ _ _ _ E)as(u & W1 & Next).
destruct(Ya3 _ _ _ _ Next)as(z & W2 & Tail).
destruct(Ya3 _ _ _ _ Tail)as(v & Off & Inc).
destruct(Ybi _ _ _ _ W1)as(Lu & Gu).
destruct(Ybi _ _ _ _ W2)as(Lz & Gz).
pose proof(Yud _ _ _ _ _ 16 Arr I)as Addr.
pose proof(Ybip _ _ _ _ _ P O)as Src.
destruct(YbE _ _ _ _ _ _ Addr Src W1)as(_ & First & Other1).
assert(Addr8:eval u(Op Add[Var Local(strlit "arr");Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)])=Some(ValWord(Yom arr i+n2w 8)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Lu,Arr,I;unfold Yom,Ygh.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
assert(T:Ya u(strlit "total")len)by(unfold Ya;rewrite Lu;exact Len).
destruct(YbE _ _ _(Var Local(strlit "total"))_ _ Addr8 T W2)as(_ & Second & Other2).
assert(Oz:Ya z(strlit "off")off)by(unfold Ya;rewrite Lz,Lu;exact O).
assert(Tz:Ya z(strlit "total")len)by(unfold Ya;rewrite Lz;exact T).
destruct(YcU _ _ _ _ Off)as(val & Eval & ->);rewrite(Ybip _ _ _ _ _ Oz Tz)in Eval;injection Eval as <-.
assert(Iv:Ya(set_var(strlit "off") (ValWord(off+len)%w)z) (strlit "i")i).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lu;exact I. }
destruct(YcU _ _ _ _ Inc)as(val & Eval & ->);change(eval(set_var(strlit "off") (ValWord(off+len)%w)z) (increment(strlit "i") (n2w 1))=Some val)in Eval;rewrite(Ybc _ _ _(n2w 1)Iv)in Eval;injection Eval as <-.
assert(distinct:Yom arr i<>(Yom arr i+n2w 8)%w).
{ intro H;assert(bad:0=8)by(apply(proj1(Ydg(Yom arr i)0 8 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)));rewrite(proj1 WORD_ADD_0);exact H);discriminate. }
unfold descriptor,Ya;cbn[set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try exact Second;try congruence.
- rewrite Other2 by exact distinct;exact First.
- intros a D1 D2;rewrite Other2,Other1 by assumption;reflexivity.
Qed.

Definition YuW {F} (s:state 64 F)arr(count lo hi:N) :=
forall j,j<count -> exists p n,descriptor s arr(n2w j)p n /\
lo<=w2n p /\ 0<w2n n /\ w2n p+w2n n<=hi.

Lemma Yzr arr j k :
Yom arr(n2w j)=(arr+n2w(j*16))%w /\
(Yom arr(n2w j)+n2w k)%w=(arr+n2w(j*16+k))%w.
Proof.
unfold Yom,Ygh;rewrite word_mul_n2w;split;[reflexivity|].
rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
Qed.

Theorem YiHe {F} (s t:state 64 F)arr i p off len lo hi :
YuW s arr i lo hi ->
(i+1)*16<=dimword 64 -> hi<dimword 64 -> lo<=w2n p -> 0<w2n len ->
w2n p+w2n off+w2n len<=hi ->
Ya s(strlit "arr")arr -> Ya s(strlit "i") (n2w i) ->
Ya s(strlit "p")p -> Ya s(strlit "off")off -> Ya s(strlit "total")len ->
evaluate(YcBJ,s)=(None,t) -> YuW t arr(i+1)lo hi.
Proof.
intros prefix capacity cap low nz upper A I P O L E.
destruct(Ye8M _ _ _ _ _ _ _ A I P O L E)as(written & _ & _ & _ & untouched).
intros j lt;destruct(N.eq_dec j i)as[->|ne].
- exists(p+off)%w,len;split;[exact written|];unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia.
- destruct(prefix j ltac:(lia))as(src & size & [addr length] & bounds).
exists src,size;split;[|exact bounds];unfold descriptor.
split;rewrite untouched;try assumption;
rewrite ?(proj2(Yzr arr j 8)),?(proj2(Yzr arr i 8)),
?(proj1(Yzr arr j 8)),?(proj1(Yzr arr i 8));
intro EQ;apply Ydg in EQ;lia.
Qed.
End Quu.

Module Q0L.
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
Definition Yaph :=
match Yh guestFn_rlp_list_to_slices with
| DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p
| _=>panLang.Skip end.

Lemma Yd3l : FLOOKUP Yi(strlit "rlp_item_total_unchecked")=
Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate YcBJ.
Lemma Yhlq {F} : @Y8A F(strlit "rlp_item_total_unchecked").
Proof. eapply(YaxJ Yc6R);[exact Yd3l|apply Yc6S|vm_compute;reflexivity]. Qed.

Definition Yb70 {F} (s:state 64 F)addr len :=
forall pc ls rt v z,lookup_code Yi(strlit "rlp_item_total_unchecked") [ValWord addr]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) -> v=ValWord len.

Theorem YldE {F} (s t:state 64 F)arr i p off len lo hi :
code s=Yi -> Yb70 s(p+off)%w len ->
YuW s arr i lo hi -> (i+1)*16<=dimword 64 ->
hi<dimword 64 -> lo<=w2n p -> 0<w2n len -> w2n p+w2n off+w2n len<=hi ->
Ya s(strlit "arr")arr -> Ya s(strlit "i") (n2w i) ->
Ya s(strlit "p")p -> Ya s(strlit "off")off ->
evaluate(Yaph,s)=(None,t) ->
YuW t arr(i+1)lo hi /\ Ya t(strlit "off") (off+len)%w /\
Ya t(strlit "i") (n2w i+n2w 1)%w /\ globals t=globals s /\
(forall a,a<>Yom arr(n2w i) -> a<>(Yom arr(n2w i)+n2w 8)%w -> memory t a=memory s a).
Proof.
intros C Read Prefix Capacity Cap Base Positive End A I P O E.
change(evaluate(DecCall(strlit "total")One(strlit "rlp_item_total_unchecked")
[Op Add[Var Local(strlit "p");Var Local(strlit "off")]]YcBJ,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(Ybip _ _ _ _ _ P O),C in E;cbn[OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try discriminate E.
match type of B with context[panSem.Return ?v]=>pose proof(Yhlq _ _ _ _ L(set_locals ls(dec_clock s))z _ C B)as MG;
rewrite(Read _ _ _ _ _ L B)in E end.
destruct(_ && _)%bool;[|discriminate].
match type of E with context[evaluate(YcBJ,?u)]=>set(entry:=u)in * end.
destruct(evaluate(YcBJ,entry))as[r u]eqn:W;injection E as -> <-.
unfold Yx in MG;injection MG as Mem Glob.
assert(M:memory entry=memory s)by exact Mem.
assert(G:globals entry=globals s)by exact Glob.
assert(AE:Ya entry(strlit "arr")arr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(IE:Ya entry(strlit "i") (n2w i))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(PE:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
assert(OE:Ya entry(strlit "off")off)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(TE:Ya entry(strlit "total")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Prev:YuW entry arr i lo hi)by(unfold YuW,descriptor in *;rewrite M;exact Prefix).
pose proof(YiHe _ _ _ _ _ _ _ _ _ Prev Capacity Cap Base Positive End AE IE PE OE TE W)as Next.
destruct(Ye8M _ _ _ _ _ _ _ AE IE PE OE TE W)as(_ & Off & Index & Globals & Other).
split;[exact Next|];unfold Ya;cbn[set_locals locals globals];repeat split;try congruence.
3: { intros a D1 D2;change(memory u a=memory s a);rewrite Other by assumption;rewrite M;reflexivity. }
all: destruct(FLOOKUP(locals s) (strlit "total"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_NEQ by discriminate];assumption.
Qed.
End Q0L.

Module Qauh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qu8 Qa2E QaUW QaOr QaaY.
Open Scope N_scope.
Import QnN.
Lemma Yh0M {F} (s:state 64 F)f args(fall:state 64 F->Prop)ret :
(forall u:state 64 F,code u=code s -> fall(set_locals(locals s)u)) ->
checks s(Call(Some(None,None))f args)fall ret.
Proof.
intros H r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;exact Logic.I].
destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- <-;exact Logic.I].
destruct(clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z]eqn:B;[destruct res|];try(injection E as <- <-;exact Logic.I).
destruct(negb _);[injection E as <- <-;exact Logic.I|injection E as <- <-;apply H;exact(evaluate_code_invariant _ _ _ _ B)].
Qed.
Definition item_slice(start rem:word 64) (v:panSem.v 64) := exists h n flag,
v=panSem.RStruct[ValWord flag;ValWord(start+h)%w;ValWord n;ValWord(h+n)%w] /\ YN3 rem h n /\ (flag=n2w 0 \/ 0<w2n h).
Lemma Ygdq {F} (s:state 64 F)start rem :
code s=Yi -> Ya s(strlit "p")start -> Ya s(strlit "len")rem ->
checks s(Yh guestFn_rlp_item) (fun _=>False) (item_slice start rem).
Proof.
intros C Src Len;unfold Yh;cbn[guestFn_rlp_item body].
Ltac item_descend :=
cbv beta;lazymatch goal with
| |- checks _(Seq _ _)_ _=>apply Yaqu;item_descend
| |- checks _(If _ _ _)_ _=>apply YaMW;[intros ? ? ?|intro];item_descend
| |- checks _(Dec _ _ _ _)_ _=>apply YauU;intros ? ?;item_descend
| |- checks _(DecCall _ _ _ _ _)_ _=>apply YdmN;intros ? ? ?;item_descend
| |- checks _(Call _ _ _)_ _=>first[apply YbD7;cbn[set_var set_locals code]in *;congruence|apply Yh0M;intros ? ?;item_descend]
| |- checks _ panLang.Skip _ _=>apply YaMY;item_descend
| |- checks _(panLang.Return _)_ _=>apply YaMX;intros result Val
end.
item_descend.
all: assert(Nonzero:rem<>n2w 0)by(exact(YfEP s(Var Local(strlit "len"))rem Len H)).
all: repeat match goal with
| G:eval _(Cmp Lower(Op Sub _) (Var Local _))=Some(ValWord(n2w 0)) |- _ =>
let x:=fresh "available" in let y:=fresh "size" in let X:=fresh "Avail" in let Y:=fresh "Size" in let B:=fresh "Bound" in
destruct(YMW _ _ _ G)as(x & y & X & Y & B);clear G
end.
all: unfold Ya in Len,Src.
Ltac item_evals Len Src E := cbn[eval extra.OPT_MMAP set_var set_locals locals]in E;repeat rewrite FLOOKUP_UPDATE in E;repeat match type of E with context[decide(?x = ?y)]=>destruct(decide(x=y))in E;try congruence end;try rewrite Len in E;try rewrite Src in E;cbn[OPTION_BIND]in E.
all: repeat match goal with G:eval _(Var Local _) = Some(ValWord _) |- _=>item_evals Len Src G end.
all: repeat match goal with G:Some ?v=Some(ValWord ?w) |- _=>is_var v;injection G as -> end.
all: repeat match goal with G:eval _(Op Sub _) = Some(ValWord _) |- _=>item_evals Len Src G end.
all: item_evals Len Src Val.
all: repeat match goal with
| G:_=Some(ValWord ?available) |- _=>is_var available;
first[change(Some(ValWord(rem-n2w 1)%w)=Some(ValWord available))in G;injection G as <-
|match goal with D:w2n ?width<=_ |- _=>change(Some(ValWord(rem-n2w 1-width)%w)=Some(ValWord available))in G;injection G as <- end]
end.
all: cbn[OPTION_BIND]in Val.
all: injection Val as <-.
all: unfold item_slice.
all: cbn[OPTION_BIND];repeat rewrite(proj1 WORD_ADD_0).
all: match goal with
| |- exists _ _ _,RStruct[_;ValWord ?ptr;_;_]=_ /\ _ =>
is_var ptr;exists(n2w 0),(n2w 1),(n2w 0);split;[rewrite(proj1 WORD_ADD_0);reflexivity|split;[apply YdXt;assumption|left;reflexivity]]
| |- exists _ _ _,RStruct[ValWord ?flag;ValWord(?ptr + (n2w 1+?width))%w;ValWord ?size;_]=_ /\ _ =>
exists(n2w 1+width)%w,size,flag;split;[rewrite(WORD_ADD_ASSOC(n2w 1)width size);reflexivity|split;[apply YeHb;assumption|right;apply(YghS rem width);assumption]]
| |- exists _ _ _,RStruct[ValWord ?flag;_;ValWord ?size;_]=_ /\ _ =>
exists(n2w 1),size,flag;split;[reflexivity|split;[apply Yg6T;assumption|right;reflexivity]]
end.
Qed.

Lemma item_lookup : FLOOKUP Yi(strlit "rlp_item")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Ycok {F} start rem pc ls sh(s u:state 64 F)value :
QQ.mapped s ->
lookup_code Yi(strlit "rlp_item") [ValWord start;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> item_slice start rem value.
Proof.
intros M L E;unfold lookup_code in L;rewrite item_lookup in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate(_,?t)=_=>set(entry:=t)in * end.
refine(Ygdq entry start rem(proj1 M)_ _ _ _ E);
unfold entry;
unfold Ya;cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YcUV start rem v ceiling :
item_slice start rem v -> w2n start+w2n rem<=ceiling -> ceiling<dimword 64 ->
exists flag addr size total,
v=RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total] /\
w2n start<=w2n addr /\ w2n addr+w2n size=w2n start+w2n total /\
0<w2n total /\ w2n total<=w2n rem /\ w2n addr+w2n size<=ceiling.
Proof.
intros(h & n & flag & -> & [Pos Fits] & Tag)End Limit.
exists flag,(start+h)%w,n,(h+n)%w;split;[reflexivity|].
unfold word_add;repeat rewrite w2n_n2w;repeat rewrite N.mod_small by lia;lia.
Qed.
End Qauh.

Module QaCw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qu8 Qa2E QaUW QaOr QaaY.
Open Scope N_scope.
Import QnN.
Import Qauh QQ.
Local Opaque Yi.

Lemma YfCP {F} (s:state 64 F)name sh f args p(fall:state 64 F->Prop)ret :
(forall vs q ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(q,(ls,rt)) ->
evaluate(q,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
checks(set_var name v(set_locals(locals s)z))p
(fun t=>fall(set_locals(res_var(locals t) (name,FLOOKUP(locals s)name))t))ret) ->
checks s(DecCall name sh f args p)fall ret.
Proof.
intros P r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact Logic.I].
destruct(lookup_code _ _ _)as[[q[ls rt]]|]eqn:L;[|injection E as <- <-;exact Logic.I].
destruct(clock s=?0);[injection E as <- <-;exact Logic.I|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,_))as[[res|]z]eqn:B;[destruct res|];try solve[injection E as <- <-;exact Logic.I].
destruct(_ && _)%bool;[|injection E as <- <-;exact Logic.I].
destruct(evaluate(p,_))as[o u]eqn:U;injection E as <- <-.
specialize(P _ _ _ _ _ _ eq_refl L B _ _ U);destruct o;exact P.
Qed.

Definition YcRC(start rem:word 64) (v:panSem.v 64) :=
exists h n flag,v=RStruct[ValWord flag;ValWord(start+h)%w;ValWord n;ValWord rem] /\
YN3 rem h n /\ (h+n)%w=rem /\ (flag=n2w 0 \/ 0<w2n h).

Lemma YiTI {F} (s:state 64 F)start rem :
mapped s -> Ya s(strlit "p")start -> Ya s(strlit "len")rem ->
checks s(Yh guestFn_rlp_decode_fully) (fun _=>False) (YcRC start rem).
Proof.
intros M P L. unfold Yh;cbn[guestFn_rlp_decode_fully body].
apply YfCP;intros vs pc ls rt v z A K B.
cbn[extra.OPT_MMAP]in A;change(eval s(Var Local(strlit "p"))=Some(ValWord start))in P;
change(eval s(Var Local(strlit "len"))=Some(ValWord rem))in L.
rewrite P,L in A;injection A as <-.
rewrite(proj1 M)in K.
destruct(Ycok start rem pc ls rt(dec_clock s)z v M K B)as(h & n & flag & -> & Fits & Tag).
apply Yaqu,YaMW.
- intros;apply YbD7;exact(eq_trans(evaluate_code_invariant _ _ _ _ B) (proj1 M)).
- intro G;apply YaMY,YaMX;intros result R.
cbn[eval set_var set_locals locals]in R,G;repeat rewrite FLOOKUP_UPDATE in R,G.
cbn[OPTION_BIND]in R,G;injection R as <-.
unfold Ya in *;cbn[eval]in L;repeat match type of G with context[decide(?x = ?y)]=>destruct(decide(x=y))in G;try congruence end;try rewrite L in G.
cbn[OPTION_BIND word_cmp]in G.
rewrite FLOOKUP_UPDATE in G;destruct(decide(strlit "it"=strlit "len"));[discriminate|].
rewrite L in G;change(Some(ValWord(if negb(bool_decide((h+n)%w=rem))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
destruct(bool_decide((h+n)%w=rem))eqn:D;[|discriminate].
apply bool_decide_spec in D;exists h,n,flag;rewrite D;auto.
Qed.
Lemma full_lookup : FLOOKUP Yi(strlit "rlp_decode_fully")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_decode_fully,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YcSc {F} start rem pc ls sh(s u:state 64 F)value :
QQ.mapped s ->
lookup_code Yi(strlit "rlp_decode_fully") [ValWord start;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> YcRC start rem value.
Proof.
intros M L E;unfold lookup_code in L;rewrite full_lookup in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate(_,?t)=_=>set(entry:=t)in * end.
refine(YiTI entry start rem M _ _ _ _ E);
unfold entry;
unfold Ya;cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YcRD start rem v :
YcRC start rem v -> w2n start+w2n rem<dimword 64 ->
exists flag addr size,
v=RStruct[ValWord flag;ValWord addr;ValWord size;ValWord rem] /\
w2n start<=w2n addr /\ w2n addr+w2n size=w2n start+w2n rem.
Proof.
intros(h & n & flag & -> & [Pos Fits] & Eq & Tag)End.
assert(Exact:w2n h+w2n n=w2n rem).
{ rewrite <-Eq;unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity. }
exists flag,(start+h)%w,n;split;[reflexivity|].
unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.
End QaCw.

Module QaYp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qu8 Qa2E QaUW QaOr QaaY.
Open Scope N_scope.
Import QnN.
Import Q0L QaCw Qauh.


Definition Ybk4(b:word 64) : option(word 64) :=
if word_cmp Lower b(n2w 128)then Some(n2w 1)
else if word_cmp NotLower(n2w 183)b then Some(n2w 1+(b-n2w 128))%w
else if word_cmp NotLower(n2w 191)b then None
else if word_cmp NotLower(n2w 247)b then Some(n2w 1+(b-n2w 192))%w
else None.

Ltac walk_short :=
cbv beta;lazymatch goal with
| |- checks _(Seq _ _)_ _=>apply Yaqu;walk_short
| |- checks _(If _ _ _)_ _=>apply YaMW;[intros ? ? ?|intro];walk_short
| |- checks _(Dec _ _ _ _)_ _=>apply YauU;intros ? ?;walk_short
| |- checks _(DecCall _ _ _ _ _)_ _=>apply YdmN;intros ? ? ?;walk_short
| |- checks _(Call _ _ _)_ _=>apply YbD7;cbn[set_var set_locals code]in *;congruence
| |- checks _ panLang.Skip _ _=>apply YaMY;walk_short
| |- checks _(panLang.Return _)_ _=>apply YaMX;intros result Val
end.
Ltac short_guards B :=
repeat match goal with
| G:eval _(LoadByte(Var Local(strlit "p")))=Some ?v |- _=>is_var v;rewrite B in G;injection G as <-
end;
repeat match goal with
| G:eval _(Cmp _(Var Local(strlit "b")) (Const _))=_ |- _=>cbn[eval set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;cbn[OPTION_BIND ValWord]in G;destruct(decide(strlit "b"=strlit "b"))in G;[|contradiction];cbn[ValWord]in G
| G:eval _(Cmp _(Const _) (Var Local(strlit "b"))) =_ |- _=>cbn[eval set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;cbn[OPTION_BIND ValWord]in G;destruct(decide(strlit "b"=strlit "b"))in G;[|contradiction];cbn[ValWord]in G
end.
Ltac classify_short S :=
unfold Ybk4 in S;
repeat match type of S with context[if ?c then _ else _]=>destruct c eqn:? in *;cbn[OPTION_BIND]in *;try discriminate S end;
try congruence.
Lemma YlFf {F} (s:state 64 F)b len :
eval s(LoadByte(Var Local(strlit "p")))=Some(ValWord b) -> Ybk4 b=Some len ->
checks s(Yh guestFn_rlp_item_total_unchecked) (fun _=>False) (fun v=>v=ValWord len).
Proof.
intros B S;unfold Yh;cbn[guestFn_rlp_item_total_unchecked body];walk_short.
all: short_guards B.
all: classify_short S.
all: injection S as <-;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Val;try rewrite FLOOKUP_UPDATE in Val;try(destruct(decide(strlit "b"=strlit "b"))in Val;[|contradiction]);cbn[OPTION_BIND ValWord]in Val;try congruence.
all: repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y) |- _=>first[discriminate G|is_var y;injection G as <-;try contradiction|clear G]end.
all: try(injection Val as <-;do 2 f_equal;stack_removeProof.wring).
all: match goal with |- ?res=ValWord(n2w 1+(?byte-n2w ?k))%w =>
change(Some(ValWord((n2w 1+(byte+n2w 0))-n2w k)%w)=Some res)in Val;
injection Val as <-;f_equal;stack_removeProof.wring end.
Qed.

Definition YcSK len(v:panSem.v 64) := exists h n tag,
v=Yac1 h n tag /\ (h+n)%w=len.
Lemma YfCE {F} (s:state 64 F)b len :
code s=Yi -> eval s(LoadByte(Var Local(strlit "p")))=Some(ValWord b) ->
Ybk4 b=Some len ->
checks s(Yh guestFn_rlp_item_header) (fun _=>False) (YcSK len).
Proof.
intros C B S;unfold Yh;cbn[guestFn_rlp_item_header body];walk_short.
all: short_guards B;classify_short S.
all: repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y) |- _=>first[discriminate G|is_var y;injection G as <-;try contradiction|clear G]end.
all: injection S as <-.
all: repeat match goal with G:eval _(Op Sub[Var Local(strlit "b");Const(n2w ?k)])=Some ?v |- _=>
cbn[eval extra.OPT_MMAP set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;
destruct(decide(strlit "b"=strlit "b"))in G;[|contradiction];
change(Some(ValWord(b-n2w k)%w)=Some v)in G;injection G as <- end.
all: cbn[eval extra.OPT_MMAP set_var set_locals locals]in Val;repeat rewrite FLOOKUP_UPDATE in Val;
repeat match type of Val with context[decide(?x = ?y)]=>destruct(decide(x=y))in Val;try congruence end;
injection Val as <-;do 3 eexists;split;reflexivity.
Qed.

Definition prefix_byte {F} (s:state 64 F)addr(b:word 64) :=
exists byte,mem_load_byte(memory s) (memaddrs s) (be s)addr=Some byte /\ b=w2w byte.
Lemma Ycv8 {F} (s:state 64 F)addr b : Ya s(strlit "p")addr ->
prefix_byte s addr b -> eval s(LoadByte(Var Local(strlit "p")))=Some(ValWord b).
Proof. intros P(x & H & ->);cbn[eval];rewrite P;cbn[ValWord];rewrite H;reflexivity. Qed.
Local Opaque Yi.
Theorem YgN5 {F} (s:state 64 F)addr b len :
prefix_byte s addr b -> Ybk4 b=Some len -> Yb70 s addr len.
Proof.
intros Byte Short pc ls rt v z L E;unfold lookup_code in L;rewrite Yd3l in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in * end.
refine(YlFf entry b len(Ycv8 entry addr b _ Byte)Short _ _ E).
change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord addr)) (strlit "p")=Some(ValWord addr));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem Yi2D {F} (s z:state 64 F)addr rem b len pc ls rt v :
code s=Yi -> prefix_byte s addr b -> Ybk4 b=Some len ->
lookup_code Yi(strlit "rlp_item_header") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),z) -> YcSK len v.
Proof.
intros C Byte Short L E;unfold lookup_code in L;rewrite header_lookup in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in * end.
refine(YfCE entry b len C(Ycv8 entry addr b _ Byte)Short _ _ E).
change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) (strlit "p")=Some(ValWord addr));repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Local Abbreviation h := (strlit "h").
Theorem YhZZ {F} (s u:state 64 F)addr rem b len pc ls sh value :
code s=Yi -> prefix_byte s addr b -> Ybk4 b=Some len ->
lookup_code Yi(strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> value=ValWord len.
Proof.
intros C Byte Short L E. unfold lookup_code in L;rewrite total_lookup in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
set(entry:=set_locals _ s)in E.
assert(args:extra.OPT_MMAP(eval entry) [Var Local(strlit "p");Var Local(strlit "len")]=Some[ValWord addr;ValWord rem]).
{ cbn[eval extra.OPT_MMAP]. unfold entry;cbn[set_locals locals].
change(extra.OPT_MMAP(eval(set_locals(FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem))s)) [Var Local(strlit "p");Var Local(strlit "len")]=Some[ValWord addr;ValWord rem]).
cbn[eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(DecCall h(Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local(strlit "p");Var Local(strlit "len")]YaLz,entry)=(Some(panSem.Return value),u))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite args in E.
change(code entry)with(code s)in E;rewrite C in E.
destruct(lookup_code _ _ _)as[[q[lc rt]]|]eqn:L;[|discriminate].
destruct(clock entry=?0);[discriminate|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,set_locals lc(dec_clock entry)))as[[res|]z]eqn:run;[destruct res|discriminate];[discriminate|discriminate|discriminate|discriminate| |discriminate|discriminate].
match type of run with context[panSem.Return ?v] =>
destruct(Yi2D(dec_clock entry)z addr rem b len q lc rt v C Byte Short L run)as(hsize & payload & flag & -> & price)end.
destruct(_ && _)%bool;[|discriminate].
match type of E with context[evaluate(YaLz,?t)]=>set(st:=t)in *;destruct(evaluate(YaLz,st))as[r tail_end]eqn:tail end.
injection E as -> _. assert(H:FLOOKUP(locals st)h=Some(Yac1 hsize payload flag)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite <-price;exact(Yd2j _ _ _ _ _ _ H tail).
Qed.

Theorem Yh0u {F} (s finished replay:state 64 F)addr rem b len pc ls rt value :
QQ.mapped s -> prefix_byte s addr b -> prefix_byte replay addr b ->
Ybk4 b=Some len ->
lookup_code Yi(strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),finished) ->
value=ValWord len /\ Yb70 replay addr len /\ 0<w2n len /\ w2n len<=w2n rem.
Proof.
intros M Byte Again Short L E.
pose proof(YhZZ s finished addr rem b len pc ls rt value(proj1 M)Byte Short L E)as V.
destruct(Yd2i YdyR(ValWord addr)rem pc ls rt s finished value M L E)as(n & N & Bounds).
rewrite V in N;injection N as <-;split;[exact V|split;[apply(YgN5 replay addr b len Again Short)|exact Bounds]].
Qed.
End QaYp.

Module QaVM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qu8 Qa2E QaUW QaOr QaaY.
Open Scope N_scope.
Import QnN.
Import Q0L QaCw Qauh.



Import QaYp QbN Qdz QaP Qcv.
Definition YanM := match Yh guestFn_rlp_read_length with
| Seq _(Dec _ _ _(Dec _ _ _(Seq(While g body)_)))=>(g,body)
| _=>(Const(n2w 0),panLang.Skip)end.
Definition YaTg(acc byte:word 64) := word_or(word_lsl acc 8)byte.
Definition Yaiv := strlit "v".
Definition YBc := strlit "i".
Definition YagL(sindex:word 64) := (sindex+n2w 1)%w.
Fixpoint length_bytes {F} (s:state 64 F)p i bs :=
match bs with nil=>True|b::rest=>prefix_byte s(p+i)%w b /\ length_bytes s p(YagL i)rest end.
Lemma Yagm {F} (s t:state 64 F)p i bs :
memory t=memory s -> memaddrs t=memaddrs s -> be t=be s ->
length_bytes s p i bs -> length_bytes t p i bs.
Proof.
intros M D B;revert i;induction bs as[|b bs IH];intros i;cbn[length_bytes];auto.
intros[(byte & Byte & ->)Rest];split;[exists byte;rewrite M,D,B;auto|apply IH,Rest].
Qed.
Definition Ybot(i acc byte:word 64) {F} (s:state 64 F) :=
set_var YBc(ValWord(YagL i)) (set_var Yaiv(ValWord(YaTg acc byte))s).
Lemma length_step {F} (s t:state 64 F)p i acc byte r :
Ya s(strlit "p")p -> Ya s YBc i -> Ya s Yaiv acc ->
prefix_byte s(p+i)%w byte ->
evaluate(snd YanM,s)=(r,t) ->
(r=None /\ t=Ybot i acc byte s) \/ r=Some Error.
Proof.
intros P I V(raw & Byte & ->)E.
change(evaluate(Seq(Assign Local Yaiv(Op Or[panLang.Shift ast.Lsl(Var Local Yaiv) (Const(n2w 8));
LoadByte(Op Add[Var Local(strlit "p");Var Local YBc])])) (Assign Local YBc(QU.increment YBc(n2w 1))),s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(A:eval s(LoadByte(Op Add[Var Local(strlit "p");Var Local YBc]))=Some(ValWord(w2w raw))).
{ change(match eval s(Op Add[Var Local(strlit "p");Var Local YBc])with Some(panSem.Val(Word w))=>match mem_load_byte(memory s) (memaddrs s) (be s)w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=Some(ValWord(w2w raw)));rewrite(Ybip _ _ _ _ _ P I);cbn[ValWord];rewrite Byte;reflexivity. }
assert(W:eval s(Op Or[panLang.Shift ast.Lsl(Var Local Yaiv) (Const(n2w 8));
LoadByte(Op Add[Var Local(strlit "p");Var Local YBc])])=Some(ValWord(YaTg acc(w2w raw)))).
{ assert(Shift:eval s(panLang.Shift ast.Lsl(Var Local Yaiv) (Const(n2w 8)))=Some(ValWord(word_lsl acc 8))).
{ cbn[eval];rewrite V;reflexivity. }
remember(panLang.Shift ast.Lsl(Var Local Yaiv) (Const(n2w 8)))as sh.
remember(LoadByte(Op Add[Var Local(strlit "p");Var Local YBc]))as ld.
cbn[eval extra.OPT_MMAP];rewrite Shift,A.
change(Some(ValWord(word_or(word_lsl acc 8) (word_or(w2w raw) (n2w 0))))=Some(ValWord(YaTg acc(w2w raw)))).
rewrite(proj1(proj2(proj2(proj2(WORD_OR_CLAUSES _)))));reflexivity. }
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;rewrite W in E.
destruct(is_valid_value _ _ _ _);[|injection E as <- <-;right;reflexivity].
set(u:=set_var Yaiv(ValWord(YaTg acc(w2w raw)))s).
assert(Iu:Ya u YBc i)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
change(eval _(QU.increment YBc(n2w 1)))with(eval u(QU.increment YBc(n2w 1)))in E.
rewrite(QU.Ybc _ _ _ _ Iu)in E.
destruct(is_valid_value _ _ _ _);injection E as <- <-;[left;auto|right;reflexivity].
Qed.

Lemma Yjsg {F} bs(s:state 64 F)p i acc limit :
Ya s(strlit "p")p -> Ya s YBc i -> Ya s Yaiv acc -> Ya s(strlit "n")limit ->
w2n i+N.of_nat(List.length bs)=w2n limit ->
length_bytes s p i bs ->
checks s(While(fst YanM) (snd YanM))
(fun t=>Ya t Yaiv(fold_left YaTg bs acc)) (fun _=>False).
Proof.
revert s i acc;induction bs as[|b rest IH];intros s i acc P I V L Bound Bytes r t E;
change(fst YanM)with(Cmp Lower(Var Local YBc) (Var Local(strlit "n")):exp 64)in E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
assert(G: eval s(Cmp Lower(Var Local YBc) (Var Local(strlit "n")))=Some(ValWord(if w2n i <? w2n limit then n2w 1 else n2w 0)))by
(cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);
rewrite G in E.
- assert(D:(w2n i <? w2n limit)=false)by(apply N.ltb_ge;cbn in Bound;lia).
rewrite D in E;change((None,s)=(r,t))in E;injection E as <- <-;exact V.
- change(w2n i+N.of_nat(Datatypes.S(List.length rest))=w2n limit)in Bound.
rewrite Nat2N.inj_succ in Bound.
assert(D:(w2n i <? w2n limit)=true)by(apply N.ltb_lt;lia).
rewrite D in E;cbn[ValWord]in E.
destruct(clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(snd YanM,dec_clock s))as[out u]eqn:Step.
destruct Bytes as[Byte Rest].
destruct(length_step(dec_clock s)u p i acc b out P I V Byte Step)as[[-> ->]| ->];[|injection E as <- <-;exact Logic.I].
eapply(IH _(YagL i) (YaTg acc b));[| | | | | |exact E].
+ unfold Ya;cbn[Ybot set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact P.
+ unfold Ya;cbn[Ybot set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold Ya;cbn[Ybot set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+ unfold Ya;cbn[Ybot set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact L.
+ unfold YagL,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1.
rewrite N.mod_small by(pose proof(w2n_lt limit);lia);lia.
+ eapply(Yagm s);[reflexivity|reflexivity|reflexivity|exact Rest].
Qed.

Lemma Ykup {F} (s:state 64 F)p width bs :
code s=Yi -> Ya s(strlit "p")p -> Ya s(strlit "n")width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s p(n2w 0)bs ->
checks s(Yh guestFn_rlp_read_length) (fun _=>False)
(fun v=>v=ValWord(fold_left YaTg bs(n2w 0))).
Proof.
intros C P Narg Width Bytes;unfold Yh;cbn[guestFn_rlp_read_length body].
apply Yaqu,YaMW;[intros;apply YbD7,C|intro;apply YaMY].
apply YauU;intros acc[= <-];apply YauU;intros i[= <-];apply Yaqu.
set(entry:=set_var _ _(set_var _ _ s)).
pose proof(Yjsg bs entry p(n2w 0) (n2w 0)width)as Loop.
assert(W:Ya entry(strlit "p")p /\ Ya entry YBc(n2w 0) /\
Ya entry Yaiv(n2w 0) /\ Ya entry(strlit "n")width).
{ unfold entry,Ya,YBc,Yaiv;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct W as(Pe & Ie & Ve & Ne).
specialize(Loop Pe Ie Ve Ne Width(Yagm s entry _ _ _ eq_refl eq_refl eq_refl Bytes)).
intros r t E;specialize(Loop _ _ E);destruct r as[res|];[destruct res;try exact Logic.I;contradiction|].
apply YaMX;intros v R;change(FLOOKUP(locals t)Yaiv=Some v)in R;rewrite Loop in R;injection R as <-;reflexivity.
Qed.

Local Opaque Yi.
Theorem YgMD {F} (s t:state 64 F)p width bs pc ls sh v :
code s=Yi -> N.of_nat(List.length bs)=w2n width -> length_bytes s p(n2w 0)bs ->
lookup_code Yi(strlit "rlp_read_length") [ValWord p;ValWord width]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> v=ValWord(fold_left YaTg bs(n2w 0)).
Proof.
intros C Width Bytes L E;unfold lookup_code in L;rewrite YdPn in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in * end.
refine(Ykup entry p width bs C _ _ Width(Yagm s entry _ _ _ eq_refl eq_refl eq_refl Bytes)_ _ E).
- change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "p")=Some(ValWord p));rewrite !FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "n")=Some(ValWord width));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaVM.

Module QbmD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qu8 Qa2E QaUW QaOr QaaY.
Open Scope N_scope.
Import QnN.
Import Q0L QaCw Qauh.


Import QaYp QaVM.
Definition YaWS(b:word 64) :=
if word_cmp Lower b(n2w 128)then None
else if word_cmp NotLower(n2w 183)b then None
else if word_cmp NotLower(n2w 191)b then Some(b-n2w 183)%w
else if word_cmp NotLower(n2w 247)b then None
else Some(b-n2w 247)%w.
Definition Ybug width bs := ((n2w 1+width)+fold_left YaTg bs(n2w 0))%w.
Ltac walk_long :=
cbv beta;lazymatch goal with
| |- checks _(Seq _ _)_ _=>apply Yaqu;walk_long
| |- checks _(If _ _ _)_ _=>apply YaMW;[intros ? ? ?|intro];walk_long
| |- checks _(Dec _ _ _ _)_ _=>apply YauU;intros ? ?;walk_long
| |- checks _(DecCall _ _ _ _ _)_ _=>apply YfCP;intros vs pc ls rt vread z Args Look Run;pose proof(evaluate_code_invariant _ _ _ _ Run)as Code;walk_long
| |- checks _(Call _ _ _)_ _=>apply YbD7;cbn[set_var set_locals dec_clock set_clock code]in *;congruence
| |- checks _ panLang.Skip _ _=>apply YaMY;walk_long
| |- checks _(panLang.Return _)_ _=>apply YaMX;intros result Val
end.
Ltac long_branch B Width :=
short_guards B;unfold YaWS in Width;
repeat match type of Width with context[if ?c then _ else _]=>destruct c eqn:? in *;cbn[OPTION_BIND]in *;try discriminate Width end;
repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y) |- _=>first[discriminate G|is_var y;injection G as <-;try contradiction|clear G]end;
injection Width as <-.
Ltac simplify_width byte :=
repeat match goal with G:eval _(Op Sub[Var Local(strlit "b");Const(n2w ?k)])=Some ?v |- _=>
cbn[eval extra.OPT_MMAP set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;
destruct(decide(strlit "b"=strlit "b"))in G;[|contradiction];
change(Some(ValWord(byte-n2w k)%w)=Some v)in G;injection G as <- end.
Ltac simplify_locals H :=
cbn[eval extra.OPT_MMAP set_var set_locals locals]in H;repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context[decide(?x = ?y)]=>destruct(decide(x=y))in H;try congruence end.

Ltac read_long_call B Width b Args P Size p vs Run z bs pc ls rt vread C s Bytes Look :=
long_branch B Width;simplify_width b;simplify_locals Args;rewrite P in Args;
match type of Size with _=w2n ?w=>
change(Some[ValWord(p+(n2w 1+n2w 0))%w;ValWord w]=Some vs)in Args;
rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-;
match type of Run with evaluate(_,set_locals _ ?entry)=_ =>
pose proof(YgMD entry z(p+n2w 1)%w w bs pc ls rt vread C Size
(Yagm s entry _ _ _ eq_refl eq_refl eq_refl Bytes)ltac:(rewrite <-C;exact Look)Run)as V end end.

Lemma YlFe {F} (s:state 64 F)p b width bs :
code s=Yi -> Ya s(strlit "p")p -> prefix_byte s p b -> YaWS b=Some width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s(p+n2w 1)%w(n2w 0)bs ->
checks s(Yh guestFn_rlp_item_total_unchecked) (fun _=>False) (fun v=>v=ValWord(Ybug width bs)).
Proof.
intros C P Prefix Width Size Bytes;pose proof(Ycv8 _ _ _ P Prefix)as B.
unfold Yh;cbn[guestFn_rlp_item_total_unchecked body];walk_long.
all: read_long_call B Width b Args P Size p vs Run z bs pc ls rt vread C s Bytes Look.
all: subst vread;simplify_locals Val;injection Val as <-;unfold Ybug;f_equal;stack_removeProof.wring.
Qed.
Lemma YhZ5 {F} (s:state 64 F)p b width bs :
code s=Yi -> Ya s(strlit "p")p -> prefix_byte s p b -> YaWS b=Some width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s(p+n2w 1)%w(n2w 0)bs ->
checks s(Yh guestFn_rlp_item_header) (fun _=>False) (YcSK(Ybug width bs)).
Proof.
intros C P Prefix Width Size Bytes;pose proof(Ycv8 _ _ _ P Prefix)as B.
unfold Yh;cbn[guestFn_rlp_item_header body];walk_long.
all: read_long_call B Width b Args P Size p vs Run z bs pc ls rt vread C s Bytes Look.
all: subst vread;simplify_locals Val;injection Val as <-;do 3 eexists;split;[reflexivity|unfold Ybug;stack_removeProof.wring].
Qed.

Local Opaque Yi.
Theorem YgNX {F} (s:state 64 F)addr b width bs :
code s=Yi -> prefix_byte s addr b -> YaWS b=Some width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s(addr+n2w 1)%w(n2w 0)bs ->
Yb70 s addr(Ybug width bs).
Proof.
intros C Byte Width Size Bytes pc ls rt v z L E;unfold lookup_code in L;rewrite Yd3l in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in * end.
refine(YlFe entry addr b width bs C _ Byte Width Size(Yagm s entry _ _ _ eq_refl eq_refl eq_refl Bytes)_ _ E).
change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord addr)) (strlit "p")=Some(ValWord addr));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem Yi2g {F} (s z:state 64 F)addr rem b width bs pc ls rt v :
code s=Yi -> prefix_byte s addr b -> YaWS b=Some width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s(addr+n2w 1)%w(n2w 0)bs ->
lookup_code Yi(strlit "rlp_item_header") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),z) -> YcSK(Ybug width bs)v.
Proof.
intros C Byte Width Size Bytes L E;unfold lookup_code in L;rewrite header_lookup in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in * end.
refine(YhZ5 entry addr b width bs C _ Byte Width Size(Yagm s entry _ _ _ eq_refl eq_refl eq_refl Bytes)_ _ E).
change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) (strlit "p")=Some(ValWord addr));repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Local Abbreviation h := (strlit "h").
Theorem YhZY {F} (s u:state 64 F)addr rem b width bs pc ls sh value :
code s=Yi -> prefix_byte s addr b -> YaWS b=Some width -> N.of_nat(List.length bs)=w2n width -> length_bytes s(addr+n2w 1)%w(n2w 0)bs ->
lookup_code Yi(strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> value=ValWord(Ybug width bs).
Proof.
intros C Byte Width Size Bytes L E. unfold lookup_code in L;rewrite total_lookup in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
set(entry:=set_locals _ s)in E.
assert(args:extra.OPT_MMAP(eval entry) [Var Local(strlit "p");Var Local(strlit "len")]=Some[ValWord addr;ValWord rem]).
{ cbn[eval extra.OPT_MMAP]. unfold entry;cbn[set_locals locals].
change(extra.OPT_MMAP(eval(set_locals(FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem))s)) [Var Local(strlit "p");Var Local(strlit "len")]=Some[ValWord addr;ValWord rem]).
cbn[eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(DecCall h(Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local(strlit "p");Var Local(strlit "len")]YaLz,entry)=(Some(panSem.Return value),u))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite args in E.
change(code entry)with(code s)in E;rewrite C in E.
destruct(lookup_code _ _ _)as[[q[lc rt]]|]eqn:L;[|discriminate].
destruct(clock entry=?0);[discriminate|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,set_locals lc(dec_clock entry)))as[[res|]z]eqn:run;[destruct res|discriminate];[discriminate|discriminate|discriminate|discriminate| |discriminate|discriminate].
match type of run with context[panSem.Return ?v] =>
destruct(Yi2g(dec_clock entry)z addr rem b width bs q lc rt v C Byte Width Size(Yagm s(dec_clock entry)_ _ _ eq_refl eq_refl eq_refl Bytes)L run)as(hsize & payload & flag & -> & price)end.
destruct(_ && _)%bool;[|discriminate].
match type of E with context[evaluate(YaLz,?t)]=>set(st:=t)in *;destruct(evaluate(YaLz,st))as[r tail_end]eqn:tail end.
injection E as -> _. assert(H:FLOOKUP(locals st)h=Some(Yac1 hsize payload flag)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite <-price;exact(Yd2j _ _ _ _ _ _ H tail).
Qed.


Inductive item_encoding := ShortItem(byte:word 64) | LongItem(byte width:word 64) (length_octets:list(word 64)).
Definition YaIL {F} (s:state 64 F)addr e len :=
match e with
| ShortItem b=>prefix_byte s addr b /\ Ybk4 b=Some len
| LongItem b w bs=>prefix_byte s addr b /\ YaWS b=Some w /\
N.of_nat(List.length bs)=w2n w /\ length_bytes s(addr+n2w 1)%w(n2w 0)bs /\ len=Ybug w bs
end.
Theorem YiA5 {F} (s finished replay:state 64 F)addr rem e len pc ls rt value :
QQ.mapped s -> code replay=Yi ->
YaIL s addr e len -> YaIL replay addr e len ->
lookup_code Yi(strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),finished) ->
value=ValWord len /\ Yb70 replay addr len /\ 0<w2n len /\ w2n len<=w2n rem.
Proof.
intros M C;destruct e as[b|b w bs].
- intros[Byte Short] [Again _];apply(Yh0u s finished replay addr rem b len pc ls rt value M Byte Again Short).
- intros(Byte & Width & Size & Bytes & ->) (Again & _ & _ & More & _)L E.
pose proof(YhZY s finished addr rem b w bs pc ls rt value(proj1 M)Byte Width Size Bytes L E)as V.
destruct(Yd2i YdyR(ValWord addr)rem pc ls rt s finished value M L E)as(n & N & Bounds).
rewrite V in N;injection N as <-;split;[exact V|split;[apply(YgNX replay addr b w bs C Again Width Size More)|exact Bounds]].
Qed.
End QbmD.

Module QSS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qu8 Qa2E QaUW QaOr QaaY.
Open Scope N_scope.
Import QnN.
Import Q0L QaCw Qauh.


Import QaYp QaVM.
Import alignment.
Import QbmD Quu.
Definition YabU {F} (s t:state 64 F)hi :=
memaddrs t=memaddrs s /\ be t=be s /\ forall a,w2n a<hi -> memory t a=memory s a.
Definition Ybft(e:item_encoding) :=
match e with ShortItem _=>1 | LongItem _ _ bytes=>1+N.of_nat(List.length bytes)end.
Lemma YeSn {F} (s t:state 64 F)hi addr b :
YabU s t hi -> w2n addr<hi -> prefix_byte s addr b -> prefix_byte t addr b.
Proof.
intros(D & B & M)Inside(raw & Byte & ->);exists raw;split;[|reflexivity].
unfold mem_load_byte in *;rewrite M,D,B;[exact Byte|].
unfold byte_align;rewrite w2n_align;change((w2n addr/8)*8<hi);lia.
Qed.
Lemma YhSd {F} (s t:state 64 F)hi p i bs :
YabU s t hi -> hi<dimword 64 ->
w2n p+w2n i+N.of_nat(List.length bs)<=hi ->
length_bytes s p i bs -> length_bytes t p i bs.
Proof.
intros Keep Cap;revert i;induction bs as[|b bs IH];intros i Bound Bytes;[exact Logic.I|].
change(w2n p+w2n i+N.of_nat(Datatypes.S(List.length bs))<=hi)in Bound.
rewrite Nat2N.inj_succ in Bound;destruct Bytes as[Byte Rest];split.
- apply(YeSn s t hi _ _ Keep);[unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia|exact Byte].
- apply IH;[|exact Rest];unfold YagL,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by lia;lia.
Qed.
Lemma YfTA {F} (s t:state 64 F)hi addr e len :
YabU s t hi -> hi<dimword 64 -> w2n addr+Ybft e<=hi ->
YaIL s addr e len -> YaIL t addr e len.
Proof.
intros Keep Cap;destruct e;cbn[Ybft YaIL];intros Bound.
- intros[Byte S];split;[eapply YeSn;[exact Keep|lia|exact Byte]|exact S].
- intros(Byte & W & Size & Bytes & Eq);split;[eapply YeSn;[exact Keep|lia|exact Byte]|].
repeat split;try assumption;eapply(YhSd s t hi);try assumption.
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;change(w2n(n2w 0:word 64))with 0;rewrite N.mod_small by lia;lia.
Qed.
End QSS.

Module QdhI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qu8 Qa2E QaUW QaOr QaaY.
Open Scope N_scope.
Import QnN.
Import Q0L QaCw Qauh.



Import QaYp QbN Qdz QaP Qcv.
Import QaVM.
Fixpoint collect_length {F} (s:state 64 F)p i(n:nat) : option(list(word 64)) :=
match n with O=>Some[] | Datatypes.S k=>
match mem_load_byte(memory s) (memaddrs s) (be s) (p+i)%w,collect_length s p(YagL i)k with
| Some b,Some bs=>Some(w2w b::bs)|_,_=>None end end.
Lemma Yh57 {F} (s:state 64 F)p i n bs :
collect_length s p i n=Some bs -> length_bytes s p i bs /\ List.length bs=n.
Proof.
revert i bs;induction n as[|k IH];intros i bs;cbn[collect_length].
- intros[= <-];split;[exact Logic.I|reflexivity].
- destruct(mem_load_byte _ _ _ _)as[b|]eqn:B;[|discriminate].
destruct(collect_length _ _ _ _)as[xs|]eqn:Rest;[|discriminate].
intros[= <-];destruct(IH _ _ Rest)as(R & Size).
split;[split;[exists b;auto|exact R]|cbn;congruence].
Qed.
Lemma YeiM {F} (s t:state 64 F)p i n :
memory t=memory s -> memaddrs t=memaddrs s -> be t=be s ->
collect_length t p i n=collect_length s p i n.
Proof.
intros M D B;revert i;induction n as[|k IH];intros i;cbn[collect_length];[reflexivity|rewrite M,D,B,IH;reflexivity].
Qed.
Lemma YjIf {F} (s:state 64 F)p i acc :
Ya s(strlit "p")p -> Ya s YBc i -> Ya s Yaiv acc ->
mem_load_byte(memory s) (memaddrs s) (be s) (p+i)%w=None ->
fst(evaluate(snd YanM,s))=Some Error.
Proof.
intros P I V Missing.
change(snd YanM)with(Seq(Assign Local Yaiv(Op Or[panLang.Shift ast.Lsl(Var Local Yaiv) (Const(n2w 8));LoadByte(Op Add[Var Local(strlit "p");Var Local YBc])])) (Assign Local YBc(QU.increment YBc(n2w 1)))).
assert(A:eval s(LoadByte(Op Add[Var Local(strlit "p");Var Local YBc]))=None).
{ change(match eval s(Op Add[Var Local(strlit "p");Var Local YBc])with Some(panSem.Val(Word w))=>match mem_load_byte(memory s) (memaddrs s) (be s)w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=None);rewrite(Ybip _ _ _ _ _ P I);cbn[ValWord];rewrite Missing;reflexivity. }
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _));cbn[evaluate_body].
remember(LoadByte(Op Add[Var Local(strlit "p");Var Local YBc]))as ld.
cbn[eval extra.OPT_MMAP];rewrite A,V;reflexivity.
Qed.

Lemma YlGb {F} k(s:state 64 F)p i acc limit :
Ya s(strlit "p")p -> Ya s YBc i -> Ya s Yaiv acc -> Ya s(strlit "n")limit ->
w2n i+N.of_nat k=w2n limit -> collect_length s p i k=None ->
checks s(While(fst YanM) (snd YanM)) (fun _=>False) (fun _=>False).
Proof.
revert s i acc;induction k as[|k IH];intros s i acc P I V L Bound Missing;[discriminate Missing|].
intros r t E;rewrite Nat2N.inj_succ in Bound.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s(fst YanM)=Some(ValWord(n2w 1))).
{ change(fst YanM)with(Cmp Lower(Var Local YBc) (Var Local(strlit "n")):exp 64).
cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n.
destruct(N.ltb_spec(w2n i) (w2n limit));[reflexivity|lia]. }
rewrite G in E;destruct(clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(snd YanM,dec_clock s))as[out u]eqn:Step.
cbn[collect_length]in Missing.
destruct(mem_load_byte _ _ _ _)as[b|]eqn:B.
- assert(Byte:prefix_byte(dec_clock s) (p+i)%w(w2w b))by(exists b;auto).
destruct(length_step(dec_clock s)_ p i acc _ _ P I V Byte Step)as[[-> ->]| ->];[|injection E as <- <-;exact Logic.I].
destruct(collect_length s p(YagL i)k)eqn:Tail;[discriminate|].
eapply(IH _(YagL i) (YaTg acc(w2w b)));[| | | | | |exact E].
+ unfold Ya;cbn[Ybot set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact P.
+ unfold Ya;cbn[Ybot set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold Ya;cbn[Ybot set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+ unfold Ya;cbn[Ybot set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact L.
+ unfold YagL,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1.
rewrite N.mod_small by(pose proof(w2n_lt limit);lia);lia.
+ match goal with |- collect_length ?u _ _ _=_=>rewrite(YeiM s u p(YagL i)k eq_refl eq_refl eq_refl);exact Tail end.
- pose proof(YjIf(dec_clock s)p i acc P I V B)as Err.
rewrite Step in Err;cbn in Err;subst out;injection E as <- <-;exact Logic.I.
Qed.
Lemma YlGa {F} (s:state 64 F)p width k :
code s=Yi -> Ya s(strlit "p")p -> Ya s(strlit "n")width ->
N.of_nat k=w2n width -> collect_length s p(n2w 0)k=None ->
checks s(Yh guestFn_rlp_read_length) (fun _=>False)
(fun _=>False).
Proof.
intros C P Narg Width Bytes;unfold Yh;cbn[guestFn_rlp_read_length body].
apply Yaqu,YaMW;[intros;apply YbD7,C|intro;apply YaMY].
apply YauU;intros acc[= <-];apply YauU;intros i[= <-];apply Yaqu.
set(entry:=set_var _ _(set_var _ _ s)).
pose proof(YlGb k entry p(n2w 0) (n2w 0)width)as Loop.
assert(W:Ya entry(strlit "p")p /\ Ya entry YBc(n2w 0) /\
Ya entry Yaiv(n2w 0) /\ Ya entry(strlit "n")width).
{ unfold entry,Ya,YBc,Yaiv;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct W as(Pe & Ie & Ve & Ne).
specialize(Loop Pe Ie Ve Ne Width ltac:(rewrite(YeiM s entry _ _ _ eq_refl eq_refl eq_refl);exact Bytes)).
intros r t E;specialize(Loop _ _ E);destruct r as[res|];[destruct res|];try exact Logic.I;contradiction.
Qed.


Local Opaque Yi.
Theorem Ykuq {F} (s t:state 64 F)p width pc ls sh v :
code s=Yi ->
lookup_code Yi(strlit "rlp_read_length") [ValWord p;ValWord width]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->
exists bs,N.of_nat(List.length bs)=w2n width /\ length_bytes s p(n2w 0)bs /\ v=ValWord(fold_left YaTg bs(n2w 0)).
Proof.
intros C L E;destruct(collect_length s p(n2w 0) (N.to_nat(w2n width)))as[bs|]eqn:Collect.
- destruct(Yh57 _ _ _ _ _ Collect)as(Bytes & Size).
assert(W:N.of_nat(List.length bs)=w2n width)by(rewrite Size,N2Nat.id;reflexivity).
exists bs;split;[exact W|split;[exact Bytes|exact(YgMD s t p width bs pc ls sh v C W Bytes L E)]].
- unfold lookup_code in L;rewrite YdPn in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in * end.
exfalso;refine(YlGa entry p width(N.to_nat(w2n width))C _ _(N2Nat.id _)_ _ _ E).
+ change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "p")=Some(ValWord p));rewrite !FLOOKUP_UPDATE;reflexivity.
+ change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "n")=Some(ValWord width));rewrite FLOOKUP_UPDATE;reflexivity.
+ rewrite(YeiM s entry _ _ _ eq_refl eq_refl eq_refl);exact Collect.
Qed.
End QdhI.

Module Qbs9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qu8 Qa2E QaUW QaOr QaaY.
Open Scope N_scope.
Import QnN.
Import Q0L QaCw Qauh.


Import QaYp QaVM.
Import QbmD QdhI QSS.
Local Opaque Yi.
Definition Ygtj {F} (s:state 64 F)p width v :=
exists bs,N.of_nat(List.length bs)=w2n width /\ length_bytes s(p+n2w 1)%w(n2w 0)bs /\
exists tag,v=Yac1(n2w 1+width)%w(fold_left YaTg bs(n2w 0))tag.
Lemma YjPN {F} (s:state 64 F)p b width :
code s=Yi -> Ya s(strlit "p")p -> prefix_byte s p b -> YaWS b=Some width ->
checks s(Yh guestFn_rlp_item_header) (fun _=>False) (Ygtj s p width).
Proof.
intros C P Prefix Width;pose proof(Ycv8 _ _ _ P Prefix)as B.
unfold Yh;cbn[guestFn_rlp_item_header body];walk_long.
all: long_branch B Width;simplify_width b;simplify_locals Args;rewrite P in Args.
all: match goal with |- Ygtj _ _ ?w _=>
change(Some[ValWord(p+(n2w 1+n2w 0))%w;ValWord w]=Some vs)in Args;
rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-;
match type of Run with evaluate(_,set_locals _ ?entry)=_ =>
destruct(Ykuq entry z(p+n2w 1)%w w pc ls rt vread C ltac:(rewrite <-C;exact Look)Run)
as(bs & Size & Bytes & ->);
exists bs;split;[exact Size|split;[exact(Yagm entry s _ _ _ eq_refl eq_refl eq_refl Bytes)|]]end end.
all: simplify_locals Val;injection Val as <-;rewrite(proj1 WORD_ADD_0);eexists;reflexivity.
Qed.
Lemma Yi2i {F} (s:state 64 F) :
code s=Yi -> eval s(LoadByte(Var Local(strlit "p")))=None ->
checks s(Yh guestFn_rlp_item_header) (fun _=>False) (fun _=>False).
Proof.
intros C Missing;unfold Yh;cbn[guestFn_rlp_item_header body].
apply Yaqu,YaMW;[intros;apply YbD7,C|intro;apply YaMY,YauU;intros v Read;congruence].
Qed.
Lemma Ykdy b : (exists len,Ybk4 b=Some len) \/ (exists width,YaWS b=Some width).
Proof. unfold Ybk4,YaWS;repeat match goal with |- context[if ?c then _ else _]=>destruct c end;eauto. Qed.
Lemma Yjx9 b width : YaWS b=Some width ->
w2n(n2w 1+width)%w=1+w2n width.
Proof.
unfold YaWS,word_cmp;repeat rewrite word_lo_w2n.
repeat match goal with |- context[if ?c then _ else _]=>destruct c eqn:? end;try discriminate.
all: intros[= <-];unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1.
all: repeat match goal with G:negb _=false |- _=>apply negb_false_iff in G end.
all: repeat match goal with G:(_ <? _)=true |- _=>apply N.ltb_lt in G end.
all: match goal with |- context[w2n(?x-n2w ?k)%w]=>rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w k:word 64))with k in *;lia);change(w2n(n2w k:word 64))with k in * end.
all: rewrite N.mod_small by(pose proof(w2n_lt b);lia);reflexivity.
Qed.
Theorem Yi2k {F} (s z:state 64 F)p rem pc ls rt v :
QQ.mapped s ->
lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),z) ->
exists e len,YaIL s p e len /\ YcSK len v /\ QSS.Ybft e<=w2n rem.
Proof.
intros M L E;pose proof(proj1 M)as C;destruct(YcSd(ValWord p)rem pc ls rt s z v M L E)as(head & payload & flag & V & Fit & Tag);unfold lookup_code in L;rewrite header_lookup in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(P:Ya entry(strlit "p")p).
{ change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "len",ValWord rem)) (strlit "p")=Some(ValWord p));rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(mem_load_byte(memory s) (memaddrs s) (be s)p)as[byte|]eqn:Read.
- assert(B:prefix_byte s p(w2w byte))by(exists byte;auto).
destruct(Ykdy(w2w byte))as[(len & Short)|(width & Long)].
+ exists(ShortItem(w2w byte)),len;split;[split;assumption|split;[exact(YfCE entry _ _ C(Ycv8 entry p _ P B)Short _ _ E)|cbn[Ybft];unfold YN3 in Fit;lia]].
+ destruct(YjPN entry p(w2w byte)width C P B Long _ _ E)as(bs & Size & Bytes & tag & H).
exists(LongItem(w2w byte)width bs),(Ybug width bs);split.
* repeat split;try assumption;exact(Yagm entry s _ _ _ eq_refl eq_refl eq_refl Bytes).
* split;[do 3 eexists;split;[exact H|reflexivity]|].
rewrite H in V;injection V as <- <- <-;unfold YN3 in Fit;cbn[Ybft];rewrite Size;rewrite(Yjx9 _ _ Long)in Fit;lia.
- exfalso;refine(Yi2i entry C _ _ _ E).
cbn[eval];rewrite P;cbn[ValWord];change(mem_load_byte(memory s) (memaddrs s) (be s)p)with(mem_load_byte(memory entry) (memaddrs entry) (be entry)p)in Read;rewrite Read;reflexivity.
Qed.
Local Abbreviation h := (strlit "h").
Theorem Ygti {F} (s u:state 64 F)addr rem pc ls sh value :
QQ.mapped s ->
lookup_code Yi(strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> exists e len,YaIL s addr e len /\ Ybft e<=w2n rem /\ value=ValWord len.
Proof.
intros M L E;pose proof(proj1 M)as C. unfold lookup_code in L;rewrite total_lookup in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
set(entry:=set_locals _ s)in E.
assert(args:extra.OPT_MMAP(eval entry) [Var Local(strlit "p");Var Local(strlit "len")]=Some[ValWord addr;ValWord rem]).
{ cbn[eval extra.OPT_MMAP]. unfold entry;cbn[set_locals locals].
change(extra.OPT_MMAP(eval(set_locals(FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem))s)) [Var Local(strlit "p");Var Local(strlit "len")]=Some[ValWord addr;ValWord rem]).
cbn[eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(DecCall h(Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local(strlit "p");Var Local(strlit "len")]YaLz,entry)=(Some(panSem.Return value),u))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite args in E.
change(code entry)with(code s)in E;rewrite C in E.
destruct(lookup_code _ _ _)as[[q[lc rt]]|]eqn:L;[|discriminate E].
destruct(clock entry=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,set_locals lc(dec_clock entry)))as[[res|]z]eqn:run;[destruct res|discriminate E];[discriminate E|discriminate E|discriminate E|discriminate E| |discriminate E|discriminate E].
match type of run with context[panSem.Return ?v] =>
destruct(Yi2k(dec_clock entry)z addr rem q lc rt v M L run)as(enc & len & Seen & (hsize & payload & flag & -> & price) & Bound)end.
destruct(_ && _)%bool;[|discriminate E].
match type of E with context[evaluate(YaLz,?t)]=>set(st:=t)in *;destruct(evaluate(YaLz,st))as[r tail_end]eqn:tail end.
injection E as -> _. assert(H:FLOOKUP(locals st)h=Some(Yac1 hsize payload flag)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
exists enc,len;split;[|split;[exact Bound|rewrite <-price;exact(Yd2j _ _ _ _ _ _ H tail)]].
destruct enc as[b|b width bs];[exact Seen|].
destruct Seen as(Byte & Width & Size & Bytes & ->);repeat split;try assumption;exact(Yagm(dec_clock entry)s _ _ _ eq_refl eq_refl eq_refl Bytes).
Qed.
End Qbs9.

Module Qf2.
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
Definition Yaw8(r:option(result 64)) :=
match r with Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>False|_=>True end.
Fixpoint ordinary_code(p:prog 64) :=
match p with Seq l r=>ordinary_code l && ordinary_code r
| DecCall _ _ _ _ body=>ordinary_code body
| Assign _ _ _ | Store _ _=>true | _=>false end.
Lemma Yaod {F} p : ordinary_code p=true -> forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) -> Yaw8 r.
Proof.
induction p;cbn[ordinary_code];intros Q st t r E;try discriminate Q;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];injection E as <- <-;exact Logic.I.
- destruct(eval st e)as[[[w]|fs|nm fs]|],(eval st e0);try solve[injection E as <- <-;exact Logic.I].
destruct(mem_stores _ _ _ _);injection E as <- <-;exact Logic.I.
- apply Bool.andb_true_iff in Q as[A B];rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o;[injection E as <- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;exact Logic.I];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as <- <-;exact Logic.I].
destruct(clock st=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[out|]u];[destruct out|];try solve[injection E as <- <-;exact Logic.I].
destruct(_ && _)%bool;[|injection E as <- <-;exact Logic.I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as <- <-;exact(IHp Q _ _ _ B).

Qed.
Definition YaEg := While(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "count")))Yaph.
Inductive item_layout {F} (original:state 64 F) (p:word 64) (size:N) : N -> nat -> Prop :=
| layout_end : item_layout original p size size O
| layout_item off len enc n :
YaIL original(p+n2w off)%w enc len -> off+Ybft enc<=size ->
0<w2n len -> off+w2n len<=size ->
item_layout original p size(off+w2n len)n -> item_layout original p size off(Datatypes.S n).

Lemma Ykxj {F} (s:state 64 F)addr enc len :
code s=Yi -> YaIL s addr enc len -> Yb70 s addr len.
Proof. intros C;destruct enc as[b|b width bs].
- intros[B Short];exact(QaYp.YgN5 _ _ _ _ B Short).
- intros(B & Width & Size & Bytes & ->);exact(YgNX _ _ _ _ _ C B Width Size Bytes).
Qed.
Lemma Yir2 {F} (original s t:state 64 F)arr i hi :
YabU original s hi -> hi<=w2n arr -> w2n arr+(i+1)*16<=dimword 64 ->
evaluate(Yaph,s)=(None,t) ->
(forall a,a<>Yom arr(n2w i) -> a<>(Yom arr(n2w i)+n2w 8)%w -> memory t a=memory s a) ->
YabU original t hi.
Proof.
intros(D & B & Memory)Sep Space E Other;destruct(evaluate_invariants _ _ _ _ E)as(D' & _ & B' & _).
split;[congruence|split;[congruence|]];intros a Below.
assert(Slot:w2n(Yom arr(n2w i))=w2n arr+i*16).
{ rewrite(proj1(Yzr arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16) (dimword 64))by lia;rewrite N.mod_small by lia;reflexivity. }
assert(Size:w2n(Yom arr(n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite(proj2(Yzr arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16+8) (dimword 64))by lia;rewrite N.mod_small by lia;lia. }
rewrite Other;[apply Memory,Below|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
Theorem Yir0 {F} (original:state 64 F)p size off n :
item_layout original p size off n ->
forall(s:state 64 F)arr i count lo hi,
code s=Yi -> YabU original s hi -> YuW s arr i lo hi ->
lo<=w2n p -> w2n p+size<=hi -> hi<dimword 64 -> hi<=w2n arr ->
w2n arr+count*16<=dimword 64 -> i+N.of_nat n=count ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p ->
Ya s(strlit "i") (n2w i) -> Ya s(strlit "off") (n2w off) -> Ya s(strlit "count") (n2w count) ->
checks s YaEg(fun t=>YuW t arr count lo hi /\ YabU original t hi /\ globals t=globals s) (fun _=>False).
Proof.
intro Trace;induction Trace as[|off len enc n Seen Head Pos Fit Tail IH];intros s arr i count lo hi C Mem Prev Base End Cap Sep Space Count A P I O N r t E;
unfold YaEg in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
assert(G:eval s(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "count")))=Some(ValWord(if i <? count then n2w 1 else n2w 0)))by
(cbn[eval];rewrite I,N;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by(cbn in Count;lia);reflexivity);
rewrite G in E.
- cbn in Count;assert(Eq:i=count)by lia;rewrite <-Eq in E;rewrite <-Eq;rewrite N.ltb_irrefl in E;injection E as <- <-;auto.
- rewrite Nat2N.inj_succ in Count;assert(D:(i <? count)=true)by(apply N.ltb_lt;lia).
rewrite D in E;destruct(clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yaph,dec_clock s))as[out u]eqn:Step.
pose proof(Yaod Yaph eq_refl _ _ _ Step)as Ordinary.
destruct out as[res|];[destruct res;try contradiction;injection E as <- <-;exact Logic.I|].
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Addr:w2n(p+n2w off)%w=w2n p+off)by(unfold word_add;rewrite w2n_n2w,Off,N.mod_small by lia;reflexivity).
assert(Ready:Yb70(dec_clock s) (p+n2w off)%w len)by
(apply(Ykxj(dec_clock s)_ enc _ C);apply(YfTA original(dec_clock s)hi(p+n2w off)%w enc len Mem Cap ltac:(lia)Seen)).
destruct(YldE(dec_clock s)u arr i p(n2w off)len lo hi C Ready Prev ltac:(lia)Cap Base Pos ltac:(lia)A I P O Step)
as(Next & O' & I' & Globals & Other).
assert(Keep:YabU original u hi)by(apply(Yir2 original(dec_clock s)u arr i hi Mem Sep ltac:(lia)Step Other)).
rewrite word_add_n2w in I';replace len with(n2w(w2n len):word 64)in O' by apply n2w_w2n;rewrite word_add_n2w in O'.
assert(Stable:forall key,framed key Yaph=true -> FLOOKUP(locals u)key=FLOOKUP(locals s)key)
by(intros key Fm;exact(Ybl key _ Fm _ _ _ Step Logic.I)).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite Stable by reflexivity;exact A).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite Stable by reflexivity;exact P).
assert(Nu:Ya u(strlit "count") (n2w count))by(unfold Ya;rewrite Stable by reflexivity;exact N).
pose proof(IH u arr(i+1)count lo hi(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Keep Next Base End Cap Sep Space ltac:(lia)Au Pu I' O' Nu _ _ E)as Done.
destruct r as[res|];[exact Done|];destruct Done as(Descriptors & Final & Gl);split;[exact Descriptors|split;[exact Final|exact(eq_trans Gl Globals)]].
Qed.
End Qf2.
