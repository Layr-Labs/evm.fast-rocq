From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0015 ProofBatch0009 ProofBatch0019 ProofBatch0004 ProofBatch0014 ProofBatch0005 ProofBatch0001 ProofBatch0022 ProofBatch0029 ProofBatch0024 ProofBatch0008 ProofBatch0007 ProofBatch0016 ProofBatch0011 ProofBatch0026 ProofBatch0003 ProofBatch0030 ProofBatch0018 ProofBatch0012 ProofBatch0010 ProofBatch0013 ProofBatch0028 ProofBatch0023 ProofBatch0017 ProofBatch0025.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QDR.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QtR QMr Qdw.
Lemma YeZu {F} (s t:state 64 F)hp ret:
Ya s(strlit "m")hp ->evaluate(Yh guestFn_heap_release,s)=(Some(panSem.Return ret),t) ->
globals t=globals s |+ (strlit "heap_ptr",ValWord hp) /\memory t=memory s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[evaluate_body Yh guestFn_heap_release body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval lookup_kvar]in E;rewrite H in E;destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as _ <-;split;reflexivity.
Qed.

Definition YdU1:=Yh guestFn_tx_put_u256.
Theorem YkZ5 {F} (s t:state 64 F)dst hp ret:
code s=Yi ->Ya s(strlit "dst")dst ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yy ->w2n dst+56<=dimword 64 ->
evaluate(YdU1,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k<=33 /\ret=ValWord(n2w k) /\globals t=globals s /\
forall a,(w2n a+8<=w2n dst \/w2n dst+k<=w2n a) ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C D Hp Hi Fit E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 L0)as ->.
destruct(Yly(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?st)=_=>set(m:=st)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ E0)as(vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & Allocate & E1 & ->).
unfold lookup_code in L1;rewrite(C:code m=Yi),Yet in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?st)=_=>set(alloc:=st)in * end.
assert(Bytes:Ya alloc(strlit "n")(n2w 32))by(unfold alloc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK alloc z1 _ tmp C Bytes Allocate)as(base & At & Room & Lim & -> & Mem1 & Gl1).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as <-.
lazymatch type of E1 with evaluate(_,?st)=_=>set(a1:=st)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ E1)as(vs & p2 & ls2 & sh2 & size & z2 & t2 & Args2 & L2 & Convert & E2 & ->).
assert(C1:code a1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
assert(D2:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(YaRv,One)))by(vm_compute;reflexivity).
assert(Tmp:Ya a1(strlit "tmp")hp)by(unfold a1,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval]in Args2;destruct(FLOOKUP(locals a1)(strlit "v"))as[arg|]in Args2;[|discriminate Args2];rewrite Tmp in Args2;injection Args2 as <-.
unfold lookup_code in L2;rewrite C1,D2 in L2;destruct(_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of Convert with evaluate(_,?st)=_=>set(conv:=st)in * end.
assert(Out:Ya conv(strlit "out")hp)by(unfold conv,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room32:w2n hp+32<=dimword 64)by(specialize(Room Hi);change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room;pose proof(w2n_lt(Yaa hp(n2w 32)));lia).
destruct(YbPi conv z2 hp size C1 Out Room32 Convert)as(len & -> & Small & Gl2 & Mem2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(a2:=st)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ E2)as(vs & p3 & ls3 & sh3 & width & z3 & t3 & Args3 & L3 & Encode & E3 & ->).
assert(C2:code a2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Convert)C1).
assert(D3:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
assert(Addr:Ya a2(strlit "dst")dst)by(unfold a2,a1,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Source:Ya a2(strlit "tmp")hp)by(unfold a2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tmp).
assert(Count:Ya a2(strlit "n")len)by(unfold a2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval]in Args3;rewrite Addr,Source,Count in Args3;injection Args3 as <-.
unfold lookup_code in L3;rewrite C2,D3 in L3;destruct(_ && _)%bool in L3;[injection L3 as <- <- <-|discriminate L3].
lazymatch type of Encode with evaluate(_,?st)=_=>set(enc:=st)in * end.
assert(De:Ya enc(strlit "dst")dst)by(unfold enc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ne:Ya enc(strlit "n")len)by(unfold enc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ya9A enc z3 dst len width C2 De Ne ltac:(lia)Fit Encode)as(k & Bound & -> & Gl3 & Mem3).
lazymatch type of E3 with evaluate(_,?st)=_=>set(a3:=st)in * end.
destruct(YaB(Call(Some(None,None))(strlit "heap_release")[loc "mark"])_ a3 t3 ret eq_refl E3)as(u & Release & Ret).
destruct(YbI _ _ _ _ _ Release Logic.I)as(vs & p4 & ls4 & sh4 & rv & z4 & Args4 & L4 & Exit & _ & ->).
assert(C3:code a3=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)C2).
assert(Saved:Ya a3(strlit "mark")hp)by(unfold a3,a2,a1,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP loc eval]in Args4;rewrite Saved in Args4;injection Args4 as <-.
unfold lookup_code in L4;rewrite C3,YbfC in L4;destruct(_ && _)%bool in L4;[injection L4 as <- <- <-|discriminate L4].
lazymatch type of Exit with evaluate(_,?st)=_=>set(rel:=st)in * end.
assert(MarkArg:Ya rel(strlit "m")hp)by(unfold rel,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YeZu rel z4 hp rv MarkArg Exit)as(Gl4 & Mem4).
assert(Width:Ya(set_locals(locals a3)z4)(strlit "w")(n2w k))by(unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yly _ _(loc "w") (n2w k)_ Width Ret)as(-> & ->).
exists k;split;[lia|split;[reflexivity|split]].
- change(globals z4=globals s);change(globals z4=globals z3 |+ (strlit "heap_ptr",ValWord hp))in Gl4.
change(globals z3=globals z2)in Gl3;change(globals z2=globals z1)in Gl2;rewrite Gl4,Gl3,Gl2,Gl1,FUPDATE_EQ.
apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;symmetry;exact Hp|reflexivity].
- intros cell A B;change(memory z4 cell=memory s cell);rewrite Mem4;change(memory z3 cell=memory s cell);rewrite Mem3 by exact A.
change(memory z2 cell=memory s cell);rewrite Mem2 by(destruct B;[left|right];lia);change(memory z1 cell=memory s cell);rewrite Mem1;reflexivity.
Qed.
End QDR.

Module QboE.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QtR QMr Qdw.
Import QSJ QDR.
Definition YaDe(e:exp 64):prog 64:=Call(Some(Some(Local,strlit "w"),None))(strlit "tx_put_u256")[loc "p";e].
Lemma Yg06 {F} (s u t:state 64 F) (base p top:word 64)e:
code s=Yi ->Ya s(strlit "p")p -> FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n Yy ->w2n base<=w2n p ->w2n p+56<=dimword 64 ->
evaluate(YaDe e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
exists n,1<=n<=33 /\Ya t(strlit "p")(p+n2w n)%w /\globals t=globals s /\
forall cell,w2n cell+8<=w2n base ->memory t cell=memory s cell.
Proof.
intros C P Hp Range Low Fit Call Advance.
rewrite evaluate_eqn in Call;cbn[YaDe evaluate_body OPT_MMAP loc eval]in Call;rewrite P in Call.
destruct(eval s e)as[scalar|]eqn:Arg in Call;[|discriminate Call].
assert(Fn:FLOOKUP Yi(strlit "tx_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(YdU1,One)))by(vm_compute;reflexivity).
cbn[OPTION_BIND]in Call;unfold lookup_code in Call;rewrite C,Fn in Call;destruct(_ && _)%bool in Call;[|discriminate Call].
destruct(clock s=?0)in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(YdU1,?st)]=>set(entry:=st)in * end.
destruct(evaluate(YdU1,entry))as[[r|]z]eqn:Run in Call;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as <-|discriminate Call].
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YkZ5 entry z p top _ C D Hp(proj2 Range)Fit Run)as(n & Bound & -> & G & Mem).
destruct(YcU _ _ _ _ Advance)as(v & Add & ->).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as <-.
exists n;split;[exact Bound|split;[|split;[exact G|intros cell Below;apply Mem;left;lia]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition scalar_field off:=panLang.Load(Comb[One;One;One;One])(increment(strlit "tx")(n2w off)).
Definition Ydhp:=match Yd9n with Seq _(Seq _ q)=>q|_=>Skip end.
Lemma Yan6:Yd9n=Seq(YaDe(scalar_field 16))(Seq cursor_advance Ydhp).
Proof. reflexivity. Qed.
End QboE.

Module QbmI.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QtR QMr Qdw.
Import QSJ QDR.
Import QboE.
Definition field_frame {F} (s t:state 64 F) (base:word 64)begin_ low high:=
exists stop,begin_+low<=stop<=begin_+high /\Ya t(strlit "p")(base+n2w stop)%w /\
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Definition YduZ {F} (s:state 64 F) (base top:word 64)offset:=
code s=Yi /\Ya s(strlit "p")(base+n2w offset)%w /\
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) /\w2n base<=w2n top<=w2n Yy.
Definition YbC9 {F} p low high:=forall(s t:state 64 F)base top offset,
YduZ s base top offset ->w2n base+offset+high+56<=dimword 64 ->
evaluate(p,s)=(None,t) ->field_frame s t base offset low high.

Lemma Yg08 {F} e(s u t:state 64 F)base top offset:
YduZ s base top offset ->w2n base+offset+33+56<=dimword 64 ->
evaluate(YaDe e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->field_frame s t base offset 1 33.
Proof.
intros(C & P & Hp & Range)Fit Call Step.
assert(Pos:w2n(base+n2w offset)%w=w2n base+offset)by(apply Yq;lia).
destruct(Yg06 s u t base _ top e C P Hp Range ltac:(lia)ltac:(lia)Call Step)as(n & Nn & T & G & Clean).
exists(offset+n);split;[lia|rewrite <-word_add_n2w,WORD_ADD_ASSOC;auto].
Qed.



Lemma Yg07 {F} e:@YbC9 F(Seq(YaDe e)cursor_advance)1 33.
Proof. intros s t base top off Inputs Fit E;destruct(Ya3 _ _ _ _ E)as(u & A & B);exact(Yg08 _ _ _ _ _ _ _ Inputs Fit A B). Qed.
Lemma Yk0k {F} e q lo hi:@YbC9 F q lo hi ->
@YbC9 F(Seq(YaDe e)(Seq cursor_advance q)) (1+lo) (33+hi).
Proof.
intros Tail s t base top off Inputs Fit E;destruct(Ya3 _ _ _ _ E)as(u & A & Rest).
destruct(Ya3 _ _ _ _ Rest)as(v & B & Q).
destruct(Yg08 e s u v base top off Inputs ltac:(lia)A B)as(j & J & P & G & Clean).
destruct Inputs as(C & _ & Hp & Range).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
destruct(Tail v t base top j ltac:(split;[exact Cv|split;[exact P|rewrite G;auto]])ltac:(lia)Q)as(k & K & T & G' & Clean').
exists k;split;[lia|split;[exact T|split;[congruence|intros a Low;exact(eq_trans(Clean' a Low)(Clean a Low))]]].
Qed.
Lemma field_choice {F} g a b al ah bl bh:@YbC9 F a al ah ->@YbC9 F b bl bh ->
@YbC9 F(If g a b) (N.min al bl)(N.max ah bh).
Proof.
intros A B s t base top off Inputs Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[v]| |]|];try discriminate E;destruct(negb _)in E.
- destruct(A _ _ _ _ _ Inputs ltac:(lia)E)as(k & Range & Rest);exists k;split;[lia|exact Rest].
- destruct(B _ _ _ _ _ Inputs ltac:(lia)E)as(k & Range & Rest);exists k;split;[lia|exact Rest].
Qed.
Definition fee_fields:=match Ydhp with Seq fees _=>fees|_=>Skip end.
Theorem YiJb {F}:@YbC9 F fee_fields 1 66.
Proof.
unfold fee_fields,Ydhp,Yd9n,Ycl4,YaNH,Yh;
cbn[guestFn_tx_encode_generic body].
exact(field_choice _ _ _ 1 33(1+1)(33+33) (Yg07 _) (Yk0k _ _ _ _(Yg07 _))).
Qed.

Definition Yhze:=match Ydhp with Seq _(Seq _(Seq _ rest))=>rest|_=>Skip end.
Definition YiVb:=Call(Some(Some(Local,strlit "w"),None))(strlit "rlp_encode_word")[loc "p";YGR 144].
End QbmI.

Module QSK.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QtR QMr Qdw.
Import QSJ QDR.
Import QboE.
Import QbmI.
Definition YgOT:=Yh guestFn_tx_put_to.
Lemma YkzA {F} (s t:state 64 F)dst ret:
code s=Yi ->Ya s(strlit "dst")dst ->w2n dst+56<=dimword 64 ->
evaluate(YgOT,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k<=21 /\ret=ValWord(n2w k) /\globals t=globals s /\YdA s t(w2n dst)k.
Proof.
intros C D Fit E;destruct(YdXg _ _ _ _ _ _ _ D E)as[(k & B & R)|Tail].
{ exists k;split;[lia|exact R]. }
rewrite evaluate_eqn in Tail;cbn[evaluate_body OPT_MMAP eval]in Tail;rewrite D in Tail.
destruct(FLOOKUP(locals s)(strlit "to"))as[to_|]in Tail;[|discriminate Tail];cbn[OPTION_BIND]in Tail.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0)in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(YLl,?st)]=>set(entry:=st)in * end.
destruct(evaluate(YLl,entry))as[[r|]z]eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _)in Tail;[discriminate Tail|injection Tail as -> <-].
assert(Base:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Len:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(Ya9A entry z dst(n2w 20)ret C Base Len ltac:(change(20<=55);lia)Fit Run).
Qed.

Definition YLT f(es:list(exp 64)):=Call(Some(Some(Local,strlit "w"),None))f es.
Lemma YapK {F} f es(s u:state 64 F):
evaluate(YLT f es,s)=(None,u) ->
exists vs pc ls sh val z,OPT_MMAP(eval s)es=Some vs /\lookup_code(code s)f vs=Some(pc,(ls,sh)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
u=set_var(strlit "w")val(set_locals(locals s)z).
Proof.
intro Call;rewrite evaluate_eqn in Call;cbn[YLT evaluate_body]in Call.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Call];destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate Call].
destruct(clock s=?0);[discriminate Call|];rewrite fix_clock_evaluate in Call.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as <-|discriminate Call].
eexists _,_,_,_,_,_;repeat split;eassumption.
Qed.

Lemma YaS8 {F} (s z t:state 64 F)p k:
Ya s(strlit "p")p ->
evaluate(cursor_advance,set_var(strlit "w")(ValWord(n2w k))(set_locals(locals s)z))=(None,t) ->
Ya t(strlit "p")(p+n2w k)%w /\globals t=globals z /\memory t=memory z.
Proof.
intros P A;destruct(YcU _ _ _ _ A)as(val & Add & ->).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as <-.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity|auto].
Qed.
Definition YeUM:=YLT(strlit "tx_put_to")[loc "p";YGR 152].
Lemma Ykzy {F} (s u t:state 64 F)base top off:
YduZ s base top off ->w2n base+off+21+56<=dimword 64 ->
evaluate(YeUM,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
field_frame s t base off 1 21.
Proof.
intros(C & P & _ & _)Fit E A.
destruct(YapK _ _ _ _ E)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord(base+n2w off)%w))in P;rewrite P in Args;destruct(eval s(YGR 152))as[recipient|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "tx_put_to")=Some([(strlit "dst",One);(strlit "to",One)],(YgOT,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")(base+n2w off)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pos:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;lia).
destruct(YkzA entry z _ val C D ltac:(lia)Run)as(k & Bound & -> & G & Clean).
destruct(YaS8 _ _ _ _ k P A)as(T & G' & M).
exists(off+k);split;[lia|split;[rewrite <-word_add_n2w,WORD_ADD_ASSOC;exact T|split;[exact(eq_trans G' G)|intros a Low;rewrite M;apply Clean;left;lia]]].
Qed.



Definition Yhzy:=match Yhze with Seq _(Seq _ q)=>q|_=>Skip end.
Definition YhIP:=match Yhzy with Seq _(Seq _ q)=>q|_=>Skip end.
End QSK.

Module Ql6.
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
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qakt Qat.
Lemma Yi2a {F} (s t:state 64 F)len ret:
code s=Yi ->Ya s(strlit "n")len ->
evaluate(Yh guestFn_rlp_header_len,s)=(Some(panSem.Return ret),t) ->
exists w,1<=w<=9 /\ret=ValWord(n2w w).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_header_len body evaluate_body]in E;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[v]| |]|];try discriminate E;destruct(negb _).
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;injection E as <- _;exists 1;split;[lia|reflexivity].
- rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & L & Measure & End & _).
cbn[OPT_MMAP eval]in Args;rewrite Nn in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(V:Ya entry(strlit "v")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yc6P entry z len val V Measure)as(n & -> & B).
lazymatch type of End with evaluate(_,?st)=_=>set(resumed:=st)in * end.
assert(R:eval resumed(Op asm.Add[Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ unfold resumed;cbn[eval OPT_MMAP loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(@ValWord 64(n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exists(1+n);split;[lia|exact(proj1(Yly _ _ _ _ _ R End))].
Qed.
Theorem Ycro {F} (s t:state 64 F)len ret:code s=Yi ->Ya s(strlit "payload_len")len ->
evaluate(Yh guestFn_rlp_list_header_len,s)=(Some(panSem.Return ret),t) ->
exists w,1<=w<=9 /\ret=ValWord(n2w w).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_list_header_len body evaluate_body OPT_MMAP eval]in E;rewrite Nn in E;cbn[OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "rlp_header_len")=Some([(strlit "n",One)],(Yh guestFn_rlp_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh _,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_rlp_header_len,entry))as[[r|]u]eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
apply(Yi2a entry u len ret C);[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Run].
Qed.
End Ql6.

Module QnR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Definition Yg8D(v:panSem.v 64):=exists n,v=ValWord(n2w n) /\ n<=33.
Lemma early_size {F} g n p:n<=33 ->@Yabt F Yg8D p ->
@Yabt F Yg8D(Seq(If g(panLang.Return(Const(n2w n)))Skip)p).
Proof.
intros Bound Rest s t val E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _);[rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;injection E as <- _;exists n;auto|].
rewrite(evaluate_eqn Skip)in E;exact(Rest s t val E).
Qed.
End QnR.

Module Qm0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Definition YxJ:=strlit "payload".


Definition YcLk:=match Yh guestFn__node_rlp_finish with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq(If _(Dec _ _ _(Seq p _))_)_)))))=>p|_=>panLang.Skip end.
Definition Ych7:=match YcLk with While _ p=>p|_=>panLang.Skip end.
Lemma YdLq {F} (s t:state 64 F)key n m:Ya s YxJ(n2w n) ->Ya s key(n2w m) ->
evaluate(Assign Local YxJ(Op Add[Var Local YxJ;Var Local key]),s)=(None,t) ->
Ya t YxJ(n2w(n+m)).
Proof.
intros Nn Mm E;destruct(YcU _ _ _ _ E)as(v & A & ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Nn,Mm in A.
change(Some(@ValWord 64(n2w n+(n2w m+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0),word_add_n2w in A;injection A as <-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qm0.

Module QoA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Definition YaTs:=match Yh guestFn__node_rlp_begin with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ p))))=>p|_=>panLang.Skip end.
Definition Yees {F} (s t:state 64 F)fr:=
memory t(fr+n2w 40)%w=panSem.Word(n2w 0) /\forall a,
a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Lemma YiQD {F} (s t:state 64 F)fr ret:
Ya s(strlit "fr")fr ->Ya s(strlit "cbuf")(n2w 0) ->
Ya s(strlit "clen")(n2w 0) ->Ya s YxJ(n2w 0) ->
evaluate(YaTs,s)=(Some(panSem.Return ret),t) ->Yees s t fr.
Proof.
intros Fr Buf Len Pay E.
destruct(YcM _ _ _ _ _ _ E)as(u & A & E1).
destruct(YcM _ _ _ _ _ _ E1)as(v & B & E2).
destruct(YcM _ _ _ _ _ _ E2)as(z & C & Ret).
pose proof(YoG _ _ _ Ret)as ->.
assert(Lu:locals u=locals s)by(lazymatch type of A with evaluate(?p,_)=_=>apply fmap_eq_flookup;intro k;exact(Ybl k p eq_refl s u None A I)end).
assert(Lv:locals v=locals s)by(lazymatch type of B with evaluate(?p,_)=_=>rewrite <-Lu;apply fmap_eq_flookup;intro k;exact(Ybl k p eq_refl u v None B I)end).
assert(Fu:Ya u(strlit "fr")fr)by(unfold Ya;rewrite Lu;exact Fr).
assert(Fv:Ya v(strlit "fr")fr)by(unfold Ya;rewrite Lv;exact Fr).
assert(L:Ya u(strlit "clen")(n2w 0))by(unfold Ya;rewrite Lu;exact Len).
assert(P:Ya v YxJ(n2w 0))by(unfold Ya;rewrite Lv;exact Pay).
destruct(YbE s u _(Var Local(strlit "cbuf"))_(n2w 0) (Ybc s _ fr(n2w 24)Fr)Buf A)as(_ & _ & OtherA).
destruct(YbE u v _(Var Local(strlit "clen"))_(n2w 0) (Ybc u _ fr(n2w 32)Fu)L B)as(_ & _ & OtherB).
destruct(YbE v z _(Var Local(strlit "payload"))_(n2w 0) (Ybc v _ fr(n2w 40)Fv)P C)as(_ & Cell & OtherC).
split;[exact Cell|intros a D1 D2 D3;change(memory z a=memory s a);rewrite OtherC,OtherB,OtherA by assumption;reflexivity].
Qed.

Definition YaFD:=panLang.Load One(increment(strlit "node")(n2w 0)):exp 64.
Theorem Ygak {F} (s t:state 64 F)fr ret:Ya s(strlit "fr")fr ->
eval s YaFD=Some(ValWord(n2w 3)) ->
evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
Yees s t fr.
Proof.
intros Fr Tag E;destruct(returned_decl _ _ _ _ _ _ _ E)as(tag & u & Read & A & ->).
change(eval s YaFD=Some tag)in Read;rewrite Tag in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(x & v & [= <-] & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(y & z & [= <-] & C & ->).
destruct(returned_decl _ _ _ _ _ _ _ C)as(zz & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(K:Ya entry(strlit "k")(n2w 3))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body eval]in Run;rewrite K in Run;change(evaluate(YaTs,entry)=(Some(panSem.Return ret),last))in Run ||
(change(evaluate(panLang.Skip,entry))with(None,entry)in Run;change(evaluate(YaTs,entry)=(Some(panSem.Return ret),last))in Run).
change(Yees entry last fr);eapply YiQD;[| | | |exact Run];
unfold entry,YxJ,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr || reflexivity.
Qed.
End QoA.

Module Qo1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qlt Qag.
Definition Yfhh:exp 64:=panLang.Load One(increment(strlit "node")(n2w 168)).
Definition Yfhe:exp 64:=panLang.Load One(increment(strlit "node")(n2w 160)).
Definition Yfhb:=DecCall(strlit "vl2")One(strlit "rlp_value_encoded_len")[Yfhe;Yfhh]
(Assign Local YxJ(Op Add[Var Local YxJ;Var Local(strlit "vl2")])).
Definition Y9S:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YcLk Yfhb).




Definition scan_readers:=map strlit["node_ref_len";"mpt_fail"].
Lemma Yg1O {F}:@Y1L F YcLk.
Proof. apply(Ycq6(reader_env scan_readers) (YaAf scan_readers ltac:(vm_compute;reflexivity)));
vm_compute;reflexivity. Qed.
End Qo1.

Module Qag7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.








Definition Ya4f:exp 64:=Op asm.Add[Var Local(strlit "hl");Var Local(strlit "payload")].
Definition buffer_tail:=match Yh guestFn__node_rlp_finish with
| Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ p)))))))=>p|_=>Skip end.
Definition YaVo:=DecCall(strlit "buf")One(strlit "alloc")[Ya4f]buffer_tail.
End Qag7.

Module Qnm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qlt Qag.
Import Qo1 Qag7.
Definition YiHW:=panLang.Load One(increment(strlit "node")(n2w 48)):exp 64.
Definition Yaag:=DecCall(strlit "rl")One(strlit "node_ref_len")[YiHW]
(Assign Local YxJ(Op Add[Var Local YxJ;Var Local(strlit "rl")])).
Definition YLS tag(p:prog 64):=If(Cmp Equal(Var Local(strlit "k"))(panLang.Const(n2w tag)))p panLang.Skip.
End Qnm.

Module Qoo.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import QaC QhQ Qaj QaZw.

Import Qb7Q.
Import QA2 Qh2 Qav Qog QcE QaB QaX QaP QZn.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Lemma Yib1 {F} (s t:state 64 F)start:
Ya s(strlit "o")start ->evaluate(While compact_guard Yai3,s)=(None,t) ->
exists last,Ya t(strlit "o")last /\w2n last+clock t<=w2n start+clock s.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t start Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t start Fuel O E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s compact_guard)as[[[w]| | ]|];try discriminate E.
destruct(negb _)eqn:A;[|injection E as <-;exists start;split;[exact O|lia]].
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yai3,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(YY6 Yai3 eq_refl _ _ _ Step);destruct r;contradiction || discriminate E. }
pose proof(Yor(strlit "o")Yai3 1 eq_refl(dec_clock s)start O)as Next;rewrite Step in Next.
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
destruct(IH(clock mid)ltac:(lia)mid t _ eq_refl Next E)as(last & At & End).
assert(D:w2n(start+n2w 1)%w<=w2n start+1)by(change((w2n start+1)mod dimword 64<=w2n start+1);apply N.Div0.mod_le).
exists last;split;[exact At|lia].
Qed.
Theorem Yh6X {F} (s t:state 64 F)ret:mapped s ->
evaluate(YbEq,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w /\w2n w<=heapEnd+2.
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E)as(flag & u & _ & R1 & _).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(i & v & _ & R2 & _).
lazymatch type of R2 with evaluate(Seq ?p _,_)=_=>assert(NoEarly:forall(a b:state 64 F)val,evaluate(p,a)<>(Some(panSem.Return val),b))end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn[evaluate_body]in Early.
destruct(eval a _)as[[[w]| | ]|];try discriminate Early;destruct(negb _)in Early;
lazymatch type of Early with evaluate(?p,_)=_=>exact(YY6 p eq_refl _ _ _ Early)end. }
destruct(Ydl _ _ _ _ _ NoEarly R2)as(before & Setup & Rest).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(o & z & [= <-] & R3 & _).
destruct(Ydl _ _ _ _ _(fun a b val Early=>Ybvo compact_guard Yai3(YY6 Yai3 eq_refl)a b _ Early)R3)as(endst & Loop & Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(While compact_guard Yai3,entry)=(None,endst))in Loop.
assert(Init:Ya entry(strlit "o")(n2w 1))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yib1 entry endst _ Init Loop)as(w & W & Size).
assert(B:@Ysi F(While compact_guard Yai3)(1+heapEnd)).
{ apply(Ygfl "nibs" _ _ 2);[exact YfFW|..];vm_compute;repeat split;discriminate || reflexivity. }
pose proof(B entry None endst(YP _ _ _ _ Setup M)Loop ltac:(discriminate))as Clock.
exists w;split;[rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite W in Ret;destruct(_<=?_)in Ret;[now injection Ret|discriminate]|change(w2n(n2w 1:word 64))with 1 in Size;lia].
Qed.
End Qoo.

Module Qna.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Lemma YbGP {F} (s:state 64 F)key ptr off w got:
Ya s key ptr ->memory s(ptr+n2w off)%w=panSem.Word w ->
eval s(panLang.Load One(increment key(n2w off)))=Some(ValWord got) ->got=w.
Proof.
intros Ptr Cell Read;cbn[eval]in Read;rewrite(Ybc _ _ _ _ Ptr)in Read;
cbn[ValWord mem_load mem_load_f]in Read.
destruct(classical_dec _);[rewrite Cell in Read;now injection Read|discriminate].
Qed.
End Qna.

Module QoN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Lemma Ygn4:FLOOKUP Yi(strlit "nibble_list_to_compact")=Some([(strlit "nibs",One);(strlit "n",One);(strlit "is_leaf",One);(strlit "dst",One)],(YbEq,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ygn5:FLOOKUP Yi(strlit "rlp_bytes_encoded_len")=Some([(strlit "first_byte",One);(strlit "n",One)],(Yh guestFn_rlp_bytes_encoded_len,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Lemma Yh65 {F} (s t:state 64 F)args:mapped s ->
evaluate(panLang.Call(Some(Some(Local,strlit "clen"),None))(strlit "nibble_list_to_compact")args,s)=(None,t) ->
exists w,Ya t(strlit "clen")w /\w2n w<=heapEnd+2.
Proof.
intros M E;destruct(YqM _ _ _ _ _ E)as(vs & b & ls & rt & val & z & _ & L & Run & ->).
unfold lookup_code in L;rewrite(proj1 M),Ygn4 in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yh6X entry _ _ M Run)as(w & -> & B).
exists w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact B].
Qed.
Definition YeiY:=match Yh guestFn__node_rlp_begin with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _(Dec _ _ _(Seq _(Dec _ _ _(Seq _ program))))_)_))))=>program|_=>panLang.Skip end.
End QoN.

Module QoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import QoN.
Definition Ybrq:=match Yh guestFn__node_rlp_begin with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))))=>p|_=>panLang.Skip end.
End QoO.

Module QpC.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import QaC QhQ Qaj QaZw.

Import Qb7Q.
Import QA2 Qh2 Qav Qog QcE QaB QaX QaP QZn.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Import Qdz Qbc QZ QaY QaJ QbN.
Lemma Yh68 {F} (s t:state 64 F)dst o len:
Ya s(strlit "dst")dst ->Ya s(strlit "o")o ->w2n o<len ->w2n dst+len<=dimword 64 ->
evaluate(Yai3,s)=(None,t) ->YdA s t(w2n dst)len.
Proof.
intros D O Below Room Run;destruct(Ya3 _ _ _ _ Run)as(u & Store & Tail).
assert(Addr:eval s(Op Add[Var Local(strlit "dst");Var Local(strlit "o")])=Some(ValWord(dst+o)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite D,O;change(Some(ValWord(dst+(o+n2w 0))%w)=Some(ValWord(dst+o)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(At:w2n(dst+o)%w=w2n dst+w2n o)by(rewrite <-(n2w_w2n o)at 1;apply Yq;lia).
destruct(YDQ _ _ s u(dst+o)%w(w2n dst)len Addr ltac:(lia)Store)as(_ & _ & Keep).
destruct(Ya3 _ _ _ _ Tail)as(v & A & B).
destruct(YcU _ _ _ _ A)as(x & _ & ->);destruct(YcU _ _ _ _ B)as(y & _ & ->);exact Keep.
Qed.
Lemma YdnU {F} key delta(s t:state 64 F)w:counter_effect key Yai3=Some delta ->
Ya s key w ->evaluate(Yai3,s)=(None,t) ->Ya t key(w+n2w delta)%w.
Proof. intros Check W Run;pose proof(Yor key Yai3 _ Check s w W)as Next;rewrite Run in Next;exact Next. Qed.
Lemma Yh67 {F} (s t:state 64 F)dst n i o:
Ya s(strlit "dst")dst ->Ya s(strlit "n")n ->Ya s(strlit "i")i ->
Ya s(strlit "o")o ->2*w2n o<=w2n i+2 ->w2n n+2<dimword 64 ->
w2n dst+(w2n n/2+2)<=dimword 64 ->
evaluate(While compact_guard Yai3,s)=(None,t) ->
YdA s t(w2n dst)(w2n n/2+2).
Proof.
remember(clock s)as fuel;revert s t i o Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i o Fuel D Nn I0 O Count Fit Space Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s compact_guard)as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection Run as <-;intros a _;reflexivity].
destruct(lower_true s _ _ _ G ltac:(intro Z;subst w;discriminate Active))as(idx & lim & Ix & Nx & Less).
unfold Ya in Ix;rewrite I0 in Ix;injection Ix as <-;change(FLOOKUP(locals s)(strlit "n")=Some(ValWord lim))in Nx;rewrite Nn in Nx;injection Nx as <-.
destruct(clock s=?0)eqn:Empty;[discriminate Run|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yai3,dec_clock s))as[[r|]mid]eqn:Step;
[pose proof(YY6 Yai3 eq_refl _ _ _ Step);destruct r;contradiction || discriminate Run|].
assert(Off:w2n o<w2n n/2+2)by lia.
pose proof(Yh68(dec_clock s)mid dst o _ D O Off Space Step)as First.
pose proof(YdnU(strlit "i")2(dec_clock s)mid i eq_refl I0 Step)as NextI.
pose proof(YdnU(strlit "o")1(dec_clock s)mid o eq_refl O Step)as NextO.
pose proof(YdnU(strlit "n")0(dec_clock s)mid n eq_refl Nn Step)as NextN.
pose proof(YdnU(strlit "dst")0(dec_clock s)mid dst eq_refl D Step)as NextD.
rewrite(proj1 WORD_ADD_0)in NextD,NextN.
pose proof(evaluate_clock _ _ _ _ Step)as Clock;cbn[clock dec_clock set_clock]in Clock.
assert(Ratio:2*w2n(o+n2w 1)%w<=w2n(i+n2w 2)%w+2)by(rewrite !Yq by lia;lia).
pose proof(IH(clock mid)ltac:(lia)mid t _ _ eq_refl NextD NextN NextI NextO Ratio Fit Space Run)as Later.
intros a Away;rewrite Later by exact Away;exact(First a Away).
Qed.

Import Qjl Qi3.
Definition compact_first_byte:=match YbEq with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Lemma YiMD {F} (s t:state 64 F)dst len:
Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w 0) ->0<len ->
evaluate(compact_first_byte,s)=(None,t) ->YdA s t(w2n dst)len /\
(exists i,Ya t(strlit "i")i) /\ forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros D I0 Pos E;destruct(YbfW _ _ _ _ _ E)as[Even|Odd].
- destruct(YDQ(Var Local(strlit "dst"))_ s t dst(w2n dst)len D ltac:(lia)Even)as(Loc & _ & Keep);
split;[exact Keep|split;[exists(n2w 0);unfold Ya;rewrite Loc;exact I0|intros;rewrite Loc;reflexivity]].
- destruct(Ya3 _ _ _ _ Odd)as(u & Byte & Assign).
destruct(YDQ(Var Local(strlit "dst"))_ s u dst(w2n dst)len D ltac:(lia)Byte)as(Loc & _ & Keep).
destruct(YcU _ _ _ _ Assign)as(v & [= <-] & ->);split;[exact Keep|split;[exists(n2w 1);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence]].
Qed.
Theorem Yh6Y {F} (s t:state 64 F)dst n ret:
Ya s(strlit "dst")dst ->Ya s(strlit "n")n ->w2n n+2<dimword 64 ->
w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(YbEq,s)=(Some(panSem.Return ret),t) ->
YdA s t(w2n dst)(w2n n/2+2).
Proof.
intros D Nn Fit Space E;destruct(returned_decl _ _ _ _ _ _ _ E)as(flag & u & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(i & v & [= <-] & R2 & ->).
lazymatch type of R2 with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in *;assert(NoEarly:forall(a b:state 64 F)val,evaluate(p,a)<>(Some(panSem.Return val),b))end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn[evaluate_body]in Early.
destruct(eval a _)as[[[w]| | ]|];try discriminate Early;destruct(negb _)in Early;
lazymatch type of Early with evaluate(?p,_)=_=>exact(YY6 p eq_refl _ _ _ Early)end. }
destruct(Ydl _ _ _ _ _ NoEarly R2)as(before & Setup & Rest).
change(evaluate(compact_first_byte,entry)=(None,before))in Setup.
assert(De:Ya entry(strlit "dst")dst /\Ya entry(strlit "n")n /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YiMD _ _ _(w2n n/2+2) (proj1 De)(proj2(proj2 De))ltac:(lia)Setup)as(First & (index & Ix) & Other).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(o & z & [= <-] & R3 & ->).
destruct(Ydl _ _ _ _ _(fun a b val Early=>Ybvo compact_guard Yai3(YY6 Yai3 eq_refl)a b _ Early)R3)as(last & Loop & Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(row:=st)in * end.
assert(LoopKeys:Ya row(strlit "dst")dst /\Ya row(strlit "n")n /\Ya row(strlit "i")index /\Ya row(strlit "o")(n2w 1)).
{ unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite(Other(strlit "dst")ltac:(discriminate)),(Other(strlit "n")ltac:(discriminate));unfold Ya in *;intuition. }
destruct LoopKeys as(Dr & Nr & Ir & Or).
pose proof(Yh67 row last dst n index(n2w 1)Dr Nr Ir Or ltac:(change(2<=w2n index+2);lia)Fit Space Loop)as Tail.
pose proof(YLD _ _ _ _ Ret)as ->.
intros a Away;change(memory last a=memory s a);rewrite Tail by exact Away;exact(First a Away).
Qed.
End QpC.

Module QoP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import QoN.
Definition YeER:exp 64:=panLang.Load One(increment(strlit "node")(n2w 56)).
Definition YeES:exp 64:=panLang.Load One(increment(strlit "node")(n2w 48)).
Definition YghH:=DecCall(strlit "vl")One(strlit "rlp_value_encoded_len")[YeES;YeER]
(Assign Local YxJ(Op Add[Var Local YxJ;Var Local(strlit "vl")])).





Import QoO.
Definition YcLP:=match YeiY with Seq p _=>p|_=>panLang.Skip end.


Lemma Yfys {F}:@Y8A F(strlit "rlp_bytes_encoded_len").
Proof. apply(YsA 4);vm_compute;reflexivity. Qed.
Local Opaque Yi.
End QoP.

Module QoV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Definition Yci3(n:word 64):word 64:=(word_lsr n 1+n2w 2)%w.
Lemma YfFX n:w2n(Yci3 n)=w2n n/2+2.
Proof.
assert(H:w2n(word_lsr n 1)=w2n n/2)by(rewrite w2n_lsr;reflexivity).
unfold Yci3;rewrite Yq;[now rewrite H|rewrite H;pose proof(w2n_lt n);change(dimword 64)with 18446744073709551616 in *;lia].
Qed.
Definition Yb80:=match Ybrq with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Lemma YgTM {F} (s t:state 64 F)hp n:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "nlen")n ->evaluate(Yb80,s)=(None,t) ->
Ya t(strlit "cbuf")hp /\memory t=memory s /\w2n hp+(w2n n/2+2)<=w2n Yy /\w2n n+2<dimword 64.
Proof.
intros C Hp Fit Nn E;destruct(YqM _ _ _ _ _ E)as(vs & b & ls & rt & val & z & Args & L & Run & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nn in Args.
change(Some[ValWord(word_lsr n 1+(n2w 2+n2w 0))%w]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-.
change(lookup_code(code s)(strlit "alloc")[ValWord(Yci3 n)]=Some(b,(ls,rt)))in L.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YdK entry z(Yci3 n)val C eq_refl Run)as(p & Old & Room & End & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Fit);rewrite YfFX in Room.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Mem|split;[lia|]]].
change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia.
Qed.

Local Opaque Yi.
Theorem compact_call_range {F} (s t:state 64 F)dst n:
code s=Yi ->Ya s(strlit "cbuf")dst ->Ya s(strlit "nlen")n ->
w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->
evaluate(YcLP,s)=(None,t) ->
YdA s t(w2n dst)(w2n n/2+2).
Proof.
intros C Buf Len Fit Space E;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & rt & value & z & Args & L & Run & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "node")(n2w 32));Var Local(strlit "nlen");Var Local(strlit "isl");Var Local(strlit "cbuf")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One _))as[ptr|];[|discriminate Args].
change(eval s(Var Local(strlit "nlen"))=Some(ValWord n))in Len;change(eval s(Var Local(strlit "cbuf"))=Some(ValWord dst))in Buf.
rewrite Len,Buf in Args;destruct(eval s(Var Local(strlit "isl")))as[leaf|];[|discriminate Args];injection Args as <-.
change(lookup_code(code s)(strlit "nibble_list_to_compact")[ptr;ValWord n;leaf;ValWord dst]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite C,Ygn4 in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
exact(Yh6Y entry z dst n value eq_refl eq_refl Fit Space Run).
Qed.
End QoV.

Module Qoe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU QZn Qex.
Open Scope N_scope.


Import QaP.
Definition YH3 {F} (s:state 64 F)key:=option_map(@shape_of 64) (FLOOKUP(locals s)key).
Definition YeDl {F} key(p:prog 64) := forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) -> resumes r -> YH3 t key=YH3 s key.
Lemma YlLR {F} key g b : @YeDl F key b -> @YeDl F key(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[|injection E as <- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;contradiction].
all: first[injection E as <- <-;exact(body _ _ _ B Logic.I)|
rewrite(IH(clock u)ltac:(lia)u eq_refl t r E ok);exact(body _ _ _ B Logic.I)].
Qed.
Fixpoint shape_checked(p:prog 64) : bool :=
match p with
| Assign Local name _=>true
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>shape_checked b
| Seq a b | If _ a b=>shape_checked a && shape_checked b
| Call(Some(None,None))_ _=>true
| Call(Some(Some(Local,name),None))_ _=>true
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | Assign Global _ _=>true
| _=>false end.
Lemma YgUP {F} key name(s u t:state 64 F) :
YH3 u key=YH3 t key ->
(key<>name -> YH3 t key=YH3 s key) ->
option_map(@shape_of 64)(FLOOKUP(res_var(locals u) (name,FLOOKUP(locals s)name))key)=YH3 s key.
Proof. intros E same;unfold YH3 in *;rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[reflexivity|rewrite E;apply same,D]. Qed.
Lemma YfCF {F} key name(st:state 64 F)value:
is_valid_value st Local name value=true ->YH3(set_var name value st)key=YH3 st key.
Proof.
unfold is_valid_value,YH3;cbn[lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[->|];[|reflexivity].
destruct(FLOOKUP(locals st)key);[|discriminate];intro H;apply bool_decide_spec in H;cbn;congruence.
Qed.
Lemma YaKV {F} key p : shape_checked p=true -> @YeDl F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply YlLR,IHp,C].
all: intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
eapply(YgUP key m st u);[exact(IHp C _ _ _ B ok)|].
intros D;unfold YH3;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as <- <-;contradiction];destruct(is_valid_value _ _ _ _)eqn:V;[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[apply YfCF,V|reflexivity].
- destruct(eval st e)as[[[w]|xs|nm xs]|],(eval st e0);try solve[injection E as <- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+ injection E as <- <-;exact(IHp1 A _ _ _ U ok).
+ rewrite(IHp2 B _ _ _ E ok);exact(IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ E ok)|exact(IHp2 B _ _ _ E ok)].
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all: destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- <-;contradiction];
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as <- <-;contradiction];
destruct(negb _);[injection E as <- <-;contradiction|].
+ destruct(is_valid_value _ _ _ _)eqn:V;[|injection E as <- <-;contradiction];injection E as <- <-.
exact(YfCF key name st v V).
+ injection E as <- <-;reflexivity.
- destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as <- <-.
eapply(YgUP key m st u);[exact(IHp C _ _ _ U ok)|].
intros D;unfold YH3;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as <- <-;contradiction];destruct(_ && _)%bool;injection E as <- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;contradiction.
Qed.
End Qoe.

Module QoR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Definition Yb3z:=match YeiY with Seq _ p=>p|_=>panLang.Skip end.
Lemma YdFZ {F}:@Y1L F Yb3z.
Proof.
apply(YRz(arithmetic_function 5)(YsA 5));vm_compute;reflexivity.
Qed.
Definition YaPS(base cell:word 64):=w2n cell+8<=w2n base \/ w2n Yy<=w2n cell.
Theorem YgFV {F} (s t:state 64 F)hp:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
evaluate(Ybrq,s)=(None,t) ->
forall a,YaPS hp a ->memory t a=memory s a.
Proof.
intros Code Hp Fit Run;destruct(YdH _ _ _ _ _ _ Run)as(n & u & Read & R1 & ->).
destruct(Yhm _ _ _ Read)as(nw & ->).
destruct(Ya3 _ _ _ _ R1)as(allocated & Alloc & R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Yb80,entry)=(None,allocated))in Alloc.
assert(Nlen:Ya entry(strlit "nlen")nw)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgTM entry allocated hp nw Code Hp Fit Nlen Alloc)as(Buf & Same & Space & Nfit).
destruct(YdH _ _ _ _ _ _ R2)as(leaf & last & _ & R3 & ->).
destruct(Ya3 _ _ _ _ R3)as(mid & Mark & Pair).
lazymatch type of Mark with evaluate(?p,?st)=_=>set(flag_entry:=st)in *;set(mark:=p)in * end.
assert(CodeA:code allocated=Yi)by exact(eq_trans(evaluate_code_invariant _ entry _ _ Alloc)Code).
assert(Mem:memory mid=memory flag_entry).
{ refine(f_equal fst(Yf6 _ Qcv.YgZ mark eq_refl flag_entry mid None CodeA Mark)). }
assert(CodeM:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ flag_entry _ _ Mark)CodeA).
assert(Bm:Ya mid(strlit "cbuf")hp).
{ unfold Ya;rewrite(Ybl(strlit "cbuf")mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf. }
assert(Nm:Ya mid(strlit "nlen")nw).
{ unfold Ya;rewrite(Ybl(strlit "nlen")mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
rewrite(Ybl(strlit "nlen")Yb80 eq_refl _ _ _ Alloc I);exact Nlen. }
destruct(Ya3 _ _ _ _ Pair)as(encoded & Compact & Measure).
pose proof(compact_call_range mid encoded hp nw CodeM Bm Nm Nfit ltac:(pose proof(w2n_lt Yy);lia)Compact)as Range.
assert(C:code encoded=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compact)CodeM).
pose proof(f_equal fst(YdFZ encoded last None C Measure))as After.
intros a Away;change(memory last a=memory s a);change(memory last=memory encoded)in After;rewrite After,Range.
- rewrite Mem;change(memory allocated a=memory s a);rewrite Same;reflexivity.
- unfold YaPS in Away;lia.
Qed.
End QoR.

Module QiQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qnm Qlt Qag Qjl.
Import Qa7 QZ.
Definition Yh0Q:=match YbeJ with Seq _(Seq _(Seq _ tail))=>tail|_=>panLang.Skip end.
Definition Ych5(parent node:word 64):YavD:=[(0,parent);(8,node);(16,n2w 0)].
Lemma header_store {F} (s t:state 64 F)key q off e v:
Ya s key q ->eval s e=Some(ValWord v) ->
evaluate(panLang.Store(increment key(n2w off))e,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\
forall a,memory t a=if decide(a=(q+n2w off)%w)then panSem.Word v else memory s a.
Proof.
intros Base Value Run;pose proof(YbE s t _ e _ v(Ybc s key q(n2w off)Base)Value Run)as(_ & Cell & Away).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybc _ _ _ _ Base),Value in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _);[|discriminate].
injection Run as <-;split;[reflexivity|split;[reflexivity|]];intro a;destruct(decide _)as[->|N];auto.
Qed.
Theorem YdmR {F} (s t:state 64 F)q parent node:
Ya s(strlit "cf")q ->Ya s(strlit "top")parent ->Ya s(strlit "child")node ->
evaluate(YbeJ,s)=(None,t) ->
exists u,evaluate(Yh0Q,u)=(None,t) /\ locals u=locals s /\ globals u=globals s /\ code u=code s /\
forall a,memory u a=written_value q(Ych5 parent node)a(memory s a).
Proof.
intros Cf Top Node Run.
destruct(Ya3 _ _ _ _ Run)as(x & A & R1);destruct(Ya3 _ _ _ _ R1)as(y & B & R2);
destruct(Ya3 _ _ _ _ R2)as(u & D & Tail).
destruct(header_store s x _ q 0(Var Local(strlit "top"))parent Cf Top A)as(Lx & Gx & Mx).
assert(Cx:Ya x(strlit "cf")q)by(unfold Ya;rewrite Lx;exact Cf).
assert(Nx:Ya x(strlit "child")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ q 8(Var Local(strlit "child"))node Cx Nx B)as(Ly & Gy & My).
assert(Cy:Ya y(strlit "cf")q)by(unfold Ya;rewrite Ly,Lx;exact Cf).
destruct(header_store y u _ q 16(panLang.Const(n2w 0)) (n2w 0)Cy eq_refl D)as(Lu & Gu & Mu).
exists u;split;[exact Tail|split;[congruence|split;[congruence|split]]].
- exact(eq_trans(evaluate_code_invariant _ _ _ _ D)(eq_trans(evaluate_code_invariant _ _ _ _ B)(evaluate_code_invariant _ _ _ _ A))).
-
intro a;rewrite Mu,My,Mx;reflexivity.
Qed.

Import Qol.


Lemma YdyP q parent node a old:w2n q+48<=dimword 64 ->(w2n a<w2n q \/w2n q+48<=w2n a) ->
written_value q(Ych5 parent node)a old=old.
Proof.
intros Room Away;cbn[Ych5 written_value];repeat match goal with |-context[decide ?p]=>destruct(decide p)as[Eq|?];[subst a;rewrite Yq in Away by lia;lia|]end;reflexivity.
Qed.
Lemma YbUy:FLOOKUP Yi(strlit "_node_rlp_begin")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_begin,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
End QiQ.

Module Qpm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Lemma YbzS {F} (s t:state 64 F)p key w:
shape_checked p=true ->Ya s key w ->evaluate(p,s)=(None,t) ->exists v,Ya t key v.
Proof.
intros Q W Run;pose proof(YaKV key p Q s t None Run I)as Shape;unfold YH3 in Shape;rewrite W in Shape.
destruct(FLOOKUP(locals t)key)as[[[v]| |]|]eqn:V;try discriminate Shape;exists v;exact V.
Qed.
Lemma YhJm {F} (s t:state 64 F)fr buf len pay ret:
Ya s(strlit "fr")fr ->Ya s(strlit "cbuf")buf ->Ya s(strlit "clen")len ->Ya s YxJ pay ->
evaluate(YaTs,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros Fr Buf Len Pay E;destruct(YcM _ _ _ _ _ _ E)as(u & A & E1).
destruct(YcM _ _ _ _ _ _ E1)as(v & B & E2).
destruct(YcM _ _ _ _ _ _ E2)as(z & D & Ret).
pose proof(YoG _ _ _ Ret)as ->.
destruct(header_store s u _ fr 24(Var Local(strlit "cbuf"))buf Fr Buf A)as(Lu & Gu & Mu).
assert(FrU:Ya u(strlit "fr")fr)by(unfold Ya;rewrite Lu;exact Fr).
assert(L:Ya u(strlit "clen")len)by(unfold Ya;rewrite Lu;exact Len).
destruct(header_store u v _ fr 32(Var Local(strlit "clen"))len FrU L B)as(Lv & Gv & Mv).
assert(FrV:Ya v(strlit "fr")fr)by(unfold Ya;rewrite Lv;exact FrU).
assert(P:Ya v YxJ pay)by(unfold Ya;rewrite Lv,Lu;exact Pay).
destruct(header_store v z _ fr 40(Var Local YxJ)pay FrV P D)as(_ & Gz & Mz).
split;[change(globals z=globals s);congruence|intros a N1 N2 N3;change(memory z a=memory s a);rewrite Mz,Mv,Mu;repeat destruct(decide _);congruence].
Qed.
Theorem Ydjt {F} (s t:state 64 F)hp fr ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "fr")fr ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
forall a,YaPS hp a ->a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros M Hp Fit Fr E;destruct(returned_decl _ _ _ _ _ _ _ E)as(tag & u & Read & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(x & v & [= <-] & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(y & z & [= <-] & C & ->).
destruct(returned_decl _ _ _ _ _ _ _ C)as(cl & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in *;set(choose:=p)in *;
destruct(Ydl choose _ _ _ _(fun a b v R=>Ywh choose eq_refl a b(Some(panSem.Return v))R)Run)as(mid & Prepare & Stores)end.
assert(Initial:Ya entry(strlit "cbuf")(n2w 0) /\Ya entry(strlit "clen")(n2w 0) /\Ya entry YxJ(n2w 0)).
{ unfold entry,Ya,YxJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Initial as(Buf & Len & Pay).
destruct(YbzS entry mid choose _ _ eq_refl Buf Prepare)as(b & Wb);
destruct(YbzS entry mid choose _ _ eq_refl Len Prepare)as(l & Wl);
destruct(YbzS entry mid choose _ _ eq_refl Pay Prepare)as(p & Wp).
assert(Fm:Ya mid(strlit "fr")fr).
{ unfold Ya;rewrite(Ybl(strlit "fr")choose eq_refl _ _ _ Prepare I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
destruct(YhJm mid last fr b l p _ Fm Wb Wl Wp Stores)as[_ Writes].
intros a Away N1 N2 N3;change(memory last a=memory s a);rewrite Writes by assumption.
destruct(YpI _ _ entry mid Prepare)as[(w & _ & _ & Exec)| ->];[exact(YgFV entry mid hp M Hp Fit Exec a Away)|reflexivity].
Qed.
End Qpm.

Module Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Theorem Yjcv {F} (s t:state 64 F)q parent node hp:
code s=Yi ->Ya s(strlit "cf")q ->Ya s(strlit "top")parent ->Ya s(strlit "child")node ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy -> w2n Yy<=w2n q ->w2n q+48<=dimword 64 ->
evaluate(YbeJ,s)=(None,t) ->
Ya t(strlit "top")q /\
memory t q=panSem.Word parent /\memory t(q+n2w 8)%w=panSem.Word node /\
forall a,YaPS hp a ->w2n a<w2n q \/w2n q+48<=w2n a ->memory t a=memory s a.
Proof.
intros C Cf Top Node Hp Bounded High Fit E;destruct(YdmR s t q parent node Cf Top Node E)as(u & Tail & Lu & Gu & Cu & Mu).
destruct(Ya3 _ _ _ _ Tail)as(v & Call & Assign).
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & Args & Look & Run & _ & ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "cf");Var Local(strlit "child")]=Some vs)in Args;
cbn[extra.OPT_MMAP eval]in Args;rewrite Lu,Cf,Node in Args;injection Args as <-.
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord q;ValWord node]=Some(p,(ls,sh)))in Look.
unfold lookup_code in Look;rewrite Cu,C,YbUy in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Fr:Ya entry(strlit "fr")q /\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu;exact Hp).
pose proof(Ydjt entry z hp q ret(eq_trans Cu C)H Bounded(proj1 Fr)Run)as Rest.
destruct(YcU _ _ _ _ Assign)as(value & Val & ->).
change(FLOOKUP(locals u)(strlit "cf")=Some value)in Val;rewrite Lu,Cf in Val;injection Val as <-.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert(Cells:forall off,off=0 \/off=8 ->memory z(q+n2w off)%w=written_value q(Ych5 parent node)(q+n2w off)%w(memory s(q+n2w off)%w)).
{ intros off Alt;rewrite Rest;try(unfold YaPS;right;rewrite Yq by lia;lia);try(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia);apply Mu. }
assert(Valid:List.Forall(fun iw:N*word 64=>fst iw<dimword 64)(Ych5 parent node))by repeat constructor.
split;[specialize(Cells 0(or_introl eq_refl));rewrite YSp in Cells by(exact Valid || (vm_compute;reflexivity));rewrite(proj1 WORD_ADD_0)in Cells;exact Cells|split].
- specialize(Cells 8(or_intror eq_refl));rewrite YSp in Cells by(exact Valid || (vm_compute;reflexivity));exact Cells.
- intros a Outside Away;change(memory z a=memory s a);rewrite Rest;try exact Outside;try(intro Eq;subst a;rewrite Yq in Away by lia;lia);change(memory u a=memory s a);rewrite Mu;apply YdyP;assumption.
Qed.

Import Qe5.
End Qoz.

Module QlP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Parameters.
Import Qe5.
Fixpoint packed_rlp_links(m:word 64->word_lab 64)low(frames:list(word 64)):Prop:=match frames with
|[]=>low<=scratchEnd
|q::rest=>low<=w2n q /\q<>n2w 0 /\m q=panSem.Word(YDu rest) /\packed_rlp_links m(w2n q+48)rest end.
Lemma Yaoj m low frames:packed_rlp_links m low frames ->low+48*N.of_nat(List.length frames)<=scratchEnd.
Proof.
revert low;induction frames as[|q rest IH];intros low Links;[change(low+0<=scratchEnd);rewrite N.add_0_r;exact Links|].
destruct Links as(Base & _ & _ & Tail);specialize(IH _ Tail);cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition Yd4o sp:=(sp-scratchStart)/48.
Definition walk_rank(sp:word 64) (frames:list(word 64)):=1+2*Yd4o(w2n sp)+N.of_nat(List.length frames).
Definition YaKK:=1+2*Yd4o scratchEnd.


Definition YmP {F} (s:state 64 F)sp frames:=
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
Ya s YbF(YDu frames) /\packed_rlp_links(memory s)(w2n sp)frames.
Lemma Ycuy {F} (s:state 64 F)sp frames:YmP s sp frames ->0<walk_rank sp frames<=YaKK.
Proof.
intros(_ & Low & _ & Chain);pose proof(Yaoj _ _ _ Chain);unfold walk_rank,YaKK,Yd4o;lia.
Qed.
Definition YbMI(sp next:word 64)(before after:list(word 64)):Prop:=
(exists q,after=q::before /\w2n next+48<=w2n sp) \/
(exists q,before=q::after /\w2n next<=w2n sp).
Lemma YfhH sp next before after:scratchStart<=w2n next ->
YbMI sp next before after -> walk_rank next after<walk_rank sp before.
Proof.
intros Low[(q & -> & Drop)|(q & -> & Drop)];unfold walk_rank,Yd4o;cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition YbkH {F} root(start:state 64 F):=
(forall s,reached root start(While YjV Yj0)s ->mapped s ->exists sp frames,YmP s sp frames) /\
(forall s t sp frames,reached root start(While YjV Yj0)s ->mapped s ->
YmP s sp frames ->YapC YjV s ->clock s<>0 ->evaluate(Yj0,dec_clock s)=(None,t) ->
YapC YjV t ->exists next after,YmP t next after /\YbMI sp next frames after).
Theorem Yk4e {F} root(start:state 64 F):YbkH root start ->
Ycj root start(While YjV Yj0)
(4+(4+YlO Yj0 YbGG)*YaKK).
Proof.
intros(Entry & Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp & frames & Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While YjV Yj0)st /\mapped st /\
((~YapC YjV st /\j=0) \/exists ptr chain,YmP st ptr chain /\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+YlO Yj0 YbGG)*walk_rank sp frames);
[|pose proof(Ycuy _ _ _ Layout);nia].
eapply(YnI YI YjV Yj0 inv(YlO Yj0 YbGG));
[|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here & Map & View)Guard NZ Clock Body NT.
assert(On:YapC YjV st)by(exists w;auto).
destruct View as[(Off & _)|(ptr & chain & Stack & ->)];[contradiction|].
split;[intros h H;exact(YiJ6(dec_clock st)res u h Map Body NT H)|].
pose proof(Ycuy _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb9P Yj0 eq_refl F _ _ Body).
- assert(Next:reached root start(While YjV Yj0)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YP _ _ _ _ Body Map)as Mu;destruct(classical_dec(YapC YjV u))as[Active|Off].
+ destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next & after & Packed & Move).
exists(walk_rank next after);split;[apply YfhH;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+ exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
End QlP.

Module QoS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Example push_tail_global:call_global_check(strlit "scratch_ptr")(preserves_key(strlit "scratch_ptr")16)YbeJ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeOJ m m' frames low lower:lower<=low ->
packed_rlp_links m low frames ->(forall a,low<=w2n a ->m' a=m a) ->
packed_rlp_links m' lower frames.
Proof.
revert low lower;induction frames as[|p rest IH];intros low lower Le Chain Same.
- cbn[packed_rlp_links]in *;lia.
- destruct Chain as(Base & NZ & Link & More);cbn[packed_rlp_links];split;[lia|split;[exact NZ|split;[rewrite Same by lia;exact Link|]]].
apply(IH(w2n p+48));[lia|exact More|intros;apply Same;lia].
Qed.
Theorem Yb5z {F} (s t:state 64 F)sp fp hp node frames:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->
Ya s YbF(YDu frames) ->packed_rlp_links(memory s)(w2n sp)frames ->
Ya s(strlit "child")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n fp ->
evaluate(YXy,s)=(None,t) ->
exists q,w2n fp<=w2n q /\ w2n q+48<=w2n sp /\ Ya t YbF q /\
YmP t q(q::frames) /\
memory t(q+n2w 8)%w=panSem.Word node /\
forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros C Sp Fp Range Top Stack Child Hp Fit Ordered Run;rewrite fill_push_code in Run.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & z & u & [= <-] & L & Alloc & Fill & ->).
unfold lookup_code in L;rewrite C,YyY in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(Yya(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=Ypx(n2w 48)sp)in *;specialize(Room(proj2 Range));change(w2n q+48<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Q:Ya entry(strlit "cf")q /\Ya entry YbF(YDu frames) /\Ya entry(strlit "child")node).
{ unfold entry,YbF,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(M:memory entry=memory s)by exact Mem.
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact Hp. }
destruct(Yjcv entry u q(YDu frames)node hp(eq_trans Cz C) (proj1 Q) (proj1(proj2 Q))(proj2(proj2 Q))H Fit ltac:(lia)ltac:(pose proof(w2n_lt sp);lia)Fill)
as(New & Link & Node & Away).
assert(Outside:forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory u a=memory s a).
{ intros a A;rewrite Away;[rewrite M;reflexivity|unfold YaPS;lia|lia]. }
exists q;split;[exact Above|split;[exact Room|split;[apply YcI;[discriminate|exact New]|]]].
split;[|exact(conj Node Outside)].
assert(G:FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals entry)(strlit "scratch_ptr"))by(exact(YbD(strlit "scratch_ptr")_(Ybw _ 16)YbeJ push_tail_global entry u _(eq_trans Cz C)Fill)).
unfold YmP;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Ordered;lia|].
split;[apply YcI;[discriminate|exact New]|].
change(packed_rlp_links(memory u)(w2n q)(q::frames));split;[lia|split;[intro Eq;rewrite Eq in Above;change(w2n fp<=0)in Above;lia|split;[exact Link|]]].
apply(YeOJ(memory s) (memory u)frames(w2n sp) (w2n q+48)Room Stack);intros;apply Outside;auto.
Qed.
End QoS.

Module QbmJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qs8.
Inductive key_fact:=Unknown | Bytes | Nibbles | InsertEntry.
Definition Ya4n(f:funname):=if bool_decide(f=strlit "mpt_set")then Bytes
else if bool_decide(f=strlit "_mpt_insert_node")then InsertEntry else Unknown.
Definition nibble_args:list(exp 64):=map(fun k=>Var Local(strlit k)) ["m";"key";"klen"].
Definition Ye34(e wanted:exp 64):=match e,wanted with
|Var Local a,Var Local b=>bool_decide(a=b)
|RField i(Var Local a),RField j(Var Local b)=>N.eqb i j && bool_decide(a=b)
|Const a,Const b=>bool_decide(a=b)
|_,_=>false end.
Fixpoint same_args es xs:=match es,xs with
|[],[]=>true|e::tail,x::rest=>Ye34 e x && same_args tail rest|_,_=>false end.
Lemma YkXQ e x:Ye34 e x=true ->e=x.
Proof.
destruct e,x;cbn[Ye34];try discriminate;
repeat match goal with |- context[match ?z with _=>_ end]=>destruct z;try discriminate end;
intros H;first[apply bool_decide_spec in H;congruence|
apply andb_true_iff in H as[A B];apply N.eqb_eq in A;apply bool_decide_spec in B;congruence].
Qed.
Lemma Yg0e es xs:same_args es xs=true ->es=xs.
Proof. revert xs;induction es;intros[|x xs];cbn;try discriminate;auto.
intro H;apply andb_true_iff in H as[A B];rewrite(YkXQ _ _ A),(IHes _ B);reflexivity. Qed.
Definition Ydhe tag k f(args:list(exp 64)):=match tag with
|Bytes=>if bool_decide(k=strlit "nk") && bool_decide(f=strlit "mpt_nibble_key") &&
same_args args nibble_args then Nibbles else Unknown
|_=>Unknown end.
Definition Ydhf tag k:=match tag with Nibbles=>if bool_decide(k=strlit "nk")then Unknown else Nibbles|_=>Unknown end.
Definition YeBp(p:prog 64):=match p with Dec a _ _(Dec b _ _(Dec c _ _(Seq(While _ _)_)))=>
bool_decide(a=strlit "result") && bool_decide(b=strlit "slot") && bool_decide(c=strlit "go")|_=>false end.
Definition YdhT tag f args:=if bool_decide(f=strlit "_mpt_insert_node")then
match tag with Nibbles=>same_args args YdWw|_=>false end else true.
Fixpoint check_keys tag(p:prog 64):bool:=
(if YeBp p then match tag with InsertEntry=>true|_=>false end else true) &&
match p with
|Seq a b=>check_keys tag a && check_keys Unknown b
|If _ a b=>check_keys tag a && check_keys tag b
|While _ b=>check_keys Unknown b
|Dec k _ _ b=>check_keys(Ydhf tag k)b
|DecCall k _ f args b=> match Ya4n f with Unknown=>check_keys(Ydhe tag k f args)b|_=>false end
|Call(Some(_,Some(_,(_,h))))f args=>YdhT tag f args && check_keys Unknown h
|Call _ f args=>YdhT tag f args
|_=>true end.
Definition key_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=check_keys(Ya4n(fst d))(fst(snd(snd d))).
Example guest_keys_checked:forallb key_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_marked:YeBp(Yh guestFn__mpt_insert_node)=true.
Proof. reflexivity. Qed.
End QbmJ.

Module Qb1y.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Definition YcBa known(f:funname) (args:list(exp 64)):bool:=
if bool_decide(f=strlit "mpt_set")then match args with
|[_;_;Const n;_;_]=> w2n n<=?32
|[_;_;Var Local k;_;_]=>known && bool_decide(k=strlit "klen")
|_=>false end else true.
Definition Yeda k f:=bool_decide(k=strlit "klen") && bool_decide(f=strlit "rlp_encode_word").
Fixpoint short_setters(known:bool) (p:prog 64):bool:=
match p with
|Seq a b=>short_setters known a && short_setters false b
|If _ a b=>short_setters known a && short_setters known b
|While _ b|Dec _ _ _ b=>short_setters false b
|DecCall k _ f args b=>YcBa known f args && short_setters(Yeda k f)b
|Call(Some(_,Some(_,(_,h))))f args=>YcBa known f args && short_setters false h
|Call _ f args=>YcBa known f args
|_=>true end.
Definition YlbU(d:funname*(list(varname*shape)*(prog 64*shape))) :=short_setters false(fst(snd(snd d))).
Example all_setter_sites_checked:forallb YlbU(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh0s f ps b sh:FLOOKUP Yi f=Some(ps,(b,sh)) ->short_setters false b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,sh)) ->short_setters false b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_setter_sites_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
End Qb1y.

Module Qb1z.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaP Qat Qap.
Open Scope N_scope.
Local Opaque evaluate.
Definition YjMy(length:word 64) (ret:panSem.v 64):=exists ptr w,
ret=panSem.RStruct[ptr;ValWord w] /\ (w=n2w 64 \/ w=(n2w 2*length)%w).
Definition Ybhw {F} (p:prog 64):=forall(s t:state 64 F)len ret,
Ya s(strlit "klen")len ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YjMy len ret.
Lemma YjME {F} a b:framed(strlit "klen")a=true ->@Ybhw F a ->@Ybhw F b ->@Ybhw F(Seq a b).
Proof.
intros Frame A B s t len ret Len E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]u]eqn:R;[injection E as -> ->;eapply A;eassumption|].
eapply B;[unfold Ya;rewrite(Ybl _ _ Frame s u None R I);exact Len|exact E].
Qed.
Lemma YjMx {F} g a b:@Ybhw F a ->@Ybhw F b ->@Ybhw F(If g a b).
Proof.
intros A B s t len ret Len E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate;destruct(negb _)in E;[eapply A|eapply B];eassumption.
Qed.
Lemma YjMt {F} name sh f es p:strlit "klen"<>name ->@Ybhw F p ->@Ybhw F(DecCall name sh f es p).
Proof.
intros D P s t len ret Len E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & rv & u & last & _ & _ & _ & Tail & _).
eapply P;[|exact Tail];unfold Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact Len.
Qed.
Lemma YjMz {F} p:YcRi p=true ->@Ybhw F p.
Proof. intros C s t len ret _ E;exact(False_rect _(YlT p C s t ret E)). Qed.
Theorem YjJ9 {F}:@Ybhw F(Yh guestFn_mpt_nibble_key).
Proof.
cbn[Yh guestFn_mpt_nibble_key body].
repeat first[apply YjME;[reflexivity| |]|apply YjMx|apply YjMt;[discriminate|]|solve[apply YjMz;reflexivity]].
all:intros s t len ret Len E;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;
try discriminate E;try rewrite Len in E;destruct(FLOOKUP _ _)as[ptr|]eqn:P in E;try discriminate;
cbn[option.OPTION_BIND ValWord andb list.EVERY forallb List.map pan_op option_map]in E.
all:destruct(_<=?_)in E;try discriminate E;injection E as <- _.
all: eexists;eexists;split;[reflexivity|].
- left;reflexivity.
- right;reflexivity.
Qed.
Corollary YlbE {F} (s t:state 64 F)len ret:
Ya s(strlit "klen")len ->w2n len<=32 ->
evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->
exists ptr w,ret=panSem.RStruct[ptr;ValWord w] /\ w2n w<=64.
Proof.
intros L Size E;destruct(YjJ9 s t len ret L E)as(ptr & w & R & [->| ->]);
eexists;eexists;split;[exact R| |exact R|];[reflexivity|].
replace(n2w 2*len)%w with(n2w(2*w2n len):word 64)by(rewrite <-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small;[lia|change(2*w2n len<18446744073709551616);lia].
Qed.
End Qb1z.

Module QcSU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qb1y.
Definition YcVA {F} (s:state 64 F)known:=known=true ->exists w,Ya s(strlit "klen")w /\w2n w<=32.
Definition Ye6K {F} p(s:state 64 F):=exists known,short_setters known p=true /\YcVA s known.
Lemma YbR7 {F} (s:state 64 F):YcVA s false.
Proof. discriminate. Qed.
Definition YeqI {F} :=forall(s t:state 64 F)args b ls sh v,
code s=Yi ->entry_call s(strlit "rlp_encode_word")args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\w2n w<=32.
Local Opaque Yi evaluate.
Lemma YfB2 {F} (s:state 64 F)f es b ls sh:
code s=Yi ->entry_call s f es b ls sh ->short_setters false b=true.
Proof.
intros C(vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[p rt]]|]eqn:D;[|discriminate].
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok end;[|discriminate].
injection Look as <- _ _;exact(Yh0s _ _ _ _ D).
Qed.
Lemma Yk9m {F} p(s:state 64 F)q u:@YeqI F ->
code s=Yi ->child_run p s q u ->Ye6K p s ->Ye6K q u.
Proof.
intros Enc C Step(known & Syntax & Bound);destruct Step;cbn[short_setters]in Syntax.
- exists false;auto using YbR7.
- exists known;apply andb_true_iff in Syntax;tauto.
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply YbR7].
- exists known;destruct(negb _);apply andb_true_iff in Syntax;tauto.
- exists false;split;[eapply YfB2;eassumption|apply YbR7].
- exists false;split;[eapply YfB2;eassumption|apply YbR7].
- exists false;auto using YbR7.
- exists false;split;[exact Syntax|apply YbR7].
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply YbR7].
- exists(Yeda key f);apply andb_true_iff in Syntax;split;[tauto|].
unfold YcVA,Yeda;intro Mark;apply andb_true_iff in Mark as[K Fn];apply bool_decide_spec in K,Fn;subst key f.
destruct(Enc s u args body ls rt val C H H0)as(w & -> & Small).
exists w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Small].
Qed.
Theorem Yk9n {F} root(start:state 64 F)p s:
@YeqI F ->code start=Yi ->short_setters false root=true ->
reached root start p s ->Ye6K p s.
Proof.
intros Enc C Entry R;induction R;[exists false;auto using YbR7|].
exact(Yk9m _ _ _ _ Enc(YN _ _ C _ _ R)H IHR).
Qed.
End QcSU.

Module Qdh7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qb1y.
Import QcSU QaEq.
Local Opaque Yi.
Lemma Yk8U {F} known(s:state 64 F)args vs:
YcVA s known ->YcBa known(strlit "mpt_set")args=true ->
OPT_MMAP(eval s)args=Some vs ->
exists a b w d e,vs=[a;b;ValWord w;d;e] /\w2n w<=32.
Proof.
intros Known OK Args;destruct args as[|a[|b[|l[|d[|e tail]]]]];try discriminate OK;try solve[destruct l;try destruct v;discriminate OK].
destruct tail;[|destruct l;try destruct v;discriminate OK].
assert(Len:exists w,eval s l=Some(ValWord w) /\ w2n w<=32).
{ destruct l;cbn[YcBa]in OK;try discriminate OK.
- eexists;split;[reflexivity|apply N.leb_le;exact OK].
- destruct v;[|discriminate OK];change(known && bool_decide(m=strlit "klen")=true)in OK.
apply andb_true_iff in OK as[K Eq];apply bool_decide_spec in Eq;subst m;exact(Known K). }
destruct Len as(w & V & Small);cbn[OPT_MMAP]in Args;rewrite V in Args.
destruct(eval s a), (eval s b), (eval s d), (eval s e);try discriminate Args.
injection Args as <-;repeat eexists;exact Small.
Qed.
Theorem Yk9a {F} known(s:state 64 F)args pc ls sh:
YcVA s known ->YcBa known(strlit "mpt_set")args=true ->code s=Yi ->
entry_call s(strlit "mpt_set")args pc ls sh ->
exists w,Ya(set_locals ls(dec_clock s))(strlit "klen")w /\w2n w<=32.
Proof.
intros K Ok C(vs & Args & Look & _);destruct(Yk8U known s args vs K Ok Args)as(a & b & w & d & e & -> & Small).
unfold lookup_code in Look;rewrite C,YaGw in Look.
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh;exists w;split;[|exact Small].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qdh7.

Module Qdh8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qfk QCs Qakt QdB Qat QaB QaP QU QT QN Qav QaC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yg6M(ret:panSem.v 64):=exists size,ret=ValWord(n2w size) /\ 1<=size<=9.
Lemma Yg6N {F} g a b tail(s t:state 64 F)ret:
evaluate(Seq(If g(Seq(StoreByte a b)(panLang.Return(Const(n2w 1))))Skip)tail,s)=(Some(panSem.Return ret),t) ->
Yg6M ret \/ evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn Skip)in E;auto].
destruct(evaluate(Seq _ _,s))as[[r|]u]eqn:R.
- injection E as -> ->;destruct(Y9I _ _ _ _ _ _ R)as(z & _ & End).
left;exists 1;split;[exact(proj1(Yly z _(Const(n2w 1))_ _ eq_refl End))|lia].
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(StoreByte a b,s))as[[r|]z];[discriminate|rewrite evaluate_eqn in R;discriminate].
Qed.
Theorem YiA3 {F} (s t:state 64 F)ret:code s=Yi ->
evaluate(Y4M,s)=(Some(panSem.Return ret),t) ->Yg6M ret.
Proof.
intros C E;destruct(Yg6N _ _ _ _ _ _ _ E)as[Done|Tail];[exact Done|].
destruct(Yg6N _ _ _ _ _ _ _ Tail)as[Done|Long];[exact Done|].
destruct(Ya8 _ _ _ _ _ _ _ _ Long)as(vs & pc & ls & sh & rv & mid & last & Args & Look & Run & Rest & _).
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "w"))as[v|];[injection Args as <-|discriminate].
assert(D:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok eqn:Accept in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh.
apply Bool.andb_true_iff in Accept as[_ Types];apply bool_decide_spec in Types;inversion Types as[|? ? ? ? Shape Other];subst.
destruct v as[[w]| |];try discriminate Shape.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(V:Ya entry(strlit "v")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yc6P entry mid w rv V Run)as(n & -> & Bound).
destruct(Y9I _ _ _ _ _ _ Rest)as(u & Byte & More).
destruct(YaB(YbMO(strlit "w"))Ycd7 u last ret eq_refl More)as(z & Call & End).
assert(Nz:Ya z(strlit "ll")(n2w n)).
{ unfold Ya;rewrite(Ybl(strlit "ll") (YbMO(strlit "w"))eq_refl u z None Call I),(YaEA _ _ _ _ Byte).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Rv:eval z(Op asm.Add[Const(n2w 1);Var Local(strlit "ll")])=Some(ValWord(n2w(1+n)))).
{ cbn[eval OPT_MMAP];rewrite Nz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exists(1+n);split;[exact(proj1(Yly _ _ _ _ _ Rv End))|lia].
Qed.
End Qdh8.

Module QcfB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qb1y.
Import lemmas.
Import QG Qb1y QcSU Qdh7 Qdh8 QCs.
Local Opaque Yi evaluate.
Theorem Yi8D {F}:@YeqI F.
Proof.
intros s t args b ls sh v C(vs & _ & Look & _)E.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B _ _;subst b;destruct(YiA3(set_locals ls(dec_clock s))t v C E)as(n & -> & Small).
exists(n2w n);split;[reflexivity|];rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
Theorem Ygcp {F} (start s:state 64 F)kind args b ls sh:
code start=Yi ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)s ->
QJ.entry_call s(strlit "mpt_set")args b ls sh ->
exists n,Ya(set_locals ls(dec_clock s))(strlit "klen")n /\w2n n<=32.
Proof.
intros C Site Args;destruct(Yk9n QG.entry_call start _ s Yi8D C eq_refl Site)as(known & Q & K).
eapply(Yk9a known s args b ls sh K);[|exact(YN _ _ C _ _ Site)|exact Args].
destruct kind as[[dst[[tag[key h]]|]]|];cbn[short_setters]in Q;try exact Q;apply andb_true_iff in Q;tauto.
Qed.
End QcfB.
