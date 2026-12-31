From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0026 ProofBatch0004 ProofBatch0002 ProofBatch0023 ProofBatch0001 ProofBatch0008 ProofBatch0007 ProofBatch0028 ProofBatch0024 ProofBatch0014 ProofBatch0018 ProofBatch0006 ProofBatch0029 ProofBatch0005 ProofBatch0009 ProofBatch0021 ProofBatch0030 ProofBatch0025 ProofBatch0013 ProofBatch0012 ProofBatch0010 ProofBatch0011.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QjM Qbw Qbq QT Qfz Qlx QJ Qmu.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qlx Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import Qqw Qas Q7f.
Definition YbGh f:=bool_decide(f=strlit "alloc" \/f=strlit "scratch_alloc").
Definition walk_helpers:=fold_left YqS Yb6V YbGh.
Lemma YbGi {F}:@YPZ F YbGh.
Proof.
intros f H;apply bool_decide_spec in H;destruct H as[->| ->];[apply Yafg|].
intros vs pc ls sh Look s t ret M Arenas Run.
destruct(Yd8 _ _ _ _ _ _ _ _ YzO Look)as(n&_&Arg& ->).
exact(YaBk(set_locals ls s)t n ret Arenas(proj1 M)Arg Run).
Qed.
Lemma YbGj {F}:@YPZ F walk_helpers.
Proof. exact(@YaDA F _ _(@YbGi F)). Qed.
Example walk_arenas_checked:arena_check walk_helpers Yiw=true/\arena_check walk_helpers YbGf=true.
Proof. vm_compute;auto. Qed.
Theorem YbGk {F}:@YaD3 F Yiw.
Proof. exact(YvQ _ YbGj _(proj1 walk_arenas_checked)). Qed.
Theorem YbGl {F}:@YaD3 F YbGf.
Proof. exact(YvQ _ YbGj _(proj2 walk_arenas_checked)). Qed.
End Qoz.
Module QsE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import Qa1 QT QJ.
Local Opaque evaluate.
Import Qaz.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Import Qk7.
Local Opaque Yi.
Import ProtectedGlobal.
Import Qqw.
Definition YbGm:=match YbGf with Seq _(Seq _(Seq _ p))=>p|_=>panLang.Skip end.
Theorem YbGn {F} (s t:state 64 F):code s=Yi ->evaluate(YbGm,s)=(None,t) ->exists node,Ya s(strlit "node")node.
Proof.
intros C Call;destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&rt&ret&z&Args&Look&Run&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "fr");Var Local(strlit "node")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "fr"))as[f|];[|discriminate].
destruct(FLOOKUP(locals s)(strlit "node"))as[n|]eqn:N;[|discriminate];injection Args as<-.
unfold lookup_code in Look;rewrite C,YbFZ in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&R&_).
lazymatch type of R with eval ?st _=_=>set(entry:=st)in R end.
assert(V:FLOOKUP(locals entry)(strlit "node")=Some n).
{ unfold entry;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
cbn[eval extra.OPT_MMAP]in R;rewrite V in R;destruct n as[[w]| |];try discriminate R.
exists w;exact N.
Qed.
End QsE.
Module QqX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Definition YbGo:=match Yh guestFn__node_rlp_fill with|DecCall _ _ _ _(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Definition YDL:=match YbGo with|Seq _(Seq _(Seq _(Seq _(Dec _ _ _ p))))=>p|_=>panLang.Skip end.
End QqX.
Module QuN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QjM QQ QT QJ.
Local Opaque evaluate.
Import Qaz.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QaM Qgn.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal QnC.
Import Qoz Qqw QsE QqX QaN Qn1 QqT Qas.
Definition YbGp(p:prog 64):=match p with|Seq(While _(Dec k _ _ _))_=>bool_decide(k=strlit "nd") |_=>false end.
Theorem YbGq {F} (s dest:state 64 F):mapped s ->Y7 s ->caller_path YbGp YDL dest(Yh guestFn__node_rlp_fill)s ->Y7 dest/\exists q node,Yk4 dest q[q] /\memory dest(q+n2w 8)%w=panSem.Word node.
Proof.
intros Map Arenas P;pose proof(proj1 Map)as C;pose proof Arenas as(hp&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&_).
destruct(Yb51 _ _ _ _ _ _ _ _ _ eq_refl P)as(p&ls&sh&rv&u& (vs& [= <-] &L&_) &Mark&Tail).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark)as[-> ->].
destruct(Yb51 _ _ _ _ _ _ _ _ _ eq_refl Tail)as(pc&locals0&rt&v&z& (vs& [= <-] &Look&_) &Alloc&Run).
unfold lookup_code in Look;change(code(set_var _ _ _))with(code s)in Look;rewrite C,YzO in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
pose proof(YI _ _ _ _ Alloc Map)as MapZ.
lazymatch type of Alloc with evaluate(_,?st)=_=>pose proof(YaBk st z(n2w 48)_ Arenas C eq_refl Alloc)as ArenaZ end.
apply(Yy4(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p0&low&Gp&Gf&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=YqK(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of Run with caller_path _ _ _ _ ?st=>set(entry:=st)in Run end.
assert(Q:Ya entry(strlit "fr")q).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact Hp. }
lazymatch type of Run with caller_path _ _ _(Seq ?a ?b)_=>destruct(Yb4D _ _ _ _ a b eq_refl Run)as(x&A&P1)end.
lazymatch type of P1 with caller_path _ _ _(Seq ?a ?b)_=>destruct(Yb4D _ _ _ _ a b eq_refl P1)as(y&B&P2)end.
lazymatch type of P2 with caller_path _ _ _(Seq ?a ?b)_=>destruct(Yb4D _ _ _ _ a b eq_refl P2)as(u&D&P3)end.
lazymatch type of P3 with caller_path _ _ _(Seq ?a ?b)_=>destruct(Yb4D _ _ _ _ a b eq_refl P3)as(last&Call&P4)end.
assert(Setup:evaluate(YbGf,entry)=(None,last)).
{ eapply QqX.normal_sequence;[exact A|eapply QqX.normal_sequence;[exact B|eapply QqX.normal_sequence;[exact D|exact Call]]]. }
pose proof(evaluate_code_invariant _ _ _ _ A)as Cx;pose proof(evaluate_code_invariant _ _ _ _ B)as Cy;pose proof(evaluate_code_invariant _ _ _ _ D)as Cu.
destruct(YbGn u last(eq_trans Cu(eq_trans Cy(eq_trans Cx(eq_trans Cz C))))Call)as(node&Orig).
assert(Node:Ya entry(strlit "node")node).
{ unfold Ya in*;rewrite(proj1(Ybl _ _ _ _ D)),(proj1(Ybl _ _ _ _ B)),(proj1(Ybl _ _ _ _ A))in Orig;exact Orig. }
destruct(YbGg entry last q node hp(eq_trans Cz C)Q Node S H Fit ltac:(lia)ltac:(lia)Setup)as(Packed&Child&Fr).
pose proof(YXB YbGp YDL dest last Ybv One(Var Local(strlit "fr"))YDL q eq_refl Fr P4)as Final.
pose proof(Yb4E YbGp YDL _ _ eq_refl Final)as Eq.
subst dest;split;[exact(YbGl entry last None MapZ ArenaZ Setup Logic.I)|];exists q,node;exact(conj Packed Child).
Qed.
End QuN.
Module Qa7t.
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
Import Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Import QbB QaZ Qfy Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qaz QtE QbJ QbX Qbb QqB Qub.
Definition YXX(dst:word 64):=N.max(w2n dst)(heapEnd+31).
Definition reached_copy_cursor {F} (s:state 64 F) (dst len:word 64):=exists x,w2n dst+x<=YXX dst/\Ya s(strlit "dst")dst/\Ya s(strlit "n")len/\Ya s(strlit "i")(n2w x).
Lemma YbGr {F} g p d dst len:Ya2B p=true ->store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->0<d<=32 ->YXX dst<dimword 64 ->forall(s t:state 64 F),mapped s ->reached_copy_cursor s dst len ->evaluate(While g p,s)=(None,t) ->reached_copy_cursor t dst len/\eval t g=Some(ValWord(n2w 0)).
Proof.
intros Head Ordinary Step Dst Len Stride Fit s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->t M Cursor E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]eqn:Guard;try discriminate E.
destruct(negb _)eqn:Go;[|apply Bool.negb_false_iff in Go;apply bool_decide_spec in Go;subst w;injection E as<-;auto].
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Ya3c p(dec_clock s)Ordinary)as Done;rewrite Body in Done;destruct r;contradiction||discriminate E. }
destruct Cursor as(x&Limit&D&Nn&I).
destruct(Ya2C p(dec_clock s)u Head(proj2 M)Body)as(w' &A&Inside).
rewrite(Ya2D(dec_clock s)dst(n2w x)D I)in A;injection A as<-;rewrite Yo in Inside by lia.
assert(New:reached_copy_cursor u dst len).
{ exists(x+d);split;[unfold YXX;lia|].
pose proof(YpR _ p _ Dst(dec_clock s)_ D)as D';pose proof(YpR _ p _ Len(dec_clock s)_ Nn)as N';pose proof(YpR _ p _ Step(dec_clock s)_ I)as I'.
rewrite Body in D',N',I';cbn[Yvs]in D',N',I';rewrite(proj1 WORD_ADD_0)in D',N';rewrite word_add_n2w in I';auto. }
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
exact(IH(clock u)ltac:(lia)u eq_refl t(YI _ _ _ _ Body M)New E).
Qed.
Definition YbGs {F} dst len p:=@YaXR F p/\forall(s t:state 64 F),mapped s ->reached_copy_cursor s dst len ->evaluate(p,s)=(None,t) ->reached_copy_cursor t dst len.
Lemma YbGt {F} g p d dst len:Ya2B p=true ->store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->0<d<=32 ->YXX dst<dimword 64 ->@YbGs F dst len(While g p).
Proof.
intros H O I D Nn S Fit;split;[apply YaXS,O|intros s t M C E;exact(proj1(YbGr _ _ _ _ _ H O I D Nn S Fit _ _ M C E))].
Qed.
Lemma YbGu {F} dst len g p q:@YbGs F dst len p ->@YbGs F dst len q -> @YbGs F dst len(If g(Seq p q)Skip).
Proof.
intros(Np&P) (Nq&Q);split.
- intros s t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[|rewrite evaluate_eqn in E;discriminate E].
destruct(YdE _ _ _ _ _ Np E)as(u&_&B);exact(Nq _ _ _ B).
- intros s t M C E;destruct(Yq3 _ _ _ _ E)as[(v&_&_&Both)| ->];[|exact C].
destruct(Ya1 _ _ _ _ Both)as(u&A&B);exact(Q _ _(YI _ _ _ _ A M)(P _ _ M C A)B).
Qed.
Theorem YbGv {F} (s t:state 64 F)dst len ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->YXX dst<dimword 64 ->evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->w2n dst+w2n len<=YXX dst.
Proof.
intros M D Len Fit E;change(Yh guestFn_memcpy)with(Y6l(strlit "i")(strlit "n")YCq)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&final& [= <-] &Body& ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(C:reached_copy_cursor start dst len).
{ exists 0;split;[unfold YXX;lia|unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto]. }
set(i:=strlit "i");set(n:=strlit "n").
assert(Wide:@YbGs F dst len(If(alignment_test YCq)(Seq(chunk i n 32(wide_block YCq))(chunk i n 8(word_block YCq)))Skip)).
{ apply YbGu;[apply(YbGt _ _ 32)|apply(YbGt _ _ 8)];try reflexivity;try exact Fit;lia. }
destruct Wide as(No&Wide);destruct(YdE _ _ _ _ _ No Body)as(u&Phase&Rest).
pose proof(Wide start u M C Phase)as Cu;pose proof(YI _ start _ _ Phase M)as Mu.
assert(Bytes:@YbGs F dst len(chunk i n 8(byte_block YCq)))by(apply(YbGt _ _ 8);try reflexivity;try exact Fit;lia).
destruct Bytes as(NoByte&Bytes);destruct(YdE _ _ _ _ _ NoByte Rest)as(z&Phase2&Last).
pose proof(Bytes _ _ Mu Cu Phase2)as Cz;pose proof(YI _ _ _ _ Phase2 Mu)as Mz.
destruct(YdE _ _ _ _ _(YaXS _(last_byte YCq)eq_refl)Last)as(v&LastLoop&_).
destruct(YbGr(chunk_guard i n 1 false) (last_byte YCq)1 dst len eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(lia)Fit z v Mz Cz LastLoop)as((x&Bound&_&Nv&Iv) &Exit).
change(eval v(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0)))in Exit;cbn[eval]in Exit;rewrite Iv,Nv in Exit;cbn[ValWord asm.word_cmp]in Exit;rewrite word_lo_w2n,w2n_n2w,N.mod_small in Exit by lia.
destruct(x<? w2n len)eqn:Less;[discriminate Exit|apply N.ltb_ge in Less;lia].
Qed.
End Qa7t.
Module Qa7u.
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
Import QT QU Qbb QwB Qa1 Qaz.
Open Scope N_scope.
Local Opaque evaluate.
Import QPu Qa0C.
Fixpoint be_width(fuel:nat) (w:word 64):N:=match fuel with|O=>0|S rest=>if bool_decide(w=n2w 0)then 0 else 1+be_width rest(word_lsr w 8)end.
Lemma YbGw {F} (fuel:nat):forall(s t:state 64 F)w n,Ya s(strlit "v")w ->Ya s(strlit "n")(n2w n) ->w2n w<256^(N.of_nat fuel) ->evaluate(Ya6o,s)=(None,t) ->Ya t(strlit "n")(n2w(n+be_width fuel w)).
Proof.
induction fuel as[|fuel IH].
{ intros s t w n W Count B Run;assert(Z:w=n2w 0)by(apply word_eq_w2n;change(w2n w=0);change(w2n w<1)in B;lia);subst w.
unfold Ya6o in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body Ya6l eval]in Run;rewrite W in Run;change((@None(result 64),s)=(None,t))in Run;injection Run as<-;cbn[be_width];rewrite N.add_0_r;exact Count. }
intros s t w n W Count Bound E;unfold Ya6o in E;rewrite evaluate_eqn in E;cbn[evaluate_body Ya6l eval]in E;rewrite W in E;cbn[ValWord asm.word_cmp]in E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;injection E as<-;cbn[be_width];rewrite Z,N.add_0_r;exact Count.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
assert(Nz:0<w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q|];[assert(w=n2w 0)as Eq by(apply word_eq_w2n;exact Q);apply(proj2(bool_decide_spec _))in Eq;congruence|lia]).
assert(Small:w2n(word_lsr w 8)<256^(N.of_nat fuel)).
{ rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;rewrite Nat2N.inj_succ,N.pow_succ_r' in Bound;exact Bound. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(b:=Seq(Ya6h(strlit "v"))(Ya6n guestFn_rlp_be_len))in*.
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Y2U b eq_refl _ _ _ Body);destruct r;contradiction||discriminate E. }
pose proof(Ya6i(strlit "v") (Ya6n guestFn_rlp_be_len) (dec_clock s)w W eq_refl)as V;fold b in V;rewrite Body in V.
pose proof(YpR(strlit "n")b 1 eq_refl(dec_clock s) (n2w n)Count)as Inc;rewrite Body in Inc;cbn[Yvs]in Inc;rewrite word_add_n2w in Inc.
cbn[be_width];rewrite Z,N.add_assoc;exact(IH u t _(n+1)V Inc Small E).
Qed.
Local Opaque be_width.
Theorem YbGx {F} (s t:state 64 F)w ret:Ya s(strlit "v")w ->evaluate(Yh guestFn_rlp_be_len,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(be_width 8 w)).
Proof.
intros W E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last& [= <-] &Run& ->).
destruct(YdE _ _ _ _ _(fun a b w=>YaGE _(Seq(Ya6h(strlit "v"))(Ya6n guestFn_rlp_be_len))a b w eq_refl)Run)as(u&Loop&Ret).
set(start:=set_var(strlit "n")(ValWord(n2w 0))s)in*.
assert(V:Ya start(strlit "v")w)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Nn:Ya start(strlit "n")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbGw 8 start u w 0 V Nn(w2n_lt w)Loop)as L;change(Ya u(strlit "n")(n2w(be_width 8 w)))in L;remember(be_width 8 w)as size in*.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite L in Ret;destruct(_<=? _)in Ret;[injection Ret as ->_|discriminate Ret];reflexivity.
Qed.
End Qa7u.
Module Q7Q.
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
Import QN QT QU Qdc QfB Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax Qa7u.
Local Opaque be_width.
Definition Ykz(w:word 64):=if asm.word_cmp asm.NotLower(n2w 55)w then 1 else 1+be_width 8 w.
Lemma length_guard {F} (s:state 64 F)w:Ya s(strlit "n")w ->eval s(Cmp asm.NotLower(Const(n2w 55))(loc "n"))=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)w then n2w 1 else n2w 0)).
Proof. intro Nn;cbn[eval loc];rewrite Nn;reflexivity. Qed.
Lemma YbGy {F} (s t:state 64 F)len ret:code s=Yi ->Ya s(strlit "n")len ->evaluate(Yh guestFn_rlp_header_len,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(Ykz len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_header_len body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?guard]=>assert(G:eval s guard=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)len then n2w 1 else n2w 0)))by exact(length_guard s len Nn);rewrite G in E end;unfold Ykz;destruct(asm.word_cmp asm.NotLower(n2w 55)len);cbn[ValWord]in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;injection E as<- _;reflexivity.
- rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&L&Measure&End&_).
cbn[OPT_MMAP eval]in Args;rewrite Nn in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(V:Ya entry(strlit "v")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YbGx entry z len val V Measure)as ->;set(n:=be_width 8 len)in*.
lazymatch type of End with evaluate(_,?st)=_=>set(resumed:=st)in*end.
assert(R:eval resumed(Op asm.Add[Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ unfold resumed;cbn[eval OPT_MMAP loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(@ValWord 64(n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exact(proj1(Ymd _ _ _ _ _ R End)).
Qed.
Theorem YbGz {F} (s t:state 64 F)len ret:code s=Yi ->Ya s(strlit "payload_len")len ->evaluate(Yh guestFn_rlp_list_header_len,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(Ykz len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_list_header_len body evaluate_body OPT_MMAP eval]in E;rewrite Nn in E;cbn[OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "rlp_header_len")=Some([(strlit "n",One)],(Yh guestFn_rlp_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh _,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_rlp_header_len,entry))as[[r|]u]eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
apply(YbGy entry u len ret C);[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Run].
Qed.
End Q7Q.
Module Qa7v.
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
Import QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QaZ QaD.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX QD8 Qbb Qec QaO Qa7u Q7Q QfB.
Local Opaque be_width.
Lemma YbH0 {F} prefix key(s t:state 64 F)n ret:Ya s(strlit "ll")(n2w n) ->evaluate(YbDh prefix key,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)).
Proof.
intros L E;destruct(Yb8x _ _ _ _ _ _ E)as(u&Store&Rest).
destruct(YaE(YbDg key)YbDb u t ret eq_refl Rest)as(z&Copy&Ret).
assert(Lz:Ya z(strlit "ll")(n2w n)).
{ unfold Ya;rewrite(Ybf(strlit "ll") (YbDg key)eq_refl _ _ _ Copy Logic.I).
rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;repeat match type of Store with context[match ?v with _=>_ end]=>destruct v in Store;try discriminate Store end;injection Store as<-;exact L. }
refine(proj1(Ymd z t _ _ ret _ Ret)).
cbn[eval loc OPT_MMAP];rewrite Lz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma YbH1 {F} prefix key(s t:state 64 F)w ret:code s=Yi ->Ya s key w ->evaluate(YbDi prefix key,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+be_width 8 w)).
Proof.
intros C W Long.
destruct(Ybd _ _ _ _ _ _ _ _ Long)as(vs&pc&ls&sh&len&mid&last&Args&Look&Measure&Write& ->).
change(OPT_MMAP(eval s)[Var Local key]=Some vs)in Args;cbn[OPT_MMAP loc eval]in Args;rewrite W in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(V:Ya entry(strlit "v")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YbGx entry mid w len V Measure)as ->.
lazymatch type of Write with evaluate(_,?st)=_=>apply(YbH0 prefix key st last(be_width 8 w)ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Write]end.
Qed.
Theorem YbH2 {F} (s t:state 64 F)len ret:code s=Yi ->Ya s(strlit "n")len ->evaluate(Yh guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(Ykz len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_write_header body evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>assert(G:eval s g=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)len then n2w 1 else n2w 0)))by exact(length_guard s len Nn);rewrite G in E end.
unfold Ykz;destruct(asm.word_cmp asm.NotLower(n2w 55)len);cbn[ValWord]in E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(evaluate(Seq(StoreByte _ _)_,s))as[[r|]u]eqn:Short;[injection E as -> ->|].
+destruct(Yb8x _ _ _ _ _ _ Short)as(z&_&R);rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;injection R as<- _;reflexivity.
+exfalso;destruct(QaZ.Ya1 _ _ _ _ Short)as(z&_&R);rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;discriminate R.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
exact(YbH1(Op asm.Add[loc "base";Const(n2w 55);loc "ll"]) (strlit "n")s t len ret C Nn E).
Qed.
End Qa7v.
Module Qa7w.
Import alist.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qbb Qa7v Q7Q Qa7u.
Theorem YbH3 {F} (s t:state 64 F)dst len ret:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_len")len ->w2n dst+9<=dimword 64 ->evaluate(Yh guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(Ykz len)) /\YbDe s t dst ret.
Proof.
intros C D L Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body OPT_MMAP eval]in Tail;rewrite D,L in Tail;cbn[OPTION_BIND]in Tail.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_&&_)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0)in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(Yh _,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_rlp_write_header,entry))as[[r|]z]eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _)in Tail;[discriminate Tail|injection Tail as -> <-].
split;[apply(YbH2 entry z len ret C)|apply(YbDn entry z dst len ret C)];try assumption;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YbH4 fuel w:be_width fuel w<=N.of_nat fuel.
Proof. revert w;induction fuel as[|fuel IH];intro w;[reflexivity|cbn[be_width];rewrite Nat2N.inj_succ;destruct(bool_decide _);[lia|specialize(IH(word_lsr w 8));lia]]. Qed.
Lemma YbH5 len:1<=Ykz len<=9.
Proof. unfold Ykz;pose proof(YbH4 8 len);change(N.of_nat 8)with 8 in*;destruct(asm.word_cmp _ _ _);lia. Qed.
End Qa7w.
Module Qa7x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qax QN QU.
Open Scope N_scope.
Import panLang.
Import Qbw QT QJ.
Local Opaque evaluate.
Import Ast.
Import Qep.
Import lemmas.
Import alist.
Import panProps.
Import Q7Q.
Definition YbH6(n first:word 64):=bool_decide(n=n2w 1) && (first<+n2w 128)%w.
Definition Yn7(n first:word 64):=if YbH6 n first then 1 else Ykz n+w2n n.
Local Opaque Ykz.
Lemma YbH7 {F} (s t:state 64 F)n first ret:code s=Yi ->Ya s(strlit "n")n ->Ya s(strlit "first_byte")first ->evaluate(Yh guestFn_rlp_bytes_encoded_len,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(Yn7 n first)).
Proof.
intros C Nn Fb E;let p:=eval hnf in(Yh guestFn_rlp_bytes_encoded_len)in change(evaluate(p,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>assert(G:eval s g=Some(ValWord(if YbH6 n first then n2w 1 else n2w 0)))by(cbn[eval extra.OPT_MMAP];rewrite Nn,Fb;unfold YbH6;cbn[ValWord asm.word_cmp];destruct(bool_decide(n=n2w 1)),((first<+n2w 128)%w);reflexivity);rewrite G in E end.
unfold Yn7;destruct(YbH6 n first);cbn[ValWord]in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;injection E as<- _;reflexivity.
- rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&Args&Look&Call&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nn in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "rlp_header_len")=Some([(strlit "n",One)],(Yh guestFn_rlp_header_len,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(Yd8 _ _ _ _ _ _ _ _ D Look)as(v& [= <-] &Arg& ->).
pose proof(YbGy(set_locals ls(dec_clock s))z n val C Arg Call)as ->;set(h:=Ykz n)in*.
apply Yuw in End;cbn[eval extra.OPT_MMAP set_var set_locals locals]in End;rewrite !FLOOKUP_UPDATE in End.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Nn.
cbn in End;rewrite Nn in End;change(Some(@ValWord 64(n2w h+(n+n2w 0))%w)=Some ret)in End.
injection End as<-;rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity.
Qed.
End Qa7x.
Module Qa7y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import Qa1 QT QJ.
Local Opaque evaluate.
Import Qi2 Qaz.
Import Ast.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import Qa7x QbB.
Definition YbH8 {F} (s:state 64 F)key(n first:word 64):=if(n2w 0<+n)%w then eval s(LoadByte(Var Local key))=Some(ValWord first)else first=n2w 0.
Lemma YbH9 {F} (s mid:state 64 F)n first:Ya s(strlit "n")n ->YbH8 s(strlit "p")n first ->let entry:=set_var(strlit "fb")(ValWord(n2w 0))s in evaluate(If(Cmp asm.Lower(panLang.Const(n2w 0))(Var Local(strlit "n"))) (Assign Local(strlit "fb")(LoadByte(Var Local(strlit "p"))))Skip,entry)=(None,mid) ->Ya mid(strlit "fb")first.
Proof.
intros Nn H entry Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval entry set_var set_locals locals]in Run;rewrite FLOOKUP_UPDATE,Nn in Run;cbn[ValWord asm.word_cmp]in Run.
destruct(decide(strlit "fb"=strlit "n"))in Run;[discriminate|];cbn[ValWord]in Run.
unfold YbH8 in H;destruct((n2w 0<+n)%w).
- change(evaluate(Assign Local(strlit "fb")(LoadByte(Var Local(strlit "p"))),entry)=(None,mid))in Run.
destruct(YcZ _ _ _ _ Run)as(v&Read& ->).
assert(R:eval entry(LoadByte(Var Local(strlit "p")))=Some(ValWord first)).
{ cbn[eval entry set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H. }
rewrite R in Read;injection Read as<-;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- change(evaluate(Skip,entry)=(None,mid))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
subst first;unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YbHA {F} (s t:state 64 F)n first ret:code s=Yi ->Ya s(strlit "n")n ->YbH8 s(strlit "p")n first ->evaluate(Yh guestFn_rlp_value_encoded_len,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(Yn7 n first)).
Proof.
intros C Nn First E;destruct(returned_decl _ _ _ _ _ _ _ E)as(fb&u& [= <-] &Body&_).
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>destruct(YdE p _ _ _ _(fun a b w R=>YuF p eq_refl a b(Some(panSem.Return w))R)Body)as(mid&A&End);assert(Nm:Ya mid(strlit "n")n)by(unfold Ya;rewrite(Ybf(strlit "n")p eq_refl st mid None A I);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nn)end.
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A)C).
rewrite evaluate_eqn in End;cbn[evaluate_body extra.OPT_MMAP eval]in End;rewrite Nm in End.
pose proof(YbH9 s mid n first Nn First A)as Fst;rewrite Fst in End;cbn[option.OPTION_BIND]in End.
assert(D:FLOOKUP Yi(strlit "rlp_bytes_encoded_len")=Some([(strlit "first_byte",One);(strlit "n",One)],(Yh guestFn_rlp_bytes_encoded_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in End;rewrite Cm,D in End;destruct(_&&_)%bool in End;[|discriminate End].
destruct(clock mid=?0)in End;[discriminate End|];rewrite fix_clock_evaluate in End.
lazymatch type of End with context[evaluate(Yh _,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_rlp_bytes_encoded_len,entry))as[[r|]z]eqn:Call in End;try destruct r;try discriminate End.
destruct(negb _)in End;[discriminate End|injection End as ->_];apply(YbH7 entry z n first ret Cm);[| |exact Call].
all:unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qa7y.
Module Qa7z.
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
Import QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QaZ QaD.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QfB QqB QP1 QaO Qa7y Qa7x Q7Q Qa7v.
Local Opaque Ykz.
Lemma YbHB {F} (s t:state 64 F)dst len ret:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->evaluate(YbED,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(Ykz len+w2n len)).
Proof.
intros C D Len E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&h&mid&last&Args&Look&Header&Tail& ->).
cbn[OPT_MMAP eval]in Args;rewrite D,Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YbH2 entry mid len h C Nn Header)as ->;set(width:=Ykz len)in*.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaE YbEE _ bound last ret eq_refl Tail)as(u&Copy&Ret).
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:Ya bound(strlit "h")(n2w width))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(L:forall key,FLOOKUP(locals u)key=FLOOKUP(locals bound)key)by(intro key;apply(Ybf key YbEE eq_refl _ _ _ Copy Logic.I)).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(width+w2n len)))).
{ cbn[eval loc OPT_MMAP];rewrite !L,Hb,Nb;change(Some(ValWord(n2w width+(len+n2w 0))%w)=Some(ValWord(n2w(width+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
exact(proj1(Ymd u last _ _ _ V Ret)).
Qed.
Theorem YbHC {F} (s t:state 64 F)dst len first ret:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->YbH8 s(strlit "src")len first ->evaluate(YNk,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(Yn7 len first)).
Proof.
intros C D Len First E;rewrite evaluate_eqn in E;cbn[YNk Yh guestFn_rlp_encode_bytes body evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Len in E;cbn[ValWord asm.word_cmp]in E.
unfold Yn7,YbH6;destruct(bool_decide(len=n2w 1))eqn:One.
2:{ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn Skip)in E;exact(YbHB s t dst len ret C D Len E). }
apply bool_decide_spec in One;subst len;change(eval s(LoadByte(Var Local(strlit "src")))=Some(ValWord first))in First.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(Dec _ _ _ _))in E;cbn[evaluate_body]in E;rewrite First in E;destruct(bool_decide _)in E;[|discriminate E].
set(bound:=set_locals(locals s|+ (strlit "b",ValWord first))s)in*.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval ?st ?g]=>assert(G:eval st g=Some(ValWord(if(first<+n2w 128)%w then n2w 1 else n2w 0)))by(cbn[eval bound set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);rewrite G in E end.
destruct((first<+n2w 128)%w);cbn[ValWord]in E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,bound)]=>destruct(evaluate(p,bound))as[[r|]u]eqn:Arm end.
+injection E as -> <-;assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
exact(proj1(YbEB _ _ _ _ _ Db Arm)).
+destruct(Ya1 _ _ _ _ Arm)as(z&_&Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
lazymatch type of E with evaluate(_,?st)=_=>set(resumed:=st)in*end.
apply(YbHB resumed t dst(n2w 1)ret C);[| |exact E].
all:unfold resumed,bound,Ya;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "b"));rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM,?FLOOKUP_UPDATE;exact D||exact Len.
Qed.
End Qa7z.
Module Q2k.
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
Import QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QaD Qaa QQ.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qaz QtE QbJ QbX Qbb QfB QqB Qd8 QP1 Qa7t.
Definition YbHD(dst:word 64):=N.max(w2n dst+9)(heapEnd+31).
Lemma YbHE {F} (s t:state 64 F)dst len h:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "h")(n2w h) ->Ya s(strlit "n")len ->h<=9 ->w2n dst+128<dimword 64 ->evaluate(YbEE,s)=(None,t) ->w2n dst+h+w2n len<=YbHD dst/\locals t=locals s/\globals t=globals s/\YdS s t(w2n dst+h)(w2n len).
Proof.
intros M D H Len Small Fit E;pose proof(proj1 M)as C;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
assert(A:eval s(Op asm.Add[loc "dst";loc "h"])=Some(ValWord(dst+n2w h)%w))by(cbn[eval loc OPT_MMAP];rewrite D,H;change(Some(ValWord(dst+(n2w h+n2w 0))%w)=Some(ValWord(dst+n2w h)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
change(OPT_MMAP(eval s)[Op asm.Add[loc "dst";loc "h"];loc "src";loc "n"]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A in Args;destruct(eval s(loc "src"))as[src|]in Args;[|discriminate Args].
change(eval s(loc "n")=Some(ValWord len))in Len;rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")(dst+n2w h)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w(w2n len)))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity).
assert(Start:w2n(dst+n2w h)%w=w2n dst+h)by(apply Yo;lia).
assert(Physical:heapEnd+128<dimword 64)by(vm_compute;reflexivity).
assert(End:w2n(dst+n2w h)%w+w2n len<=YXX(dst+n2w h)%w).
{ apply(YbGv entry z _ len val M Base);[rewrite n2w_w2n in Nn;exact Nn|unfold YXX;rewrite Start;lia|exact Call]. }
unfold YXX in End;rewrite Start in End;split;[unfold YbHD;lia|].
split;[reflexivity|split;[exact(YOk entry z _ C Call)|]].
rewrite<-Start;apply(YXV entry z _(w2n len)val Base Nn);[lia|rewrite Start;lia|exact Call].
Qed.
Lemma YbHF {F} (s t:state 64 F)dst len ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+128<dimword 64 ->evaluate(YbED,s)=(Some(panSem.Return ret),t) ->exists k,1<=k/\w2n dst+k<=YbHD dst/\ret=ValWord(n2w k) /\globals t=globals s/\YdS s t(w2n dst)k.
Proof.
intros M D Len Fit E;pose proof(proj1 M)as C;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&h&mid&last&Args&Look&Header&Tail& ->).
cbn[OPT_MMAP eval]in Args;rewrite D,Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDn entry mid dst len h C Base Nn ltac:(lia)Header)as(width&Small& -> &G&Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaE YbEE _ bound last ret eq_refl Tail)as(u&Copy&Ret).
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:Ya bound(strlit "h")(n2w width))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped bound)by exact(YI _ entry _ _ Header M).
destruct(YbHE bound u dst len width Mb Db Hb Nb(proj2 Small)Fit Copy)as(End&L&G' &Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(width+w2n len)))).
{ cbn[eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w width+(len+n2w 0))%w)=Some(ValWord(n2w(width+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(Ymd u last _ _ _ V Ret)as(-> & ->).
exists(width+w2n len);split;[lia|split;[lia|split;[reflexivity|split;[exact(eq_trans G' G)|]]]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by(destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.
Theorem YbHG {F} (s t:state 64 F)dst len ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+128<dimword 64 ->evaluate(YNk,s)=(Some(panSem.Return ret),t) ->exists k,1<=k/\w2n dst+k<=YbHD dst/\ret=ValWord(n2w k) /\globals t=globals s/\YdS s t(w2n dst)k.
Proof.
intros M D Len Fit E;eapply(YbEH s t dst len ret);[exact D|exact Len| | |exact E].
- intros(R&G&Mem);exists 1;split;[lia|split;[unfold YbHD;lia|auto]].
- intros u Cu Dom Du Nu G Mem Run;assert(Mu:mapped u)by(split;[rewrite Cu;apply M|rewrite Dom;apply M]).
destruct(YbHF u t dst len ret Mu Du Nu Fit Run)as(k&Lo&Hi&R&Gu&Outside).
exists k;split;[exact Lo|split;[exact Hi|split;[exact R|split;[congruence|intros a H;rewrite<-Mem;exact(Outside a H)]]]].
Qed.
End Q2k.
Module Qa80.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB QP1 Qa7y Qa7x Q7Q Qa7w.
Local Opaque Ykz.
Import Qa7z Q2k.
Lemma YbHH {F} (write written:state 64 F)dst len first emitted:mapped write ->Ya write(strlit "dst")dst ->Ya write(strlit "n")len ->YbH8 write(strlit "src")len first ->w2n dst+128<dimword 64 ->w2n len+9<dimword 64 ->evaluate(YNk,write)=(Some(panSem.Return emitted),written) ->globals written=globals write/\YdS write written(w2n dst)(Yn7 len first).
Proof.
intros Map D Nn First Fit Size Written.
destruct(YbHG write written dst len emitted Map D Nn Fit Written)as(k&_&Cap&Ret&G&Area).
rewrite(YbHC write written dst len first emitted(proj1 Map)D Nn First Written)in Ret.
injection Ret as Eq;assert(Bk:k<dimword 64)by(unfold YbHD in Cap;change heapEnd with 33806089704 in Cap;change(dimword 64)with 18446744073709551616 in*;lia).
assert(Bs:Yn7 len first<dimword 64)by(unfold Yn7;destruct(YbH6 len first);[change(1<18446744073709551616);lia|pose proof(YbH5 len);lia]).
rewrite !N.mod_small in Eq by assumption;rewrite Eq;auto.
Qed.
End Qa80.
Module Q6G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QbB Ql4.
Import asm.
Import Q6R.
Definition YKQ:=strlit "off".
Definition YbHI:=match YbEy with|DecCall _ _ _ _(Seq _(Dec _ _ _(Seq(If _ _(Dec _ _ _(Seq p _)))_)))=>p|_=>panLang.Skip end.
Definition write_guard:=Cmp Less(named "j")(panLang.Const(n2w 16)):exp 64.
Definition YbHJ:=match YbHI with While _ p=>p|_=>panLang.Skip end.
Lemma offset_add {F} (s t:state 64 F)key n m:Ya s YKQ(n2w n) ->Ya s key(n2w m) ->evaluate(Assign Local YKQ(Op Add[Var Local YKQ;Var Local key]),s)=(None,t) ->Ya t YKQ(n2w(n+m)).
Proof.
intros Nn Mm E;destruct(YcZ _ _ _ _ E)as(v&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Nn,Mm in A.
change(Some(@ValWord 64(n2w n+(n2w m+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0),word_add_n2w in A;injection A as<-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Q6G.
Module Qa81.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB QP1 Qa7y Qa7x Q7Q.
Local Opaque Ykz.
Import Qa80 Qa7z.
Definition Ype {F} (s:state 64 F) (src n first:word 64):=if(n2w 0<+n)%w then eval s(LoadByte(panLang.Const src))=Some(ValWord first)else first=n2w 0.
Lemma YbHK {F} (s t:state 64 F)key dest source size tail dst ptr len first:mapped s ->eval s dest=Some(ValWord dst) ->eval s source=Some(ValWord ptr) ->eval s size=Some(ValWord len) ->Ype s ptr len first ->w2n dst+128<dimword 64 ->w2n len+9<dimword 64 ->evaluate(DecCall key One(strlit "rlp_encode_bytes")[dest;source;size]tail,s)=(None,t) ->exists write last,let width:=Yn7 len first in evaluate(tail,write)=(None,last) /\t=YcU s last key/\globals write=globals s/\ locals write=locals s|+ (key,ValWord(n2w width)) /\mapped write/\be write=be s/\ YdS s write(w2n dst)width.
Proof.
intros Map D P Nn First Room Size Run.
destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&last&A&L&Exec&Tail&End).
cbn[extra.OPT_MMAP]in A;rewrite D,P,Nn in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YNk,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "dst")dst/\Ya entry(strlit "src")ptr/\Ya entry(strlit "n")len).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Keys as(Dst&Src&Len).
assert(Obs:YbH8 entry(strlit "src")len first).
{ unfold YbH8,Ype in*;destruct((n2w 0<+len)%w);[cbn[eval];rewrite Src|];exact First. }
pose proof(YbHC entry z dst len first v(proj1 Map)Dst Len Obs Exec)as ->.
destruct(YbHH entry z dst len first _ Map Dst Len Obs Room Size Exec)as(G&Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
exact(conj Tail(conj End(conj G(conj eq_refl(conj(YI _ entry z _ Exec Map) (conj(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec))))Frame)))))).
Qed.
End Qa81.
Module Q7F.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Qa7x Q7Q.
Local Opaque Ykz.
Import Q6G Qa81.
Definition YbHL:exp 64:=Op asm.Add[Var Local(strlit "buf");Var Local YKQ].
Definition YbHM key:prog 64:=Assign Local YKQ(Op asm.Add[Var Local YKQ;Var Local key]).
Definition YbHN key src len:=DecCall key One(strlit "rlp_encode_bytes")[YbHL;src;len](YbHM key).
Lemma YbHO {F} (s:state 64 F)buf off:Ya s(strlit "buf")buf ->Ya s YKQ(n2w off) ->eval s YbHL=Some(ValWord(buf+n2w off)%w).
Proof.
intros B O;cbn[YbHL eval extra.OPT_MMAP];rewrite B,O.
change(Some(@ValWord 64(buf+(n2w off+n2w 0))%w)=Some(ValWord(buf+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem YbHP {F} (s t:state 64 F)key source size buf off ptr len first:key<>YKQ ->mapped s ->Ya s(strlit "buf")buf ->Ya s YKQ(n2w off) ->eval s source=Some(ValWord ptr) ->eval s size=Some(ValWord len) ->Ype s ptr len first ->w2n buf+off+128<dimword 64 ->w2n len+9<dimword 64 ->evaluate(YbHN key source size,s)=(None,t) ->Ya t YKQ(n2w(off+Yn7 len first)) /\globals t=globals s/\ YdS s t(w2n buf+off)(Yn7 len first).
Proof.
intros K Map B O P Nn First Room Size Run.
assert(At:w2n(buf+n2w off)%w=w2n buf+off)by(apply Yo;lia).
destruct(YbHK s t key YbHL source size(YbHM key) (buf+n2w off)%w ptr len first Map(YbHO s buf off B O)P Nn First ltac:(rewrite At;lia)Size Run)as(st&fin&Adv& -> &G&L&_&_&Frame).
assert(Old:Ya st YKQ(n2w off)).
{ unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(W:Ya st key(n2w(Yn7 len first))).
{ unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(offset_add st fin key off(Yn7 len first)Old W Adv)as Updated.
destruct(YcZ _ _ _ _ Adv)as(v&Read& ->).
split;[apply Ycw;assumption|split;[exact G|rewrite At in Frame;exact Frame]].
Qed.
End Q7F.
Module Qa82.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import Qa81 Q7F Q6R.
Import alignment.
Definition Yjt n:exp 64:=panLang.Load One(increment(strlit "node")(n2w n)).
Definition YbHQ:=YbHN(strlit "w2")(Yjt 48)(Yjt 56).
Definition YbHR:=match buffer_tail with|Seq _(Dec _ _ _(Seq(If _ p _)_))=>p|_=>panLang.Skip end.
Definition YbHS:=match YbHR with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma Y3g {F} (s t:state 64 F)ptr len first:memaddrs t=memaddrs s ->be t=be s ->memory t(byte_align ptr)=memory s(byte_align ptr) ->Ype s ptr len first ->Ype t ptr len first.
Proof.
intros D B M;unfold Ype;destruct((n2w 0<+len)%w);[|auto].
cbn[eval ValWord];unfold mem_load_byte;rewrite D,B,M;auto.
Qed.
Lemma YRB {F} (s t:state 64 F)node slot:Ya s(strlit "node")node ->Ya t(strlit "node")node ->memaddrs t=memaddrs s ->memory t(node+n2w slot)%w=memory s(node+n2w slot)%w ->eval t(Yjt slot)=eval s(Yjt slot).
Proof.
intros N T D M;unfold Yjt;cbn[eval is_wf_shape];rewrite(Ybh _ _ _ _ N),(Ybh _ _ _ _ T).
cbn[ValWord mem_load mem_load_f];rewrite D,M;reflexivity.
Qed.
End Qa82.
Module Qa83.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Qa7x Q7Q.
Local Opaque Ykz.
Import Q6G Qa81 Q7F.
Import alignment.
Import Qa82.
Theorem YbHT {F} (s t:state 64 F)node buf off compact clen cf value vlen vf:mapped s ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->Ya s(strlit "buf")buf ->Ya s YKQ(n2w off) ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->Ype s compact clen cf ->Ype s value vlen vf ->eval s(Yjt 48)=Some(ValWord value) ->eval s(Yjt 56)=Some(ValWord vlen) ->let start:=w2n buf+off in let key_size:=Yn7 clen cf in let val_size:=Yn7 vlen vf in start+key_size+128<dimword 64 ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 -> (forall a,In a[(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true/\a=byte_align value) ->w2n a+8<=start \/start+key_size<=w2n a) ->evaluate(YbHR,s)=(None,t) ->Ya t YKQ(n2w(off+key_size+val_size)) /\globals t=globals s/\ YdS s t start(key_size+val_size).
Proof.
intros Map Node Kind Buf Off Compact Length CFirst VFirst Ptr Size start ks vs Room CS VS Disjoint Run.
assert(KAt:w2n(buf+n2w off)%w=start)by(unfold start;apply Yo;lia).
destruct(YbHK s t(strlit "w")YbHL(Var Local(strlit "cbuf")) (Var Local(strlit "clen"))YbHS(buf+n2w off)%w compact clen cf Map(YbHO _ _ _ Buf Off)Compact Length CFirst ltac:(rewrite KAt;lia)CS Run)as(st&last&Tail& -> &G&L&Ms&Endian&Frame).
change(YdS s st(w2n(buf+n2w off)%w)ks)in Frame;rewrite KAt in Frame.
destruct(Ya1 _ _ _ _ Tail)as(mid&Adv&Choice).
assert(Old:Ya st YKQ(n2w off))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Off).
assert(Emit:Ya st(strlit "w")(n2w ks))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(offset_add st mid(strlit "w")off ks Old Emit Adv)as New.
destruct(YcZ _ _ _ _ Adv)as(v&_& ->).
lazymatch type of Choice with evaluate(_,?mid)=_=>set(current:=mid)in*end.
assert(Keys:Ya current(strlit "k")(n2w 1) /\Ya current(strlit "buf")buf/\Ya current(strlit "node")node).
{ unfold current,Ya;cbn[set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;auto. }
destruct Keys as(K&B&N).
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite K in Choice.
change(evaluate(YbHQ,current)=(None,last))in Choice.
assert(D:memaddrs current=memaddrs s)by(exact(eq_trans(proj2 Ms)(eq_sym(proj2 Map)))).
assert(Fields:forall i,In i[48;56] ->eval current(Yjt i)=eval s(Yjt i)).
{ intros i I;apply(YRB s current node i Node N D);apply Frame;apply Disjoint;left.
destruct I as[<-|[<-|[]]];cbn;auto. }
assert(First:Ype current value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Positive.
- apply(Y3g s current value vlen vf D Endian);[apply Frame,Disjoint;auto|exact VFirst].
- unfold Ype in*;rewrite Positive in*;exact VFirst. }
destruct(YbHP current last(strlit "w2") (Yjt 48)(Yjt 56)buf(off+ks)value vlen vf ltac:(discriminate)Ms B New(eq_trans(Fields 48 ltac:(cbn;auto))Ptr) (eq_trans(Fields 56 ltac:(cbn;auto))Size)First ltac:(unfold start in Room;lia)VS Choice)as(Done&G2&Far).
split;[apply Ycw;[discriminate|exact Done]|split;[change(globals last=globals s);exact(eq_trans G2 G)|]].
intros a Away;change(memory last a=memory s a);rewrite Far by(unfold start in Away;lia);apply Frame;lia.
Qed.
End Qa83.
Module Qa84.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QaM.
Import asm.
Import QaH Qao Qbb QaZ Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaD QfB QaH Q6R QaM.
Definition YbHU:=match buffer_tail with Seq _(Dec _ _ _(Seq _ final))=>final|_=>panLang.Skip end.
Lemma YbHV {F} (s t:state 64 F)node buf off ret:Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s(strlit "off")off ->evaluate(YbHU,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf/\memory t(node+n2w 16)%w=panSem.Word off/\ (forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->memory t a=memory s a).
Proof.
intros Node Buf Off E;change(evaluate(Seq(panLang.Store(increment(strlit "node")(n2w 8))(Var Local(strlit "buf"))) (Seq(panLang.Store(increment(strlit "node")(n2w 16))(Var Local(strlit "off")))(panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaE(panLang.Store(increment(strlit "node")(n2w 8))(Var Local(strlit "buf")))_ _ _ _ eq_refl E)as(u&Store&Tail).
destruct(YaE(panLang.Store(increment(strlit "node")(n2w 16))(Var Local(strlit "off")))_ _ _ _ eq_refl Tail)as(v&Write&End).
pose proof(proj1(Ybl _ _ _ _ Store))as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Ou:eval u(Var Local(strlit "off"))=Some(ValWord off))by(cbn[eval];rewrite Lu;exact Off).
destruct(YbS s u(increment(strlit "node")(n2w 8))(Var Local(strlit "buf"))_ buf(Ybh _ _ _ _ Node)Buf Store)as(_&Cached&Outside).
destruct(YbS u v(increment(strlit "node")(n2w 16))(Var Local(strlit "off"))_ off(Ybh _ _ _ _ Nu)Ou Write)as(_&Size&Rest).
destruct(Ymd v t(panLang.Const(n2w 0))_ ret eq_refl End)as(-> & ->);split;[reflexivity|].
cbn[empty_locals set_locals memory].
split;[rewrite Rest;[exact Cached|intro Same;apply Ydy in Same;change(dimword 64)with 18446744073709551616 in*;lia]|split;[exact Size|]].
intros a A B;rewrite Rest by exact B;apply Outside;exact A.
Qed.
End Qa84.
Module Qa85.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qaz QtE QbJ QbX Qbb QqB Q7Q Qa7w.
Local Opaque Ykz.
Import Q6R.
Import alignment.
Definition YbHW:=match buffer_tail with Seq h _=>h|_=>panLang.Skip end.
Theorem YbHX {F} (s t:state 64 F)buf payload:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "payload")payload ->w2n buf+9<=dimword 64 ->evaluate(YbHW,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdS s t(w2n buf)(Ykz payload).
Proof.
intros C B P Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "buf");Var Local(strlit "payload")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite B,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
set(bindings:=FEMPTY|++ [(strlit "dst",ValWord buf);(strlit "payload_len",ValWord payload)]).
assert(Known:lookup_code(code s)(strlit "rlp_encode_list_header")[ValWord buf;ValWord payload]=Some(pc,(ls,sh)) ->(pc=Yh guestFn_rlp_encode_list_header/\ls=bindings/\sh=One)).
{ unfold lookup_code;rewrite C,Fn;destruct(_&&_)%bool;[intros[= <- <- <-];repeat split;reflexivity|discriminate]. }
change(lookup_code(code s)(strlit "rlp_encode_list_header")[ValWord buf;ValWord payload]=Some(pc,(ls,sh)))in L.
destruct(Known L)as[-> [-> ->]];unfold bindings in Run.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "dst")buf/\Ya entry(strlit "payload_len")payload).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct(YbH3 entry z buf payload ret C(proj1 Keys)(proj2 Keys)Room Run)as(-> &n&Bound&Ret&G&Frame).
injection Ret as Eq;rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;pose proof(YbH5 payload);lia).
split;[reflexivity|split;[exact G|rewrite Eq;exact Frame]].
Qed.
End Qa85.
Module Qa86.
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
Import Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import Qi2 ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qaz QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q.
Local Opaque Ykz.
Import Q6G Qa81 Q6R.
Import alignment.
Import Qa82 Qa83 Qa85 Qa84.
Definition YbHY(node compact value clen vlen a:word 64):=In a[(node+n2w 48)%w;(node+n2w 56)%w] \/ ((n2w 0<+clen)%w=true/\a=byte_align compact) \/((n2w 0<+vlen)%w=true/\a=byte_align value).
Theorem YbHZ {F} (s t:state 64 F)node buf payload compact clen cf value vlen vf ret:mapped s ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w(Ykz payload)) ->Ya s(strlit "payload")payload ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->Ype s compact clen cf ->Ype s value vlen vf ->eval s(Yjt 48)=Some(ValWord value) ->eval s(Yjt 56)=Some(ValWord vlen) -> (forall a,YbHY node compact value clen vlen a ->w2n a+8<=w2n buf) ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->let hw:=Ykz payload in let ks:=Yn7 clen cf in let vs:=Yn7 vlen vf in w2n buf+hw+ks+128<dimword 64 ->evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf/\ memory t(node+n2w 16)%w=panSem.Word(n2w(hw+ks+vs)) /\ forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w -> (w2n a+8<=w2n buf \/w2n buf+(hw+ks+vs)<=w2n a) ->memory t a=memory s a.
Proof.
intros Map Node Kind Buf Hl Pay Comp Len CF VF Ptr Size Sep CS VS hw ks vs Room E.
destruct(YdE YbHW _ s t ret(fun a b v R=>YuF YbHW eq_refl a b(Some(panSem.Return v))R)E)as(u&Header&Rest).
destruct(YbHX s u buf payload(proj1 Map)Buf Pay ltac:(lia)Header)as(L&G&HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(off&fin&Read&Body& ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off)in Read;rewrite L,Hl in Read;injection Read as<-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in*;destruct(YdE p _ entry fin ret(fun a b v R=>YuF p eq_refl a b(Some(panSem.Return v))R)Body)as(mid&Choose&Publish)end.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "buf")buf/\ Ya entry YKQ(n2w hw) /\Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya,YKQ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;auto 8. }
destruct Keys as(N&K&B&Off&C&Cl).
pose proof(YI _ _ _ _ Header Map)as Mu.
pose proof(evaluate_invariants _ _ _ _ Header)as(D&_&Byte&_).
assert(First:forall ptr n first,Ype s ptr n first -> ((n2w 0<+n)%w=true ->YbHY node compact value clen vlen(byte_align ptr)) ->Ype entry ptr n first).
{ intros addr n first Initial Before;destruct((n2w 0<+n)%w)eqn:Positive.
- apply(Y3g s entry addr n first D Byte);[apply HF;left;apply Sep,Before;reflexivity|exact Initial].
- unfold Ype in*;rewrite Positive in*;exact Initial. }
assert(Field:forall i,In i[48;56] ->eval entry(Yjt i)=eval s(Yjt i)).
{ intros i I;apply(YRB s entry node i Node N D);apply HF;left;apply Sep;left;destruct I as[<-|[<-|[]]];cbn;auto. }
rewrite evaluate_eqn in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
change(evaluate(YbHR,entry)=(None,mid))in Choose.
destruct(YbHT entry mid node buf hw compact clen cf value vlen vf Mu N K B Off C Cl(First _ _ _ CF ltac:(unfold YbHY;auto)) (First _ _ _ VF ltac:(unfold YbHY;auto)) (eq_trans(Field 48 ltac:(cbn;auto))Ptr) (eq_trans(Field 56 ltac:(cbn;auto))Size)Room CS VS ltac:(intros a A;left;assert(P:YbHY node compact value clen vlen a)by(unfold YbHY;tauto);specialize(Sep a P);lia)Choose)as(Written&_&Payload).
assert(NM:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbHR eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:Ya mid(strlit "buf")buf)by(unfold Ya;rewrite(Ybf(strlit "buf")YbHR eq_refl _ _ _ Choose Logic.I);exact B).
destruct(YbHV mid fin node buf(n2w(hw+ks+vs))ret NM BM Written Publish)as(-> &Buffer&Count&Cache).
split;[reflexivity|split;[exact Buffer|split;[exact Count|]]].
intros a X Y A;change(memory fin a=memory s a);rewrite Cache by assumption.
rewrite Payload by lia;apply HF;lia.
Qed.
End Qa86.
Module Qa87.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Qa7y Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import QsZ Qo1 Qa7y.
Lemma YbHa(table:fmap funname(list(varname*shape)*(prog 64*shape)))name x y body(a b:word 64)pc ls rt:FLOOKUP table name=Some([(x,One);(y,One)],(body,One)) ->lookup_code table name[ValWord a;ValWord b]=Some(pc,(ls,rt)) ->pc=body/\ls=FEMPTY|++ [(x,ValWord a);(y,ValWord b)] /\rt=One.
Proof. intros Lookup;unfold lookup_code;rewrite Lookup;destruct(_&&_)%bool;[intros[= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
Theorem YbHb {F} (s t:state 64 F)n value len first:code s=Yi ->Ya s YwL(n2w n) ->eval s YbFE=Some(ValWord value) ->eval s YbFD=Some(ValWord len) ->Ype s value len first ->evaluate(YbFF,s)=(None,t) ->Ya t YwL(n2w(n+Yn7 len first)).
Proof.
intros Code Base Ptr Len Read Run;destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&A&L&Call&Update& ->).
cbn[extra.OPT_MMAP]in A;rewrite Ptr,Len in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "rlp_value_encoded_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_value_encoded_len,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "rlp_value_encoded_len")[ValWord value;ValWord len]=Some(pc,(ls,rt)))in L.
rewrite Code in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ D L)as[-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
assert(Keys:Ya entry(strlit "p")value/\Ya entry(strlit "n")len).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(First:YbH8 entry(strlit "p")len first).
{ unfold YbH8,Ype in*;destruct((n2w 0<+len)%w);[cbn[eval];rewrite(proj1 Keys)|];exact Read. }
pose proof(YbHA entry z len first val Code(proj2 Keys)First Call)as ->.
lazymatch type of Update with evaluate(_,?st)=_=>set(resumed:=st)in Update end.
assert(K:Ya resumed YwL(n2w n) /\Ya resumed(strlit "vl")(n2w(Yn7 len first))).
{ unfold resumed,Ya,YwL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
apply Ycw;[discriminate|exact(YbEn _ _ _ _ _(proj1 K)(proj2 K)Update)].
Qed.
End Qa87.
Module Qa88.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qaj.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import Qa82 QsZ Qo1 Qa87 Qs1 QsU.
Theorem YbHc {F} (s t:state 64 F)node clen cf value vlen vf:code s=Yi ->Ya s(strlit "k")(n2w 1) ->Ya s(strlit "node")node ->Ya s(strlit "clen")clen ->eval s(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord cf) ->eval s YbFE=Some(ValWord value) ->eval s YbFD=Some(ValWord vlen) ->Ype s value vlen vf ->evaluate(YbFR,s)=(None,t) ->Ya t YwL(n2w(Yn7 clen cf+Yn7 vlen vf)) /\Yx t=Yx s.
Proof.
intros C K Node Len First P V Read Run.
split;[|exact(YbFS s t None C Run)].
destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&last&A&L&Call&Store& ->).
cbn[extra.OPT_MMAP]in A;rewrite First in A;change(eval s(Var Local(strlit "clen"))=Some(ValWord clen))in Len;rewrite Len in A;injection A as<-.
change(lookup_code(code s)(strlit "rlp_bytes_encoded_len")[ValWord cf;ValWord clen]=Some(pc,(ls,sh)))in L.
rewrite C in L;pose proof(YbFH _ _ _ _ L(set_locals ls(dec_clock s))z _ C Call)as Data.
pose proof(f_equal fst Data)as Mem;change(memory z=memory s)in Mem.
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Endian&_).
destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbF4 L)as[-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
assert(Binds:Ya entry(strlit "first_byte")cf/\Ya entry(strlit "n")clen).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
pose proof(YbH7 entry z clen cf val C(proj2 Binds)(proj1 Binds)Call)as ->.
destruct(Ya1 _ _ _ _ Store)as(assigned&Assign&Arm).
destruct(YcZ _ _ _ _ Assign)as(v&Ev& ->).
cbn[eval set_var set_locals locals]in Ev;rewrite FLOOKUP_UPDATE in Ev;injection Ev as<-.
lazymatch type of Arm with evaluate(_,?st)=_=>set(cur:=st)in Arm end.
assert(Keys:Ya cur(strlit "k")(n2w 1) /\Ya cur(strlit "node")node/\Ya cur YwL(n2w(Yn7 clen cf))).
{ unfold cur,Ya,YwL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Kind&Nd&Payload).
rewrite evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite Kind in Arm;change(evaluate(YbFF,cur)=(None,last))in Arm.
assert(Fld:forall i,eval cur(Yjt i)=eval s(Yjt i)).
{ intro;apply(YRB s cur node _ Node Nd Dom);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:Ype cur value vlen vf)by(apply(Y3g s cur _ _ _ Dom Endian);[exact(f_equal(fun m=>m(byte_align value))Mem)|exact Read]).
apply Ycw;[discriminate|exact(YbHb cur last _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Payload(eq_trans(Fld 48)P) (eq_trans(Fld 56)V)Fir Arm)].
Qed.
End Qa88.
Module Qa89.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qaj.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Qa7x Q7Q.
Local Opaque Ykz.
Import alignment.
Import QsZ Qo1 Qa87 Qs1 QsU.
Theorem YbHd {F} (s t:state 64 F)clen cf:code s=Yi ->Ya s(strlit "k")(n2w 2) ->Ya s(strlit "clen")clen ->eval s(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord cf) ->evaluate(YbFR,s)=(None,t) ->Ya t YwL(n2w(Yn7 clen cf)) /\Yx t=Yx s.
Proof.
intros C K Len First Run.
split;[|exact(YbFS s t None C Run)].
destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&last&A&L&Call&Store& ->).
cbn[extra.OPT_MMAP]in A;rewrite First in A;change(eval s(Var Local(strlit "clen"))=Some(ValWord clen))in Len;rewrite Len in A;injection A as<-.
change(lookup_code(code s)(strlit "rlp_bytes_encoded_len")[ValWord cf;ValWord clen]=Some(pc,(ls,sh)))in L.
rewrite C in L;pose proof(YbFH _ _ _ _ L(set_locals ls(dec_clock s))z _ C Call)as Data.
pose proof(f_equal fst Data)as Mem;change(memory z=memory s)in Mem.
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Endian&_).
destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbF4 L)as[-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
assert(Binds:Ya entry(strlit "first_byte")cf/\Ya entry(strlit "n")clen).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
pose proof(YbH7 entry z clen cf val C(proj2 Binds)(proj1 Binds)Call)as ->.
destruct(Ya1 _ _ _ _ Store)as(assigned&Assign&Arm).
destruct(YcZ _ _ _ _ Assign)as(v&Ev& ->).
cbn[eval set_var set_locals locals]in Ev;rewrite FLOOKUP_UPDATE in Ev;injection Ev as<-.
lazymatch type of Arm with evaluate(_,?st)=_=>set(cur:=st)in Arm end.
assert(Keys:Ya cur(strlit "k")(n2w 2) /\Ya cur YwL(n2w(Yn7 clen cf))).
{ unfold cur,Ya,YwL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Kind&Payload).
rewrite evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite Kind in Arm;change(evaluate(panLang.Skip,cur)=(None,last))in Arm.
rewrite evaluate_eqn in Arm;injection Arm as<-;apply Ycw;[discriminate|exact Payload].
Qed.
End Qa89.
Module Qa8A.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import QsZ QsU Qs1 Qs4.
Definition YbHe(n raw:word64):word64:=if(n2w 0<+n)%w then raw else n2w 0.
Lemma YbHf n raw:Yn7 n(YbHe n raw)=Yn7 n raw.
Proof.
unfold YbHe;destruct((n2w 0<+n)%w)eqn:Pos;[reflexivity|].
unfold Yn7,YbH6;destruct(bool_decide(n=n2w 1))eqn:IsOne;[apply bool_decide_spec in IsOne;subst;discriminate|reflexivity].
Qed.
Theorem YbHg {F} (s t:state 64 F)dst n:mapped s ->Ya s(strlit "cbuf")dst ->Ya s(strlit "nlen")n ->w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(YbF6,s)=(None,t) ->exists mid clen raw,evaluate(YbFG,s)=(None,mid) /\evaluate(YbFR,mid)=(None,t) /\ Ya mid(strlit "clen")clen/\w2n clen<=heapEnd+2/\eval mid(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord raw) /\ YdS s mid(w2n dst)(w2n n/2+2) /\ Ype mid dst clen(YbHe clen raw).
Proof.
intros M Buf Len Fit Space E;destruct(Ya1 _ _ _ _ E)as(mid&Compact&Tail).
destruct(YbF5 _ _ _ M Compact)as(clen&Cl&Bound).
assert(B:Ya mid(strlit "cbuf")dst)by(unfold Ya;rewrite(Ybf(strlit "cbuf")YbFG eq_refl _ _ _ Compact Logic.I);exact Buf).
pose proof Tail as Tmp;destruct(Yhl _ _ _ _ _ _ _ Tmp)as(vs&pc&ls&rt&val&z&fin&Args&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval mid(LoadByte(Var Local(strlit "cbuf"))))as[v|]eqn:Read;[|discriminate].
cbn[eval]in Read;rewrite B in Read;cbn[ValWord]in Read;destruct(mem_load_byte _ _ _ _)as[b|]eqn:Byte;[|discriminate];injection Read as<-.
exists mid,clen,(w2w b);split;[exact Compact|split;[exact Tail|split;[exact Cl|split;[exact Bound|split]]]].
- cbn[eval];rewrite B;cbn[ValWord];rewrite Byte;reflexivity.
- split;[exact(compact_call_range s mid dst n(proj1 M)Buf Len Fit Space Compact)|].
unfold Ype,YbHe;destruct((n2w 0<+clen)%w);[cbn[eval ValWord];rewrite Byte|];reflexivity.
Qed.
End Qa8A.
Module Qa8B.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QaZ QQ Qaj QcY Qc8.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB QaO Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import Qa82 Qo1 Qs4 Qa8A QsK QsZ Qs1.
Theorem YbHh {F} (s t:state 64 F)hp node kind:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "k")kind ->evaluate(YbF7,s)=(None,t) ->exists(enc last:state 64 F)clen raw,mapped enc/\Ya enc(strlit "node")node/\Ya enc(strlit "k")kind/\ Ya enc(strlit "clen")clen/\eval enc(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord raw) /\ evaluate(YbFR,enc)=(None,last) /\ (forall a,YbFT hp a ->memory enc a=memory s a) /\be enc=be s/\ Ya t(strlit "cbuf")hp/\Ya t(strlit "clen")clen/\w2n clen<=heapEnd+2/\ Ype t hp clen(YbHe clen raw) /\forall val,Ya last YwL val ->Ya t YwL val.
Proof.
intros Map Hp Fit Node Kind Run;pose proof(proj1 Map)as Code.
destruct(YdV _ _ _ _ _ _ Run)as(n&u&Read&R1& ->).
destruct(Yhi _ _ _ Read)as(nw& ->).
destruct(Ya1 _ _ _ _ R1)as(allocated&Alloc&R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(YbFK,entry)=(None,allocated))in Alloc.
assert(Nlen:Ya entry(strlit "nlen")nw)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbFL entry allocated hp nw Code Hp Fit Nlen Alloc)as(Buf&Same&Space&Nfit).
destruct(YdV _ _ _ _ _ _ R2)as(leaf&last&_&R3& ->).
destruct(Ya1 _ _ _ _ R3)as(mid&Mark&Pair).
lazymatch type of Mark with evaluate(?p,?st)=_=>set(flag_entry:=st)in*;set(mark:=p)in*end.
assert(CodeA:code allocated=Yi)by exact(eq_trans(evaluate_code_invariant _ entry _ _ Alloc)Code).
assert(Mem:memory mid=memory flag_entry).
{ refine(f_equal fst(Ygj _ QcY.YhD mark eq_refl flag_entry mid None CodeA Mark)). }
assert(CodeM:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ flag_entry _ _ Mark)CodeA).
assert(Bm:Ya mid(strlit "cbuf")hp).
{ unfold Ya;rewrite(Ybf(strlit "cbuf")mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf. }
assert(Nm:Ya mid(strlit "nlen")nw).
{ unfold Ya;rewrite(Ybf(strlit "nlen")mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
rewrite(Ybf(strlit "nlen")YbFK eq_refl _ _ _ Alloc I);exact Nlen. }
assert(Am:mapped allocated)by(exact(YI _ entry allocated _ Alloc Map)).
assert(Mm:mapped mid)by(exact(YI _ flag_entry mid _ Mark Am)).
destruct(YbHg mid last hp nw Mm Bm Nm Nfit ltac:(pose proof(w2n_lt Yy);lia)Pair)as(encoded&clen&raw&Compact&Measure&Cl&Bound&Byte&Range&Obs).
assert(Me:mapped encoded)by(exact(YI _ _ _ _ Compact Mm)).
assert(Keep:forall key w,key<>strlit "isl" ->key<>strlit "nlen" ->framed key YbFK=true ->framed key mark=true ->framed key YbFG=true ->Ya s key w ->Ya encoded key w).
{ intros key w I N A B C H;unfold Ya;rewrite(Ybf key _ C _ _ _ Compact Logic.I),(Ybf key _ B _ _ _ Mark Logic.I).
unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|].
rewrite(Ybf key _ A _ _ _ Alloc Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Benc:Ya encoded(strlit "cbuf")hp)by(unfold Ya;rewrite(Ybf(strlit "cbuf")YbFG eq_refl _ _ _ Compact Logic.I);exact Bm).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_&_&BE1&_);pose proof(evaluate_invariants _ _ _ _ Mark)as(_&_&BE2&_);pose proof(evaluate_invariants _ _ _ _ Compact)as(_&_&BE3&_);change(be allocated=be s)in BE1;change(be mid=be allocated)in BE2.
pose proof(evaluate_invariants _ _ _ _ Measure)as(Dlast&_&BElast&_).
pose proof(f_equal fst(YbFS encoded last None(proj1 Me)Measure))as Data;change(memory last=memory encoded)in Data.
exists encoded,last,clen,raw;split;[exact Me|split;[exact(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)eq_refl eq_refl eq_refl Node)|split;[exact(Keep(strlit "k")kind ltac:(discriminate)ltac:(discriminate)eq_refl eq_refl eq_refl Kind)|]]].
split;[exact Cl|split;[exact Byte|split;[exact Measure|split]]].
- intros a Outside;rewrite Range;[rewrite Mem;exact(f_equal(fun m=>m a)Same)|unfold YbFT in Outside;lia].
- split;[congruence|split].
+do 2(apply Ycw;[discriminate|]);unfold Ya;rewrite(Ybf(strlit "cbuf")YbFR eq_refl _ _ _ Measure Logic.I);exact Benc.
+split;[do 2(apply Ycw;[discriminate|]);unfold Ya;rewrite(Ybf(strlit "clen")YbFR eq_refl _ _ _ Measure Logic.I);exact Cl|split;[exact Bound|split]].
*apply(Y3g encoded last _ _ _ Dlast BElast);[rewrite Data;reflexivity|exact Obs].
*intros val H;do 2(apply Ycw;[discriminate|]);exact H.
Qed.
End Qa8B.
Module Qa8C.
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
Import Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qi2 ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qaz QtE QbJ QbX Qbb QqB QaO Q7Q.
Local Opaque Ykz.
Import alignment.
Import Qsv QsK.
Theorem YbHi {F} (s t:state 64 F)fr node kind ret:Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->eval s YbEr=Some(ValWord kind) -> (kind=n2w 1 \/kind=n2w 2) ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->exists entry mid last:state 64 F,evaluate(YbF7,entry)=(None,mid) /\evaluate(YbEo,mid)=(Some(panSem.Return ret),last) /\ memory t=memory last/\memory entry=memory s/\globals entry=globals s/\memaddrs entry=memaddrs s/\be entry=be s/\code entry=code s/\ Ya entry(strlit "node")node/\Ya entry(strlit "k")kind/\Ya mid(strlit "fr")fr/\globals t=globals last.
Proof.
intros Fr Node Tag Which E;destruct(returned_decl _ _ _ _ _ _ _ E)as(tag&u&Read&A& ->).
change(eval s YbEr=Some tag)in Read;rewrite Tag in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(x&v& [= <-] &B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(y&z& [= <-] &C& ->).
destruct(returned_decl _ _ _ _ _ _ _ C)as(zz&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry(strlit "k")kind)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>destruct(YdE p _ _ _ _(fun a b v R=>YuF p eq_refl a b(Some(panSem.Return v))R)Run)as(mid&Prepare&Stores)end.
assert(Frame:Ya entry(strlit "fr")fr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr).
assert(Fm:Ya mid(strlit "fr")fr)by(unfold Ya;lazymatch type of Prepare with evaluate(?p,_)=_=>rewrite(Ybf(strlit "fr")p eq_refl _ _ _ Prepare I);exact Frame end).
rewrite evaluate_eqn in Prepare;cbn[evaluate_body eval]in Prepare;rewrite K in Prepare.
assert(Prep:evaluate(YbF7,entry)=(None,mid))by(destruct Which as[->| ->];exact Prepare).
exists entry,mid,last;split;[exact Prep|split;[exact Stores|]];repeat split;try reflexivity;try assumption;unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node.
Qed.
End Qa8C.
Module Qa8D.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import Qa82 Qo1 Qa88 Qa89 Qa8A QsK Qs1 Qa8B.
Theorem YbHj {F} (s t:state 64 F)hp node:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 2) ->evaluate(YbF7,s)=(None,t) ->exists clen cf,Ya t(strlit "cbuf")hp/\Ya t(strlit "clen")clen/\ w2n clen<=heapEnd+2/\Ype t hp clen cf/\Ya t YwL(n2w(Yn7 clen cf)).
Proof.
intros M Hp Fit Node K Run;destruct(YbHh s t hp node _ M Hp Fit Node K Run)as(enc&last&clen&raw&Me&Ne&Ke&Cl&Byte&Tail&Keep&BE&Buf&Len&Bound&First&Payload).
exists clen,(YbHe clen raw);split;[exact Buf|split;[exact Len|split;[exact Bound|split;[exact First|]]]].
apply Payload;rewrite YbHf;exact(proj1(YbHd enc last clen raw(proj1 Me)Ke Cl Byte Tail)).
Qed.
Theorem YbHk {F} (s t:state 64 F)hp node value vlen vf:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->eval s(Yjt 48)=Some(ValWord value) ->eval s(Yjt 56)=Some(ValWord vlen) ->Ype s value vlen vf -> (forall a,In a[(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true/\a=byte_align value) ->YbFT hp a) ->evaluate(YbF7,s)=(None,t) ->exists clen cf,Ya t(strlit "cbuf")hp/\Ya t(strlit "clen")clen/\w2n clen<=heapEnd+2/\ Ype t hp clen cf/\Ya t YwL(n2w(Yn7 clen cf+Yn7 vlen vf)).
Proof.
intros M Hp Fit Node K V L Vf Sep Run;destruct(YbHh s t hp node _ M Hp Fit Node K Run)as(enc&last&clen&raw&Me&Ne&Ke&Cl&Byte&Tail&Keep&BE&Buf&Len&Bound&First&Payload).
assert(D:memaddrs enc=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,In i[48;56] ->eval enc(Yjt i)=eval s(Yjt i)).
{ intros i H;apply(YRB s enc node i Node Ne D);apply Keep,Sep;left;destruct H as[<-|[<-|[]]];cbn;auto. }
assert(Fir:Ype enc value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Positive;[|unfold Ype in*;rewrite Positive in*;exact Vf].
apply(Y3g s enc _ _ _ D BE);[apply Keep,Sep;right;auto|exact Vf]. }
exists clen,(YbHe clen raw);split;[exact Buf|split;[exact Len|split;[exact Bound|split;[exact First|]]]].
apply Payload;rewrite YbHf;exact(proj1(YbHc enc last node clen raw value vlen vf(proj1 Me)Ke Ne Cl Byte(eq_trans(Field 48 ltac:(cbn;auto))V)(eq_trans(Field 56 ltac:(cbn;auto))L)Fir Tail)).
Qed.
End Qa8D.
Module Qa8E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Qaz.
Import Ast.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import asm.
Import Qo1 Qam Qao Qbb Qsv QaH Qa6.
Theorem YbHl {F} (s t:state 64 F)fr compact clen payload ret:Ya s(strlit "fr")fr ->Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->Ya s YwL payload ->evaluate(YbEo,s)=(Some(panSem.Return ret),t) ->memory t(fr+n2w 24)%w=panSem.Word compact/\memory t(fr+n2w 32)%w=panSem.Word clen/\memory t(fr+n2w 40)%w=panSem.Word payload/\ forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros Fr Buf Len Pay E.
destruct(YcY _ _ _ _ _ _ E)as(u&A&E1).
destruct(YcY _ _ _ _ _ _ E1)as(v&B&E2).
destruct(YcY _ _ _ _ _ _ E2)as(z&C&Ret).
pose proof(YpX _ _ _ Ret)as ->.
assert(Lu:locals u=locals s)by(lazymatch type of A with evaluate(?p,_)=_=>apply fmap_eq_flookup;intro k;exact(Ybf k p eq_refl s u None A I)end).
assert(Lv:locals v=locals s)by(lazymatch type of B with evaluate(?p,_)=_=>rewrite<-Lu;apply fmap_eq_flookup;intro k;exact(Ybf k p eq_refl u v None B I)end).
assert(Fu:Ya u(strlit "fr")fr)by(unfold Ya;rewrite Lu;exact Fr).
assert(Fv:Ya v(strlit "fr")fr)by(unfold Ya;rewrite Lv;exact Fr).
assert(L:Ya u(strlit "clen")clen)by(unfold Ya;rewrite Lu;exact Len).
assert(P:Ya v YwL payload)by(unfold Ya;rewrite Lv;exact Pay).
destruct(YbS s u _(Var Local(strlit "cbuf"))_ compact(Ybh s _ fr(n2w 24)Fr)Buf A)as(_&CA&OtherA).
destruct(YbS u v _(Var Local(strlit "clen"))_ clen(Ybh u _ fr(n2w 32)Fu)L B)as(_&CB&OtherB).
destruct(YbS v z _(Var Local(strlit "payload"))_ payload(Ybh v _ fr(n2w 40)Fv)P C)as(_&Cell&OtherC).
change(memory(empty_locals z))with(memory z).
assert(D:forall i j,i<64 ->j<64 ->i<>j ->(fr+n2w i)%w<>(fr+n2w j)%w).
{ intros i j I J Ne Same;apply Ne;eapply Ydy;[change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia|exact Same]. }
split;[rewrite OtherC,OtherB by(apply D;lia);exact CA|split;[rewrite OtherC by(apply D;lia);exact CB|split;[exact Cell|]]].
intros a D1 D2 D3;rewrite OtherC,OtherB,OtherA by assumption;reflexivity.
Qed.
End Qa8E.
Module Qa8F.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB Qa7x Q7Q.
Local Opaque Ykz.
Import Qa81.
Import alignment.
Import Qa82 Qo1 Qs1 Qa8C Qa8D Qa8E Qsv.
Definition YbHm {F} (s:state 64 F) (kind node hp:word64)(extra:N):= (kind=n2w 2/\extra=0) \/(kind=n2w 1/\exists value vlen vf,eval s(Yjt 48)=Some(ValWord value) /\eval s(Yjt 56)=Some(ValWord vlen) /\Ype s value vlen vf/\ (forall a,In a[(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true/\a=byte_align value) ->YbFT hp a) /\extra=Yn7 vlen vf).
Theorem YbHn {F} (s t:state 64 F)fr node hp kind extra ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->eval s YbEr=Some(ValWord kind) ->YbHm s kind node hp extra -> (forall i,In i[24;32;40] ->byte_align hp<>(fr+n2w i)%w) ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->exists clen cf,memory t(fr+n2w 24)%w=panSem.Word hp/\memory t(fr+n2w 32)%w=panSem.Word clen/\ memory t(fr+n2w 40)%w=panSem.Word(n2w(Yn7 clen cf+extra)) /\w2n clen<=heapEnd+2/\Ype t hp clen cf/\ forall a,YbFT hp a ->(forall i,In i[24;32;40] ->a<>(fr+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M Hp Fit Fr Node Tag Src Sep Run.
assert(Which:kind=n2w 1 \/kind=n2w 2)by(destruct Src as[[? _]|[? _]];auto).
destruct(YbHi s t fr node kind ret Fr Node Tag Which Run)as(entry&mid&last&Prepare&Stores&Out&Mem&G&D&BE&C&N&K&Fm&Gout).
assert(Me:mapped entry)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(He:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(rewrite G;exact Hp).
assert(W:exists clen cf,Ya mid(strlit "cbuf")hp/\Ya mid(strlit "clen")clen/\w2n clen<=heapEnd+2/\ Ype mid hp clen cf/\Ya mid YwL(n2w(Yn7 clen cf+extra))).
{ destruct Src as[[-> ->]|[-> (value&vl&vf&Ptr&Len&First&Away& ->)]].
- destruct(YbHj entry mid hp node Me He Fit N K Prepare)as(cl&fb&A&B&H&Fi&P).
exists cl,fb;rewrite N.add_0_r;auto 6.
- assert(Field:forall i,eval entry(Yjt i)=eval s(Yjt i))by(intro;apply(YRB s entry node _ Node N D);rewrite Mem;reflexivity).
assert(Fir:Ype entry value vl vf)by(apply(Y3g s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
exact(YbHk entry mid hp node value vl vf Me He Fit N K(eq_trans(Field 48)Ptr)(eq_trans(Field 56)Len)Fir Away Prepare). }
destruct W as(clen&cf&Buf&Cl&Bound&First&Payload).
destruct(YbHl mid last fr hp clen _ ret Fm Buf Cl Payload Stores)as(StoreBuf&StoreLen&StorePay&Other).
exists clen,cf;rewrite Out;split;[exact StoreBuf|split;[exact StoreLen|split;[exact StorePay|split;[exact Bound|split]]]].
- pose proof(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_);pose proof(evaluate_invariants _ _ _ _ Prepare)as(Dm&_&Bm&_).
apply(Y3g mid t _ _ _ ltac:(congruence)ltac:(congruence));[rewrite Out;apply Other;apply Sep;cbn;auto|exact First].
- intros a Away Sites;rewrite Other by(apply Sites;cbn;auto);rewrite(YbFU entry mid hp(proj1 Me)He Fit Prepare a Away),Mem;reflexivity.
Qed.
End Qa8F.
Module Qa8G.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QaZ QQ Qc8.
Import Parameters SourceSemantics.
Import Qad Qa2 ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QhP QfC Qas QtE QbJ QbX Qbb QqB Q7Q.
Local Opaque Ykz.
Import alignment.
Import Qs4 QsK.
Import Qf1 QhP ProtectedGlobal.
Definition YbHo:=match YbF7 with Dec _ _ _(Seq _ p)=>p|_=>panLang.Skip end.
Example after_reserve_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")16)YbHo=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbHp {F} (s t:state 64 F)hp fp sp n:code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "nlen")n ->evaluate(YbFK,s)=(None,t) ->exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n Yy.
Proof.
intros C P Ord Nn E;destruct(Yqi _ _ _ _ _ E)as(vs&b&ls&rt&val&z&Args&L&Run& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nn in Args.
change(Some[ValWord(word_lsr n 1+(n2w 2+n2w 0))%w]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
change(lookup_code(code s)(strlit "alloc")[ValWord(YbFI n)]=Some(b,(ls,rt)))in L.
rewrite C in L;destruct(YAp _ _ _ _(dec_clock s)z hp fp sp _ C P Ord L Run)as(-> &Room&Ptrs&Ordered&_).
set(next:=Qad.Yac hp(YbFI n))in*;exists next;split;[exact(proj1 Ptrs)|].
destruct Ord as(_&_&_&_&_&Ah&_);destruct Ordered as(_&High&_&_&_&An&_).
apply aligned_iff in Ah,An;change(w2n hp mod 8=0)in Ah;change(w2n next mod 8=0)in An.
rewrite YbFJ in Room;change(w2n Yy)with scratchStart;lia.
Qed.
Theorem YbHq {F} (s t:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(YbF7,s)=(None,t) ->exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n Yy.
Proof.
intros M P Ord Run;destruct(YdV _ _ _ _ _ _ Run)as(n&u&Read&R1& ->).
destruct(Yhi _ _ _ Read)as(nw& ->).
destruct(Ya1 _ _ _ _ R1)as(allocated&Alloc&R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Nlen:Ya entry(strlit "nlen")nw)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbHp entry allocated hp fp sp nw(proj1 M)P Ord Nlen Alloc)as(next&G&Bounds).
exists next;split;[|exact Bounds].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord next)).
rewrite(YbP _ _(YbL _ 16)YbHo after_reserve_heap allocated u None(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))R2);exact G.
Qed.
End Qa8G.
