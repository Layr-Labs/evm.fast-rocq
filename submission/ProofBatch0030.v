From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0026 ProofBatch0004 ProofBatch0002 ProofBatch0023 ProofBatch0001 ProofBatch0008 ProofBatch0007 ProofBatch0028 ProofBatch0024 ProofBatch0014 ProofBatch0018 ProofBatch0006 ProofBatch0029 ProofBatch0005 ProofBatch0009 ProofBatch0021 ProofBatch0025 ProofBatch0012.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
Module Qqg.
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
Import asm.
Import QpG.
Definition YbFV:=panLang.Load One(increment(strlit "node")(n2w 48)):exp 64.
Definition YHU:=DecCall(strlit "rl")One(strlit "node_ref_len")[YbFV] (Assign Local YvT(Op Add[Var Local YvT;Var Local(strlit "rl")])).
Definition Yu5 tag(p:prog 64):=If(Cmp Equal(Var Local(strlit "k"))(panLang.Const(n2w tag)))p panLang.Skip.
End Qqg.
Module Qr6.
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
Import QT QU QQ QaY QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import QeI.
Import Qe7.
Import Qa0q QwU Qi4 QaA QrV Qa1.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Lemma YbFW {F} (s t:state 64 F)start:Ya s(strlit "o")start ->evaluate(While compact_guard YaDh,s)=(None,t) ->exists last,Ya t(strlit "o")last/\w2n last+clock t<=w2n start+clock s.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t start Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t start Fuel O E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s compact_guard)as[[[w]| | ]|];try discriminate E.
destruct(negb _)eqn:A;[|injection E as<-;exists start;split;[exact O|lia]].
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaDh,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(Y3h YaDh eq_refl _ _ _ Step);destruct r;contradiction||discriminate E. }
pose proof(Yp1(strlit "o")YaDh 1 eq_refl(dec_clock s)start O)as Next;rewrite Step in Next.
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
destruct(IH(clock mid)ltac:(lia)mid t _ eq_refl Next E)as(last&At&End).
assert(D:w2n(start+n2w 1)%w<=w2n start+1)by(change((w2n start+1)mod dimword 64<=w2n start+1);apply N.Div0.mod_le).
exists last;split;[exact At|lia].
Qed.
Theorem YbFX {F} (s t:state 64 F)ret:mapped s ->evaluate(YaDg,s)=(Some(panSem.Return ret),t) ->exists w,ret=ValWord w/\w2n w<=heapEnd+2.
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E)as(flag&u&_&R1&_).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(i&v&_&R2&_).
lazymatch type of R2 with evaluate(Seq ?p _,_)=_=>assert(NoEarly:forall(a b:state 64 F)val,evaluate(p,a)<>(Some(panSem.Return val),b))end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn[evaluate_body]in Early.
destruct(eval a _)as[[[w]| | ]|];try discriminate Early;destruct(negb _)in Early;lazymatch type of Early with evaluate(?p,_)=_=>exact(Y3h p eq_refl _ _ _ Early)end. }
destruct(YdA _ _ _ _ _ NoEarly R2)as(before&Setup&Rest).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(o&z& [= <-] &R3&_).
destruct(YdA _ _ _ _ _(fun a b val Early=>Yb9c compact_guard YaDh(Y3h YaDh eq_refl)a b _ Early)R3)as(endst&Loop&Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(While compact_guard YaDh,entry)=(None,endst))in Loop.
assert(Init:Ya entry(strlit "o")(n2w 1))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbFW entry endst _ Init Loop)as(w&W&Size).
assert(B:@YtV F(While compact_guard YaDh)(1+heapEnd)).
{ apply(YaDe "nibs" _ _ 2);[exact YaDi|..];vm_compute;repeat split;discriminate||reflexivity. }
pose proof(B entry None endst(YI _ _ _ _ Setup M)Loop ltac:(discriminate))as Clock.
exists w;split;[rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite W in Ret;destruct(_<=?_)in Ret;[now injection Ret|discriminate]|change(w2n(n2w 1:word 64))with 1 in Size;lia].
Qed.
End Qr6.
Module Qqj.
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
Import asm.
Import Qao Qbb.
Lemma YbFY {F} (s:state 64 F)key ptr off w got:Ya s key ptr ->memory s(ptr+n2w off)%w=panSem.Word w ->eval s(panLang.Load One(increment key(n2w off)))=Some(ValWord got) ->got=w.
Proof.
intros Ptr Cell Read;cbn[eval]in Read;rewrite(Ybg _ _ _ _ Ptr)in Read;cbn[ValWord mem_load mem_load_f]in Read.
destruct(classical_dec _);[rewrite Cell in Read;now injection Read|discriminate].
Qed.
End Qqj.
Module Qtq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb Qr6 QrV.
Import Parameters.
Lemma YbFZ:FLOOKUP Yi(strlit "nibble_list_to_compact")=Some([(strlit "nibs",One);(strlit "n",One);(strlit "is_leaf",One);(strlit "dst",One)],(YaDg,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YbFa:FLOOKUP Yi(strlit "rlp_bytes_encoded_len")=Some([(strlit "first_byte",One);(strlit "n",One)],(Yh guestFn_rlp_bytes_encoded_len,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Lemma YbFb {F} (s t:state 64 F)args:mapped s ->evaluate(panLang.Call(Some(Some(Local,strlit "clen"),None))(strlit "nibble_list_to_compact")args,s)=(None,t) ->exists w,Ya t(strlit "clen")w/\w2n w<=heapEnd+2.
Proof.
intros M E;destruct(Yqm _ _ _ _ _ E)as(vs&b&ls&rt&val&z&_&L&Run& ->).
unfold lookup_code in L;rewrite(proj1 M),YbFZ in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbFX entry _ _ M Run)as(w& -> &B).
exists w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact B].
Qed.
Definition YbFc:=match Yh guestFn__node_rlp_begin with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _(Dec _ _ _(Seq _(Dec _ _ _(Seq _ program))))_)_))))=>program|_=>panLang.Skip end.
End Qtq.
Module Qtn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Definition YbFd:=match Yh guestFn__node_rlp_begin with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))))=>p|_=>panLang.Skip end.
End Qtn.
Module Quo.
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
Import QT QU QaZ QaY QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qe7.
Import QwU Qi4 QaA QrV Qa1.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Import QcW Qbb Qaa QaZ QbB.
Lemma YbFe {F} (s t:state 64 F)dst o len:Ya s(strlit "dst")dst ->Ya s(strlit "o")o ->w2n o<len ->w2n dst+len<=dimword 64 ->evaluate(YaDh,s)=(None,t) ->YdV s t(w2n dst)len.
Proof.
intros D O Below Room Run;destruct(Ya2 _ _ _ _ Run)as(u&Store&Tail).
assert(Addr:eval s(Op Add[Var Local(strlit "dst");Var Local(strlit "o")])=Some(ValWord(dst+o)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite D,O;change(Some(ValWord(dst+(o+n2w 0))%w)=Some(ValWord(dst+o)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(At:w2n(dst+o)%w=w2n dst+w2n o)by(rewrite<-(n2w_w2n o)at 1;apply Yo;lia).
destruct(YF5 _ _ s u(dst+o)%w(w2n dst)len Addr ltac:(lia)Store)as(_&_&Keep).
destruct(Ya2 _ _ _ _ Tail)as(v&A&B).
destruct(YcZ _ _ _ _ A)as(x&_& ->);destruct(YcZ _ _ _ _ B)as(y&_& ->);exact Keep.
Qed.
Lemma YbFf {F} key delta(s t:state 64 F)w:counter_effect key YaDh=Some delta ->Ya s key w ->evaluate(YaDh,s)=(None,t) ->Ya t key(w+n2w delta)%w.
Proof. intros Check W Run;pose proof(Yp1 key YaDh _ Check s w W)as Next;rewrite Run in Next;exact Next. Qed.
Lemma YbFg {F} (s t:state 64 F)dst n i o:Ya s(strlit "dst")dst ->Ya s(strlit "n")n ->Ya s(strlit "i")i ->Ya s(strlit "o")o ->2*w2n o<=w2n i+2 ->w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(While compact_guard YaDh,s)=(None,t) ->YdV s t(w2n dst)(w2n n/2+2).
Proof.
remember(clock s)as fuel;revert s t i o Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i o Fuel D Nn I0 O Count Fit Space Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s compact_guard)as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection Run as<-;intros a _;reflexivity].
destruct(lower_true s _ _ _ G ltac:(intro Z;subst w;discriminate Active))as(idx&lim&Ix&Nx&Less).
unfold Ya in Ix;rewrite I0 in Ix;injection Ix as<-;change(FLOOKUP(locals s)(strlit "n")=Some(ValWord lim))in Nx;rewrite Nn in Nx;injection Nx as<-.
destruct(clock s=?0)eqn:Empty;[discriminate Run|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YaDh,dec_clock s))as[[r|]mid]eqn:Step; [pose proof(Y3h YaDh eq_refl _ _ _ Step);destruct r;contradiction||discriminate Run|].
assert(Off:w2n o<w2n n/2+2)by lia.
pose proof(YbFe(dec_clock s)mid dst o _ D O Off Space Step)as First.
pose proof(YbFf(strlit "i")2(dec_clock s)mid i eq_refl I0 Step)as NextI.
pose proof(YbFf(strlit "o")1(dec_clock s)mid o eq_refl O Step)as NextO.
pose proof(YbFf(strlit "n")0(dec_clock s)mid n eq_refl Nn Step)as NextN.
pose proof(YbFf(strlit "dst")0(dec_clock s)mid dst eq_refl D Step)as NextD.
rewrite(proj1 WORD_ADD_0)in NextD,NextN.
pose proof(evaluate_clock _ _ _ _ Step)as Clock;cbn[clock dec_clock set_clock]in Clock.
assert(Ratio:2*w2n(o+n2w 1)%w<=w2n(i+n2w 2)%w+2)by(rewrite !Yo by lia;lia).
pose proof(IH(clock mid)ltac:(lia)mid t _ _ eq_refl NextD NextN NextI NextO Ratio Fit Space Run)as Later.
intros a Away;rewrite Later by exact Away;exact(First a Away).
Qed.
Import Qje QkB.
Definition compact_first_byte:=match YaDg with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Lemma YbFh {F} (s t:state 64 F)dst len:Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w 0) ->0<len ->evaluate(compact_first_byte,s)=(None,t) ->YdV s t(w2n dst)len/\ (exists i,Ya t(strlit "i")i) /\ forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros D I0 Pos E;destruct(Yb55 _ _ _ _ _ E)as[Even|Odd].
- destruct(YF5(Var Local(strlit "dst"))_ s t dst(w2n dst)len D ltac:(lia)Even)as(Loc&_&Keep);split;[exact Keep|split;[exists(n2w 0);unfold Ya;rewrite Loc;exact I0|intros;rewrite Loc;reflexivity]].
- destruct(Ya2 _ _ _ _ Odd)as(u&Byte&Assign).
destruct(YF5(Var Local(strlit "dst"))_ s u dst(w2n dst)len D ltac:(lia)Byte)as(Loc&_&Keep).
destruct(YcZ _ _ _ _ Assign)as(v& [= <-] & ->);split;[exact Keep|split;[exists(n2w 1);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence]].
Qed.
Theorem YbFi {F} (s t:state 64 F)dst n ret:Ya s(strlit "dst")dst ->Ya s(strlit "n")n ->w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(YaDg,s)=(Some(panSem.Return ret),t) ->YdV s t(w2n dst)(w2n n/2+2).
Proof.
intros D Nn Fit Space E;destruct(returned_decl _ _ _ _ _ _ _ E)as(flag&u&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(i&v& [= <-] &R2& ->).
lazymatch type of R2 with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in*;assert(NoEarly:forall(a b:state 64 F)val,evaluate(p,a)<>(Some(panSem.Return val),b))end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn[evaluate_body]in Early.
destruct(eval a _)as[[[w]| | ]|];try discriminate Early;destruct(negb _)in Early;lazymatch type of Early with evaluate(?p,_)=_=>exact(Y3h p eq_refl _ _ _ Early)end. }
destruct(YdA _ _ _ _ _ NoEarly R2)as(before&Setup&Rest).
change(evaluate(compact_first_byte,entry)=(None,before))in Setup.
assert(De:Ya entry(strlit "dst")dst/\Ya entry(strlit "n")n/\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YbFh _ _ _(w2n n/2+2) (proj1 De)(proj2(proj2 De))ltac:(lia)Setup)as(First& (index&Ix) &Other).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(o&z& [= <-] &R3& ->).
destruct(YdA _ _ _ _ _(fun a b val Early=>Yb9c compact_guard YaDh(Y3h YaDh eq_refl)a b _ Early)R3)as(last&Loop&Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(row:=st)in*end.
assert(LoopKeys:Ya row(strlit "dst")dst/\Ya row(strlit "n")n/\Ya row(strlit "i")index/\Ya row(strlit "o")(n2w 1)).
{ unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite(Other(strlit "dst")ltac:(discriminate)),(Other(strlit "n")ltac:(discriminate));unfold Ya in*;intuition. }
destruct LoopKeys as(Dr&Nr&Ir&Or).
pose proof(YbFg row last dst n index(n2w 1)Dr Nr Ir Or ltac:(change(2<=w2n index+2);lia)Fit Space Loop)as Tail.
pose proof(YM2 _ _ _ _ Ret)as ->.
intros a Away;change(memory last a=memory s a);rewrite Tail by exact Away;exact(First a Away).
Qed.
End Quo.
Module Qts.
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
Import asm.
Import QpG Qao Qbb QfI Qaj Qa6 Qgb.
Import Parameters.
Import Qtq.
Definition YbFj:exp 64:=panLang.Load One(increment(strlit "node")(n2w 56)).
Definition YbFk:exp 64:=panLang.Load One(increment(strlit "node")(n2w 48)).
Definition YbFl:=DecCall(strlit "vl")One(strlit "rlp_value_encoded_len")[YbFk;YbFj] (Assign Local YvT(Op Add[Var Local YvT;Var Local(strlit "vl")])).
Definition YbFm:=match YbFc with Seq p _=>p|_=>panLang.Skip end.
Lemma YbFn {F}:@Y4n F(strlit "rlp_bytes_encoded_len").
Proof. apply(YtZ 4);vm_compute;reflexivity. Qed.
Local Opaque Yi.
End Qts.
Module QtA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qaa Qgb.
Import Parameters.
Import Qtn Qtq Quo Qts.
Definition YbFo(n:word 64):word 64:=(word_lsr n 1+n2w 2)%w.
Lemma YbFp n:w2n(YbFo n)=w2n n/2+2.
Proof.
assert(H:w2n(word_lsr n 1)=w2n n/2)by(rewrite w2n_lsr;reflexivity).
unfold YbFo;rewrite Yo;[now rewrite H|rewrite H;pose proof(w2n_lt n);change(dimword 64)with 18446744073709551616 in*;lia].
Qed.
Definition YbFq:=match YbFd with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Lemma YbFr {F} (s t:state 64 F)hp n:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nlen")n ->evaluate(YbFq,s)=(None,t) ->Ya t(strlit "cbuf")hp/\memory t=memory s/\w2n hp+(w2n n/2+2)<=w2n Yy/\w2n n+2<dimword 64.
Proof.
intros C Hp Fit Nn E;destruct(Yqm _ _ _ _ _ E)as(vs&b&ls&rt&val&z&Args&L&Run& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nn in Args.
change(Some[ValWord(word_lsr n 1+(n2w 2+n2w 0))%w]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
change(lookup_code(code s)(strlit "alloc")[ValWord(YbFo n)]=Some(b,(ls,rt)))in L.
unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdX entry z(YbFo n)val C eq_refl Run)as(p&Old&Room&End& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Fit);rewrite YbFp in Room.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Mem|split;[lia|]]].
change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia.
Qed.
Local Opaque Yi.
Theorem compact_call_range {F} (s t:state 64 F)dst n:code s=Yi ->Ya s(strlit "cbuf")dst ->Ya s(strlit "nlen")n ->w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(YbFm,s)=(None,t) ->YdV s t(w2n dst)(w2n n/2+2).
Proof.
intros C Buf Len Fit Space E;destruct(Yqm _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&Args&L&Run& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "node")(n2w 32));Var Local(strlit "nlen");Var Local(strlit "isl");Var Local(strlit "cbuf")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One _))as[ptr|];[|discriminate Args].
change(eval s(Var Local(strlit "nlen"))=Some(ValWord n))in Len;change(eval s(Var Local(strlit "cbuf"))=Some(ValWord dst))in Buf.
rewrite Len,Buf in Args;destruct(eval s(Var Local(strlit "isl")))as[leaf|];[|discriminate Args];injection Args as<-.
change(lookup_code(code s)(strlit "nibble_list_to_compact")[ptr;ValWord n;leaf;ValWord dst]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite C,YbFZ in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
exact(YbFi entry z dst n value eq_refl eq_refl Fit Space Run).
Qed.
End QtA.
Module Qs0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QdL.
Open Scope N_scope.
Import QaO.
Definition YKo {F} (s:state 64 F)key:=option_map(@shape_of 64) (FLOOKUP(locals s)key).
Definition YbFs {F} key(p:prog 64) :=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->resumes r ->YKo t key=YKo s key.
Lemma YbFt {F} key g b: @YbFs F key b -> @YbFs F key(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;reflexivity].
destruct(negb _);[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
all:first[injection E as<- <-;exact(body _ _ _ B Logic.I)|rewrite(IH(clock u)ltac:(lia)u eq_refl t r E ok);exact(body _ _ _ B Logic.I)].
Qed.
Fixpoint shape_checked(p:prog 64) :bool:=match p with|Assign Local name _=>true|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>shape_checked b|Seq a b|If _ a b=>shape_checked a&&shape_checked b|Call(Some(None,None))_ _=>true|Call(Some(Some(Local,name),None))_ _=>true|panLang.Return _|Raise _ _|panLang.Skip|Store _ _|Assign Global _ _=>true|_=>false end.
Lemma YbFu {F} key name(s u t:state 64 F) :YKo u key=YKo t key -> (key<>name ->YKo t key=YKo s key) ->option_map(@shape_of 64)(FLOOKUP(res_var(locals u) (name,FLOOKUP(locals s)name))key)=YKo s key.
Proof. intros E same;unfold YKo in*;rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[reflexivity|rewrite E;apply same,D]. Qed.
Lemma YbFv {F} key name(st:state 64 F)value:is_valid_value st Local name value=true ->YKo(set_var name value st)key=YKo st key.
Proof.
unfold is_valid_value,YKo;cbn[lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[->|];[|reflexivity].
destruct(FLOOKUP(locals st)key);[|discriminate];intro H;apply bool_decide_spec in H;cbn;congruence.
Qed.
Lemma YbFw {F} key p:shape_checked p=true -> @YbFs F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply YbFt,IHp,C].
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
eapply(YbFu key m st u);[exact(IHp C _ _ _ B ok)|].
intros D;unfold YKo;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _)eqn:V;[|injection E as<- <-;contradiction].
injection E as<- <-;destruct v;[apply YbFv,V|reflexivity].
- destruct(eval st e)as[[[w]|xs|nm xs]|],(eval st e0);try solve[injection E as<- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IHp1 A _ _ _ U ok).
+rewrite(IHp2 B _ _ _ E ok);exact(IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ E ok)|exact(IHp2 B _ _ _ E ok)].
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all:destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction];destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as<- <-;contradiction];destruct(negb _);[injection E as<- <-;contradiction|].
+destruct(is_valid_value _ _ _ _)eqn:V;[|injection E as<- <-;contradiction];injection E as<- <-.
exact(YbFv key name st v V).
+injection E as<- <-;reflexivity.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as<- <-.
eapply(YbFu key m st u);[exact(IHp C _ _ _ U ok)|].
intros D;unfold YKo;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;contradiction];destruct(_&&_)%bool;injection E as<- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;contradiction.
Qed.
End Qs0.
Module Qtx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QT QaB QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QfI QaZ Qdb Qaj Qa6 Qgb.
Import Parameters.
Import Qtn Qtq QtA.
Local Opaque Yi.
Definition YbFx:=match YbFc with Seq _ p=>p|_=>panLang.Skip end.
Lemma YbFy {F}:@Y4o F YbFx.
Proof.
apply(YTL(arithmetic_function 5)(YtZ 5));vm_compute;reflexivity.
Qed.
Definition YbFz(base cell:word 64):=w2n cell+8<=w2n base \/w2n Yy<=w2n cell.
Theorem YbG0 {F} (s t:state 64 F)hp:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(YbFd,s)=(None,t) ->forall a,YbFz hp a ->memory t a=memory s a.
Proof.
intros Code Hp Fit Run;destruct(YdW _ _ _ _ _ _ Run)as(n&u&Read&R1& ->).
destruct(Yg4 _ _ _ Read)as(nw& ->).
destruct(Ya2 _ _ _ _ R1)as(allocated&Alloc&R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(YbFq,entry)=(None,allocated))in Alloc.
assert(Nlen:Ya entry(strlit "nlen")nw)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbFr entry allocated hp nw Code Hp Fit Nlen Alloc)as(Buf&Same&Space&Nfit).
destruct(YdW _ _ _ _ _ _ R2)as(leaf&last&_&R3& ->).
destruct(Ya2 _ _ _ _ R3)as(mid&Mark&Pair).
lazymatch type of Mark with evaluate(?p,?st)=_=>set(flag_entry:=st)in*;set(mark:=p)in*end.
assert(CodeA:code allocated=Yi)by exact(eq_trans(evaluate_code_invariant _ entry _ _ Alloc)Code).
assert(Mem:memory mid=memory flag_entry).
{ refine(f_equal fst(Ygp _ QcZ.YhH mark eq_refl flag_entry mid None CodeA Mark)). }
assert(CodeM:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ flag_entry _ _ Mark)CodeA).
assert(Bm:Ya mid(strlit "cbuf")hp).
{ unfold Ya;rewrite(Ybf(strlit "cbuf")mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf. }
assert(Nm:Ya mid(strlit "nlen")nw).
{ unfold Ya;rewrite(Ybf(strlit "nlen")mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
rewrite(Ybf(strlit "nlen")YbFq eq_refl _ _ _ Alloc I);exact Nlen. }
destruct(Ya2 _ _ _ _ Pair)as(encoded&Compact&Measure).
pose proof(compact_call_range mid encoded hp nw CodeM Bm Nm Nfit ltac:(pose proof(w2n_lt Yy);lia)Compact)as Range.
assert(C:code encoded=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compact)CodeM).
pose proof(f_equal fst(YbFy encoded last None C Measure))as After.
intros a Away;change(memory last a=memory s a);change(memory last=memory encoded)in After;rewrite After,Range.
- rewrite Mem;change(memory allocated a=memory s a);rewrite Same;reflexivity.
- unfold YbFz in Away;lia.
Qed.
End Qtx.
Module Qlv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT Qph QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QaI Qao Qbb QaZ Qa6 Qaa.
Definition YbG1:=match Yb75 with Seq _(Seq _(Seq _ tail))=>tail|_=>panLang.Skip end.
Definition YbG2(parent node:word 64):YaAS:=[(0,parent);(8,node);(16,n2w 0)].
Lemma header_store {F} (s t:state 64 F)key q off e v:Ya s key q ->eval s e=Some(ValWord v) ->evaluate(panLang.Store(increment key(n2w off))e,s)=(None,t) ->locals t=locals s/\ globals t=globals s/\ forall a,memory t a=if decide(a=(q+n2w off)%w)then panSem.Word v else memory s a.
Proof.
intros Base Value Run;pose proof(YbQ s t _ e _ v(Ybg s key q(n2w off)Base)Value Run)as(_&Cell&Away).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybg _ _ _ _ Base),Value in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _);[|discriminate].
injection Run as<-;split;[reflexivity|split;[reflexivity|]];intro a;destruct(decide _)as[->|N];auto.
Qed.
Theorem YbG3 {F} (s t:state 64 F)q parent node:Ya s(strlit "cf")q ->Ya s(strlit "top")parent ->Ya s(strlit "child")node ->evaluate(Yb75,s)=(None,t) ->exists u,evaluate(YbG1,u)=(None,t) /\ locals u=locals s/\ globals u=globals s/\ code u=code s/\ forall a,memory u a=written_value q(YbG2 parent node)a(memory s a).
Proof.
intros Cf Top Node Run.
destruct(Ya2 _ _ _ _ Run)as(x&A&R1);destruct(Ya2 _ _ _ _ R1)as(y&B&R2);destruct(Ya2 _ _ _ _ R2)as(u&D&Tail).
destruct(header_store s x _ q 0(Var Local(strlit "top"))parent Cf Top A)as(Lx&Gx&Mx).
assert(Cx:Ya x(strlit "cf")q)by(unfold Ya;rewrite Lx;exact Cf).
assert(Nx:Ya x(strlit "child")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ q 8(Var Local(strlit "child"))node Cx Nx B)as(Ly&Gy&My).
assert(Cy:Ya y(strlit "cf")q)by(unfold Ya;rewrite Ly,Lx;exact Cf).
destruct(header_store y u _ q 16(panLang.Const(n2w 0)) (n2w 0)Cy eq_refl D)as(Lu&Gu&Mu).
exists u;split;[exact Tail|split;[congruence|split;[congruence|split]]].
- exact(eq_trans(evaluate_code_invariant _ _ _ _ D)(eq_trans(evaluate_code_invariant _ _ _ _ B)(evaluate_code_invariant _ _ _ _ A))).
- intro a;rewrite Mu,My,Mx;reflexivity.
Qed.
Lemma YbG4 q parent node a old:w2n q+48<=dimword 64 ->(w2n a<w2n q \/w2n q+48<=w2n a) ->written_value q(YbG2 parent node)a old=old.
Proof.
intros Room Away;cbn[YbG2 written_value];repeat match goal with|-context[decide ?p]=>destruct(decide p)as[Eq|?];[subst a;rewrite Yo in Away by lia;lia|]end;reflexivity.
Qed.
Lemma YbG5:FLOOKUP Yi(strlit "_node_rlp_begin")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_begin,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
End Qlv.
Module Qt4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import Qa1 QT QJ.
Local Opaque evaluate.
Import Qi4 QaA.
Import Ast.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbB.
Import asm.
Import QpG Qam Qao Qbb Qs7 Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Import Qs0 Qtx Qlv.
Lemma YbG6 {F} (s t:state 64 F)p key w:shape_checked p=true ->Ya s key w ->evaluate(p,s)=(None,t) ->exists v,Ya t key v.
Proof.
intros Q W Run;pose proof(YbFw key p Q s t None Run I)as Shape;unfold YKo in Shape;rewrite W in Shape.
destruct(FLOOKUP(locals t)key)as[[[v]| |]|]eqn:V;try discriminate Shape;exists v;exact V.
Qed.
Lemma YbG7 {F} (s t:state 64 F)fr buf len pay ret:Ya s(strlit "fr")fr ->Ya s(strlit "cbuf")buf ->Ya s(strlit "clen")len ->Ya s YvT pay ->evaluate(YbFK,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros Fr Buf Len Pay E;destruct(YcV _ _ _ _ _ _ E)as(u&A&E1).
destruct(YcV _ _ _ _ _ _ E1)as(v&B&E2).
destruct(YcV _ _ _ _ _ _ E2)as(z&D&Ret).
pose proof(Yp5 _ _ _ Ret)as ->.
destruct(header_store s u _ fr 24(Var Local(strlit "cbuf"))buf Fr Buf A)as(Lu&Gu&Mu).
assert(FrU:Ya u(strlit "fr")fr)by(unfold Ya;rewrite Lu;exact Fr).
assert(L:Ya u(strlit "clen")len)by(unfold Ya;rewrite Lu;exact Len).
destruct(header_store u v _ fr 32(Var Local(strlit "clen"))len FrU L B)as(Lv&Gv&Mv).
assert(FrV:Ya v(strlit "fr")fr)by(unfold Ya;rewrite Lv;exact FrU).
assert(P:Ya v YvT pay)by(unfold Ya;rewrite Lv,Lu;exact Pay).
destruct(header_store v z _ fr 40(Var Local YvT)pay FrV P D)as(_&Gz&Mz).
split;[change(globals z=globals s);congruence|intros a N1 N2 N3;change(memory z a=memory s a);rewrite Mz,Mv,Mu;repeat destruct(decide _);congruence].
Qed.
Theorem YbG8 {F} (s t:state 64 F)hp fr ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "fr")fr ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->forall a,YbFz hp a ->a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros M Hp Fit Fr E;destruct(returned_decl _ _ _ _ _ _ _ E)as(tag&u&Read&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(x&v& [= <-] &B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(y&z& [= <-] &C& ->).
destruct(returned_decl _ _ _ _ _ _ _ C)as(cl&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in*;set(choose:=p)in*;destruct(YdA choose _ _ _ _(fun a b v R=>Ytb choose eq_refl a b(Some(panSem.Return v))R)Run)as(mid&Prepare&Stores)end.
assert(Initial:Ya entry(strlit "cbuf")(n2w 0) /\Ya entry(strlit "clen")(n2w 0) /\Ya entry YvT(n2w 0)).
{ unfold entry,Ya,YvT;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Initial as(Buf&Len&Pay).
destruct(YbG6 entry mid choose _ _ eq_refl Buf Prepare)as(b&Wb);destruct(YbG6 entry mid choose _ _ eq_refl Len Prepare)as(l&Wl);destruct(YbG6 entry mid choose _ _ eq_refl Pay Prepare)as(p&Wp).
assert(Fm:Ya mid(strlit "fr")fr).
{ unfold Ya;rewrite(Ybf(strlit "fr")choose eq_refl _ _ _ Prepare I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
destruct(YbG7 mid last fr b l p _ Fm Wb Wl Wp Stores)as[_ Writes].
intros a Away N1 N2 N3;change(memory last a=memory s a);rewrite Writes by assumption.
destruct(Yq9 _ _ entry mid Prepare)as[(w&_&_&Exec)| ->];[exact(YbG0 entry mid hp M Hp Fit Exec a Away)|reflexivity].
Qed.
End Qt4.
Module Qsh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QT Qph QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QbB.
Import asm.
Import Qao Qbb QaZ Qa6 Qaa Qgb.
Import Parameters.
Local Opaque Yi.
Import Qtx Qlv Qt4.
Local Opaque Yi.
Theorem YbG9 {F} (s t:state 64 F)q parent node hp:code s=Yi ->Ya s(strlit "cf")q ->Ya s(strlit "top")parent ->Ya s(strlit "child")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n q ->w2n q+48<=dimword 64 ->evaluate(Yb75,s)=(None,t) ->Ya t(strlit "top")q/\ memory t q=panSem.Word parent/\memory t(q+n2w 8)%w=panSem.Word node/\ forall a,YbFz hp a ->w2n a<w2n q \/w2n q+48<=w2n a ->memory t a=memory s a.
Proof.
intros C Cf Top Node Hp Bounded High Fit E;destruct(YbG3 s t q parent node Cf Top Node E)as(u&Tail&Lu&Gu&Cu&Mu).
destruct(Ya2 _ _ _ _ Tail)as(v&Call&Assign).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z&Args&Look&Run&_& ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "cf");Var Local(strlit "child")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Lu,Cf,Node in Args;injection Args as<-.
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord q;ValWord node]=Some(p,(ls,sh)))in Look.
unfold lookup_code in Look;rewrite Cu,C,YbG5 in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fr:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu;exact Hp).
pose proof(YbG8 entry z hp q ret(eq_trans Cu C)H Bounded(proj1 Fr)Run)as Rest.
destruct(YcZ _ _ _ _ Assign)as(value&Val& ->).
change(FLOOKUP(locals u)(strlit "cf")=Some value)in Val;rewrite Lu,Cf in Val;injection Val as<-.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert(Cells:forall off,off=0 \/off=8 ->memory z(q+n2w off)%w=written_value q(YbG2 parent node)(q+n2w off)%w(memory s(q+n2w off)%w)).
{ intros off Alt;rewrite Rest;try(unfold YbFz;right;rewrite Yo by lia;lia);try(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia);apply Mu. }
assert(Valid:List.Forall(fun iw:N*word 64=>fst iw<dimword 64)(YbG2 parent node))by repeat constructor.
split;[specialize(Cells 0(or_introl eq_refl));rewrite YV0 in Cells by(exact Valid|| (vm_compute;reflexivity));rewrite(proj1 WORD_ADD_0)in Cells;exact Cells|split].
- specialize(Cells 8(or_intror eq_refl));rewrite YV0 in Cells by(exact Valid|| (vm_compute;reflexivity));exact Cells.
- intros a Outside Away;change(memory z a=memory s a);rewrite Rest;try exact Outside;try(intro Eq;subst a;rewrite Yo in Away by lia;lia);change(memory u a=memory s a);rewrite Mu;apply YbG4;assumption.
Qed.
End Qsh.
Module QnU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QlK QJ QiN Qp3 QnQ QmP QmT Qdd Qap Qbt.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgE.
Import asm.
Import Qao Qbb QlK Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import Parameters.
Import Qf8.
Fixpoint packed_rlp_links(m:word 64->word_lab 64)low(frames:list(word 64)):Prop:=match frames with|[]=>low<=scratchEnd|q::rest=>low<=w2n q/\q<>n2w 0/\m q=panSem.Word(Yz0 rest) /\packed_rlp_links m(w2n q+48)rest end.
Lemma YbGA m low frames:packed_rlp_links m low frames ->low+48*N.of_nat(List.length frames)<=scratchEnd.
Proof.
revert low;induction frames as[|q rest IH];intros low Links;[change(low+0<=scratchEnd);rewrite N.add_0_r;exact Links|].
destruct Links as(Base&_&_&Tail);specialize(IH _ Tail);cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition YbGB sp:=(sp-scratchStart)/48.
Definition walk_rank(sp:word 64) (frames:list(word 64)):=1+2*YbGB(w2n sp)+N.of_nat(List.length frames).
Definition YbGC:=1+2*YbGB scratchEnd.
Definition Ykm {F} (s:state 64 F)sp frames:=FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s Ybx(Yz0 frames) /\packed_rlp_links(memory s)(w2n sp)frames.
Lemma YbGD {F} (s:state 64 F)sp frames:Ykm s sp frames ->0<walk_rank sp frames<=YbGC.
Proof.
intros(_&Low&_&Chain);pose proof(YbGA _ _ _ Chain);unfold walk_rank,YbGC,YbGB;lia.
Qed.
Definition YbGE(sp next:word 64)(before after:list(word 64)):Prop:= (exists q,after=q::before/\w2n next+48<=w2n sp) \/ (exists q,before=q::after/\w2n next<=w2n sp).
Lemma YbGF sp next before after:scratchStart<=w2n next ->YbGE sp next before after ->walk_rank next after<walk_rank sp before.
Proof.
intros Low[(q& -> &Drop)|(q& -> &Drop)];unfold walk_rank,YbGB;cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition YbGG {F} root(start:state 64 F):= (forall s,reached root start(While Yix YhA)s ->mapped s ->exists sp frames,Ykm s sp frames) /\ (forall s t sp frames,reached root start(While Yix YhA)s ->mapped s ->Ykm s sp frames ->Yb0r Yix s ->clock s<>0 ->evaluate(YhA,dec_clock s)=(None,t) ->Yb0r Yix t ->exists next after,Ykm t next after/\YbGE sp next frames after).
Theorem YbGH {F} root(start:state 64 F):YbGG root start ->YbY root start(While Yix YhA) (4+(4+Yne YhA YaE1)*YbGC).
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While Yix YhA)st/\mapped st/\ ((~Yb0r Yix st/\j=0) \/exists ptr chain,Ykm st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+Yne YhA YaE1)*walk_rank sp frames); [|pose proof(YbGD _ _ _ Layout);nia].
eapply(Yn7 YE Yix YhA inv(Yne YhA YaE1)); [|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0r Yix st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(Yb15(dec_clock st)res u h Map Body NT H)|].
pose proof(YbGD _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1k YhA eq_refl F _ _ Body).
- assert(Next:reached root start(While Yix YhA)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YI _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0r Yix u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbGF;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
End QnU.
Module Qtt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import Qkb QT QaB Qph QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgE.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Import Qtx.
Local Opaque Yi.
Import Qsh ProtectedGlobal QnU Qf8 Qa2.
Example push_tail_global:call_global_check(strlit "scratch_ptr")(preserves_key(strlit "scratch_ptr")16)Yb75=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbGI m m' frames low lower:lower<=low ->packed_rlp_links m low frames ->(forall a,low<=w2n a ->m' a=m a) ->packed_rlp_links m' lower frames.
Proof.
revert low lower;induction frames as[|p rest IH];intros low lower Le Chain Same.
- cbn[packed_rlp_links]in*;lia.
- destruct Chain as(Base&NZ&Link&More);cbn[packed_rlp_links];split;[lia|split;[exact NZ|split;[rewrite Same by lia;exact Link|]]].
apply(IH(w2n p+48));[lia|exact More|intros;apply Same;lia].
Qed.
Theorem YbGJ {F} (s t:state 64 F)sp fp hp node frames:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->Ya s Ybx(Yz0 frames) ->packed_rlp_links(memory s)(w2n sp)frames ->Ya s(strlit "child")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n fp ->evaluate(YKR,s)=(None,t) ->exists q,w2n fp<=w2n q/\ w2n q+48<=w2n sp/\ Ya t Ybx q/\ Ykm t q(q::frames) /\ memory t(q+n2w 8)%w=panSem.Word node/\ forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros C Sp Fp Range Top Stack Child Hp Fit Ordered Run;rewrite fill_push_code in Run.
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&z&u& [= <-] &L&Alloc&Fill& ->).
unfold lookup_code in L;rewrite C,Yz5 in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(Yzm(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(q:=YqL(n2w 48)sp)in*;specialize(Room(proj2 Range));change(w2n q+48<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "cf")q/\Ya entry Ybx(Yz0 frames) /\Ya entry(strlit "child")node).
{ unfold entry,Ybx,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(M:memory entry=memory s)by exact Mem.
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact Hp. }
destruct(YbG9 entry u q(Yz0 frames)node hp(eq_trans Cz C) (proj1 Q) (proj1(proj2 Q))(proj2(proj2 Q))H Fit ltac:(lia)ltac:(pose proof(w2n_lt sp);lia)Fill)as(New&Link&Node&Away).
assert(Outside:forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory u a=memory s a).
{ intros a A;rewrite Away;[rewrite M;reflexivity|unfold YbFz;lia|lia]. }
exists q;split;[exact Above|split;[exact Room|split;[apply Ycy;[discriminate|exact New]|]]].
split;[|exact(conj Node Outside)].
assert(G:FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals entry)(strlit "scratch_ptr"))by(exact(YbN(strlit "scratch_ptr")_(YbK _ 16)Yb75 push_tail_global entry u _(eq_trans Cz C)Fill)).
unfold Ykm;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Ordered;lia|].
split;[apply Ycy;[discriminate|exact New]|].
change(packed_rlp_links(memory u)(w2n q)(q::frames));split;[lia|split;[intro Eq;rewrite Eq in Above;change(w2n fp<=0)in Above;lia|split;[exact Link|]]].
apply(YbGI(memory s) (memory u)frames(w2n sp) (w2n q+48)Room Stack);intros;apply Outside;auto.
Qed.
End Qtt.
Module Qa7e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import QyL.
Inductive key_fact:=Unknown|Bytes|Nibbles|InsertEntry.
Definition YbGK(f:funname):=if bool_decide(f=strlit "mpt_set")then Bytes else if bool_decide(f=strlit "_mpt_insert_node")then InsertEntry else Unknown.
Definition nibble_args:list(exp 64):=map(fun k=>Var Local(strlit k)) ["m";"key";"klen"].
Definition YbGL(e wanted:exp 64):=match e,wanted with|Var Local a,Var Local b=>bool_decide(a=b) |RField i(Var Local a),RField j(Var Local b)=>N.eqb i j&&bool_decide(a=b) |Const a,Const b=>bool_decide(a=b) |_,_=>false end.
Fixpoint same_args es xs:=match es,xs with|[],[]=>true|e::tail,x::rest=>YbGL e x&&same_args tail rest|_,_=>false end.
Lemma YbGM e x:YbGL e x=true ->e=x.
Proof.
destruct e,x;cbn[YbGL];try discriminate;repeat match goal with|- context[match ?z with _=>_ end]=>destruct z;try discriminate end;intros H;first[apply bool_decide_spec in H;congruence|apply andb_true_iff in H as[A B];apply N.eqb_eq in A;apply bool_decide_spec in B;congruence].
Qed.
Lemma YbGN es xs:same_args es xs=true ->es=xs.
Proof. revert xs;induction es;intros[|x xs];cbn;try discriminate;auto.
intro H;apply andb_true_iff in H as[A B];rewrite(YbGM _ _ A),(IHes _ B);reflexivity. Qed.
Definition YbGO tag k f(args:list(exp 64)):=match tag with|Bytes=>if bool_decide(k=strlit "nk") &&bool_decide(f=strlit "mpt_nibble_key") &&same_args args nibble_args then Nibbles else Unknown|_=>Unknown end.
Definition YbGP tag k:=match tag with Nibbles=>if bool_decide(k=strlit "nk")then Unknown else Nibbles|_=>Unknown end.
Definition YbGQ(p:prog 64):=match p with Dec a _ _(Dec b _ _(Dec c _ _(Seq(While _ _)_)))=>bool_decide(a=strlit "result") &&bool_decide(b=strlit "slot") &&bool_decide(c=strlit "go")|_=>false end.
Definition YbGR tag f args:=if bool_decide(f=strlit "_mpt_insert_node")then match tag with Nibbles=>same_args args Yb2B|_=>false end else true.
Fixpoint check_keys tag(p:prog 64):bool:= (if YbGQ p then match tag with InsertEntry=>true|_=>false end else true) &&match p with|Seq a b=>check_keys tag a&&check_keys Unknown b|If _ a b=>check_keys tag a&&check_keys tag b|While _ b=>check_keys Unknown b|Dec k _ _ b=>check_keys(YbGP tag k)b|DecCall k _ f args b=>match YbGK f with Unknown=>check_keys(YbGO tag k f args)b|_=>false end|Call(Some(_,Some(_,(_,h))))f args=>YbGR tag f args&&check_keys Unknown h|Call _ f args=>YbGR tag f args|_=>true end.
Definition key_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=check_keys(YbGK(fst d))(fst(snd(snd d))).
Example guest_keys_checked:forallb key_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_marked:YbGQ(Yh guestFn__mpt_insert_node)=true.
Proof. reflexivity. Qed.
End Qa7e.
Module Qa7f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Definition YbGS known(f:funname) (args:list(exp 64)):bool:=if bool_decide(f=strlit "mpt_set")then match args with|[_;_;Const n;_;_]=>w2n n<=?32|[_;_;Var Local k;_;_]=>known&&bool_decide(k=strlit "klen") |_=>false end else true.
Definition YbGT k f:=bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word").
Fixpoint short_setters(known:bool) (p:prog 64):bool:=match p with|Seq a b=>short_setters known a&&short_setters false b|If _ a b=>short_setters known a&&short_setters known b|While _ b|Dec _ _ _ b=>short_setters false b|DecCall k _ f args b=>YbGS known f args&&short_setters(YbGT k f)b|Call(Some(_,Some(_,(_,h))))f args=>YbGS known f args&&short_setters false h|Call _ f args=>YbGS known f args|_=>true end.
Definition YbGU(d:funname*(list(varname*shape)*(prog 64*shape))) :=short_setters false(fst(snd(snd d))).
Example all_setter_sites_checked:forallb YbGU(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbGV f ps b sh:FLOOKUP Yi f=Some(ps,(b,sh)) ->short_setters false b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,sh)) ->short_setters false b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_setter_sites_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
End Qa7f.
Module Qa7g.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaO Qax Qao.
Open Scope N_scope.
Local Opaque evaluate.
Definition YbGW(length:word 64) (ret:panSem.v 64):=exists ptr w,ret=panSem.RStruct[ptr;ValWord w] /\ (w=n2w 64 \/w=(n2w 2*length)%w).
Definition YbGX {F} (p:prog 64):=forall(s t:state 64 F)len ret,Ya s(strlit "klen")len ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YbGW len ret.
Lemma YbGY {F} a b:framed(strlit "klen")a=true ->@YbGX F a ->@YbGX F b ->@YbGX F(Seq a b).
Proof.
intros Frame A B s t len ret Len E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]u]eqn:R;[injection E as -> ->;eapply A;eassumption|].
eapply B;[unfold Ya;rewrite(Ybf _ _ Frame s u None R I);exact Len|exact E].
Qed.
Lemma YbGZ {F} g a b:@YbGX F a ->@YbGX F b ->@YbGX F(If g a b).
Proof.
intros A B s t len ret Len E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate;destruct(negb _)in E;[eapply A|eapply B];eassumption.
Qed.
Lemma YbGa {F} name sh f es p:strlit "klen"<>name ->@YbGX F p ->@YbGX F(DecCall name sh f es p).
Proof.
intros D P s t len ret Len E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&u&last&_&_&_&Tail&_).
eapply P;[|exact Tail];unfold Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Len.
Qed.
Lemma YbGb {F} p:YaMa p=true ->@YbGX F p.
Proof. intros C s t len ret _ E;exact(False_rect _(Ynh p C s t ret E)). Qed.
Theorem YbGc {F}:@YbGX F(Yh guestFn_mpt_nibble_key).
Proof.
cbn[Yh guestFn_mpt_nibble_key body].
repeat first[apply YbGY;[reflexivity| |]|apply YbGZ|apply YbGa;[discriminate|]|solve[apply YbGb;reflexivity]].
all:intros s t len ret Len E;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;try discriminate E;try rewrite Len in E;destruct(FLOOKUP _ _)as[ptr|]eqn:P in E;try discriminate;cbn[option.OPTION_BIND ValWord andb list.EVERY forallb List.map pan_op option_map]in E.
all:destruct(_<=?_)in E;try discriminate E;injection E as<- _.
all:eexists;eexists;split;[reflexivity|].
- left;reflexivity.
- right;reflexivity.
Qed.
Corollary YbGd {F} (s t:state 64 F)len ret:Ya s(strlit "klen")len ->w2n len<=32 ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->exists ptr w,ret=panSem.RStruct[ptr;ValWord w] /\ w2n w<=64.
Proof.
intros L Size E;destruct(YbGc s t len ret L E)as(ptr&w&R& [->| ->]);eexists;eexists;split;[exact R| |exact R|];[reflexivity|].
replace(n2w 2*len)%w with(n2w(2*w2n len):word 64)by(rewrite<-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small;[lia|change(2*w2n len<18446744073709551616);lia].
Qed.
End Qa7g.
Module Qa7h.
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
Import Qa7f.
Definition YbGe {F} (s:state 64 F)known:=known=true ->exists w,Ya s(strlit "klen")w/\w2n w<=32.
Definition YbGf {F} p(s:state 64 F):=exists known,short_setters known p=true/\YbGe s known.
Lemma YbGg {F} (s:state 64 F):YbGe s false.
Proof. discriminate. Qed.
Definition YbGh {F} :=forall(s t:state 64 F)args b ls sh v,code s=Yi ->entry_call s(strlit "rlp_encode_word")args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\w2n w<=32.
Local Opaque Yi evaluate.
Lemma YbGi {F} (s:state 64 F)f es b ls sh:code s=Yi ->entry_call s f es b ls sh ->short_setters false b=true.
Proof.
intros C(vs&_&Look&_);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[p rt]]|]eqn:D;[|discriminate].
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok end;[|discriminate].
injection Look as<- _ _;exact(YbGV _ _ _ _ D).
Qed.
Lemma YbGj {F} p(s:state 64 F)q u:@YbGh F ->code s=Yi ->child_run p s q u ->YbGf p s ->YbGf q u.
Proof.
intros Enc C Step(known&Syntax&Bound);destruct Step;cbn[short_setters]in Syntax.
- exists false;auto using YbGg.
- exists known;apply andb_true_iff in Syntax;tauto.
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply YbGg].
- exists known;destruct(negb _);apply andb_true_iff in Syntax;tauto.
- exists false;split;[eapply YbGi;eassumption|apply YbGg].
- exists false;split;[eapply YbGi;eassumption|apply YbGg].
- exists false;auto using YbGg.
- exists false;split;[exact Syntax|apply YbGg].
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply YbGg].
- exists(YbGT key f);apply andb_true_iff in Syntax;split;[tauto|].
unfold YbGe,YbGT;intro Mark;apply andb_true_iff in Mark as[K Fn];apply bool_decide_spec in K,Fn;subst key f.
destruct(Enc s u args body ls rt val C H H0)as(w& -> &Small).
exists w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Small].
Qed.
Theorem YbGk {F} root(start:state 64 F)p s: @YbGh F ->code start=Yi ->short_setters false root=true ->reached root start p s ->YbGf p s.
Proof.
intros Enc C Entry R;induction R;[exists false;auto using YbGg|].
exact(YbGj _ _ _ _ Enc(YJ _ _ C _ _ R)H IHR).
Qed.
End Qa7h.
Module Qa7i.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import Qa7f Qa7h Qa6Q.
Local Opaque Yi.
Lemma YbGl {F} known(s:state 64 F)args vs:YbGe s known ->YbGS known(strlit "mpt_set")args=true ->OPT_MMAP(eval s)args=Some vs ->exists a b w d e,vs=[a;b;ValWord w;d;e] /\w2n w<=32.
Proof.
intros Known OK Args;destruct args as[|a[|b[|l[|d[|e tail]]]]];try discriminate OK;try solve[destruct l;try destruct v;discriminate OK].
destruct tail;[|destruct l;try destruct v;discriminate OK].
assert(Len:exists w,eval s l=Some(ValWord w) /\ w2n w<=32).
{ destruct l;cbn[YbGS]in OK;try discriminate OK.
- eexists;split;[reflexivity|apply N.leb_le;exact OK].
- destruct v;[|discriminate OK];change(known&&bool_decide(m=strlit "klen")=true)in OK.
apply andb_true_iff in OK as[K Eq];apply bool_decide_spec in Eq;subst m;exact(Known K). }
destruct Len as(w&V&Small);cbn[OPT_MMAP]in Args;rewrite V in Args.
destruct(eval s a), (eval s b), (eval s d), (eval s e);try discriminate Args.
injection Args as<-;repeat eexists;exact Small.
Qed.
Theorem YbGm {F} known(s:state 64 F)args pc ls sh:YbGe s known ->YbGS known(strlit "mpt_set")args=true ->code s=Yi ->entry_call s(strlit "mpt_set")args pc ls sh ->exists w,Ya(set_locals ls(dec_clock s))(strlit "klen")w/\w2n w<=32.
Proof.
intros K Ok C(vs&Args&Look&_);destruct(YbGl known s args vs K Ok Args)as(a&b&w&d&e& -> &Small).
unfold lookup_code in Look;rewrite C,Yb26 in Look.
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh;exists w;split;[|exact Small].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qa7i.
Module Qa7j.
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
Import QfL QEs Qa7a Qef Qax QaD QaO QU QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbGn(ret:panSem.v 64):=exists size,ret=ValWord(n2w size) /\ 1<=size<=9.
Lemma YbGo {F} g a b tail(s t:state 64 F)ret:evaluate(Seq(If g(Seq(StoreByte a b)(panLang.Return(Const(n2w 1))))Skip)tail,s)=(Some(panSem.Return ret),t) ->YbGn ret \/evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn Skip)in E;auto].
destruct(evaluate(Seq _ _,s))as[[r|]u]eqn:R.
- injection E as -> ->;destruct(Yb9U _ _ _ _ _ _ R)as(z&_&End).
left;exists 1;split;[exact(proj1(Yml z _(Const(n2w 1))_ _ eq_refl End))|lia].
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(StoreByte a b,s))as[[r|]z];[discriminate|rewrite evaluate_eqn in R;discriminate].
Qed.
Theorem YbGp {F} (s t:state 64 F)ret:code s=Yi ->evaluate(YZe,s)=(Some(panSem.Return ret),t) ->YbGn ret.
Proof.
intros C E;destruct(YbGo _ _ _ _ _ _ _ E)as[Done|Tail];[exact Done|].
destruct(YbGo _ _ _ _ _ _ _ Tail)as[Done|Long];[exact Done|].
destruct(Ybc _ _ _ _ _ _ _ _ Long)as(vs&pc&ls&sh&rv&mid&last&Args&Look&Run&Rest&_).
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "w"))as[v|];[injection Args as<-|discriminate].
assert(D:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok eqn:Accept in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh.
apply Bool.andb_true_iff in Accept as[_ Types];apply bool_decide_spec in Types;inversion Types as[|? ? ? ? Shape Other];subst.
destruct v as[[w]| |];try discriminate Shape.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(V:Ya entry(strlit "v")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDx entry mid w rv V Run)as(n& -> &Bound).
destruct(Yb9U _ _ _ _ _ _ Rest)as(u&Byte&More).
destruct(YaE(YbEC(strlit "w"))YbE7 u last ret eq_refl More)as(z&Call&End).
assert(Nz:Ya z(strlit "ll")(n2w n)).
{ unfold Ya;rewrite(Ybf(strlit "ll") (YbEC(strlit "w"))eq_refl u z None Call I),(Yb9V _ _ _ _ Byte).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Rv:eval z(Op asm.Add[Const(n2w 1);Var Local(strlit "ll")])=Some(ValWord(n2w(1+n)))).
{ cbn[eval OPT_MMAP];rewrite Nz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exists(1+n);split;[exact(proj1(Yml _ _ _ _ _ Rv End))|lia].
Qed.
End Qa7j.
Module Qa7k.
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
Import Qa7f.
Import lemmas.
Import QG Qa7f Qa7h Qa7i Qa7j QEs.
Local Opaque Yi evaluate.
Theorem YbGq {F}:@YbGh F.
Proof.
intros s t args b ls sh v C(vs&_&Look&_)E.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YZe,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B _ _;subst b;destruct(YbGp(set_locals ls(dec_clock s))t v C E)as(n& -> &Small).
exists(n2w n);split;[reflexivity|];rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
Theorem YbGr {F} (start s:state 64 F)kind args b ls sh:code start=Yi ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)s ->QJ.entry_call s(strlit "mpt_set")args b ls sh ->exists n,Ya(set_locals ls(dec_clock s))(strlit "klen")n/\w2n n<=32.
Proof.
intros C Site Args;destruct(YbGk QG.entry_call start _ s YbGq C eq_refl Site)as(known&Q&K).
eapply(YbGm known s args b ls sh K);[|exact(YJ _ _ C _ _ Site)|exact Args].
destruct kind as[[dst[[tag[key h]]|]]|];cbn[short_setters]in Q;try exact Q;apply andb_true_iff in Q;tauto.
Qed.
End Qa7k.
Module Qa7l.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import Qa7e Qa7g.
Definition YbGs {F} tag(s:state 64 F):Prop:=match tag with|Unknown=>True|Bytes=>exists w,Ya s(strlit "klen")w/\w2n w<=32|Nibbles=>exists ptr n,FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) /\w2n n<=64|InsertEntry=>exists n,Ya s(strlit "klen")n/\Ya s(strlit "level")(n2w 0) /\w2n n<=64 end.
Local Opaque Yi evaluate.
Lemma YbGt {F} (s u:state 64 F)tag key f args b ls sh v:code s=Yi ->YbGs tag s ->entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->YbGs(YbGO tag key f args)(set_var key v(set_locals(locals s)u)).
Proof.
intros C K(vs&Args&Look&_)E;destruct tag;cbn[YbGO];try exact I.
destruct(_&&_)%bool eqn:Check;[|exact I].
apply andb_true_iff in Check as[Mark As];apply andb_true_iff in Mark as[Key Fn].
apply bool_decide_spec in Key,Fn;apply YbGN in As;subst key f args.
destruct K as(len&L&Small);cbn[nibble_args List.map OPT_MMAP eval]in Args;rewrite L in Args.
destruct(FLOOKUP(locals s)(strlit "m"))as[m|],(FLOOKUP(locals s)(strlit "key"))as[k|];try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)], (Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B Ls Sh;subst b ls sh.
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:Ya entry(strlit "klen")len)by(unfold entry,Ya;cbn[locals set_locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbGd entry u len v B Small E)as(ptr&n& -> &Bound).
exists ptr,n;split;[cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Bound].
Qed.
Lemma YbGu {F} (s:state 64 F)tag key val:YbGs tag s ->YbGs(YbGP tag key)(set_var key val s).
Proof.
destruct tag;cbn[YbGP];try exact(fun _=>I).
intros(ptr&n&P&B);destruct(bool_decide _)eqn:K;[exact I|].
exists ptr,n;split;[|exact B];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Ne];[subst key;assert(T:bool_decide(strlit "nk"=strlit "nk")=true)by(apply bool_decide_spec;reflexivity);congruence|exact P].
Qed.
End Qa7l.
Module Qa7m.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import Qa7e QyL QG Qa7k Qa7l.
Local Opaque evaluate.
Lemma YbGv f ps b sh:FLOOKUP Yi f=Some(ps,(b,sh)) ->check_keys(YbGK f)b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,sh)) ->check_keys(YbGK f)b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_keys_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque Yi.
Lemma YbGw {F} (s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->check_keys(YbGK f)b=true.
Proof.
intros C(vs&_&Look&_);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[p rt]]|]eqn:D;[|discriminate Look].
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as<- _ _;exact(YbGv _ _ _ _ D).
Qed.
Lemma YbGx {F} (start s:state 64 F)tag kind f args b ls sh:code start=Yi ->reached QG.entry_call start(Call kind f args)s ->YbGs tag s ->YbGR tag f args=true ->QJ.entry_call s f args b ls sh ->YbGs(YbGK f)(set_locals ls(dec_clock s)).
Proof.
intros C Site K Ok Args;unfold YbGK;destruct(bool_decide(f=strlit "mpt_set"))eqn:S.
- apply bool_decide_spec in S;subst f;exact(YbGr start s kind args b ls sh C Site Args).
- destruct(bool_decide(f=strlit "_mpt_insert_node"))eqn:I;[|exact Logic.I].
apply bool_decide_spec in I;subst f;unfold YbGR in Ok.
change(match tag with Nibbles=>same_args args Yb2B|_=>false end=true)in Ok.
destruct tag;try discriminate Ok;apply YbGN in Ok;subst args.
destruct K as(ptr&n&P&Size);destruct(Yb2C s ptr n b ls sh P Args(YJ _ _ C _ _ Site))as(_&Len&Zero).
exists n;auto.
Qed.
Definition YbGy {F} p(s:state 64 F):=exists tag,check_keys tag p=true/\YbGs tag s.
Theorem YbGz {F} (start:state 64 F)p s:code start=Yi ->reached QG.entry_call start p s ->YbGy p s.
Proof.
intros C R;induction R.
- exists Unknown;split;reflexivity.
- destruct IHR as(tag&Syn&K).
pose proof(YJ _ _ C _ _ R)as Code.
destruct H;cbn[check_keys]in Syn;apply andb_true_iff in Syn as[_ Syn].
+exists(YbGP tag x);split;[exact Syn|apply YbGu;exact K].
+exists tag;apply andb_true_iff in Syn;tauto.
+exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+exists tag;destruct(negb _);apply andb_true_iff in Syn;tauto.
+exists(YbGK f);split;[eapply YbGw;eassumption|].
eapply(YbGx start s tag kind f args body ls rt C R K);[|exact H].
destruct kind as[[dst[[exc[key h]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
+pose proof(YbGw s f args body ls rt Code H)as Ch.
exists(YbGK f);split;[exact Ch|destruct(YbGK f);try discriminate Syn;exact I].
+exists Unknown;exact(conj Syn I).
+exists Unknown;exact(conj Syn I).
+exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+exists(YbGO tag key f args);destruct(YbGK f);try discriminate Syn;split;[exact Syn|].
exact(YbGt s u tag key f args body ls rt val Code K H H0).
Qed.
Theorem YbH0 {F} (start s:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->YbGs InsertEntry s.
Proof.
intros C Site;destruct(YbGz start _ s C Site)as(tag&Syn&K).
assert(Sound:forall p,check_keys tag p=true ->YbGQ p=true ->match tag with InsertEntry=>true|_=>false end=true).
{ intros p Q Sig;destruct p;cbn[check_keys]in Q;apply andb_true_iff in Q as[Mark _];rewrite Sig in Mark;exact Mark. }
pose proof(Sound _ Syn body_marked)as Mark;destruct tag;try discriminate Mark;exact K.
Qed.
End Qa7m.
Module Qa7n.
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
Import Qa7e.
Import alist.
Definition YbH1(p:prog 64):=match p with|DecCall k _ f[Op asm.Add[Var Local a;Var Local b]]_=>bool_decide(k=strlit "buf") &&bool_decide(f=strlit "alloc") &&bool_decide(a=strlit "hl") &&bool_decide(b=strlit "payload") |_=>false end.
Definition YbH2 k f(args:list(exp 64)):=bool_decide(k=strlit "hl") &&bool_decide(f=strlit "rlp_list_header_len") &&same_args args[Var Local(strlit "payload")].
Fixpoint check_header fresh(p:prog 64):bool:= (if YbH1 p then fresh else true) &&match p with|Seq a b|If _ a b=>check_header false a&&check_header false b|While _ b|Dec _ _ _ b=>check_header false b|DecCall k _ f args b=>check_header(YbH2 k f args)b|Call(Some(_,Some(_,(_,h))))_ _=>check_header false h|_=>true end.
Local Opaque Yi.
End Qa7n.
Module Qa7o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import Qa7e Q6r.
Import alist.
Local Opaque Yi.
Definition payload_room {F} root(start:state 64 F):=forall s,reached root start YbFU s ->mapped s ->forall n,Ya s(strlit "payload")n ->w2n n+9<dimword 64.
End Qa7o.
Module Qa7p.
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
Import Qa7e QG.
Import alist.
Import Qa7n.
Local Opaque Yi.
Section HeaderPost.
Context {F:Type}.
Variable post:state 64 F->Prop.
Hypothesis installed:forall(s u:state 64 F)k f args b ls rt val,code s=Yi ->YbH2 k f args=true ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->post(set_var k val(set_locals(locals s)u)).
End HeaderPost.
End Qa7p.
Module Qa7q.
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
Import Qa7e Q6r.
Import alist.
Local Opaque Yi.
Import lemmas.
Lemma YbH3 {F} (s:state 64 F)a b:Ya s(strlit "hl")a ->Ya s(strlit "payload")b ->eval s YbFT=Some(ValWord(a+b)%w).
Proof. intros A B;unfold YbFT;cbn[eval extra.OPT_MMAP];rewrite A,B;change(Some(@ValWord 64(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
End Qa7q.
Module Qa7r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import Q6r QpG.
Import lemmas.
Definition Y6p:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local YvT]YbFU.
End Qa7r.
Module Qa7s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QaB QlK QJ.
Local Opaque evaluate.
Import Qi4.
Import Ast.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import asm.
Import QaI Qao Qbb QfI QaZ QaY QlK Qnn Qje.
Definition Yrf:=match YhA with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq p _))))=>p|_=>panLang.Skip end.
Definition YbH4:=[strlit "_node_needs_rlp"].
Lemma YbH5 {F} p(s t:state 64 F)r:arithmetic_body(reader_env YbH4)p=true ->code s=Yi ->evaluate(p,s)=(r,t) ->memory t=memory s.
Proof.
intros Q C E;refine(f_equal fst(YTL _(YbEQ YbH4 _)p Q s t r C E));vm_compute;reflexivity.
Qed.
Lemma YbH6 {F} (s t:state 64 F):evaluate(While YaDp child_step,s)=(None,t) ->exists i,Ya t(strlit "i")i.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t Fuel E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YaDp)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active.
- destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(Ytb child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction||discriminate E. }
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
exact(IH(clock mid)ltac:(lia)mid t eq_refl E).
- injection E as<-;unfold YaDp,YaDo,YaDm in G;cbn[local_arg eval extra.OPT_MMAP]in G.
destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]| |]|]eqn:L;try discriminate G;exists i;exact L.
Qed.
Theorem YbH7 {F} (s t:state 64 F)top a:code s=Yi ->Ya s(strlit "top")top ->a<>(top+n2w 16)%w ->evaluate(Yrf,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Code Top Away E.
destruct(Yb55 _ _ _ _ _ E)as[Ext|Other].
- destruct(Yb55 _ _ _ _ _ Ext)as[Take|Skip];[|rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as<-;reflexivity].
destruct(Ya2 _ _ _ _ Take)as(u&Store&Tail).
lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(YbH5 p u t None eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Store)Code)Tail)end.
exact(proj2(proj2(YbQ s u _(panLang.Const(n2w 1))_(n2w 1) (Ybg s _ top(n2w 16)Top)eq_refl Store))a Away).
- destruct(Yb55 _ _ _ _ _ Other)as[Take|Skip];[|rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as<-;reflexivity].
destruct(YdW _ _ _ _ _ _ Take)as(v&u&Read&Run& ->).
destruct(Ya2 _ _ _ _ Run)as(mid&Loop&Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(While YaDp child_step,entry)=(None,mid))in Loop.
destruct(YbH6 entry mid Loop)as(i&Idx).
assert(T:Ya mid(strlit "top")top).
{ unfold Ya;rewrite(Ybf(strlit "top")(While YaDp child_step)eq_refl _ _ _ Loop I).
unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
change(memory u a=memory s a);rewrite(proj2(proj2(YbQ mid u _(Var Local(strlit "i"))_ i(Ybg mid _ top(n2w 16)T)Idx Store))a Away).
rewrite(YbH5(While YaDp child_step)entry mid None eq_refl Code Loop);reflexivity.
Qed.
End Qa7s.
Module QrW.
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
Import QdL Qa7s.
Lemma YbH8:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition YbH9:=match Yrf with If _ _ p=>p|_=>panLang.Skip end.
End QrW.
Module Qq9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QgE.
Import asm.
Import Qao Qbb QaZ Qa6 Qaa Qgb.
Import Parameters.
Local Opaque Yi.
Import Qtx Qlv Qt4.
Local Opaque Yi.
Import ProtectedGlobal QnU Qa2.
Definition YbHA:=match Yh guestFn__node_rlp_fill with|DecCall _ _ _ _(DecCall _ _ _ _(Seq a(Seq b(Seq c(Seq d _))))) =>Seq a(Seq b(Seq c d)) |_=>panLang.Skip end.
Example setup_keeps_scratch:call_global_check(strlit "scratch_ptr") (preserves_key(strlit "scratch_ptr")16)YbHA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbHB {F} (s t:state 64 F)fr node hp:code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->evaluate(YbHA,s)=(None,t) ->Ykm(set_var Ybx(ValWord fr)t)fr[fr] /\ memory t(fr+n2w 8)%w=panSem.Word node/\Ya t(strlit "fr")fr.
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
pose proof(YbN _ _(YbK _ 16)YbHA setup_keeps_scratch s t _ C Run)as Scratch.
assert(FrT:Ya t(strlit "fr")fr)by(unfold Ya;rewrite(Ybf(strlit "fr")YbHA eq_refl _ _ _ Run Logic.I);exact Fr).
destruct(Ya2 _ _ _ _ Run)as(x&A&R1).
destruct(Ya2 _ _ _ _ R1)as(y&B&R2).
destruct(Ya2 _ _ _ _ R2)as(u&D&Call).
destruct(header_store s x _ fr 0(panLang.Const(n2w 0)) (n2w 0)Fr eq_refl A)as(Lx&Gx&Mx).
assert(Fx:Ya x(strlit "fr")fr)by(unfold Ya;rewrite Lx;exact Fr).
assert(Nx:Ya x(strlit "node")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8(Var Local(strlit "node"))node Fx Nx B)as(Ly&Gy&My).
assert(Fy:Ya y(strlit "fr")fr)by(unfold Ya;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16(panLang.Const(n2w 0)) (n2w 0)Fy eq_refl D)as(Lu&Gu&Mu).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z&Args&Look&Exec&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lu,Ly,Lx,Fr,Node in Args;injection Args as<-.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ D),(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord fr;ValWord node]=Some(p,(ls,sh)))in Look.
unfold lookup_code in Look;rewrite Cu,YbG5 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(FE:Ya entry(strlit "fr")fr)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(YbG8 entry z hp fr ret Cu HE Fit FE Exec)as Rest.
assert(End:w2n fr+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia).
assert(Lo:w2n Yy<=w2n fr)by(exact Low).
assert(Cells:forall off,off=0 \/off=8 ->memory z(fr+n2w off)%w=memory u(fr+n2w off)%w).
{ intros off Alt;apply Rest;try(unfold YbFz;right;rewrite Yo by lia;lia);intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
assert(Sep:forall i j,i<48 ->j<48 ->i<>j ->(fr+n2w i)%w<>(fr+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
assert(Root:memory z fr=panSem.Word(n2w 0)).
{ rewrite<-((proj1 WORD_ADD_0)fr)at 1;rewrite Cells by auto;rewrite Mu,My,Mx.
destruct(decide _)as[Bad|_];[exfalso;exact(Sep 0 16 ltac:(lia)ltac:(lia)ltac:(lia)Bad)|].
destruct(decide _)as[Bad|_];[exfalso;exact(Sep 0 8 ltac:(lia)ltac:(lia)ltac:(lia)Bad)|].
destruct(decide _);congruence. }
assert(Child:memory z(fr+n2w 8)%w=panSem.Word node).
{ rewrite Cells by auto;rewrite Mu,My.
destruct(decide _)as[Bad|_];[exfalso;exact(Sep 8 16 ltac:(lia)ltac:(lia)ltac:(lia)Bad)|].
destruct(decide _);congruence. }
split;[|exact(conj Child FrT)].
split;[exact(eq_trans Scratch Sp)|split;[exact Low|split]].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[lia|split;[intro Eq;rewrite Eq in Low;change(2952790016<=0)in Low;lia|exact(conj Root Room)]].
Qed.
End Qq9.
