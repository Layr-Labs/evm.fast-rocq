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
Module Q6y.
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
Definition YbFY:exp 64:=Op asm.Add[Var Local(strlit "hl");Var Local(strlit "payload")].
Definition buffer_tail:=match Yh guestFn__node_rlp_finish with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ p)))))))=>p|_=>Skip end.
Definition YbFZ:=DecCall(strlit "buf")One(strlit "alloc")[YbFY]buffer_tail.
End Q6y.
Module Qrx.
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
Import QqX.
Definition YbFa:=panLang.Load One(increment(strlit "node")(n2w 48)):exp 64.
Definition YI9:=DecCall(strlit "rl")One(strlit "node_ref_len")[YbFa] (Assign Local YwJ(Op Add[Var Local YwJ;Var Local(strlit "rl")])).
Definition YvS tag(p:prog 64):=If(Cmp Equal(Var Local(strlit "k"))(panLang.Const(n2w tag)))p panLang.Skip.
End Qrx.
Module Qto.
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
Import QT QU QQ QaY QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qew.
Import QeQ.
Import Qa0p QvV QjB QaA Qtk Qa1.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Lemma YbFb {F} (s t:state 64 F)start:Ya s(strlit "o")start ->evaluate(While compact_guard YaDe,s)=(None,t) ->exists last,Ya t(strlit "o")last/\w2n last+clock t<=w2n start+clock s.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t start Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t start Fuel O E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s compact_guard)as[[[w]| | ]|];try discriminate E.
destruct(negb _)eqn:A;[|injection E as<-;exists start;split;[exact O|lia]].
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaDe,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(Y40 YaDe eq_refl _ _ _ Step);destruct r;contradiction||discriminate E. }
pose proof(YqD(strlit "o")YaDe 1 eq_refl(dec_clock s)start O)as Next;rewrite Step in Next.
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
destruct(IH(clock mid)ltac:(lia)mid t _ eq_refl Next E)as(last&At&End).
assert(D:w2n(start+n2w 1)%w<=w2n start+1)by(change((w2n start+1)mod dimword 64<=w2n start+1);apply N.Div0.mod_le).
exists last;split;[exact At|lia].
Qed.
Theorem YbFc {F} (s t:state 64 F)ret:mapped s ->evaluate(YaDd,s)=(Some(panSem.Return ret),t) ->exists w,ret=ValWord w/\w2n w<=heapEnd+2.
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E)as(flag&u&_&R1&_).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(i&v&_&R2&_).
lazymatch type of R2 with evaluate(Seq ?p _,_)=_=>assert(NoEarly:forall(a b:state 64 F)val,evaluate(p,a)<>(Some(panSem.Return val),b))end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn[evaluate_body]in Early.
destruct(eval a _)as[[[w]| | ]|];try discriminate Early;destruct(negb _)in Early;lazymatch type of Early with evaluate(?p,_)=_=>exact(Y40 p eq_refl _ _ _ Early)end. }
destruct(YdO _ _ _ _ _ NoEarly R2)as(before&Setup&Rest).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(o&z& [= <-] &R3&_).
destruct(YdO _ _ _ _ _(fun a b val Early=>Yb9g compact_guard YaDe(Y40 YaDe eq_refl)a b _ Early)R3)as(endst&Loop&Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(While compact_guard YaDe,entry)=(None,endst))in Loop.
assert(Init:Ya entry(strlit "o")(n2w 1))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbFb entry endst _ Init Loop)as(w&W&Size).
assert(B:@YuA F(While compact_guard YaDe)(1+heapEnd)).
{ apply(YaDb "nibs" _ _ 2);[exact YaDf|..];vm_compute;repeat split;discriminate||reflexivity. }
pose proof(B entry None endst(YI _ _ _ _ Setup M)Loop ltac:(discriminate))as Clock.
exists w;split;[rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite W in Ret;destruct(_<=?_)in Ret;[now injection Ret|discriminate]|change(w2n(n2w 1:word 64))with 1 in Size;lia].
Qed.
End Qto.
Module Qrp.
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
Import Qap Qbe.
Lemma YbFd {F} (s:state 64 F)key ptr off w got:Ya s key ptr ->memory s(ptr+n2w off)%w=panSem.Word w ->eval s(panLang.Load One(increment key(n2w off)))=Some(ValWord got) ->got=w.
Proof.
intros Ptr Cell Read;cbn[eval]in Read;rewrite(Ybj _ _ _ _ Ptr)in Read;cbn[ValWord mem_load mem_load_f]in Read.
destruct(classical_dec _);[rewrite Cell in Read;now injection Read|discriminate].
Qed.
End Qrp.
Module QuA.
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
Import Qap Qbe Qa7 QgM Qto Qtk.
Import Parameters.
Lemma YbFe:FLOOKUP Yi(strlit "nibble_list_to_compact")=Some([(strlit "nibs",One);(strlit "n",One);(strlit "is_leaf",One);(strlit "dst",One)],(YaDd,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YbFf:FLOOKUP Yi(strlit "rlp_bytes_encoded_len")=Some([(strlit "first_byte",One);(strlit "n",One)],(Yh guestFn_rlp_bytes_encoded_len,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Lemma YbFg {F} (s t:state 64 F)args:mapped s ->evaluate(panLang.Call(Some(Some(Local,strlit "clen"),None))(strlit "nibble_list_to_compact")args,s)=(None,t) ->exists w,Ya t(strlit "clen")w/\w2n w<=heapEnd+2.
Proof.
intros M E;destruct(YqI _ _ _ _ _ E)as(vs&b&ls&rt&val&z&_&L&Run& ->).
unfold lookup_code in L;rewrite(proj1 M),YbFe in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbFc entry _ _ M Run)as(w& -> &B).
exists w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact B].
Qed.
Definition YbFh:=match Yh guestFn__node_rlp_begin with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _(Dec _ _ _(Seq _(Dec _ _ _(Seq _ program))))_)_))))=>program|_=>panLang.Skip end.
End QuA.
Module Qur.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Definition YbFi:=match Yh guestFn__node_rlp_begin with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))))=>p|_=>panLang.Skip end.
End Qur.
Module Qvn.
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
Import QT QU QaZ QaY QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QeQ.
Import QvV QjB QaA Qtk Qa1.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Import QcQ Qbe Qaa QaZ QbC.
Lemma YbFj {F} (s t:state 64 F)dst o len:Ya s(strlit "dst")dst ->Ya s(strlit "o")o ->w2n o<len ->w2n dst+len<=dimword 64 ->evaluate(YaDe,s)=(None,t) ->Yeh s t(w2n dst)len.
Proof.
intros D O Below Room Run;destruct(Ya5 _ _ _ _ Run)as(u&Store&Tail).
assert(Addr:eval s(Op Add[Var Local(strlit "dst");Var Local(strlit "o")])=Some(ValWord(dst+o)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite D,O;change(Some(ValWord(dst+(o+n2w 0))%w)=Some(ValWord(dst+o)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(At:w2n(dst+o)%w=w2n dst+w2n o)by(rewrite<-(n2w_w2n o)at 1;apply Yq;lia).
destruct(YG3 _ _ s u(dst+o)%w(w2n dst)len Addr ltac:(lia)Store)as(_&_&Keep).
destruct(Ya5 _ _ _ _ Tail)as(v&A&B).
destruct(Yc5 _ _ _ _ A)as(x&_& ->);destruct(Yc5 _ _ _ _ B)as(y&_& ->);exact Keep.
Qed.
Lemma YbFk {F} key delta(s t:state 64 F)w:counter_effect key YaDe=Some delta ->Ya s key w ->evaluate(YaDe,s)=(None,t) ->Ya t key(w+n2w delta)%w.
Proof. intros Check W Run;pose proof(YqD key YaDe _ Check s w W)as Next;rewrite Run in Next;exact Next. Qed.
Lemma YbFl {F} (s t:state 64 F)dst n i o:Ya s(strlit "dst")dst ->Ya s(strlit "n")n ->Ya s(strlit "i")i ->Ya s(strlit "o")o ->2*w2n o<=w2n i+2 ->w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(While compact_guard YaDe,s)=(None,t) ->Yeh s t(w2n dst)(w2n n/2+2).
Proof.
remember(clock s)as fuel;revert s t i o Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i o Fuel D Nn I0 O Count Fit Space Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s compact_guard)as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection Run as<-;intros a _;reflexivity].
destruct(lower_true s _ _ _ G ltac:(intro Z;subst w;discriminate Active))as(idx&lim&Ix&Nx&Less).
unfold Ya in Ix;rewrite I0 in Ix;injection Ix as<-;change(FLOOKUP(locals s)(strlit "n")=Some(ValWord lim))in Nx;rewrite Nn in Nx;injection Nx as<-.
destruct(clock s=?0)eqn:Empty;[discriminate Run|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YaDe,dec_clock s))as[[r|]mid]eqn:Step; [pose proof(Y40 YaDe eq_refl _ _ _ Step);destruct r;contradiction||discriminate Run|].
assert(Off:w2n o<w2n n/2+2)by lia.
pose proof(YbFj(dec_clock s)mid dst o _ D O Off Space Step)as First.
pose proof(YbFk(strlit "i")2(dec_clock s)mid i eq_refl I0 Step)as NextI.
pose proof(YbFk(strlit "o")1(dec_clock s)mid o eq_refl O Step)as NextO.
pose proof(YbFk(strlit "n")0(dec_clock s)mid n eq_refl Nn Step)as NextN.
pose proof(YbFk(strlit "dst")0(dec_clock s)mid dst eq_refl D Step)as NextD.
rewrite(proj1 WORD_ADD_0)in NextD,NextN.
pose proof(evaluate_clock _ _ _ _ Step)as Clock;cbn[clock dec_clock set_clock]in Clock.
assert(Ratio:2*w2n(o+n2w 1)%w<=w2n(i+n2w 2)%w+2)by(rewrite !Yq by lia;lia).
pose proof(IH(clock mid)ltac:(lia)mid t _ _ eq_refl NextD NextN NextI NextO Ratio Fit Space Run)as Later.
intros a Away;rewrite Later by exact Away;exact(First a Away).
Qed.
Import Qjl Qlg.
Definition compact_first_byte:=match YaDd with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Lemma YbFm {F} (s t:state 64 F)dst len:Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w 0) ->0<len ->evaluate(compact_first_byte,s)=(None,t) ->Yeh s t(w2n dst)len/\ (exists i,Ya t(strlit "i")i) /\ forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros D I0 Pos E;destruct(Yb57 _ _ _ _ _ E)as[Even|Odd].
- destruct(YG3(Var Local(strlit "dst"))_ s t dst(w2n dst)len D ltac:(lia)Even)as(Loc&_&Keep);split;[exact Keep|split;[exists(n2w 0);unfold Ya;rewrite Loc;exact I0|intros;rewrite Loc;reflexivity]].
- destruct(Ya5 _ _ _ _ Odd)as(u&Byte&Assign).
destruct(YG3(Var Local(strlit "dst"))_ s u dst(w2n dst)len D ltac:(lia)Byte)as(Loc&_&Keep).
destruct(Yc5 _ _ _ _ Assign)as(v& [= <-] & ->);split;[exact Keep|split;[exists(n2w 1);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence]].
Qed.
Theorem YbFn {F} (s t:state 64 F)dst n ret:Ya s(strlit "dst")dst ->Ya s(strlit "n")n ->w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(YaDd,s)=(Some(panSem.Return ret),t) ->Yeh s t(w2n dst)(w2n n/2+2).
Proof.
intros D Nn Fit Space E;destruct(returned_decl _ _ _ _ _ _ _ E)as(flag&u&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(i&v& [= <-] &R2& ->).
lazymatch type of R2 with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in*;assert(NoEarly:forall(a b:state 64 F)val,evaluate(p,a)<>(Some(panSem.Return val),b))end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn[evaluate_body]in Early.
destruct(eval a _)as[[[w]| | ]|];try discriminate Early;destruct(negb _)in Early;lazymatch type of Early with evaluate(?p,_)=_=>exact(Y40 p eq_refl _ _ _ Early)end. }
destruct(YdO _ _ _ _ _ NoEarly R2)as(before&Setup&Rest).
change(evaluate(compact_first_byte,entry)=(None,before))in Setup.
assert(De:Ya entry(strlit "dst")dst/\Ya entry(strlit "n")n/\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YbFm _ _ _(w2n n/2+2) (proj1 De)(proj2(proj2 De))ltac:(lia)Setup)as(First& (index&Ix) &Other).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(o&z& [= <-] &R3& ->).
destruct(YdO _ _ _ _ _(fun a b val Early=>Yb9g compact_guard YaDe(Y40 YaDe eq_refl)a b _ Early)R3)as(last&Loop&Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(row:=st)in*end.
assert(LoopKeys:Ya row(strlit "dst")dst/\Ya row(strlit "n")n/\Ya row(strlit "i")index/\Ya row(strlit "o")(n2w 1)).
{ unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite(Other(strlit "dst")ltac:(discriminate)),(Other(strlit "n")ltac:(discriminate));unfold Ya in*;intuition. }
destruct LoopKeys as(Dr&Nr&Ir&Or).
pose proof(YbFl row last dst n index(n2w 1)Dr Nr Ir Or ltac:(change(2<=w2n index+2);lia)Fit Space Loop)as Tail.
pose proof(YOg _ _ _ _ Ret)as ->.
intros a Away;change(memory last a=memory s a);rewrite Tail by exact Away;exact(First a Away).
Qed.
End Qvn.
Module QuC.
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
Import QqX Qap Qbe QfV Qaj Qa7 QgM.
Import Parameters.
Import QuA.
Definition YbFo:exp 64:=panLang.Load One(increment(strlit "node")(n2w 56)).
Definition YbFp:exp 64:=panLang.Load One(increment(strlit "node")(n2w 48)).
Definition YbFq:=DecCall(strlit "vl")One(strlit "rlp_value_encoded_len")[YbFp;YbFo] (Assign Local YwJ(Op Add[Var Local YwJ;Var Local(strlit "vl")])).
Definition YbFr:=match YbFh with Seq p _=>p|_=>panLang.Skip end.
Lemma YbFs {F}:@Y58 F(strlit "rlp_bytes_encoded_len").
Proof. apply(Yt3 4);vm_compute;reflexivity. Qed.
Local Opaque Yi.
End QuC.
Module QuL.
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
Import Qap Qbe Qa7 Qaa QgM.
Import Parameters.
Import Qur QuA Qvn QuC.
Definition YbFt(n:word 64):word 64:=(word_lsr n 1+n2w 2)%w.
Lemma YbFu n:w2n(YbFt n)=w2n n/2+2.
Proof.
assert(H:w2n(word_lsr n 1)=w2n n/2)by(rewrite w2n_lsr;reflexivity).
unfold YbFt;rewrite Yq;[now rewrite H|rewrite H;pose proof(w2n_lt n);change(dimword 64)with 18446744073709551616 in*;lia].
Qed.
Definition YbFv:=match YbFi with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Lemma YbFw {F} (s t:state 64 F)hp n:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nlen")n ->evaluate(YbFv,s)=(None,t) ->Ya t(strlit "cbuf")hp/\memory t=memory s/\w2n hp+(w2n n/2+2)<=w2n Yy/\w2n n+2<dimword 64.
Proof.
intros C Hp Fit Nn E;destruct(YqI _ _ _ _ _ E)as(vs&b&ls&rt&val&z&Args&L&Run& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nn in Args.
change(Some[ValWord(word_lsr n 1+(n2w 2+n2w 0))%w]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
change(lookup_code(code s)(strlit "alloc")[ValWord(YbFt n)]=Some(b,(ls,rt)))in L.
unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd8 entry z(YbFt n)val C eq_refl Run)as(p&Old&Room&End& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Fit);rewrite YbFu in Room.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Mem|split;[lia|]]].
change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia.
Qed.
Local Opaque Yi.
Theorem compact_call_range {F} (s t:state 64 F)dst n:code s=Yi ->Ya s(strlit "cbuf")dst ->Ya s(strlit "nlen")n ->w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(YbFr,s)=(None,t) ->Yeh s t(w2n dst)(w2n n/2+2).
Proof.
intros C Buf Len Fit Space E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&Args&L&Run& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "node")(n2w 32));Var Local(strlit "nlen");Var Local(strlit "isl");Var Local(strlit "cbuf")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One _))as[ptr|];[|discriminate Args].
change(eval s(Var Local(strlit "nlen"))=Some(ValWord n))in Len;change(eval s(Var Local(strlit "cbuf"))=Some(ValWord dst))in Buf.
rewrite Len,Buf in Args;destruct(eval s(Var Local(strlit "isl")))as[leaf|];[|discriminate Args];injection Args as<-.
change(lookup_code(code s)(strlit "nibble_list_to_compact")[ptr;ValWord n;leaf;ValWord dst]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite C,YbFe in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
exact(YbFn entry z dst n value eq_refl eq_refl Fit Space Run).
Qed.
End QuL.
Module Qt7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QdH.
Open Scope N_scope.
Import QaN.
Definition YLC {F} (s:state 64 F)key:=option_map(@shape_of 64) (FLOOKUP(locals s)key).
Definition YbFx {F} key(p:prog 64) :=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->resumes r ->YLC t key=YLC s key.
Lemma YbFy {F} key g b: @YbFx F key b -> @YbFx F key(While g b).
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
Lemma YbFz {F} key name(s u t:state 64 F) :YLC u key=YLC t key -> (key<>name ->YLC t key=YLC s key) ->option_map(@shape_of 64)(FLOOKUP(res_var(locals u) (name,FLOOKUP(locals s)name))key)=YLC s key.
Proof. intros E same;unfold YLC in*;rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[reflexivity|rewrite E;apply same,D]. Qed.
Lemma YbG0 {F} key name(st:state 64 F)value:is_valid_value st Local name value=true ->YLC(set_var name value st)key=YLC st key.
Proof.
unfold is_valid_value,YLC;cbn[lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[->|];[|reflexivity].
destruct(FLOOKUP(locals st)key);[|discriminate];intro H;apply bool_decide_spec in H;cbn;congruence.
Qed.
Lemma YbG1 {F} key p:shape_checked p=true -> @YbFx F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply YbFy,IHp,C].
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
eapply(YbFz key m st u);[exact(IHp C _ _ _ B ok)|].
intros D;unfold YLC;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _)eqn:V;[|injection E as<- <-;contradiction].
injection E as<- <-;destruct v;[apply YbG0,V|reflexivity].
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
exact(YbG0 key name st v V).
+injection E as<- <-;reflexivity.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as<- <-.
eapply(YbFz key m st u);[exact(IHp C _ _ _ U ok)|].
intros D;unfold YLC;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;contradiction];destruct(_&&_)%bool;injection E as<- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;contradiction.
Qed.
End Qt7.
Module QuG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QT QaC QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import QaN.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QfV QaZ Qdd Qaj Qa7 QgM.
Import Parameters.
Import Qur QuA QuL.
Local Opaque Yi.
Definition YbG2:=match YbFh with Seq _ p=>p|_=>panLang.Skip end.
Lemma YbG3 {F}:@Y59 F YbG2.
Proof.
apply(YVf(arithmetic_function 5)(Yt3 5));vm_compute;reflexivity.
Qed.
Definition YbG4(base cell:word 64):=w2n cell+8<=w2n base \/w2n Yy<=w2n cell.
Theorem YbG5 {F} (s t:state 64 F)hp:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(YbFi,s)=(None,t) ->forall a,YbG4 hp a ->memory t a=memory s a.
Proof.
intros Code Hp Fit Run;destruct(Yd3 _ _ _ _ _ _ Run)as(n&u&Read&R1& ->).
destruct(YgT _ _ _ Read)as(nw& ->).
destruct(Ya5 _ _ _ _ R1)as(allocated&Alloc&R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(YbFv,entry)=(None,allocated))in Alloc.
assert(Nlen:Ya entry(strlit "nlen")nw)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbFw entry allocated hp nw Code Hp Fit Nlen Alloc)as(Buf&Same&Space&Nfit).
destruct(Yd3 _ _ _ _ _ _ R2)as(leaf&last&_&R3& ->).
destruct(Ya5 _ _ _ _ R3)as(mid&Mark&Pair).
lazymatch type of Mark with evaluate(?p,?st)=_=>set(flag_entry:=st)in*;set(mark:=p)in*end.
assert(CodeA:code allocated=Yi)by exact(eq_trans(evaluate_code_invariant _ entry _ _ Alloc)Code).
assert(Mem:memory mid=memory flag_entry).
{ refine(f_equal fst(YgH _ Qdb.Yh3 mark eq_refl flag_entry mid None CodeA Mark)). }
assert(CodeM:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ flag_entry _ _ Mark)CodeA).
assert(Bm:Ya mid(strlit "cbuf")hp).
{ unfold Ya;rewrite(Ybg(strlit "cbuf")mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf. }
assert(Nm:Ya mid(strlit "nlen")nw).
{ unfold Ya;rewrite(Ybg(strlit "nlen")mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
rewrite(Ybg(strlit "nlen")YbFv eq_refl _ _ _ Alloc I);exact Nlen. }
destruct(Ya5 _ _ _ _ Pair)as(encoded&Compact&Measure).
pose proof(compact_call_range mid encoded hp nw CodeM Bm Nm Nfit ltac:(pose proof(w2n_lt Yy);lia)Compact)as Range.
assert(C:code encoded=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compact)CodeM).
pose proof(f_equal fst(YbG3 encoded last None C Measure))as After.
intros a Away;change(memory last a=memory s a);change(memory last=memory encoded)in After;rewrite After,Range.
- rewrite Mem;change(memory allocated a=memory s a);rewrite Same;reflexivity.
- unfold YbG4 in Away;lia.
Qed.
End QuG.
Module Qmh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT Qqu QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QaK Qap Qbe QaZ Qa7 Qaa.
Definition YbG6:=match Yb78 with Seq _(Seq _(Seq _ tail))=>tail|_=>panLang.Skip end.
Definition YbG7(parent node:word 64):YaAP:=[(0,parent);(8,node);(16,n2w 0)].
Lemma header_store {F} (s t:state 64 F)key q off e v:Ya s key q ->eval s e=Some(ValWord v) ->evaluate(panLang.Store(increment key(n2w off))e,s)=(None,t) ->locals t=locals s/\ globals t=globals s/\ forall a,memory t a=if decide(a=(q+n2w off)%w)then panSem.Word v else memory s a.
Proof.
intros Base Value Run;pose proof(YbT s t _ e _ v(Ybj s key q(n2w off)Base)Value Run)as(_&Cell&Away).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybj _ _ _ _ Base),Value in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _);[|discriminate].
injection Run as<-;split;[reflexivity|split;[reflexivity|]];intro a;destruct(decide _)as[->|N];auto.
Qed.
Theorem YbG8 {F} (s t:state 64 F)q parent node:Ya s(strlit "cf")q ->Ya s(strlit "top")parent ->Ya s(strlit "child")node ->evaluate(Yb78,s)=(None,t) ->exists u,evaluate(YbG6,u)=(None,t) /\ locals u=locals s/\ globals u=globals s/\ code u=code s/\ forall a,memory u a=written_value q(YbG7 parent node)a(memory s a).
Proof.
intros Cf Top Node Run.
destruct(Ya5 _ _ _ _ Run)as(x&A&R1);destruct(Ya5 _ _ _ _ R1)as(y&B&R2);destruct(Ya5 _ _ _ _ R2)as(u&D&Tail).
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
Lemma YbG9 q parent node a old:w2n q+48<=dimword 64 ->(w2n a<w2n q \/w2n q+48<=w2n a) ->written_value q(YbG7 parent node)a old=old.
Proof.
intros Room Away;cbn[YbG7 written_value];repeat match goal with|-context[decide ?p]=>destruct(decide p)as[Eq|?];[subst a;rewrite Yq in Away by lia;lia|]end;reflexivity.
Qed.
Lemma YbGA:FLOOKUP Yi(strlit "_node_rlp_begin")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_begin,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
End Qmh.
Module Qu8.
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
Import QjB QaA.
Import Ast.
Import lemmas.
Import QaN.
Import alist.
Import panProps.
Import QbC.
Import asm.
Import QqX Qam Qap Qbe Qud Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Import Qt7 QuG Qmh.
Lemma YbGB {F} (s t:state 64 F)p key w:shape_checked p=true ->Ya s key w ->evaluate(p,s)=(None,t) ->exists v,Ya t key v.
Proof.
intros Q W Run;pose proof(YbG1 key p Q s t None Run I)as Shape;unfold YLC in Shape;rewrite W in Shape.
destruct(FLOOKUP(locals t)key)as[[[v]| |]|]eqn:V;try discriminate Shape;exists v;exact V.
Qed.
Lemma YbGC {F} (s t:state 64 F)fr buf len pay ret:Ya s(strlit "fr")fr ->Ya s(strlit "cbuf")buf ->Ya s(strlit "clen")len ->Ya s YwJ pay ->evaluate(YbFP,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros Fr Buf Len Pay E;destruct(Yc4 _ _ _ _ _ _ E)as(u&A&E1).
destruct(Yc4 _ _ _ _ _ _ E1)as(v&B&E2).
destruct(Yc4 _ _ _ _ _ _ E2)as(z&D&Ret).
pose proof(Yqg _ _ _ Ret)as ->.
destruct(header_store s u _ fr 24(Var Local(strlit "cbuf"))buf Fr Buf A)as(Lu&Gu&Mu).
assert(FrU:Ya u(strlit "fr")fr)by(unfold Ya;rewrite Lu;exact Fr).
assert(L:Ya u(strlit "clen")len)by(unfold Ya;rewrite Lu;exact Len).
destruct(header_store u v _ fr 32(Var Local(strlit "clen"))len FrU L B)as(Lv&Gv&Mv).
assert(FrV:Ya v(strlit "fr")fr)by(unfold Ya;rewrite Lv;exact FrU).
assert(P:Ya v YwJ pay)by(unfold Ya;rewrite Lv,Lu;exact Pay).
destruct(header_store v z _ fr 40(Var Local YwJ)pay FrV P D)as(_&Gz&Mz).
split;[change(globals z=globals s);congruence|intros a N1 N2 N3;change(memory z a=memory s a);rewrite Mz,Mv,Mu;repeat destruct(decide _);congruence].
Qed.
Theorem YbGD {F} (s t:state 64 F)hp fr ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "fr")fr ->evaluate(Yh guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->forall a,YbG4 hp a ->a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros M Hp Fit Fr E;destruct(returned_decl _ _ _ _ _ _ _ E)as(tag&u&Read&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(x&v& [= <-] &B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(y&z& [= <-] &C& ->).
destruct(returned_decl _ _ _ _ _ _ _ C)as(cl&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in*;set(choose:=p)in*;destruct(YdO choose _ _ _ _(fun a b v R=>Ys8 choose eq_refl a b(Some(panSem.Return v))R)Run)as(mid&Prepare&Stores)end.
assert(Initial:Ya entry(strlit "cbuf")(n2w 0) /\Ya entry(strlit "clen")(n2w 0) /\Ya entry YwJ(n2w 0)).
{ unfold entry,Ya,YwJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Initial as(Buf&Len&Pay).
destruct(YbGB entry mid choose _ _ eq_refl Buf Prepare)as(b&Wb);destruct(YbGB entry mid choose _ _ eq_refl Len Prepare)as(l&Wl);destruct(YbGB entry mid choose _ _ eq_refl Pay Prepare)as(p&Wp).
assert(Fm:Ya mid(strlit "fr")fr).
{ unfold Ya;rewrite(Ybg(strlit "fr")choose eq_refl _ _ _ Prepare I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
destruct(YbGC mid last fr b l p _ Fm Wb Wl Wp Stores)as[_ Writes].
intros a Away N1 N2 N3;change(memory last a=memory s a);rewrite Writes by assumption.
destruct(YrC _ _ entry mid Prepare)as[(w&_&_&Exec)| ->];[exact(YbG5 entry mid hp M Hp Fit Exec a Away)|reflexivity].
Qed.
End Qu8.
Module Qtv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QT Qqu QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QbC.
Import asm.
Import Qap Qbe QaZ Qa7 Qaa QgM.
Import Parameters.
Local Opaque Yi.
Import QuG Qmh Qu8.
Local Opaque Yi.
Theorem YbGE {F} (s t:state 64 F)q parent node hp:code s=Yi ->Ya s(strlit "cf")q ->Ya s(strlit "top")parent ->Ya s(strlit "child")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n q ->w2n q+48<=dimword 64 ->evaluate(Yb78,s)=(None,t) ->Ya t(strlit "top")q/\ memory t q=panSem.Word parent/\memory t(q+n2w 8)%w=panSem.Word node/\ forall a,YbG4 hp a ->w2n a<w2n q \/w2n q+48<=w2n a ->memory t a=memory s a.
Proof.
intros C Cf Top Node Hp Bounded High Fit E;destruct(YbG8 s t q parent node Cf Top Node E)as(u&Tail&Lu&Gu&Cu&Mu).
destruct(Ya5 _ _ _ _ Tail)as(v&Call&Assign).
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z&Args&Look&Run&_& ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "cf");Var Local(strlit "child")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Lu,Cf,Node in Args;injection Args as<-.
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord q;ValWord node]=Some(p,(ls,sh)))in Look.
unfold lookup_code in Look;rewrite Cu,C,YbGA in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fr:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu;exact Hp).
pose proof(YbGD entry z hp q ret(eq_trans Cu C)H Bounded(proj1 Fr)Run)as Rest.
destruct(Yc5 _ _ _ _ Assign)as(value&Val& ->).
change(FLOOKUP(locals u)(strlit "cf")=Some value)in Val;rewrite Lu,Cf in Val;injection Val as<-.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert(Cells:forall off,off=0 \/off=8 ->memory z(q+n2w off)%w=written_value q(YbG7 parent node)(q+n2w off)%w(memory s(q+n2w off)%w)).
{ intros off Alt;rewrite Rest;try(unfold YbG4;right;rewrite Yq by lia;lia);try(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia);apply Mu. }
assert(Valid:List.Forall(fun iw:N*word 64=>fst iw<dimword 64)(YbG7 parent node))by repeat constructor.
split;[specialize(Cells 0(or_introl eq_refl));rewrite YXF in Cells by(exact Valid|| (vm_compute;reflexivity));rewrite(proj1 WORD_ADD_0)in Cells;exact Cells|split].
- specialize(Cells 8(or_intror eq_refl));rewrite YXF in Cells by(exact Valid|| (vm_compute;reflexivity));exact Cells.
- intros a Outside Away;change(memory z a=memory s a);rewrite Rest;try exact Outside;try(intro Eq;subst a;rewrite Yq in Away by lia;lia);change(memory u a=memory s a);rewrite Mu;apply YbG9;assumption.
Qed.
End Qtv.
Module Qo6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT Qms QJ Qjb Qrh QoO Qnm Qns QcV Qao Qbn.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgX.
Import asm.
Import Qap Qbe Qms Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import Parameters.
Import QgS.
Fixpoint packed_rlp_links(m:word 64->word_lab 64)low(frames:list(word 64)):Prop:=match frames with|[]=>low<=scratchEnd|q::rest=>low<=w2n q/\q<>n2w 0/\m q=panSem.Word(YAV rest) /\packed_rlp_links m(w2n q+48)rest end.
Lemma YbGF m low frames:packed_rlp_links m low frames ->low+48*N.of_nat(List.length frames)<=scratchEnd.
Proof.
revert low;induction frames as[|q rest IH];intros low Links;[change(low+0<=scratchEnd);rewrite N.add_0_r;exact Links|].
destruct Links as(Base&_&_&Tail);specialize(IH _ Tail);cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition YbGG sp:=(sp-scratchStart)/48.
Definition walk_rank(sp:word 64) (frames:list(word 64)):=1+2*YbGG(w2n sp)+N.of_nat(List.length frames).
Definition YbGH:=1+2*YbGG scratchEnd.
Definition YkH {F} (s:state 64 F)sp frames:=FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s YbB(YAV frames) /\packed_rlp_links(memory s)(w2n sp)frames.
Lemma YbGI {F} (s:state 64 F)sp frames:YkH s sp frames ->0<walk_rank sp frames<=YbGH.
Proof.
intros(_&Low&_&Chain);pose proof(YbGF _ _ _ Chain);unfold walk_rank,YbGH,YbGG;lia.
Qed.
Definition YbGJ(sp next:word 64)(before after:list(word 64)):Prop:= (exists q,after=q::before/\w2n next+48<=w2n sp) \/ (exists q,before=q::after/\w2n next<=w2n sp).
Lemma YbGK sp next before after:scratchStart<=w2n next ->YbGJ sp next before after ->walk_rank next after<walk_rank sp before.
Proof.
intros Low[(q& -> &Drop)|(q& -> &Drop)];unfold walk_rank,YbGG;cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition YbGL {F} root(start:state 64 F):= (forall s,reached root start(While Yig YhW)s ->mapped s ->exists sp frames,YkH s sp frames) /\ (forall s t sp frames,reached root start(While Yig YhW)s ->mapped s ->YkH s sp frames ->Yb0q Yig s ->clock s<>0 ->evaluate(YhW,dec_clock s)=(None,t) ->Yb0q Yig t ->exists next after,YkH t next after/\YbGJ sp next frames after).
Theorem YbGM {F} root(start:state 64 F):YbGL root start ->YbZ root start(While Yig YhW) (4+(4+YnH YhW YaDy)*YbGH).
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While Yig YhW)st/\mapped st/\ ((~Yb0q Yig st/\j=0) \/exists ptr chain,YkH st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+YnH YhW YaDy)*walk_rank sp frames); [|pose proof(YbGI _ _ _ Layout);nia].
eapply(Yos YA Yig YhW inv(YnH YhW YaDy)); [|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0q Yig st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(Yb16(dec_clock st)res u h Map Body NT H)|].
pose proof(YbGI _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1l YhW eq_refl F _ _ Body).
- assert(Next:reached root start(While Yig YhW)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YI _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0q Yig u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbGK;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
End Qo6.
Module QuD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QkU QT QaC Qqu QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgX.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Import QuG.
Local Opaque Yi.
Import Qtv ProtectedGlobal Qo6 QgS Qa4.
Example push_tail_global:call_global_check(strlit "scratch_ptr")(preserves_key(strlit "scratch_ptr")16)Yb78=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbGN m m' frames low lower:lower<=low ->packed_rlp_links m low frames ->(forall a,low<=w2n a ->m' a=m a) ->packed_rlp_links m' lower frames.
Proof.
revert low lower;induction frames as[|p rest IH];intros low lower Le Chain Same.
- cbn[packed_rlp_links]in*;lia.
- destruct Chain as(Base&NZ&Link&More);cbn[packed_rlp_links];split;[lia|split;[exact NZ|split;[rewrite Same by lia;exact Link|]]].
apply(IH(w2n p+48));[lia|exact More|intros;apply Same;lia].
Qed.
Theorem YbGO {F} (s t:state 64 F)sp fp hp node frames:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->Ya s YbB(YAV frames) ->packed_rlp_links(memory s)(w2n sp)frames ->Ya s(strlit "child")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n fp ->evaluate(YL8,s)=(None,t) ->exists q,w2n fp<=w2n q/\ w2n q+48<=w2n sp/\ Ya t YbB q/\ YkH t q(q::frames) /\ memory t(q+n2w 8)%w=panSem.Word node/\ forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros C Sp Fp Range Top Stack Child Hp Fit Ordered Run;rewrite fill_push_code in Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&z&u& [= <-] &L&Alloc&Fill& ->).
unfold lookup_code in L;rewrite C,YAx in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YzG(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(q:=Yp9(n2w 48)sp)in*;specialize(Room(proj2 Range));change(w2n q+48<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "cf")q/\Ya entry YbB(YAV frames) /\Ya entry(strlit "child")node).
{ unfold entry,YbB,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(M:memory entry=memory s)by exact Mem.
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact Hp. }
destruct(YbGE entry u q(YAV frames)node hp(eq_trans Cz C) (proj1 Q) (proj1(proj2 Q))(proj2(proj2 Q))H Fit ltac:(lia)ltac:(pose proof(w2n_lt sp);lia)Fill)as(New&Link&Node&Away).
assert(Outside:forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory u a=memory s a).
{ intros a A;rewrite Away;[rewrite M;reflexivity|unfold YbG4;lia|lia]. }
exists q;split;[exact Above|split;[exact Room|split;[apply YcJ;[discriminate|exact New]|]]].
split;[|exact(conj Node Outside)].
assert(G:FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals entry)(strlit "scratch_ptr"))by(exact(YbU(strlit "scratch_ptr")_(YbM _ 16)Yb78 push_tail_global entry u _(eq_trans Cz C)Fill)).
unfold YkH;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Ordered;lia|].
split;[apply YcJ;[discriminate|exact New]|].
change(packed_rlp_links(memory u)(w2n q)(q::frames));split;[lia|split;[intro Eq;rewrite Eq in Above;change(w2n fp<=0)in Above;lia|split;[exact Link|]]].
apply(YbGN(memory s) (memory u)frames(w2n sp) (w2n q+48)Room Stack);intros;apply Outside;auto.
Qed.
End QuD.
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
Import QT QJ.
Open Scope N_scope.
Import QAh.
Inductive key_fact:=Unknown|Bytes|Nibbles|InsertEntry.
Definition YbGP(f:funname):=if bool_decide(f=strlit "mpt_set")then Bytes else if bool_decide(f=strlit "_mpt_insert_node")then InsertEntry else Unknown.
Definition nibble_args:list(exp 64):=map(fun k=>Var Local(strlit k)) ["m";"key";"klen"].
Definition YbGQ(e wanted:exp 64):=match e,wanted with|Var Local a,Var Local b=>bool_decide(a=b) |RField i(Var Local a),RField j(Var Local b)=>N.eqb i j&&bool_decide(a=b) |Const a,Const b=>bool_decide(a=b) |_,_=>false end.
Fixpoint same_args es xs:=match es,xs with|[],[]=>true|e::tail,x::rest=>YbGQ e x&&same_args tail rest|_,_=>false end.
Lemma YbGR e x:YbGQ e x=true ->e=x.
Proof.
destruct e,x;cbn[YbGQ];try discriminate;repeat match goal with|- context[match ?z with _=>_ end]=>destruct z;try discriminate end;intros H;first[apply bool_decide_spec in H;congruence|apply andb_true_iff in H as[A B];apply N.eqb_eq in A;apply bool_decide_spec in B;congruence].
Qed.
Lemma YbGS es xs:same_args es xs=true ->es=xs.
Proof. revert xs;induction es;intros[|x xs];cbn;try discriminate;auto.
intro H;apply andb_true_iff in H as[A B];rewrite(YbGR _ _ A),(IHes _ B);reflexivity. Qed.
Definition YbGT tag k f(args:list(exp 64)):=match tag with|Bytes=>if bool_decide(k=strlit "nk") &&bool_decide(f=strlit "mpt_nibble_key") &&same_args args nibble_args then Nibbles else Unknown|_=>Unknown end.
Definition YbGU tag k:=match tag with Nibbles=>if bool_decide(k=strlit "nk")then Unknown else Nibbles|_=>Unknown end.
Definition YbGV(p:prog 64):=match p with Dec a _ _(Dec b _ _(Dec c _ _(Seq(While _ _)_)))=>bool_decide(a=strlit "result") &&bool_decide(b=strlit "slot") &&bool_decide(c=strlit "go")|_=>false end.
Definition YbGW tag f args:=if bool_decide(f=strlit "_mpt_insert_node")then match tag with Nibbles=>same_args args Yb2C|_=>false end else true.
Fixpoint check_keys tag(p:prog 64):bool:= (if YbGV p then match tag with InsertEntry=>true|_=>false end else true) &&match p with|Seq a b=>check_keys tag a&&check_keys Unknown b|If _ a b=>check_keys tag a&&check_keys tag b|While _ b=>check_keys Unknown b|Dec k _ _ b=>check_keys(YbGU tag k)b|DecCall k _ f args b=>match YbGP f with Unknown=>check_keys(YbGT tag k f args)b|_=>false end|Call(Some(_,Some(_,(_,h))))f args=>YbGW tag f args&&check_keys Unknown h|Call _ f args=>YbGW tag f args|_=>true end.
Definition key_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=check_keys(YbGP(fst d))(fst(snd(snd d))).
Example guest_keys_checked:forallb key_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_marked:YbGV(Yh guestFn__mpt_insert_node)=true.
Proof. reflexivity. Qed.
End Qa7f.
Module Qa7g.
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
Definition YbGX known(f:funname) (args:list(exp 64)):bool:=if bool_decide(f=strlit "mpt_set")then match args with|[_;_;Const n;_;_]=>w2n n<=?32|[_;_;Var Local k;_;_]=>known&&bool_decide(k=strlit "klen") |_=>false end else true.
Definition YbGY k f:=bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word").
Fixpoint short_setters(known:bool) (p:prog 64):bool:=match p with|Seq a b=>short_setters known a&&short_setters false b|If _ a b=>short_setters known a&&short_setters known b|While _ b|Dec _ _ _ b=>short_setters false b|DecCall k _ f args b=>YbGX known f args&&short_setters(YbGY k f)b|Call(Some(_,Some(_,(_,h))))f args=>YbGX known f args&&short_setters false h|Call _ f args=>YbGX known f args|_=>true end.
Definition YbGZ(d:funname*(list(varname*shape)*(prog 64*shape))) :=short_setters false(fst(snd(snd d))).
Example all_setter_sites_checked:forallb YbGZ(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbGa f ps b sh:FLOOKUP Yi f=Some(ps,(b,sh)) ->short_setters false b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,sh)) ->short_setters false b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_setter_sites_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
End Qa7g.
Module Qa7h.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaN Qax Qap.
Open Scope N_scope.
Local Opaque evaluate.
Definition YbGb(length:word 64) (ret:panSem.v 64):=exists ptr w,ret=panSem.RStruct[ptr;ValWord w] /\ (w=n2w 64 \/w=(n2w 2*length)%w).
Definition YbGc {F} (p:prog 64):=forall(s t:state 64 F)len ret,Ya s(strlit "klen")len ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YbGb len ret.
Lemma YbGd {F} a b:framed(strlit "klen")a=true ->@YbGc F a ->@YbGc F b ->@YbGc F(Seq a b).
Proof.
intros Frame A B s t len ret Len E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]u]eqn:R;[injection E as -> ->;eapply A;eassumption|].
eapply B;[unfold Ya;rewrite(Ybg _ _ Frame s u None R I);exact Len|exact E].
Qed.
Lemma YbGe {F} g a b:@YbGc F a ->@YbGc F b ->@YbGc F(If g a b).
Proof.
intros A B s t len ret Len E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate;destruct(negb _)in E;[eapply A|eapply B];eassumption.
Qed.
Lemma YbGf {F} name sh f es p:strlit "klen"<>name ->@YbGc F p ->@YbGc F(DecCall name sh f es p).
Proof.
intros D P s t len ret Len E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&u&last&_&_&_&Tail&_).
eapply P;[|exact Tail];unfold Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Len.
Qed.
Lemma YbGg {F} p:YaMT p=true ->@YbGc F p.
Proof. intros C s t len ret _ E;exact(False_rect _(YnG p C s t ret E)). Qed.
Theorem YbGh {F}:@YbGc F(Yh guestFn_mpt_nibble_key).
Proof.
cbn[Yh guestFn_mpt_nibble_key body].
repeat first[apply YbGd;[reflexivity| |]|apply YbGe|apply YbGf;[discriminate|]|solve[apply YbGg;reflexivity]].
all:intros s t len ret Len E;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;try discriminate E;try rewrite Len in E;destruct(FLOOKUP _ _)as[ptr|]eqn:P in E;try discriminate;cbn[option.OPTION_BIND ValWord andb list.EVERY forallb List.map pan_op option_map]in E.
all:destruct(_<=?_)in E;try discriminate E;injection E as<- _.
all:eexists;eexists;split;[reflexivity|].
- left;reflexivity.
- right;reflexivity.
Qed.
Corollary YbGi {F} (s t:state 64 F)len ret:Ya s(strlit "klen")len ->w2n len<=32 ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->exists ptr w,ret=panSem.RStruct[ptr;ValWord w] /\ w2n w<=64.
Proof.
intros L Size E;destruct(YbGh s t len ret L E)as(ptr&w&R& [->| ->]);eexists;eexists;split;[exact R| |exact R|];[reflexivity|].
replace(n2w 2*len)%w with(n2w(2*w2n len):word 64)by(rewrite<-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small;[lia|change(2*w2n len<18446744073709551616);lia].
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
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qa7g.
Definition YbGj {F} (s:state 64 F)known:=known=true ->exists w,Ya s(strlit "klen")w/\w2n w<=32.
Definition YbGk {F} p(s:state 64 F):=exists known,short_setters known p=true/\YbGj s known.
Lemma YbGl {F} (s:state 64 F):YbGj s false.
Proof. discriminate. Qed.
Definition YbGm {F} :=forall(s t:state 64 F)args b ls sh v,code s=Yi ->entry_call s(strlit "rlp_encode_word")args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\w2n w<=32.
Local Opaque Yi evaluate.
Lemma YbGn {F} (s:state 64 F)f es b ls sh:code s=Yi ->entry_call s f es b ls sh ->short_setters false b=true.
Proof.
intros C(vs&_&Look&_);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[p rt]]|]eqn:D;[|discriminate].
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok end;[|discriminate].
injection Look as<- _ _;exact(YbGa _ _ _ _ D).
Qed.
Lemma YbGo {F} p(s:state 64 F)q u:@YbGm F ->code s=Yi ->child_run p s q u ->YbGk p s ->YbGk q u.
Proof.
intros Enc C Step(known&Syntax&Bound);destruct Step;cbn[short_setters]in Syntax.
- exists false;auto using YbGl.
- exists known;apply andb_true_iff in Syntax;tauto.
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply YbGl].
- exists known;destruct(negb _);apply andb_true_iff in Syntax;tauto.
- exists false;split;[eapply YbGn;eassumption|apply YbGl].
- exists false;split;[eapply YbGn;eassumption|apply YbGl].
- exists false;auto using YbGl.
- exists false;split;[exact Syntax|apply YbGl].
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply YbGl].
- exists(YbGY key f);apply andb_true_iff in Syntax;split;[tauto|].
unfold YbGj,YbGY;intro Mark;apply andb_true_iff in Mark as[K Fn];apply bool_decide_spec in K,Fn;subst key f.
destruct(Enc s u args body ls rt val C H H0)as(w& -> &Small).
exists w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Small].
Qed.
Theorem YbGp {F} root(start:state 64 F)p s: @YbGm F ->code start=Yi ->short_setters false root=true ->reached root start p s ->YbGk p s.
Proof.
intros Enc C Entry R;induction R;[exists false;auto using YbGl|].
exact(YbGo _ _ _ _ Enc(YN _ _ C _ _ R)H IHR).
Qed.
End Qa7i.
Module Qa7j.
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
Import Qa7g Qa7i Qa6P.
Local Opaque Yi.
Lemma YbGq {F} known(s:state 64 F)args vs:YbGj s known ->YbGX known(strlit "mpt_set")args=true ->OPT_MMAP(eval s)args=Some vs ->exists a b w d e,vs=[a;b;ValWord w;d;e] /\w2n w<=32.
Proof.
intros Known OK Args;destruct args as[|a[|b[|l[|d[|e tail]]]]];try discriminate OK;try solve[destruct l;try destruct v;discriminate OK].
destruct tail;[|destruct l;try destruct v;discriminate OK].
assert(Len:exists w,eval s l=Some(ValWord w) /\ w2n w<=32).
{ destruct l;cbn[YbGX]in OK;try discriminate OK.
- eexists;split;[reflexivity|apply N.leb_le;exact OK].
- destruct v;[|discriminate OK];change(known&&bool_decide(m=strlit "klen")=true)in OK.
apply andb_true_iff in OK as[K Eq];apply bool_decide_spec in Eq;subst m;exact(Known K). }
destruct Len as(w&V&Small);cbn[OPT_MMAP]in Args;rewrite V in Args.
destruct(eval s a), (eval s b), (eval s d), (eval s e);try discriminate Args.
injection Args as<-;repeat eexists;exact Small.
Qed.
Theorem YbGr {F} known(s:state 64 F)args pc ls sh:YbGj s known ->YbGX known(strlit "mpt_set")args=true ->code s=Yi ->entry_call s(strlit "mpt_set")args pc ls sh ->exists w,Ya(set_locals ls(dec_clock s))(strlit "klen")w/\w2n w<=32.
Proof.
intros K Ok C(vs&Args&Look&_);destruct(YbGq known s args vs K Ok Args)as(a&b&w&d&e& -> &Small).
unfold lookup_code in Look;rewrite C,Yb27 in Look.
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh;exists w;split;[|exact Small].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qa7j.
Module Qa7k.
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
Import Qgh QFS Qa7b Qep Qax QaB QaN QU QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbGs(ret:panSem.v 64):=exists size,ret=ValWord(n2w size) /\ 1<=size<=9.
Lemma YbGt {F} g a b tail(s t:state 64 F)ret:evaluate(Seq(If g(Seq(StoreByte a b)(panLang.Return(Const(n2w 1))))Skip)tail,s)=(Some(panSem.Return ret),t) ->YbGs ret \/evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn Skip)in E;auto].
destruct(evaluate(Seq _ _,s))as[[r|]u]eqn:R.
- injection E as -> ->;destruct(Yb9Y _ _ _ _ _ _ R)as(z&_&End).
left;exists 1;split;[exact(proj1(YmR z _(Const(n2w 1))_ _ eq_refl End))|lia].
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(StoreByte a b,s))as[[r|]z];[discriminate|rewrite evaluate_eqn in R;discriminate].
Qed.
Theorem YbGu {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Y01,s)=(Some(panSem.Return ret),t) ->YbGs ret.
Proof.
intros C E;destruct(YbGt _ _ _ _ _ _ _ E)as[Done|Tail];[exact Done|].
destruct(YbGt _ _ _ _ _ _ _ Tail)as[Done|Long];[exact Done|].
destruct(Ybd _ _ _ _ _ _ _ _ Long)as(vs&pc&ls&sh&rv&mid&last&Args&Look&Run&Rest&_).
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "w"))as[v|];[injection Args as<-|discriminate].
assert(D:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok eqn:Accept in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh.
apply Bool.andb_true_iff in Accept as[_ Types];apply bool_decide_spec in Types;inversion Types as[|? ? ? ? Shape Other];subst.
destruct v as[[w]| |];try discriminate Shape.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(V:Ya entry(strlit "v")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbE1 entry mid w rv V Run)as(n& -> &Bound).
destruct(Yb9Y _ _ _ _ _ _ Rest)as(u&Byte&More).
destruct(YaG(YbEG(strlit "w"))YbEB u last ret eq_refl More)as(z&Call&End).
assert(Nz:Ya z(strlit "ll")(n2w n)).
{ unfold Ya;rewrite(Ybg(strlit "ll") (YbEG(strlit "w"))eq_refl u z None Call I),(Yb9Z _ _ _ _ Byte).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Rv:eval z(Op asm.Add[Const(n2w 1);Var Local(strlit "ll")])=Some(ValWord(n2w(1+n)))).
{ cbn[eval OPT_MMAP];rewrite Nz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exists(1+n);split;[exact(proj1(YmR _ _ _ _ _ Rv End))|lia].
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
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qa7g.
Import lemmas.
Import QG Qa7g Qa7i Qa7j Qa7k QFS.
Local Opaque Yi evaluate.
Theorem YbGv {F}:@YbGm F.
Proof.
intros s t args b ls sh v C(vs&_&Look&_)E.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B _ _;subst b;destruct(YbGu(set_locals ls(dec_clock s))t v C E)as(n& -> &Small).
exists(n2w n);split;[reflexivity|];rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
Theorem YbGw {F} (start s:state 64 F)kind args b ls sh:code start=Yi ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)s ->QJ.entry_call s(strlit "mpt_set")args b ls sh ->exists n,Ya(set_locals ls(dec_clock s))(strlit "klen")n/\w2n n<=32.
Proof.
intros C Site Args;destruct(YbGp QG.entry_call start _ s YbGv C eq_refl Site)as(known&Q&K).
eapply(YbGr known s args b ls sh K);[|exact(YN _ _ C _ _ Site)|exact Args].
destruct kind as[[dst[[tag[key h]]|]]|];cbn[short_setters]in Q;try exact Q;apply andb_true_iff in Q;tauto.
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
Import QN QT QJ QU.
Open Scope N_scope.
Import Qa7f Qa7h.
Definition YbGx {F} tag(s:state 64 F):Prop:=match tag with|Unknown=>True|Bytes=>exists w,Ya s(strlit "klen")w/\w2n w<=32|Nibbles=>exists ptr n,FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) /\w2n n<=64|InsertEntry=>exists n,Ya s(strlit "klen")n/\Ya s(strlit "level")(n2w 0) /\w2n n<=64 end.
Local Opaque Yi evaluate.
Lemma YbGy {F} (s u:state 64 F)tag key f args b ls sh v:code s=Yi ->YbGx tag s ->entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->YbGx(YbGT tag key f args)(set_var key v(set_locals(locals s)u)).
Proof.
intros C K(vs&Args&Look&_)E;destruct tag;cbn[YbGT];try exact I.
destruct(_&&_)%bool eqn:Check;[|exact I].
apply andb_true_iff in Check as[Mark As];apply andb_true_iff in Mark as[Key Fn].
apply bool_decide_spec in Key,Fn;apply YbGS in As;subst key f args.
destruct K as(len&L&Small);cbn[nibble_args List.map OPT_MMAP eval]in Args;rewrite L in Args.
destruct(FLOOKUP(locals s)(strlit "m"))as[m|],(FLOOKUP(locals s)(strlit "key"))as[k|];try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)], (Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B Ls Sh;subst b ls sh.
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:Ya entry(strlit "klen")len)by(unfold entry,Ya;cbn[locals set_locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbGi entry u len v B Small E)as(ptr&n& -> &Bound).
exists ptr,n;split;[cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Bound].
Qed.
Lemma YbGz {F} (s:state 64 F)tag key val:YbGx tag s ->YbGx(YbGU tag key)(set_var key val s).
Proof.
destruct tag;cbn[YbGU];try exact(fun _=>I).
intros(ptr&n&P&B);destruct(bool_decide _)eqn:K;[exact I|].
exists ptr,n;split;[|exact B];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Ne];[subst key;assert(T:bool_decide(strlit "nk"=strlit "nk")=true)by(apply bool_decide_spec;reflexivity);congruence|exact P].
Qed.
End Qa7m.
Module Qa7n.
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
Import Qa7f QAh QG Qa7l Qa7m.
Local Opaque evaluate.
Lemma YbH0 f ps b sh:FLOOKUP Yi f=Some(ps,(b,sh)) ->check_keys(YbGP f)b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,sh)) ->check_keys(YbGP f)b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_keys_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque Yi.
Lemma YbH1 {F} (s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->check_keys(YbGP f)b=true.
Proof.
intros C(vs&_&Look&_);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[p rt]]|]eqn:D;[|discriminate Look].
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as<- _ _;exact(YbH0 _ _ _ _ D).
Qed.
Lemma YbH2 {F} (start s:state 64 F)tag kind f args b ls sh:code start=Yi ->reached QG.entry_call start(Call kind f args)s ->YbGx tag s ->YbGW tag f args=true ->QJ.entry_call s f args b ls sh ->YbGx(YbGP f)(set_locals ls(dec_clock s)).
Proof.
intros C Site K Ok Args;unfold YbGP;destruct(bool_decide(f=strlit "mpt_set"))eqn:S.
- apply bool_decide_spec in S;subst f;exact(YbGw start s kind args b ls sh C Site Args).
- destruct(bool_decide(f=strlit "_mpt_insert_node"))eqn:I;[|exact Logic.I].
apply bool_decide_spec in I;subst f;unfold YbGW in Ok.
change(match tag with Nibbles=>same_args args Yb2C|_=>false end=true)in Ok.
destruct tag;try discriminate Ok;apply YbGS in Ok;subst args.
destruct K as(ptr&n&P&Size);destruct(Yb2D s ptr n b ls sh P Args(YN _ _ C _ _ Site))as(_&Len&Zero).
exists n;auto.
Qed.
Definition YbH3 {F} p(s:state 64 F):=exists tag,check_keys tag p=true/\YbGx tag s.
Theorem YbH4 {F} (start:state 64 F)p s:code start=Yi ->reached QG.entry_call start p s ->YbH3 p s.
Proof.
intros C R;induction R.
- exists Unknown;split;reflexivity.
- destruct IHR as(tag&Syn&K).
pose proof(YN _ _ C _ _ R)as Code.
destruct H;cbn[check_keys]in Syn;apply andb_true_iff in Syn as[_ Syn].
+exists(YbGU tag x);split;[exact Syn|apply YbGz;exact K].
+exists tag;apply andb_true_iff in Syn;tauto.
+exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+exists tag;destruct(negb _);apply andb_true_iff in Syn;tauto.
+exists(YbGP f);split;[eapply YbH1;eassumption|].
eapply(YbH2 start s tag kind f args body ls rt C R K);[|exact H].
destruct kind as[[dst[[exc[key h]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
+pose proof(YbH1 s f args body ls rt Code H)as Ch.
exists(YbGP f);split;[exact Ch|destruct(YbGP f);try discriminate Syn;exact I].
+exists Unknown;exact(conj Syn I).
+exists Unknown;exact(conj Syn I).
+exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+exists(YbGT tag key f args);destruct(YbGP f);try discriminate Syn;split;[exact Syn|].
exact(YbGy s u tag key f args body ls rt val Code K H H0).
Qed.
Theorem YbH5 {F} (start s:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->YbGx InsertEntry s.
Proof.
intros C Site;destruct(YbH4 start _ s C Site)as(tag&Syn&K).
assert(Sound:forall p,check_keys tag p=true ->YbGV p=true ->match tag with InsertEntry=>true|_=>false end=true).
{ intros p Q Sig;destruct p;cbn[check_keys]in Q;apply andb_true_iff in Q as[Mark _];rewrite Sig in Mark;exact Mark. }
pose proof(Sound _ Syn body_marked)as Mark;destruct tag;try discriminate Mark;exact K.
Qed.
End Qa7n.
Module Qa7o.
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
Import Qa7f.
Import alist.
Definition YbH6(p:prog 64):=match p with|DecCall k _ f[Op asm.Add[Var Local a;Var Local b]]_=>bool_decide(k=strlit "buf") &&bool_decide(f=strlit "alloc") &&bool_decide(a=strlit "hl") &&bool_decide(b=strlit "payload") |_=>false end.
Definition YbH7 k f(args:list(exp 64)):=bool_decide(k=strlit "hl") &&bool_decide(f=strlit "rlp_list_header_len") &&same_args args[Var Local(strlit "payload")].
Fixpoint check_header fresh(p:prog 64):bool:= (if YbH6 p then fresh else true) &&match p with|Seq a b|If _ a b=>check_header false a&&check_header false b|While _ b|Dec _ _ _ b=>check_header false b|DecCall k _ f args b=>check_header(YbH7 k f args)b|Call(Some(_,Some(_,(_,h))))_ _=>check_header false h|_=>true end.
Local Opaque Yi.
End Qa7o.
Module Qa7p.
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
Import Qa7f Q6y.
Import alist.
Local Opaque Yi.
Definition payload_room {F} root(start:state 64 F):=forall s,reached root start YbFZ s ->mapped s ->forall n,Ya s(strlit "payload")n ->w2n n+9<dimword 64.
End Qa7p.
Module Qa7q.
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
Import Qa7f QG.
Import alist.
Import Qa7o.
Local Opaque Yi.
Section HeaderPost.
Context {F:Type}.
Variable post:state 64 F->Prop.
Hypothesis installed:forall(s u:state 64 F)k f args b ls rt val,code s=Yi ->YbH7 k f args=true ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->post(set_var k val(set_locals(locals s)u)).
End HeaderPost.
End Qa7q.
Module Qa7r.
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
Import Qa7f Q6y.
Import alist.
Local Opaque Yi.
Import lemmas.
Lemma YbH8 {F} (s:state 64 F)a b:Ya s(strlit "hl")a ->Ya s(strlit "payload")b ->eval s YbFY=Some(ValWord(a+b)%w).
Proof. intros A B;unfold YbFY;cbn[eval extra.OPT_MMAP];rewrite A,B;change(Some(@ValWord 64(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
End Qa7r.
Module Qa7s.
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
Import Q6y QqX.
Import lemmas.
Definition Y8t:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local YwJ]YbFZ.
End Qa7s.
Module Qa7t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QaC Qms QJ.
Local Opaque evaluate.
Import QjB.
Import Ast.
Import lemmas.
Import QaN.
Import alist.
Import panProps.
Import asm.
Import QaK Qap Qbe QfV QaZ QaY Qms Qoe Qjl.
Definition YrN:=match YhW with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq p _))))=>p|_=>panLang.Skip end.
Definition YbH9:=[strlit "_node_needs_rlp"].
Lemma YbHA {F} p(s t:state 64 F)r:arithmetic_body(YbET YbH9)p=true ->code s=Yi ->evaluate(p,s)=(r,t) ->memory t=memory s.
Proof.
intros Q C E;refine(f_equal fst(YVf _(YbEU YbH9 _)p Q s t r C E));vm_compute;reflexivity.
Qed.
Lemma YbHB {F} (s t:state 64 F):evaluate(While YaDm child_step,s)=(None,t) ->exists i,Ya t(strlit "i")i.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t Fuel E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YaDm)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active.
- destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(Ys8 child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction||discriminate E. }
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
exact(IH(clock mid)ltac:(lia)mid t eq_refl E).
- injection E as<-;unfold YaDm,YaDl,YaDj in G;cbn[local_arg eval extra.OPT_MMAP]in G.
destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]| |]|]eqn:L;try discriminate G;exists i;exact L.
Qed.
Theorem YbHC {F} (s t:state 64 F)top a:code s=Yi ->Ya s(strlit "top")top ->a<>(top+n2w 16)%w ->evaluate(YrN,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Code Top Away E.
destruct(Yb57 _ _ _ _ _ E)as[Ext|Other].
- destruct(Yb57 _ _ _ _ _ Ext)as[Take|Skip];[|rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as<-;reflexivity].
destruct(Ya5 _ _ _ _ Take)as(u&Store&Tail).
lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(YbHA p u t None eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Store)Code)Tail)end.
exact(proj2(proj2(YbT s u _(panLang.Const(n2w 1))_(n2w 1) (Ybj s _ top(n2w 16)Top)eq_refl Store))a Away).
- destruct(Yb57 _ _ _ _ _ Other)as[Take|Skip];[|rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as<-;reflexivity].
destruct(Yd3 _ _ _ _ _ _ Take)as(v&u&Read&Run& ->).
destruct(Ya5 _ _ _ _ Run)as(mid&Loop&Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(While YaDm child_step,entry)=(None,mid))in Loop.
destruct(YbHB entry mid Loop)as(i&Idx).
assert(T:Ya mid(strlit "top")top).
{ unfold Ya;rewrite(Ybg(strlit "top")(While YaDm child_step)eq_refl _ _ _ Loop I).
unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
change(memory u a=memory s a);rewrite(proj2(proj2(YbT mid u _(Var Local(strlit "i"))_ i(Ybj mid _ top(n2w 16)T)Idx Store))a Away).
rewrite(YbHA(While YaDm child_step)entry mid None eq_refl Code Loop);reflexivity.
Qed.
End Qa7t.
Module Qtf.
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
Import QdH Qa7t.
Lemma YbHD:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition YbHE:=match YrN with If _ _ p=>p|_=>panLang.Skip end.
End Qtf.
