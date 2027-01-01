From Candidate Require Import ProofBatch0044 ProofBatch0012 ProofBatch0000 ProofBatch0007 ProofBatch0036 ProofBatch0035 ProofBatch0003 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0026 ProofBatch0028 ProofBatch0039 ProofBatch0005 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0034 ProofBatch0032 ProofBatch0002 ProofBatch0030 ProofBatch0006 ProofBatch0040 ProofBatch0023 ProofBatch0013 ProofBatch0045 ProofBatch0037 ProofBatch0042 ProofBatch0021 ProofBatch0064 ProofBatch0060 ProofBatch0011 ProofBatch0043 ProofBatch0027 ProofBatch0050 ProofBatch0041 ProofBatch0033 ProofBatch0049 ProofBatch0022 ProofBatch0009 ProofBatch0059 ProofBatch0058 ProofBatch0051 ProofBatch0063 ProofBatch0054 ProofBatch0047 ProofBatch0018 ProofBatch0038 ProofBatch0014 ProofBatch0046 ProofBatch0053 ProofBatch0056 ProofBatch0055 ProofBatch0061 ProofBatch0052 ProofBatch0062 ProofBatch0017 ProofBatch0020 ProofBatch0057 ProofBatch0031 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
Module QanP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qbg QaC QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ Qr9 QyY Qaa.
Import Parameters.
Import Qr9 QoR QgX QaC QaK QMY QgM.
Import QaX QAT QaO QbX QAr QZs.
Import alignment.
Import QAT QZs Qam4 Qaf Qa7 QZH QgM Qame QyY QAr Qr9 Qam6 Qam5 Qam7 Qam8 QamA QaK QaC QgX QaZ QU.
Import SourceSemantics.
Import Qamh QaZ QaC Qbg Qd0 QaK Qaa QaO QU QanO QT1 Qbe Qame Qa7O QMY Qa7T Qnm QgM QR5 QmU.
  Inductive dl_frame:=DExt(seg sl:word 64) |DBranch(idx:N).
Fixpoint dl_stack(m:YxU)(top:word 64)(fs:list(word 64*dl_frame)):Prop:=match fs with|[]=>top=n2w 0|(n,f)::rest=>top<>n2w 0/\scratchStart<=w2n top/\w2n top+40<=scratchEnd/\m(top+n2w 8)%w=panSem.Word n/\ (match f with|DExt seg sl=>m(top+n2w 16)%w=panSem.Word(n2w 2) /\m(top+n2w 24)%w=panSem.Word seg/\m(top+n2w 32)%w=panSem.Word sl|DBranch i=>m(top+n2w 16)%w=panSem.Word(n2w 3) /\m(top+n2w 32)%w=panSem.Word(n2w i) /\i<16 end) /\ exists prev,m top=panSem.Word prev/\dl_stack m prev rest end.
Fixpoint dl_ok {F}(s:state 64 F)(hp hp0:word 64)(live:word 64->Prop)kinds lo(fs:list(word 64*dl_frame)):Prop:=match fs with|[]=>True|(n,f)::rest=>live n/\n<>n2w 0/\w2n n+8<=w2n hp0/\ (match f with DExt seg sl=>kinds n=extension_block/\YrH s(w2n hp)lo live kinds seg sl|DBranch _=>kinds n=branch_block end) /\ (match rest with[]=>True|(n',_)::_=>n'<>n end) /\dl_ok s hp hp0 live kinds lo rest end.
Definition YdpF(fs:list(word 64*dl_frame))(res:word 64):=match fs with[]=>True|(n,_)::_=>res<>n end.
Lemma YdpG(m m':YxU)top fs:(forall a,scratchStart<=w2n a ->m' a=m a) ->dl_stack m top fs ->dl_stack m' top fs.
Proof.
intros Keep;revert top;induction fs as[|(n,f)rest IH];intros top S;[exact S|].
destruct S as(Nz&Lo&Hi&N8&Fr&prev&Pv&R).
assert(Off:forall o,o<40 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(K:forall o,o<40 ->m'(top+n2w o)%w=m(top+n2w o)%w)by(intros o O;apply Keep;rewrite Off by exact O;lia).
split;[exact Nz|split;[exact Lo|split;[exact Hi|split;[rewrite K by lia;exact N8|split]]]].
- destruct f;rewrite !K by lia;exact Fr.
- exists prev;split;[rewrite Keep by lia;exact Pv|exact(IH prev R)].
Qed.
Lemma YdpH {F}(s t:state 64 F)h hp out sec live kinds lo hp' more ks hp0 fs:Ydoh s t h hp out sec live kinds lo hp' more ks ->dl_ok s hp hp0 live kinds lo fs ->dl_ok t hp' hp0 more ks lo fs.
Proof.
intros(_&_&_&_&Same&Ks&_);induction fs as[|(n,f)rest IH];intros D;[exact Logic.I|].
destruct D as(In&Nz&Lo&Fk&Adj&R);destruct(Same n In)as(Mn&Kn).
split;[exact Mn|split;[exact Nz|split;[exact Lo|split;[|split;[exact Adj|exact(IH R)]]]]].
destruct f as[seg sl|i];[rewrite Kn;exact(conj(proj1 Fk)(Ks _ _(proj2 Fk)))|rewrite Kn;exact Fk].
Qed.
Lemma YdpI {F}(s:state 64 F)e c w:eval s(Cmp asm.Equal e(panLang.Const c))=Some(ValWord w) ->exists v,eval s e=Some(ValWord v) /\w=(if bool_decide(v=c)then n2w 1 else n2w 0).
Proof.
intros E;cbn[eval]in E;destruct(eval s e)as[[[v]| |]|];cbn in E;try discriminate E.
injection E as<-;exists v;split;[reflexivity|reflexivity].
Qed.
  Theorem YdpJ {F}(start s1 s2:state 64 F)h hp out sec live kinds lo top n seg sl res:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YbA1 s1 ->YnO s1 h hp out sec live kinds ->YhG s1(w2n hp)lo live kinds ->YUF lo<=w2n hp ->w2n hp<=w2n Yy ->live n ->kinds n=extension_block ->YrH s1(w2n hp)lo live kinds seg sl ->YfX live res ->res<>n ->Ya s1(strlit "fnode")n ->Ya s1 YbB top ->Ya s1(strlit "res")res ->memory s1(top+n2w 24)%w=panSem.Word seg ->memory s1(top+n2w 32)%w=panSem.Word sl ->evaluate(YbA1,s1)=(None,s2) ->exists r hp' more ks,Ydoh s1 s2 h hp out sec live kinds lo hp' more ks/\YfX more r/\(r=n2w 0 \/r=n \/w2n hp<=w2n r) /\ Ya s2(strlit "res")r/\(forall k w,k<>strlit "res" ->Ya s1 k w ->Ya s2 k w).
Proof.
intros M B At Pool Paths Lo Lim In Kn Ks Lr Ne Fn Tp Rs M24 M32 Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
unfold YbA1,Yb9y in Run,At.
destruct(YqI _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s1))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact Run]]]. }
unfold YbA0 in Args;cbn[extra.OPT_MMAP]in Args.
assert(EF:eval s1(named "fnode")=Some(ValWord n))by exact Fn.
assert(ER:eval s1(named "res")=Some(ValWord res))by exact Rs.
rewrite EF,ER in Args.
destruct(eval s1(panLang.Load One(increment YbB(n2w 24))))as[v24|]eqn:E24;[|discriminate Args].
destruct(eval s1 saved_slot)as[v32|]eqn:E32;[|discriminate Args].
cbv beta iota in Args;injection Args as<-.
unfold increment in E24;destruct(Y5J s1 YbB top 24 v24 Tp E24)as(w24& -> &W24);rewrite M24 in W24;injection W24 as<-.
unfold saved_slot,increment in E32;destruct(Y5J s1 YbB top 32 v32 Tp E32)as(w32& -> &W32);rewrite M32 in W32;injection W32 as<-.
assert(D:FLOOKUP Yi(strlit "_delete_ext_finish")=Some([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(Yh guestFn__delete_ext_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "node")n/\Ya callee(strlit "seg")seg/\Ya callee(strlit "sl")sl/\Ya callee(strlit "nc")res).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1&H2&H3&H4).
destruct(Ydor start callee z h hp out sec live kinds lo n seg sl res v M B Visit Pool Paths Lo In Kn Lr Ne Ks H1 H2 H3 H4 Lim Call)as(r& -> & (hp' &more&ks&Step&Lc) &Rr).
exists r,hp',more,ks;split;[exact Step|split;[exact Lc|split;[exact Rr|split;[apply YaS|]]]].
intros k w X W;apply Yat;[congruence|exact W].
Qed.
  Theorem YdpK {F}(start s1 s2:state 64 F)h hp out sec live kinds lo top n i res:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb9z s1 ->YnO s1 h hp out sec live kinds ->YhG s1(w2n hp)lo live kinds ->YUF lo<=w2n hp ->w2n hp<=w2n Yy ->live n ->kinds n=branch_block ->i<16 ->YfX live res ->res<>n ->Ya s1(strlit "fnode")n ->Ya s1 YbB top ->Ya s1(strlit "res")res ->memory s1(top+n2w 32)%w=panSem.Word(n2w i) ->evaluate(Yb9z,s1)=(None,s2) ->exists r hp' more ks,Ydoh s1 s2 h hp out sec live kinds lo hp' more ks/\YfX more r/\(r=n \/w2n hp<=w2n r) /\ Ya s2(strlit "res")r/\(forall k w,k<>strlit "res" ->Ya s1 k w ->Ya s2 k w).
Proof.
intros M B At Pool Paths Lo Lim In Kn I Lr Ne Fn Tp Rs M32 Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
unfold Yb9z in Run,At.
destruct(Ya5 _ _ _ _ Run)as(s3&St&Col).
assert(ES:eval s1 saved_slot=Some(ValWord(n2w i))).
{ destruct(eval s1 saved_slot)as[sv|]eqn:E0.
- unfold saved_slot,increment in E0;destruct(Y5J s1 YbB top 32 sv Tp E0)as(w& -> &W);rewrite M32 in W;injection W as ->;reflexivity.
- exfalso;assert(EA:eval s1 Yb9v=None).
{ unfold Yb9v;cbn[eval extra.OPT_MMAP];rewrite Fn,E0;reflexivity. }
unfold Yb9w in St;rewrite evaluate_eqn in St;cbn[evaluate_body]in St;rewrite EA in St;discriminate St. }
pose proof(Ydly s1(strlit "fnode")saved_slot n i Fn ES)as A0.
destruct(YbT s1 s3 Yb9v(Var Local(strlit "res"))(slot_address n i)res A0 Rs St)as(_&Cell&Away).
destruct(Ybr _ _ _ _ St)as(Loc&Gl).
destruct(evaluate_invariants _ _ _ _ St)as(D3&_&B3&_).
assert(MemT:forall a,memory s3 a=if decide(a=slot_address n i)then panSem.Word res else memory s1 a).
{ intros a;destruct(decide _)as[->|Na];[exact Cell|exact(Away a Na)]. }
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[Yc6]in NF.
assert(Os:w2n(slot_address n i)=w2n n+(32+i*8))by(unfold slot_address;apply Yq;lia).
assert(Chg:forall a,memory s3 a<>memory s1 a ->YxJ live kinds a).
{ intros a X;rewrite MemT in X;destruct(decide _)as[->|_];[|contradiction].
exists n;split;[exact In|rewrite Kn,Os;cbn[Yc6];lia]. }
assert(Step1:Ydoh s1 s3 h hp out sec live kinds lo hp live kinds).
{ split;[|split;[|split;[lia|split;[intros q Q;now left|split;[intros q Q;auto|split;[|split;[|split;[exact D3|split;[exact B3|exact Lim]]]]]]]]].
- apply(YdkN s1 s3 h hp out sec live kinds Pool Gl).
+exact(YdkI h hp kinds live n i res(memory s1)(memory s3)Blocks In Kn I Lr Ne Mem MemT).
+apply Away;unfold slot_address;intro E0;apply(YdkB h hp n kinds live(32+i*8)Blocks In(Ap n In)Room);[rewrite Kn;cbn[Yc6];lia|exact E0].
- apply(Ydki s1 s3 hp n lo live kinds[32+i*8]Blocks In);[|exact D3|exact B3| |exact Paths].
+intros o[<-|[]];rewrite Kn;split;[cbn[Yc6];lia|intros[E0|E0];discriminate E0].
+intros a Ch;rewrite MemT in Ch;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction].
- intros k0 l0 S0;exact(YdkY s1 s3(w2n hp)lo live kinds k0 l0 HpL D3 B3(fun a X=>or_introl(Chg a X))S0).
- constructor;[intros a A;apply Away;intro E0;subst a;lia|].
intros a _ Clear;destruct(decide(memory s3 a=memory s1 a))as[Yes|No];[exact Yes|exact(False_rect _(Clear(Chg a No)))]. }
pose proof Step1 as(P3&Q3&_).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ St))as AtC.
unfold Yb9y in Col,AtC.
destruct(YqI _ _ _ _ _ Col)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s3))).
{ eapply reached_child;[exact AtC|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact Col]]]. }
assert(Fn3:Ya s3(strlit "fnode")n)by(unfold Ya;rewrite Loc;exact Fn).
cbn[extra.OPT_MMAP eval named]in Args;rewrite Fn3 in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(C3:code s3=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ St);exact C).
unfold lookup_code in Look;rewrite C3,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(H1:Ya callee(strlit "node")n).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(YdpE start callee z h hp out sec live kinds lo n v M B Visit P3 Q3 Lo In Kn H1 Lim Call)as(r& -> & (hp' &more&ks&Step2&Lc) &Rr).
exists r,hp',more,ks;split;[exact(Ydoj s1 s3 _ h hp out sec live kinds lo hp live kinds hp' more ks Step1 Step2)|].
split;[exact Lc|split;[exact Rr|split;[apply YaS|]]].
intros k w X W;apply Yat;[congruence|unfold Ya in*;cbn[set_locals locals];rewrite Loc;exact W].
Qed.
Lemma YdpL {F}(s:state 64 F)k w:Ya s k w ->eval s(Cmp asm.NotEqual(Var Local k)(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(w=n2w 0)then n2w 0 else n2w 1)).
Proof. intros H;cbn[eval];rewrite H;cbn;destruct(bool_decide(w=n2w 0));reflexivity. Qed.
  Theorem YdpM {F}(start s t:state 64 F)h hp out sec live kinds lo hp0 top fs res:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YoJ s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YUF lo<=w2n hp ->w2n hp0<=w2n hp ->w2n hp<=w2n Yy ->Ya s YbB top ->Ya s(strlit "res")res ->dl_stack(memory s)top fs ->top<>n2w 0 ->dl_ok s hp hp0 live kinds lo fs ->YfX live res ->YdpF fs res ->evaluate(YoJ,s)=(None,t) ->exists hp' more ks top' fs' res',Ydoh s t h hp out sec live kinds lo hp' more ks/\Ya t YbB top' /\Ya t(strlit "res")res' /\ dl_stack(memory t)top' fs' /\dl_ok t hp' hp0 more ks lo fs' /\YfX more res' /\YdpF fs' res' /\(length fs'<length fs)%nat/\ (forall k w,k<>YbB ->k<>strlit "res" ->k<>strlit "fnode" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool Paths Lo H0 Lim Tp Rs St Nz Ok Lr Tr Run.
destruct fs as[|(n,f)rest];[cbn in St;contradiction|].
destruct St as(_&SLo&SHi&N8&Fr&prev&Pv&Rest).
destruct Ok as(In&Nn&NLo&Fk&Adj&OkR).
cbn in Tr.
assert(HLs:w2n Yy=scratchStart)by(vm_compute;reflexivity).
rewrite Yb8s in Run,At.
destruct(Yd3 _ _ _ _ _ _ Run)as(vf&u&Ef&Body& ->).
unfold Yb8r,increment in Ef;destruct(Y5J s YbB top 8 vf Tp Ef)as(w8& -> &W8);rewrite N8 in W8;injection W8 as<-.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ef eq_refl))as At1.
set(s1:=set_var(strlit "fnode")(ValWord n)s)in*.
assert(W1:forall k0 w0,k0<>strlit "fnode" ->Ya s k0 w0 ->Ya s1 k0 w0)by(intros k0 w0 X W;unfold s1;apply Yat;[congruence|exact W]).
assert(Fn1:Ya s1(strlit "fnode")n)by apply YaS.
assert(Tp1:Ya s1 YbB top)by(apply W1;[discriminate|exact Tp]).
assert(Rs1:Ya s1(strlit "res")res)by(apply W1;[discriminate|exact Rs]).
destruct(Ya5 _ _ _ _ Body)as(s2&Fin&Pop).
pose proof(reached_child _ _ _ _ _ _ At1(seq_left_run _ _ _))as AtF.
rewrite unwind_branches in Fin,AtF.
destruct(eval s1 YbA2)as[[[gw]| |]|]eqn:G;try(rewrite(evaluate_eqn(If _ _ _))in Fin;cbn[evaluate_body]in Fin;rewrite G in Fin;discriminate Fin).
destruct(YdpI s1 _ _ _ G)as(v16&E16& ->).
destruct(Y5J s1 YbB top 16(ValWord v16)Tp1 E16)as(w16&Ew&W16);injection Ew as<-.
  assert(Post:exists r hp' more ks,Ydoh s1 s2 h hp out sec live kinds lo hp' more ks/\YfX more r/\(r=n2w 0 \/r=n \/w2n hp<=w2n r) /\ Ya s2(strlit "res")r/\(forall k w,k<>strlit "res" ->Ya s1 k w ->Ya s2 k w)).
{ destruct f as[seg sl|i].
- destruct Fr as(T16&T24&T32);change(memory s1)with(memory s)in W16;rewrite T16 in W16;injection W16 as<-.
destruct Fk as(Ke&Ks).
assert(G1:eval s1 YbA2=Some(ValWord(n2w 1)))by(rewrite G;vm_compute;reflexivity).
rewrite Yrw in Fin by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtF(branch_run _ _ _ s1 _ G1))as AtE;cbn in AtE.
exact(YdpJ start s1 s2 h hp out sec live kinds lo top n seg sl res M B AtE Pool Paths Lo Lim In Ke Ks Lr Tr Fn1 Tp1 Rs1 T24 T32 Fin).
- destruct Fr as(T16&T32&I);change(memory s1)with(memory s)in W16;rewrite T16 in W16;injection W16 as<-.
assert(G0:eval s1 YbA2=Some(ValWord(n2w 0)))by(rewrite G;vm_compute;reflexivity).
rewrite Ynk in Fin by exact G0.
pose proof(reached_child _ _ _ _ _ _ AtF(branch_run _ _ _ s1 _ G0))as AtBr;cbn in AtBr.
destruct(YdpK start s1 s2 h hp out sec live kinds lo top n i res M B AtBr Pool Paths Lo Lim In Fk I Lr Tr Fn1 Tp1 Rs1 T32 Fin)as(r&hp' &more&ks&Step&Lc&Rr&R2&K2).
exists r,hp',more,ks;split;[exact Step|split;[exact Lc|split;[destruct Rr as[E|E];[right;left;exact E|right;right;exact E]|split;[exact R2|exact K2]]]]. }
destruct Post as(r&hp' &more&ks&Step&Lc&Rr&R2&K2).
pose proof Step as(P2&Q2&G' &_&Same&_&Above&_&_&Lim').
  assert(Tp2:Ya s2 YbB top)by(apply K2;[discriminate|exact Tp1]).
unfold Yb8q in Pop.
destruct(QaFk.assigned_value _ _ _ _ Pop)as(vp&Ep& ->).
unfold increment in Ep;destruct(Y5J s2 YbB top 0 vp Tp2 Ep)as(w0& -> &W0).
rewrite(proj1 WORD_ADD_0)in W0.
assert(Keep:forall a,scratchStart<=w2n a ->memory s2 a=memory s a)by(intros a A;rewrite(deletion_above Above a)by lia;reflexivity).
rewrite Keep in W0 by lia;rewrite Pv in W0;injection W0 as<-.
exists hp',more,ks,prev,rest,r.
split;[exact Step|].
split;[apply YcJ;[discriminate|apply YaS]|].
split;[apply YcJ;[discriminate|apply Yat;[discriminate|exact R2]]|].
split;[exact(YdpG(memory s)(memory s2)prev rest Keep Rest)|].
split.
{ pose proof(YdpH s s1 h hp out sec live kinds lo hp live kinds hp0 rest(Ydol s s1 h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)OkR)as O1.
pose proof(YdpH s1 s2 h hp out sec live kinds lo hp' more ks hp0 rest Step O1)as O2.
exact(YdpH s2(YcX s(set_var YbB(ValWord prev)s2)(strlit "fnode"))h hp' out sec more ks lo hp' more ks hp0 rest(Ydol s2 _ h hp' out sec more ks lo eq_refl eq_refl eq_refl eq_refl P2 Q2 Lim')O2). }
split;[exact Lc|split;[|split;[cbn;lia|]]].
- destruct rest as[|(n',f')rest'];[exact Logic.I|cbn].
destruct OkR as(_&Nn' &Lo' &_).
intro E0;subst r;destruct Rr as[Z|[Z|Z]];[exact(Nn' Z)|exact(Adj Z)|lia].
- intros k w X1 X2 X3 W;apply YcJ;[congruence|apply Yat;[congruence|apply K2;[exact X2|apply W1;[exact X3|exact W]]]].
Qed.
  Theorem YdpN {F}(start:state 64 F)h out sec lo hp0:mapped start ->base_addr start=n2w sourceBase ->forall s t hp live kinds top fs res,reached QG.entry_call start(While Yig YoJ)s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YUF lo<=w2n hp ->w2n hp0<=w2n hp ->w2n hp<=w2n Yy ->Ya s YbB top ->Ya s(strlit "res")res ->dl_stack(memory s)top fs ->dl_ok s hp hp0 live kinds lo fs ->YfX live res ->YdpF fs res ->evaluate(While Yig YoJ,s)=(None,t) ->exists hp' more ks r,Ydoh s t h hp out sec live kinds lo hp' more ks/\Ya t(strlit "res")r/\YfX more r/\ (forall k w,k<>YbB ->k<>strlit "res" ->k<>strlit "fnode" ->Ya s k w ->Ya t k w).
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds top fs res At Pool Paths Lo H0 Lim Tp Rs St Ok Lr Tr E.
pose proof(YdpL s _ _ Tp)as G.
destruct(bool_decide(top=n2w 0))eqn:Z.
-   rewrite evaluate_eqn in E;cbn[evaluate_body]in E;change(eval s Yig)with(eval s(Cmp asm.NotEqual(Var Local YbB)(panLang.Const(n2w 0))))in E.
rewrite G in E;injection E as<-.
exists hp,live,kinds,res;split;[exact(Ydol s s h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)|].
split;[exact Rs|split;[exact Lr|intros k w _ _ _ W;exact W]].
- assert(Nz:top<>n2w 0)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
assert(G1:eval s Yig=Some(ValWord(n2w 1)))by exact G.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G1 in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(YoJ,dec_clock s))as[[o|]u]eqn:Row.
+assert(Q:ordinary_with_bytes YoJ=true)by(vm_compute;reflexivity).
pose proof(YfU YoJ Q _ _ _ Row)as Qo;destruct o;try contradiction;discriminate E.
+assert(Site:reached QG.entry_call start YoJ(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G1|discriminate|exact C]]).
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
destruct(YdpM start(dec_clock s)u h hp out sec live kinds lo hp0 top fs res M B Site Pool Paths Lo H0 Lim Tp Rs St Nz(YdpH s(dec_clock s)h hp out sec live kinds lo hp live kinds hp0 fs(Ydol s(dec_clock s)h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)Ok)Lr Tr Row)as(hp1&m1&k1&top1&fs1&res1&Step1&Tp1&Rs1&St1&Ok1&Lr1&Tr1&_&K1).
pose proof Step1 as(P1&Q1&G1' &_&_&_&_&_&_&Lim1).
assert(Next:reached QG.entry_call start(While Yig YoJ)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G1|discriminate|exact C|exact Row|auto]]).
destruct(IH(clock u)ltac:(lia)u eq_refl t hp1 m1 k1 top1 fs1 res1 Next P1 Q1 ltac:(lia)ltac:(lia)Lim1 Tp1 Rs1 St1 Ok1 Lr1 Tr1 E)as(hp2&m2&k2&r&Step2&R2&L2&K2).
exists hp2,m2,k2,r;split;[exact(Ydoj s u t h hp out sec live kinds lo hp1 m1 k1 hp2 m2 k2 Step1 Step2)|].
split;[exact R2|split;[exact L2|intros k w X1 X2 X3 W;exact(K2 k w X1 X2 X3(K1 k w X1 X2 X3 W))]].
Qed.
End QanP.
Module QanQ.
Import Qb6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qbg QaC QQ QgS.
Import lemmas.
Import Qlv QLZ Qs0 Qd0 QoR Qjb.
Import Parameters.
Import QoR Qlv QaQ Qr9 QyY Qaa.
Import Parameters.
Import Qr9 QyC QoR QgX QaC QgS QI2 QOv Qmh QaK QgM.
Import QaX QAT Qlv QaO QbX QyC QAr QZs Qa6G Qaj.
Import alignment.
Import QAT QZs Qam4 Qaf Qgh Qa7 Qae QZH QI2 QgM Qame Qsr QyY QAr QaSw Qr9 Qam6 Qam5 Qam7 Qam8 QamA QaK QaC QgX Qamf Qamd Qamb Qmh QEV QaZ Qa6G Qs0 QU Qalh QaA QOv.
Import SourceSemantics.
Import Qamh QaZ QaC Qbg QaSw Qd0 QaK Qaa Qa1 QaA QaO QU QanO QT1 Qbe Qame Qnm QgM QR5 QanP QgS QLZ Qlv QyC Qa7.
Definition YdpO:prog 64:=Seq(Assign Local YbB(lv "fr"))(Seq(Assign Local(strlit "node")(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 48)]))) (Seq(Assign Local(strlit "level")(Op asm.Add[lv "level";lv "sl"]))(Assign Local(strlit "go")(panLang.Const(n2w 1))))).
Definition YdpP:prog 64:=Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 0)])(lv "top")) (Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 8)])(lv "node"))(Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 16)])(panLang.Const(n2w 2))) (Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 24)])(lv "seg"))(Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 32)])(lv "sl"))YdpO)))).
Lemma YdpQ:Yb8t(strlit "fr")=YdpP.
Proof. vm_compute;reflexivity. Qed.
Definition YdpR:prog 64:=Seq(Assign Local YbB(lv "fr2"))(Seq(Assign Local(strlit "node")(panLang.Load One(slot_expr(strlit "node")(lv "idx")))) (Seq(Assign Local(strlit "level")(Op asm.Add[lv "level";panLang.Const(n2w 1)]))(Assign Local(strlit "go")(panLang.Const(n2w 1))))).
Definition YdpS:prog 64:=Seq(panLang.Store(Op asm.Add[lv "fr2";panLang.Const(n2w 0)])(lv "top")) (Seq(panLang.Store(Op asm.Add[lv "fr2";panLang.Const(n2w 8)])(lv "node"))(Seq(panLang.Store(Op asm.Add[lv "fr2";panLang.Const(n2w 16)])(panLang.Const(n2w 3))) (Seq(panLang.Store(Op asm.Add[lv "fr2";panLang.Const(n2w 32)])(lv "idx"))YdpR))).
Lemma YdpT:Yb8t(strlit "fr2")=YdpS.
Proof. vm_compute;reflexivity. Qed.
Import QkU.
  Theorem YdpU {F}(s t:state 64 F)sp fp qs node seg sl level:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->Ya s YbB(YAV qs) ->deletion_stack(memory s)(w2n sp)qs ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "level")level ->w2n node+56<=w2n fp ->evaluate(YuC true,s)=(None,t) ->exists q child,Ya t YbB q/\globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\w2n fp<=w2n q/\w2n q+40<=w2n sp/\ deletion_stack(memory t)(w2n q)(q::qs) /\ (forall a,(forall o,o<40 ->a<>(q+n2w o)%w) ->memory t a=memory s a) /\ memory t(q+n2w 8)%w=panSem.Word node/\memory t(q+n2w 16)%w=panSem.Word(n2w 2) /\memory t(q+n2w 24)%w=panSem.Word seg/\memory t(q+n2w 32)%w=panSem.Word sl/\ memory s(node+n2w 48)%w=panSem.Word child/\Ya t(strlit "node")child/\Ya t(strlit "level")(level+sl)%w/\Ya t(strlit "go")(n2w 1) /\ (forall k w,k<>YbB ->k<>strlit "node" ->k<>strlit "level" ->k<>strlit "go" ->Ya s k w ->Ya t k w) /\ memaddrs t=memaddrs s/\be t=be s.
Proof.
intros C Sp Fp Range Top Stack Nd Sg Sl Lv Below E.
destruct(Yb98 true s t sp fp qs C Sp Fp Range Top Stack(conj(ex_intro _ node Nd)(ex_intro _ seg(ex_intro _ sl(conj Sg Sl))))E)as(q&Tq&Gt&Fq&Room&DS&High).
destruct(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_).
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &L&Alloc&Fill& ->).
unfold lookup_code in L;rewrite C,YAx in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YzG(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room' & -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
set(q':=Yp9(n2w 40)sp)in*.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fr:Ya entry(strlit "fr")q')by(unfold entry;cbn[Yb96];apply YaS).
assert(We:forall k w,k<>strlit "fr" ->Ya s k w ->Ya entry k w)by(intros k w X W;unfold entry;apply Yat;[cbn[Yb96];congruence|exact W]).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
assert(Rq:w2n q'+40<=w2n sp).
{ specialize(Room'(proj2 Range));change(w2n q'+40<=w2n sp)in Room';exact Room'. }
pose proof(w2n_lt sp)as SpL.
assert(Off:forall o,o<40 ->w2n(q'+n2w o)%w=w2n q'+o)by(intros o O;apply Yq;lia).
assert(Nq:forall o r,o<40 ->r<40 ->o<>r ->(q'+n2w o)%w<>(q'+n2w r)%w)by(intros o r O R Dq E0;apply(f_equal w2n)in E0;rewrite !Off in E0 by assumption;lia).
cbn[Yb96]in Fill;rewrite YdpQ in Fill;unfold YdpP in Fill.
destruct(Ya5 _ _ _ _ Fill)as(m1&S1&F1).
destruct(Ya5 _ _ _ _ F1)as(m2&S2&F2).
destruct(Ya5 _ _ _ _ F2)as(m3&S3&F3).
destruct(Ya5 _ _ _ _ F3)as(m4&S4&F4).
destruct(Ya5 _ _ _ _ F4)as(m5&S5&Tl).
destruct(Ybr _ _ _ _ S1)as(L1&G1).
destruct(Ybr _ _ _ _ S2)as(L2&G2).
destruct(Ybr _ _ _ _ S3)as(L3&G3).
destruct(Ybr _ _ _ _ S4)as(L4&G4).
destruct(Ybr _ _ _ _ S5)as(L5&G5).
assert(H1:forall k w,Ya entry k w ->Ya m1 k w)by(intros k w X;unfold Ya in*;rewrite L1;exact X).
assert(H2:forall k w,Ya entry k w ->Ya m2 k w)by(intros k w X;unfold Ya in*;rewrite L2,L1;exact X).
assert(H3:forall k w,Ya entry k w ->Ya m3 k w)by(intros k w X;unfold Ya in*;rewrite L3,L2,L1;exact X).
assert(H4:forall k w,Ya entry k w ->Ya m4 k w)by(intros k w X;unfold Ya in*;rewrite L4,L3,L2,L1;exact X).
assert(H5:forall k w,Ya entry k w ->Ya m5 k w)by(intros k w X;unfold Ya in*;rewrite L5,L4,L3,L2,L1;exact X).
assert(Te:Ya entry YbB(YAV qs))by(apply We;[discriminate|exact Top]).
assert(Ne:Ya entry(strlit "node")node)by(apply We;[discriminate|exact Nd]).
assert(Se:Ya entry(strlit "seg")seg)by(apply We;[discriminate|exact Sg]).
assert(Le:Ya entry(strlit "sl")sl)by(apply We;[discriminate|exact Sl]).
assert(Ve:Ya entry(strlit "level")level)by(apply We;[discriminate|exact Lv]).
destruct(YbT entry m1 _(lv "top")(q'+n2w 0)%w(YAV qs)(Ybj _ _ _(n2w 0)Fr)Te S1)as(_&C1&W1).
destruct(YbT m1 m2 _(lv "node")(q'+n2w 8)%w node(Ybj _ _ _(n2w 8)(H1 _ _ Fr))(H1 _ _ Ne)S2)as(_&C2&W2).
destruct(YbT m2 m3 _(panLang.Const(n2w 2))(q'+n2w 16)%w(n2w 2)(Ybj _ _ _(n2w 16)(H2 _ _ Fr))eq_refl S3)as(_&C3&W3).
destruct(YbT m3 m4 _(lv "seg")(q'+n2w 24)%w seg(Ybj _ _ _(n2w 24)(H3 _ _ Fr))(H3 _ _ Se)S4)as(_&C4&W4).
destruct(YbT m4 m5 _(lv "sl")(q'+n2w 32)%w sl(Ybj _ _ _(n2w 32)(H4 _ _ Fr))(H4 _ _ Le)S5)as(_&C5&W5).
assert(Frame:forall a,(forall o,o<40 ->a<>(q'+n2w o)%w) ->memory m5 a=memory s a).
{ intros a X;rewrite W5,W4,W3,W2,W1 by(apply X;lia);change(memory z a=memory s a);rewrite Mem;reflexivity. }
destruct(evaluate_invariants _ _ _ _ S1)as(D1&_&B1&_).
unfold YdpO in Tl.
destruct(Ya5 _ _ _ _ Tl)as(m6&T1&Tl2).
rewrite(YMR _ _ _ _ _(H5 _ _ Fr)T1)in Tl2.
destruct(Ya5 _ _ _ _ Tl2)as(m7&T2&Tl3).
destruct(QaFk.assigned_value _ _ _ _ T2)as(v7&E7& ->).
assert(N6:Ya(set_var YbB(ValWord q')m5)(strlit "node")node)by(apply Yat;[discriminate|exact(H5 _ _ Ne)]).
destruct(Y5J _(strlit "node")node 48 v7 N6 E7)as(child& -> &M48).
assert(K48:memory s(node+n2w 48)%w=panSem.Word child).
{ change(memory m5(node+n2w 48)%w=panSem.Word child)in M48;rewrite Frame in M48;[exact M48|].
pose proof(w2n_lt fp);intros o O E0;apply(f_equal w2n)in E0;rewrite Off in E0 by exact O;rewrite Yq in E0 by lia;lia. }
destruct(Ya5 _ _ _ _ Tl3)as(m8&T3&T4).
destruct(QaFk.assigned_value _ _ _ _ T3)as(v8&E8& ->).
assert(V7:Ya(set_var(strlit "node")(ValWord child)(set_var YbB(ValWord q')m5))(strlit "level")level)by(apply Yat;[discriminate|apply Yat;[discriminate|exact(H5 _ _ Ve)]]).
destruct(Ydom _ _ _ _ _ V7 E8)as(wsl&Esl& ->).
assert(Sl7:Ya(set_var(strlit "node")(ValWord child)(set_var YbB(ValWord q')m5))(strlit "sl")sl)by(apply Yat;[discriminate|apply Yat;[discriminate|exact(H5 _ _ Le)]]).
unfold Ya in Sl7;cbn[eval lv]in Esl;rewrite Sl7 in Esl;injection Esl as<-.
destruct(QaFk.assigned_value _ _ _ _ T4)as(v9&E9& ->);cbn in E9;injection E9 as<-.
assert(Qe:q=q').
{ lazymatch type of Tq with Ya ?st _ _=>assert(Tq':Ya st YbB q')end.
{ apply YcJ;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]]]. }
unfold Ya in Tq,Tq';rewrite Tq' in Tq;injection Tq as ->;reflexivity. }
subst q.
exists q',child;split;[exact Tq|split;[exact Gt|split;[exact Fq|split;[exact Room|split;[exact DS|]]]]].
split;[intros a X;change(memory m5 a=memory s a);exact(Frame a X)|].
split;[change(memory m5(q'+n2w 8)%w=panSem.Word node);rewrite W5,W4,W3 by(apply Nq;lia);exact C2|].
split;[change(memory m5(q'+n2w 16)%w=panSem.Word(n2w 2));rewrite W5,W4 by(apply Nq;lia);exact C3|].
split;[change(memory m5(q'+n2w 24)%w=panSem.Word seg);rewrite W5 by(apply Nq;lia);exact C4|].
split;[exact C5|split;[exact K48|]].
split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]]|].
split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply YaS]]|].
split;[apply YcJ;[discriminate|apply YaS]|].
split;[|split;[exact Dt|exact Bt]].
intros k w X1 X2 X3 X4 W.
destruct(decide(k=strlit "fr"))as[->|Xf].
- unfold Ya in*;cbn[YcX set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[_|Nn];[exact W|contradiction].
- apply YcJ;[cbn[Yb96];congruence|].
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|]]]].
exact(H5 _ _(We k w Xf W)).
Qed.
  Theorem YdpV {F}(s t:state 64 F)sp fp qs node i level:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->Ya s YbB(YAV qs) ->deletion_stack(memory s)(w2n sp)qs ->Ya s(strlit "node")node ->Ya s(strlit "idx")(n2w i) ->i<16 ->Ya s(strlit "level")level ->w2n node+176<=w2n fp ->evaluate(YuC false,s)=(None,t) ->exists q child,Ya t YbB q/\globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\w2n fp<=w2n q/\w2n q+40<=w2n sp/\ deletion_stack(memory t)(w2n q)(q::qs) /\ (forall a,(forall o,o<40 ->a<>(q+n2w o)%w) ->memory t a=memory s a) /\ memory t(q+n2w 8)%w=panSem.Word node/\memory t(q+n2w 16)%w=panSem.Word(n2w 3) /\memory t(q+n2w 32)%w=panSem.Word(n2w i) /\ memory s(slot_address node i)=panSem.Word child/\Ya t(strlit "node")child/\Ya t(strlit "level")(level+n2w 1)%w/\Ya t(strlit "go")(n2w 1) /\ (forall k w,k<>YbB ->k<>strlit "node" ->k<>strlit "level" ->k<>strlit "go" ->Ya s k w ->Ya t k w) /\ memaddrs t=memaddrs s/\be t=be s.
Proof.
intros C Sp Fp Range Top Stack Nd Ix I Lv Below E.
destruct(Yb98 false s t sp fp qs C Sp Fp Range Top Stack(conj(ex_intro _ node Nd)(ex_intro _(n2w i)Ix))E)as(q&Tq&Gt&Fq&Room&DS&High).
destruct(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_).
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &L&Alloc&Fill& ->).
unfold lookup_code in L;rewrite C,YAx in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YzG(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room' & -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
set(q':=Yp9(n2w 40)sp)in*.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fr:Ya entry(strlit "fr2")q')by(unfold entry;cbn[Yb96];apply YaS).
assert(We:forall k w,k<>strlit "fr2" ->Ya s k w ->Ya entry k w)by(intros k w X W;unfold entry;apply Yat;[cbn[Yb96];congruence|exact W]).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
assert(Rq:w2n q'+40<=w2n sp).
{ specialize(Room'(proj2 Range));change(w2n q'+40<=w2n sp)in Room';exact Room'. }
pose proof(w2n_lt sp)as SpL.
assert(Off:forall o,o<40 ->w2n(q'+n2w o)%w=w2n q'+o)by(intros o O;apply Yq;lia).
assert(Nq:forall o r,o<40 ->r<40 ->o<>r ->(q'+n2w o)%w<>(q'+n2w r)%w)by(intros o r O R Dq E0;apply(f_equal w2n)in E0;rewrite !Off in E0 by assumption;lia).
cbn[Yb96]in Fill;rewrite YdpT in Fill;unfold YdpS in Fill.
destruct(Ya5 _ _ _ _ Fill)as(m1&S1&F1).
destruct(Ya5 _ _ _ _ F1)as(m2&S2&F2).
destruct(Ya5 _ _ _ _ F2)as(m3&S3&F3).
destruct(Ya5 _ _ _ _ F3)as(m4&S4&Tl).
destruct(Ybr _ _ _ _ S1)as(L1&G1).
destruct(Ybr _ _ _ _ S2)as(L2&G2).
destruct(Ybr _ _ _ _ S3)as(L3&G3).
destruct(Ybr _ _ _ _ S4)as(L4&G4).
assert(H1:forall k w,Ya entry k w ->Ya m1 k w)by(intros k w X;unfold Ya in*;rewrite L1;exact X).
assert(H2:forall k w,Ya entry k w ->Ya m2 k w)by(intros k w X;unfold Ya in*;rewrite L2,L1;exact X).
assert(H3:forall k w,Ya entry k w ->Ya m3 k w)by(intros k w X;unfold Ya in*;rewrite L3,L2,L1;exact X).
assert(H4:forall k w,Ya entry k w ->Ya m4 k w)by(intros k w X;unfold Ya in*;rewrite L4,L3,L2,L1;exact X).
assert(Te:Ya entry YbB(YAV qs))by(apply We;[discriminate|exact Top]).
assert(Ne:Ya entry(strlit "node")node)by(apply We;[discriminate|exact Nd]).
assert(Ie:Ya entry(strlit "idx")(n2w i))by(apply We;[discriminate|exact Ix]).
assert(Ve:Ya entry(strlit "level")level)by(apply We;[discriminate|exact Lv]).
destruct(YbT entry m1 _(lv "top")(q'+n2w 0)%w(YAV qs)(Ybj _ _ _(n2w 0)Fr)Te S1)as(_&C1&W1).
destruct(YbT m1 m2 _(lv "node")(q'+n2w 8)%w node(Ybj _ _ _(n2w 8)(H1 _ _ Fr))(H1 _ _ Ne)S2)as(_&C2&W2).
destruct(YbT m2 m3 _(panLang.Const(n2w 3))(q'+n2w 16)%w(n2w 3)(Ybj _ _ _(n2w 16)(H2 _ _ Fr))eq_refl S3)as(_&C3&W3).
destruct(YbT m3 m4 _(lv "idx")(q'+n2w 32)%w(n2w i)(Ybj _ _ _(n2w 32)(H3 _ _ Fr))(H3 _ _ Ie)S4)as(_&C4&W4).
assert(Frame:forall a,(forall o,o<40 ->a<>(q'+n2w o)%w) ->memory m4 a=memory s a).
{ intros a X;rewrite W4,W3,W2,W1 by(apply X;lia);change(memory z a=memory s a);rewrite Mem;reflexivity. }
unfold YdpR in Tl.
destruct(Ya5 _ _ _ _ Tl)as(m6&T1&Tl2).
rewrite(YMR _ _ _ _ _(H4 _ _ Fr)T1)in Tl2.
destruct(Ya5 _ _ _ _ Tl2)as(m7&T2&Tl3).
destruct(QaFk.assigned_value _ _ _ _ T2)as(v7&E7& ->).
assert(N6:Ya(set_var YbB(ValWord q')m4)(strlit "node")node)by(apply Yat;[discriminate|exact(H4 _ _ Ne)]).
assert(I6:Ya(set_var YbB(ValWord q')m4)(strlit "idx")(n2w i))by(apply Yat;[discriminate|exact(H4 _ _ Ie)]).
pose proof(Ydly _(strlit "node")(lv "idx")node i N6 I6)as A7.
destruct(Y0j _ _ _ v7 A7 E7)as(child& -> &M7).
assert(K7:memory s(slot_address node i)=panSem.Word child).
{ change(memory m4(slot_address node i)=panSem.Word child)in M7;rewrite Frame in M7;[exact M7|].
pose proof(w2n_lt fp);intros o O E0;apply(f_equal w2n)in E0;rewrite Off in E0 by exact O;unfold slot_address in E0;rewrite Yq in E0 by lia;lia. }
destruct(Ya5 _ _ _ _ Tl3)as(m8&T3&T4).
destruct(QaFk.assigned_value _ _ _ _ T3)as(v8&E8& ->).
assert(V7:Ya(set_var(strlit "node")(ValWord child)(set_var YbB(ValWord q')m4))(strlit "level")level)by(apply Yat;[discriminate|apply Yat;[discriminate|exact(H4 _ _ Ve)]]).
destruct(Ydom _ _ _ _ _ V7 E8)as(w1&E1& ->);cbn in E1;injection E1 as<-.
destruct(QaFk.assigned_value _ _ _ _ T4)as(v9&E9& ->);cbn in E9;injection E9 as<-.
assert(Qe:q=q').
{ lazymatch type of Tq with Ya ?st _ _=>assert(Tq':Ya st YbB q')end.
{ apply YcJ;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]]]. }
unfold Ya in Tq,Tq';rewrite Tq' in Tq;injection Tq as ->;reflexivity. }
subst q.
exists q',child;split;[exact Tq|split;[exact Gt|split;[exact Fq|split;[exact Room|split;[exact DS|]]]]].
split;[intros a X;change(memory m4 a=memory s a);exact(Frame a X)|].
split;[change(memory m4(q'+n2w 8)%w=panSem.Word node);rewrite W4,W3 by(apply Nq;lia);exact C2|].
split;[change(memory m4(q'+n2w 16)%w=panSem.Word(n2w 3));rewrite W4 by(apply Nq;lia);exact C3|].
split;[exact C4|split;[exact K7|]].
split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]]|].
split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply YaS]]|].
split;[apply YcJ;[discriminate|apply YaS]|].
split;[|split;[exact Dt|exact Bt]].
intros k w X1 X2 X3 X4 W.
destruct(decide(k=strlit "fr2"))as[->|Xf].
- unfold Ya in*;cbn[YcX set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[_|Nn];[exact W|contradiction].
- apply YcJ;[cbn[Yb96];congruence|].
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|]]]].
exact(H4 _ _(We k w Xf W)).
Qed.
Import QI2 Qam5 Qalh.
Lemma YdpW hp h kinds(live:word 64->Prop):YB1 hp h kinds live(n2w 0)(n2w 0).
Proof. split;[split;[change(w2n(@n2w 64 0))with 0;change heapEnd with 33806089704;lia|intro X;vm_compute in X;discriminate X]|intro X;vm_compute in X;discriminate X]. Qed.
  Lemma YdpX {F}(s t:state 64 F)h hp out sec live kinds lo node:code s=Yi ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->live node ->Ya s(strlit "node")node ->evaluate(Y0c,s)=(None,t) ->YnO t h hp out sec live kinds/\YhG t(w2n hp)lo live kinds/\locals t=locals s/\ memaddrs t=memaddrs s/\be t=be s/\(forall a,memory t a<>memory s a ->YxJ live kinds a) /\ (forall k l,YrH s(w2n hp)lo live kinds k l ->YrH t(w2n hp)lo live kinds k l).
Proof.
intros C Pool Paths In N Run.
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(w2n_lt hp)as HpL;pose proof(proj1 Blocks node In)as NF;pose proof(YkQ(kinds node)).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
destruct(Ybiw s t node C N Run)as(G&W).
assert(Loc:locals t=locals s).
{ destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&u&_&_&_&_& ->);reflexivity. }
assert(St:Ydk9 t h(n2w 0)(n2w 0)hp out sec live kinds).
{ apply(YdkC s t h(n2w 0)(n2w 0)hp out sec live kinds node C); [apply(proj2(YdkJ _ _ _ _ _ _ _ _ _));exact(conj Pool(YdpW hp h kinds live))|exact In|exact N|exact Run]. }
destruct(proj1(YdkJ _ _ _ _ _ _ _ _ _)St)as(Pt&_).
assert(Wo:forall a,memory t a<>memory s a ->exists o,List.In o[8;16;24] /\a=(node+n2w o)%w).
{ intros a Ch;rewrite W in Ch;destruct(decide _)as[I|_];[|contradiction].
destruct I as[<-|[<-|[<-|[]]]];[exists 8|exists 16|exists 24];(split;[cbn;tauto|reflexivity]). }
assert(Ex:forall a,memory t a<>memory s a ->YxJ live kinds a).
{ intros a Ch;destruct(Wo a Ch)as(o&Io& ->);exists node;split;[exact In|].
destruct Io as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia. }
split;[exact Pt|split;[|split;[exact Loc|split;[exact D|split;[exact Be|split;[exact Ex|]]]]]].
- apply(Ydki s t hp node lo live kinds[8;16;24]Blocks In);[|exact D|exact Be|exact Wo|exact Paths].
intros o Io;split;[destruct Io as[<-|[<-|[<-|[]]]];lia|intros _;destruct Io as[<-|[<-|[<-|[]]]];split;discriminate].
- intros k l K;exact(YdkY s t _ _ _ _ _ _ HpL D Be(fun a X=>or_introl(Ex a X))K).
Qed.
  Lemma YdpY(m m':YxU)low qs top fs:deletion_stack m low qs ->top=YAV qs ->length qs=length fs ->dl_stack m top fs ->(forall a,low<=w2n a ->m' a=m a) ->dl_stack m' top fs.
Proof.
revert low top fs;induction qs as[|q qs IH];intros low top fs DS Tp Ln S Keep;destruct fs as[|(n,f)rest];try discriminate Ln;[exact S|].
cbn in Tp;subst top;destruct DS as(Lo&Nz&Lk&DR).
destruct S as(_&SLo&Hi&N8&Fr&prev&Pv&R).
rewrite Lk in Pv;injection Pv as<-.
assert(Off:forall o,o<40 ->w2n(q+n2w o)%w=w2n q+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(K:forall o,o<40 ->m'(q+n2w o)%w=m(q+n2w o)%w)by(intros o O;apply Keep;rewrite Off by exact O;lia).
split;[exact Nz|split;[exact SLo|split;[exact Hi|split;[rewrite K by lia;exact N8|split]]]].
- destruct f;rewrite !K by lia;exact Fr.
- exists(YAV qs);split;[rewrite Keep by lia;exact Lk|].
exact(IH(w2n q+40)(YAV qs)rest DR eq_refl ltac:(cbn in Ln;congruence)R(fun a A=>Keep a ltac:(lia))).
Qed.
Definition YdpZ:prog 64:=Seq(Assign Local(strlit "res")(lv "node")) (If(Cmp asm.Equal(ln "node" 40)(Op asm.Sub[lv "klen";lv "level"])) (DecCall(strlit "eq")One(strlit "memeq")[ln "node" 32;Op asm.Add[lv "key";lv "level"];Op asm.Sub[lv "klen";lv "level"]] (If(Cmp asm.NotEqual(lv "eq")(panLang.Const(n2w 0)))(Assign Local(strlit "res")(panLang.Const(n2w 0)))panLang.Skip))panLang.Skip).
Definition er_ext:prog 64:=Dec(strlit "seg")One(ln "node" 32)(Dec(strlit "sl")One(ln "node" 40) (DecCall(strlit "pl")One(strlit "common_prefix_length")[lv "seg";lv "sl";Op asm.Add[lv "key";lv "level"];Op asm.Sub[lv "klen";lv "level"]] (If(Cmp asm.Lower(lv "pl")(lv "sl"))(Assign Local(strlit "res")(lv "node"))(YuC true)))).
Definition Ydpa:prog 64:=If(Cmp asm.Equal(ln "node" 168)(panLang.Const(n2w 0)))(Assign Local(strlit "res")(lv "node")) (Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 160)])(panLang.Const(n2w 0)))(Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 168)])(panLang.Const(n2w 0))) (panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[lv "node"]))).
Definition Ydpb:prog 64:=If(Cmp asm.Equal(lv "level")(lv "klen"))Ydpa(Dec(strlit "idx")One(LoadByte(Op asm.Add[lv "key";lv "level"]))(YuC false)).
Definition Ydpc:prog 64:=Dec(strlit "k")One(ln "node" 0)(Seq(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip) (Seq Y0c(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))YdpZ(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))er_ext Ydpb)))).
Definition Ydpd:prog 64:=If(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))(Assign Local(strlit "res")(panLang.Const(n2w 0)))Ydpc.
Lemma Ydpe:YaHx=Ydpd.
Proof. vm_compute;reflexivity. Qed.
Import Qs0.
  Lemma Ydpf {F}(s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->evaluate(YdpZ,s)=(None,t) ->memory t=memory s/\globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\ (exists r,Ya t(strlit "res")r/\(r=node \/r=n2w 0)) /\(forall k w,k<>strlit "res" ->k<>strlit "eq" ->Ya s k w ->Ya t k w).
Proof.
intros C Nd Run.
assert(Ro:YmY YaEs YdpZ=true)by(vm_compute;reflexivity).
pose proof(YgH YaEs(@YPG F)YdpZ Ro s t None C Run)as Obs.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact D|split;[exact Be|]]]].
unfold YdpZ in Run.
destruct(Ya5 _ _ _ _ Run)as(u&A1&R).
rewrite(YMR _ _ _ _ _ Nd A1)in R.
set(u1:=set_var(strlit "res")(ValWord node)s)in*.
assert(Wu:forall k w,k<>strlit "res" ->Ya s k w ->Ya u1 k w)by(intros k w X W;unfold u1;apply Yat;[congruence|exact W]).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(eval u1(Cmp asm.Equal(ln "node" 40)(Op asm.Sub[lv "klen";lv "level"])))as[[[gw]| |]|]eqn:G;try discriminate R.
destruct(negb(bool_decide(gw=n2w 0))).
- destruct(Yhn _ _ _ _ _ _ _ R)as(vs&pc&ls&rt&val&z&u2&_&_&_&Fin& ->).
set(e1:=set_var(strlit "eq")val(set_locals(locals u1)z))in*.
assert(We:forall k w,k<>strlit "eq" ->Ya u1 k w ->Ya e1 k w)by(intros k w X W;unfold e1;apply Yat;[congruence|exact W]).
rewrite evaluate_eqn in Fin;cbn[evaluate_body]in Fin.
destruct(eval e1(Cmp asm.NotEqual(lv "eq")(panLang.Const(n2w 0))))as[[[w2]| |]|]eqn:G2;try discriminate Fin.
destruct(negb(bool_decide(w2=n2w 0))).
+destruct(QaFk.assigned_value _ _ _ _ Fin)as(v0&E0& ->);cbn in E0;injection E0 as<-.
split;[exists(n2w 0);split;[apply YcJ;[discriminate|apply YaS]|now right]|].
intros k w X1 X2 W;apply YcJ;[congruence|apply Yat;[congruence|exact(We k w X2(Wu k w X1 W))]].
+rewrite evaluate_eqn in Fin;cbn[evaluate_body]in Fin;injection Fin as<-.
split;[exists node;split;[apply YcJ;[discriminate|apply We;[discriminate|apply YaS]]|now left]|].
intros k w X1 X2 W;apply YcJ;[congruence|exact(We k w X2(Wu k w X1 W))].
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;injection R as<-.
split;[exists node;split;[apply YaS|now left]|].
intros k w X1 X2 W;exact(Wu k w X1 W).
Qed.
  Lemma Ydpg {F}(s t:state 64 F)h hp out sec live kinds lo v:YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->globals t=globals s|+ (strlit "scratch_ptr",v) ->(forall a,memory t a<>memory s a ->w2n hp<=w2n a) ->memaddrs t=memaddrs s ->be t=be s ->YnO t h hp out sec live kinds/\YhG t(w2n hp)lo live kinds/\ (forall k l,YrH s(w2n hp)lo live kinds k l ->YrH t(w2n hp)lo live kinds k l).
Proof.
intros Pool Paths G W D Be.
pose proof Pool as(P&O&R&K&Kn&Ap&Blocks&Fl&Mem&Sec).
pose proof(w2n_lt hp)as HpL.
assert(Old:forall a,w2n a<w2n hp ->memory t a=memory s a).
{ intros a A;destruct(decide(memory t a=memory s a))as[E|X];[exact E|pose proof(W a X);lia]. }
split;[|split].
- split;[unfold Yn in*;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact P]|].
split;[rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact O]|].
split;[exact R|split;[exact K|split;[exact Kn|split;[exact Ap|split;[exact Blocks|split;[exact Fl|split]]]]]].
+apply(holds_local _(memory s)(memory t));[|exact Mem].
intros x(n&In&Lw&Up);pose proof(proj1 Blocks n In);apply Old;lia.
+rewrite Old;[exact Sec|rewrite Yq by lia;lia].
- apply(YdkZ s t(w2n hp)lo live kinds HpL D Be);[intros a X;right;exact(W a X)| |exact Paths].
intros n In Pb;pose proof(proj1 Blocks n In);assert(R2:48<=Yc6(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Old;rewrite Yq by lia;lia.
- intros k l Kl;exact(YdkY s t _ _ _ _ _ _ HpL D Be(fun a X=>or_intror(W a X))Kl).
Qed.
Lemma Ydph {F}(s t:state 64 F)hp hp0 live kinds lo fs: (forall k l,YrH s(w2n hp)lo live kinds k l ->YrH t(w2n hp)lo live kinds k l) ->dl_ok s hp hp0 live kinds lo fs ->dl_ok t hp hp0 live kinds lo fs.
Proof.
intros K;induction fs as[|(n,f)rest IH];intros D;[exact Logic.I|].
destruct D as(In&Nz&Lo&Fk&Adj&R);split;[exact In|split;[exact Nz|split;[exact Lo|split;[|split;[exact Adj|exact(IH R)]]]]].
destruct f;[exact(conj(proj1 Fk)(K _ _(proj2 Fk)))|exact Fk].
Qed.
  Definition Ydpi {F}(s:state 64 F)(h hp out sec:word 64)live kinds lo(key klen level node top sp fp:word 64)fs qs:=YnO s h hp out sec live kinds/\YhG s(w2n hp)lo live kinds/\YUF lo<=w2n hp/\w2n hp<=w2n Yy/\ YrH s(w2n hp)lo live kinds key klen/\w2n level<=w2n klen/\ Ya s(strlit "key")key/\Ya s(strlit "klen")klen/\Ya s(strlit "level")level/\Ya s(strlit "node")node/\Ya s YbB top/\ YfX live node/\dl_stack(memory s)top fs/\dl_ok s hp hp live kinds lo fs/\YdpF fs node/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ 0<w2n fp<=w2n sp/\scratchStart<=w2n fp/\w2n sp<=scratchEnd/\ deletion_stack(memory s)(w2n sp)qs/\top=YAV qs/\length qs=length fs.
Lemma Ydpj {F}(s:state 64 F)x y a b w:Ya s x a ->Ya s y b ->eval s(Cmp asm.Lower(Var Local x)(Var Local y))=Some(ValWord w) ->(w=n2w 0 ->w2n b<=w2n a) /\(w<>n2w 0 ->w2n a<w2n b).
Proof.
intros A B E;cbn[eval]in E;rewrite A,B in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n a)(w2n b))as[L|L];injection E as<-;split;intro X;try lia.
- apply(f_equal w2n)in X;vm_compute in X;discriminate X.
- exfalso;exact(X eq_refl).
Qed.
  Lemma Ydpk {F}(s z:state 64 F)f vs b ls rt val:code s=Yi ->YaEs f=true ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->memory z=memory s/\globals z=globals s.
Proof.
intros C A L E;rewrite C in L.
pose proof(@YPG F f A vs b ls rt L(set_locals ls(dec_clock s))z _ C E)as Obs.
exact(conj(f_equal fst Obs)(f_equal snd Obs)).
Qed.
Import Qa6G Qamd.
  Theorem Ydpl {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level node top sp fp fs qs:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start er_ext s ->Ydpi s h hp out sec live kinds lo key klen level node top sp fp fs qs ->live node ->node<>n2w 0 ->kinds node=extension_block ->evaluate(er_ext,s)=(None,t) -> (memory t=memory s/\globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\Ya t(strlit "res")node/\ (forall k w,k<>strlit "res" ->k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->Ya s k w ->Ya t k w)) \/ (exists q child seg sl,Ydpi t h hp out sec live kinds lo key klen(level+sl)%w child q q fp((node,DExt seg sl)::fs)(q::qs) /\ Ya t(strlit "go")(n2w 1) /\(forall a,w2n a+8<=w2n hp ->memory t a=memory s a)).
Proof.
intros M B At(Pool&Paths&Lo&Lim&Ks&Le&K&Kl&Lv&Nd&Tp&Lc&St&Ok&Tr&SP&FP&Rg&SS&SE&DS&TQ&Ln)In Nz Kn Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Yc6]in NF.
destruct(YdkX s(w2n hp)lo live kinds node Paths In ltac:(rewrite Kn;now right))as(seg&sl&K32&K40&Ksg).
unfold er_ext in Run,At.
destruct(Yd3 _ _ _ _ _ _ Run)as(v1&u1&E1&R1& ->).
destruct(Y5J s(strlit "node")node 32 v1 Nd E1)as(w1& -> &M1);rewrite K32 in M1;injection M1 as<-.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ E1 eq_refl))as At1.
set(s1:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Nd1:Ya s1(strlit "node")node)by(apply Yat;[discriminate|exact Nd]).
destruct(Yd3 _ _ _ _ _ _ R1)as(v2&u2&E2&R2& ->).
destruct(Y5J s1(strlit "node")node 40 v2 Nd1 E2)as(w2& -> &M2);change(memory s1)with(memory s)in M2;rewrite K40 in M2;injection M2 as<-.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ s1 _ E2 eq_refl))as At2.
set(s2:=set_var(strlit "sl")(ValWord sl)s1)in*.
assert(W2:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->Ya s k w ->Ya s2 k w)by(intros k w X Y W;unfold s2,s1;apply Yat;[congruence|apply Yat;[congruence|exact W]]).
assert(Sg2:Ya s2(strlit "seg")seg)by(unfold s2;apply Yat;[discriminate|apply YaS]).
assert(Sl2:Ya s2(strlit "sl")sl)by(unfold s2;apply YaS).
assert(K2:Ya s2(strlit "key")key)by(apply W2;[discriminate|discriminate|exact K]).
assert(Kl2:Ya s2(strlit "klen")klen)by(apply W2;[discriminate|discriminate|exact Kl]).
assert(Lv2:Ya s2(strlit "level")level)by(apply W2;[discriminate|discriminate|exact Lv]).
assert(Ck:clock s2<>0).
{ intro Z;pose proof R2 as R2';rewrite evaluate_eqn in R2';cbn[evaluate_body]in R2';destruct(extra.OPT_MMAP _ _);[|discriminate R2'];destruct(lookup_code _ _ _)as[[? [? ?]]|];[rewrite Z in R2';discriminate R2'|discriminate R2']. }
destruct(Yhn _ _ _ _ _ _ _ R2)as(vs&pc&ls&rt&val&z&u3&Args&Look&Call&Fin& ->).
pose proof Args as Args0;pose proof Look as Look0.
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Sg2,Sl2,K2,Lv2,Kl2 in Args;cbn in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "common_prefix_length")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_common_prefix_length,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(C:code s2=Yi),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Ydpk s2 z(strlit "common_prefix_length")_ _ _ _ val C ltac:(vm_compute;reflexivity)Look0 Call)as(Mz&Gz).
destruct(evaluate_invariants _ _ _ _ Call)as(Dz&_&Bz&_).
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "al")sl/\Ya callee(strlit "bl")(klen-level)%w).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Hw as(Hal&Hbl).
destruct(Yb1O callee z sl(klen-level)%w val C Hal Hbl Call)as(w& -> &Wsl&Wbl).
rewrite(Ydlr klen level Le),w2n_n2w,N.mod_small in Wbl by(pose proof(w2n_lt klen);lia).
assert(AtF:reached QG.entry_call start(If(Cmp asm.Lower(lv "pl")(lv "sl"))(Assign Local(strlit "res")(lv "node"))(YuC true)) (set_var(strlit "pl")(ValWord w)(set_locals(locals s2)z))).
{ eapply reached_child;[exact At2|eapply continuation_run;[eexists;split;[exact Args0|split;[exact Look0|exact Ck]]|exact Call|reflexivity|reflexivity]]. }
set(e3:=set_var(strlit "pl")(ValWord w)(set_locals(locals s2)z))in*.
assert(W3:forall k w0,k<>strlit "pl" ->Ya s2 k w0 ->Ya e3 k w0)by(intros k w0 X W;unfold e3;apply Yat;[congruence|exact W]).
assert(Pl3:Ya e3(strlit "pl")w)by(unfold e3;apply YaS).
assert(Sl3:Ya e3(strlit "sl")sl)by(apply W3;[discriminate|exact Sl2]).
rewrite evaluate_eqn in Fin;cbn[evaluate_body]in Fin.
destruct(eval e3(Cmp asm.Lower(lv "pl")(lv "sl")))as[[[gw]| |]|]eqn:G;try discriminate Fin.
destruct(Ydpj e3 _ _ w sl gw Pl3 Sl3 G)as(G0&G1).
pose proof(reached_child _ _ _ _ _ _ AtF(branch_run _ _ _ e3 _ G))as AtB.
destruct(decide(gw=n2w 0))as[->|Ngw].
-   right.
assert(Bz0:bool_decide((n2w 0:word 64)=n2w 0)=true)by reflexivity.
rewrite Bz0 in Fin,AtB;cbn[negb]in Fin,AtB.
pose proof(G0 eq_refl)as Ge.
assert(HLs:w2n Yy=scratchStart)by(vm_compute;reflexivity).
assert(Ce:code e3=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
assert(SP3:FLOOKUP(globals e3)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp));rewrite Gz;exact SP).
assert(FP3:FLOOKUP(globals e3)(strlit "frame_mem_ptr")=Some(ValWord fp))by(change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gz;exact FP).
assert(DS3:deletion_stack(memory e3)(w2n sp)qs)by(change(deletion_stack(memory z)(w2n sp)qs);rewrite Mz;exact DS).
assert(Tp3:Ya e3 YbB(YAV qs))by(rewrite<-TQ;apply W3;[discriminate|apply W2;[discriminate|discriminate|exact Tp]]).
assert(Nd3:Ya e3(strlit "node")node)by(apply W3;[discriminate|apply W2;[discriminate|discriminate|exact Nd]]).
assert(Sg3:Ya e3(strlit "seg")seg)by(apply W3;[discriminate|exact Sg2]).
assert(Lv3:Ya e3(strlit "level")level)by(apply W3;[discriminate|exact Lv2]).
destruct(YdpU e3 u3 sp fp qs node seg sl level Ce SP3 FP3 Rg Tp3 DS3 Nd3 Sg3 Sl3 Lv3 ltac:(lia)Fin)as(q&child&Tq&Gq&Fq&Room&DS' &Frame&R8&R16&R24&R32&Kc&Nc&Lvq&Goq&Keepq&Dq&Bq).
pose proof(w2n_lt sp)as SpL.
assert(Offq:forall o,o<40 ->w2n(q+n2w o)%w=w2n q+o)by(intros o O;apply Yq;lia).
assert(Chg:forall a,memory u3 a<>memory s a ->w2n hp<=w2n a).
{ intros a X;destruct(classical_dec(exists o,o<40/\a=(q+n2w o)%w))as[(o&O& ->)|NX].
- rewrite Offq by exact O;lia.
- exfalso;apply X;rewrite Frame;[change(memory z a=memory s a);rewrite Mz;reflexivity|intros o O E0;apply NX;exists o;auto]. }
assert(Gt:globals u3=globals s|+ (strlit "scratch_ptr",ValWord q))by(rewrite Gq;change(globals z|+ (strlit "scratch_ptr",ValWord q)=globals s|+ (strlit "scratch_ptr",ValWord q));rewrite Gz;reflexivity).
assert(Dt:memaddrs u3=memaddrs s)by(rewrite Dq;change(memaddrs z=memaddrs s);rewrite Dz;reflexivity).
assert(Bt:be u3=be s)by(rewrite Bq;change(be z=be s);rewrite Bz;reflexivity).
destruct(Ydpg s u3 h hp out sec live kinds lo(ValWord q)Pool Paths Gt Chg Dt Bt)as(PoolT&PathsT&KsT).
assert(Kc':memory s(node+n2w 48)%w=panSem.Word child)by(change(memory z(node+n2w 48)%w=panSem.Word child)in Kc;rewrite Mz in Kc;exact Kc).
destruct Mem as((Graph&_&_&Edges&_) &_).
assert(Lcc:YfX live child).
{ destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YET]in Ed;rewrite Kc' in Ed;exact Ed. }
assert(Cne:child<>node).
{ pose proof(Edges node In)as Ed;rewrite Kn in Ed;rewrite Kc' in Ed;exact Ed. }
assert(Keep_t:forall k w0,k<>YbB ->k<>strlit "node" ->k<>strlit "level" ->k<>strlit "go" ->k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->Ya s k w0 ->Ya(YcX s(YcX s1(YcX s2 u3(strlit "pl"))(strlit "sl"))(strlit "seg"))k w0).
{ intros k w0 X1 X2 X3 X4 X5 X6 X7 W;apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|]]].
apply Keepq;[exact X1|exact X2|exact X3|exact X4|apply W3;[exact X7|apply W2;[exact X5|exact X6|exact W]]]. }
assert(Lv':w2n level+w2n sl<=w2n klen)by lia.
exists q,child,seg,sl.
split;[|split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|exact Goq]]]|]].
2:{ intros a Low;change(memory u3 a=memory s a);destruct(decide(memory u3 a=memory s a))as[Yes|No];[exact Yes|specialize(Chg a No);lia]. }
split;[exact PoolT|split;[exact PathsT|split;[exact Lo|split;[exact Lim|split;[exact(KsT _ _ Ks)|split]]]]].
{ pose proof(Yq level(w2n sl)ltac:(pose proof(w2n_lt klen);lia))as X;rewrite n2w_w2n in X;rewrite X;lia. }
assert(LvT:forall k w0,k<>strlit "pl" ->k<>strlit "sl" ->k<>strlit "seg" ->Ya u3 k w0 ->Ya(YcX s(YcX s1(YcX s2 u3(strlit "pl"))(strlit "sl"))(strlit "seg"))k w0)by(intros k w0 X1 X2 X3 W;apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|exact W]]]).
split;[apply Keep_t;[discriminate..|exact K]|].
split;[apply Keep_t;[discriminate..|exact Kl]|].
split;[apply LvT;[discriminate..|exact Lvq]|].
split;[apply LvT;[discriminate..|exact Nc]|].
split;[apply LvT;[discriminate..|exact Tq]|].
split;[exact Lcc|].
assert(KeepSp:forall a,w2n sp<=w2n a ->memory u3 a=memory s a).
{ intros a A;rewrite Frame;[change(memory z a=memory s a);rewrite Mz;reflexivity|intros o O E0;subst a;rewrite Offq in A by exact O;lia]. }
split.
{ cbn[dl_stack];split;[intro Z;subst q;change(w2n(@n2w 64 0))with 0 in Fq;lia|].
split;[lia|split;[lia|split;[exact R8|split;[exact(conj R16(conj R24 R32))|]]]].
exists(YAV qs);split;[destruct DS' as(_&_&Lk&_);exact Lk|].
rewrite TQ in St;exact(YdpY(memory s)(memory u3)(w2n sp)qs(YAV qs)fs DS eq_refl Ln St KeepSp). }
split.
{ cbn[dl_ok];split;[exact In|split;[exact Nz|split;[lia|split;[exact(conj Kn(KsT _ _ Ksg))|split]]]].
- destruct fs as[|(n',f')rest];[exact Logic.I|cbn in Tr;exact(not_eq_sym Tr)].
- exact(Ydph s(YcX s(YcX s1(YcX s2 u3(strlit "pl"))(strlit "sl"))(strlit "seg"))hp hp live kinds lo fs KsT Ok). }
split;[exact Cne|].
split;[change(FLOOKUP(globals u3)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gt,FLOOKUP_UPDATE;reflexivity|].
split;[change(FLOOKUP(globals u3)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gt,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact FP]|].
split;[lia|split;[exact SS|split;[lia|split;[exact DS'|split;[reflexivity|cbn;congruence]]]]].
-   left.
pose proof(G1 Ngw)as Glt.
assert(Bn:bool_decide(gw=n2w 0)=false)by(destruct(bool_decide(gw=n2w 0))eqn:X;[apply(proj1(bool_decide_spec _))in X;contradiction|reflexivity]).
rewrite Bn in Fin;cbn[negb]in Fin.
assert(Nd3:Ya e3(strlit "node")node)by(apply W3;[discriminate|apply W2;[discriminate|discriminate|exact Nd]]).
rewrite(YMR _ _ _ _ _ Nd3 Fin).
split;[change(memory z=memory s);exact Mz|split;[change(globals z=globals s);exact Gz|split;[change(memaddrs z=memaddrs s);exact Dz|split;[change(be z=be s);exact Bz|split]]]].
+apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|apply YaS]]].
+intros k w0 X1 X2 X3 X4 W;apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|]]].
apply Yat;[congruence|apply W3;[exact X4|apply W2;[exact X2|exact X3|exact W]]].
Qed.
Import Qmh Qam6.
  Theorem Ydpm {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level node top sp fp fs qs:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydpb s ->Ydpi s h hp out sec live kinds lo key klen level node top sp fp fs qs ->live node ->node<>n2w 0 ->kinds node=branch_block ->evaluate(Ydpb,s)=(None,t) -> (exists hp' more ks r,Ydoh s t h hp out sec live kinds lo hp' more ks/\YfX more r/\(r=node \/w2n hp<=w2n r) /\ Ya t(strlit "res")r/\(forall k w,k<>strlit "res" ->k<>strlit "idx" ->Ya s k w ->Ya t k w)) \/ (exists q child i,Ydpi t h hp out sec live kinds lo key klen(level+n2w 1)%w child q q fp((node,DBranch i)::fs)(q::qs) /\ Ya t(strlit "go")(n2w 1) /\(forall a,w2n a+8<=w2n hp ->memory t a=memory s a)).
Proof.
intros M B At(Pool&Paths&Lo&Lim&Ks&Le&K&Kl&Lv&Nd&Tp&Lc&St&Ok&Tr&SP&FP&Rg&SS&SE&DS&TQ&Ln)In Nz Kn Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Yc6]in NF.
assert(HLs:w2n Yy=scratchStart)by(vm_compute;reflexivity).
unfold Ydpb in Run,At.
assert(GL:eval s(Cmp asm.Equal(lv "level")(lv "klen"))=Some(ValWord(if bool_decide(level=klen)then n2w 1 else n2w 0)))by(pose proof Lv as A;pose proof Kl as Bq;unfold Ya in A,Bq;cbn[eval lv];rewrite A,Bq;reflexivity).
destruct(bool_decide(level=klen))eqn:EL.
-   left.
rewrite Yrw in Run by exact GL.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ GL))as AtV;cbn in AtV.
unfold Ydpa in Run,AtV.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s(Cmp asm.Equal(ln "node" 168)(panLang.Const(n2w 0))))as[[[gv]| |]|]eqn:GV;try discriminate Run.
destruct(YdpI s _ _ _ GV)as(vl&EV& ->).
destruct(Y5J s(strlit "node")node 168(ValWord vl)Nd EV)as(vl' &Ev&M168);injection Ev as<-.
pose proof(reached_child _ _ _ _ _ _ AtV(branch_run _ _ _ s _ GV))as AtW.
destruct(bool_decide(vl=n2w 0))eqn:Ev0;cbn[negb]in Run,AtW.
+rewrite(YMR _ _ _ _ _ Nd Run).
exists hp,live,kinds,node;split;[exact(Ydol s _ h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)|].
split;[now right|split;[now left|split;[apply YaS|intros k w X _ W;apply Yat;[congruence|exact W]]]].
+destruct(Ya5 _ _ _ _ Run)as(u1&W1&R1);destruct(Ya5 _ _ _ _ R1)as(u2&W2&Col).
destruct(header_store s u1(strlit "node")node 160(panLang.Const(n2w 0))(n2w 0)Nd eq_refl W1)as(Lu&Gu&S1).
assert(Nu:Ya u1(strlit "node")node)by(unfold Ya;rewrite Lu;exact Nd).
destruct(header_store u1 u2(strlit "node")node 168(panLang.Const(n2w 0))(n2w 0)Nu eq_refl W2)as(Lu2&Gu2&S2).
destruct(evaluate_invariants _ _ _ _ W1)as(D1&_&B1&_);destruct(evaluate_invariants _ _ _ _ W2)as(D2&_&B2&_).
assert(MemT:forall a,memory u2 a=if decide(a=(node+n2w 168)%w)then panSem.Word(n2w 0)else if decide(a=(node+n2w 160)%w)then panSem.Word(n2w 0)else memory s a)by(intros a;rewrite S2,S1;reflexivity).
assert(O160:w2n(node+n2w 160)%w=w2n node+160)by(apply Yq;lia).
assert(O168:w2n(node+n2w 168)%w=w2n node+168)by(apply Yq;lia).
assert(Chg:forall a,memory u2 a<>memory s a ->YxJ live kinds a).
{ intros a X;rewrite MemT in X;destruct(decide _)as[->|_];[exists node;split;[exact In|rewrite Kn,O168;cbn;lia]|].
destruct(decide _)as[->|_];[exists node;split;[exact In|rewrite Kn,O160;cbn;lia]|contradiction]. }
assert(Step1:Ydoh s u2 h hp out sec live kinds lo hp live kinds).
{ split;[|split;[|split;[lia|split;[intros q Q;now left|split;[intros q Q;auto|split;[|split;[|split;[rewrite D2;exact D1|split;[rewrite B2;exact B1|exact Lim]]]]]]]]].
- apply(YdkN s u2 h hp out sec live kinds Pool(eq_trans Gu2 Gu)).
+exact(YdkH h hp kinds live node(n2w 0)(n2w 0)(memory s)(memory u2)Blocks In Kn Mem(YdpW hp h kinds live)MemT).
+rewrite MemT;destruct(decide _)as[E|_];[exfalso;exact(YdkB h hp node kinds live 168 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[Yc6];lia)E)|].
destruct(decide _)as[E|_];[exfalso;exact(YdkB h hp node kinds live 160 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[Yc6];lia)E)|reflexivity].
- apply(Ydki s u2 hp node lo live kinds[160;168]Blocks In); [intros o[<-|[<-|[]]];rewrite Kn;split;[cbn[Yc6];lia|intros[E|E];discriminate E|cbn[Yc6];lia|intros[E|E];discriminate E] |rewrite D2;exact D1|rewrite B2;exact B1|intros a Ch;rewrite MemT in Ch;destruct(decide _)as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|];destruct(decide _)as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction] |exact Paths].
- intros k0 l0 S0;exact(YdkY s u2(w2n hp)lo live kinds k0 l0 HpL ltac:(rewrite D2;exact D1)ltac:(rewrite B2;exact B1)(fun a X=>or_introl(Chg a X))S0).
- constructor;[|intros a _ Clear;destruct(decide(memory u2 a=memory s a))as[Yes|No];[exact Yes|exact(False_rect _(Clear(Chg a No))) ]].
intros a A;rewrite MemT;destruct(decide _)as[->|_];[lia|];destruct(decide _)as[->|_];[lia|reflexivity]. }
pose proof Step1 as(P2&Q2&_).
assert(AtC:reached QG.entry_call start(panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[lv "node"])u2).
{ eapply reached_child;[eapply reached_child;[exact AtW|apply seq_right_run;exact W1]|apply seq_right_run;exact W2]. }
destruct(YqI _ _ _ _ _ Col)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock u2))).
{ eapply reached_child;[exact AtC|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact Col]]]. }
assert(Nu2:Ya u2(strlit "node")node)by(unfold Ya;rewrite Lu2;exact Nu).
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Nu2 in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(C2:code u2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W2),(evaluate_code_invariant _ _ _ _ W1);exact C).
unfold lookup_code in Look;rewrite C2,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(H1:Ya callee(strlit "node")node).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(YdpE start callee z h hp out sec live kinds lo node v M B Visit P2 Q2 Lo In Kn H1 Lim Call)as(r& -> & (hp' &more&ks&Step2&Lc2) &Rr).
exists hp',more,ks,r;split;[exact(Ydoj s u2 _ h hp out sec live kinds lo hp live kinds hp' more ks Step1 Step2)|].
split;[exact Lc2|split;[exact Rr|split;[apply YaS|]]].
intros k w X _ W;apply Yat;[congruence|unfold Ya in*;cbn[set_locals locals];rewrite Lu2,Lu;exact W].
-   right.
rewrite Ynk in Run by exact GL.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ GL))as AtD;cbn in AtD.
assert(Ne:level<>klen)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
assert(Lt:w2n level<w2n klen).
{ destruct(N.eq_dec(w2n level)(w2n klen))as[E|E];[exfalso;apply Ne;rewrite<-(n2w_w2n level),<-(n2w_w2n klen),E;reflexivity|lia]. }
assert(Z1:(klen-level)%w<>n2w 0).
{ intro E0;rewrite(Ydlr klen level Le)in E0;apply(f_equal w2n)in E0.
rewrite w2n_n2w,N.mod_small in E0 by(pose proof(w2n_lt klen);lia);change(w2n(n2w 0:word 64))with 0 in E0;lia. }
destruct(Ydlc s key klen level(w2n hp)HpL(proj1 Ks)Le Z1)as(i&I&_&Byte).
destruct(Yd3 _ _ _ _ _ _ Run)as(vi&u&Vi&Body& ->).
pose proof Vi as Vi0;unfold lv in Vi;rewrite(Ydm0 s _ _ key level K Lv),Byte in Vi;injection Vi as<-.
pose proof(reached_child _ _ _ _ _ _ AtD(dec_run _ _ _ _ s _ Vi0 eq_refl))as AtP.
set(s1:=set_var(strlit "idx")(ValWord(n2w i))s)in*.
assert(W1:forall k w0,k<>strlit "idx" ->Ya s k w0 ->Ya s1 k w0)by(intros k w0 X W;unfold s1;apply Yat;[congruence|exact W]).
assert(Tp1:Ya s1 YbB(YAV qs))by(rewrite<-TQ;apply W1;[discriminate|exact Tp]).
destruct(YdpV s1 u sp fp qs node i level C SP FP Rg Tp1 DS ltac:(apply W1;[discriminate|exact Nd])ltac:(unfold s1;apply YaS)I ltac:(apply W1;[discriminate|exact Lv])ltac:(lia)Body)as(q&child&Tq&Gq&Fq&Room' &DS' &Frame&R8&R16&R32&Kc&Nc&Lvq&Goq&Keepq&Dq&Bq).
pose proof(w2n_lt sp)as SpL.
assert(Offq:forall o,o<40 ->w2n(q+n2w o)%w=w2n q+o)by(intros o O;apply Yq;lia).
assert(Chg:forall a,memory u a<>memory s a ->w2n hp<=w2n a).
{ intros a X;destruct(classical_dec(exists o,o<40/\a=(q+n2w o)%w))as[(o&O& ->)|NX].
- rewrite Offq by exact O;lia.
- exfalso;apply X;rewrite Frame;[reflexivity|intros o O E0;apply NX;exists o;auto]. }
destruct(Ydpg s u h hp out sec live kinds lo(ValWord q)Pool Paths Gq Chg Dq Bq)as(PoolT&PathsT&KsT).
change(memory s1)with(memory s)in Kc.
destruct Mem as((Graph&_&_&Edges&_) &_).
assert(Lcc:YfX live child).
{ destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YET]in Ed;specialize(Ed i I);unfold Ylm in Ed;rewrite Kc in Ed;exact Ed. }
assert(Cne:child<>node).
{ pose proof(Edges node In)as Ed;rewrite Kn in Ed;specialize(Ed i I);unfold Ylm in Ed;rewrite Kc in Ed;exact Ed. }
assert(LvT:forall k w0,k<>strlit "idx" ->Ya u k w0 ->Ya(YcX s u(strlit "idx"))k w0)by(intros k w0 X W;apply YcJ;[congruence|exact W]).
assert(Keep_t:forall k w0,k<>YbB ->k<>strlit "node" ->k<>strlit "level" ->k<>strlit "go" ->k<>strlit "idx" ->Ya s k w0 ->Ya(YcX s u(strlit "idx"))k w0)by(intros k w0 X1 X2 X3 X4 X5 W;apply LvT;[exact X5|apply Keepq;[exact X1|exact X2|exact X3|exact X4|apply W1;[exact X5|exact W]]]).
exists q,child,i.
split;[|split;[apply LvT;[discriminate|exact Goq]|]].
2:{ intros a Low;change(memory u a=memory s a);destruct(decide(memory u a=memory s a))as[Yes|No];[exact Yes|specialize(Chg a No);lia]. }
split;[exact PoolT|split;[exact PathsT|split;[exact Lo|split;[exact Lim|split;[exact(KsT _ _ Ks)|split]]]]].
{ pose proof(Yq level 1 ltac:(pose proof(w2n_lt klen);lia))as X;rewrite X;lia. }
split;[apply Keep_t;[discriminate..|exact K]|].
split;[apply Keep_t;[discriminate..|exact Kl]|].
split;[apply LvT;[discriminate|exact Lvq]|].
split;[apply LvT;[discriminate|exact Nc]|].
split;[apply LvT;[discriminate|exact Tq]|].
split;[exact Lcc|].
assert(KeepSp:forall a,w2n sp<=w2n a ->memory u a=memory s a).
{ intros a A;rewrite Frame;[reflexivity|intros o O E0;subst a;rewrite Offq in A by exact O;lia]. }
split.
{ cbn[dl_stack];split;[intro Z;subst q;change(w2n(@n2w 64 0))with 0 in Fq;lia|].
split;[lia|split;[lia|split;[exact R8|split;[exact(conj R16(conj R32 I))|]]]].
exists(YAV qs);split;[destruct DS' as(_&_&Lk&_);exact Lk|].
rewrite TQ in St;exact(YdpY(memory s)(memory u)(w2n sp)qs(YAV qs)fs DS eq_refl Ln St KeepSp). }
split.
{ cbn[dl_ok];split;[exact In|split;[exact Nz|split;[lia|split;[exact Kn|split]]]].
- destruct fs as[|(n',f')rest];[exact Logic.I|cbn in Tr;exact(not_eq_sym Tr)].
- exact(Ydph s(YcX s u(strlit "idx"))hp hp live kinds lo fs KsT Ok). }
split;[exact Cne|].
split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gq,FLOOKUP_UPDATE;reflexivity|].
split;[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gq,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact FP]|].
split;[lia|split;[exact SS|split;[lia|split;[exact DS'|split;[reflexivity|cbn;congruence]]]]].
Qed.
  Definition Ydpn {F}(s t:state 64 F)(h hp out sec:word 64)live kinds lo(top:word 64)fs:=exists hp' more ks r,Ydoh s t h hp out sec live kinds lo hp' more ks/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "res")r/\YfX more r/\ YdpF fs r/\Ya t YbB top/\dl_stack(memory t)top fs/\dl_ok t hp' hp more ks lo fs.
Lemma Ydpo {F}(s0 t:state 64 F)k h hp out sec live kinds lo key klen level node top sp fp fs qs:k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->k<>strlit "node" ->k<>YbB ->Ydpi t h hp out sec live kinds lo key klen level node top sp fp fs qs ->Ydpi(YcX s0 t k)h hp out sec live kinds lo key klen level node top sp fp fs qs.
Proof.
intros X1 X2 X3 X4 X5(Pool&Paths&Lo&Lim&Ks&Le&K&Kl&Lv&Nd&Tp&Lc&St&Ok&Tr&SP&FP&Rg&SS&SE&DS&TQ&Ln).
split;[exact Pool|split;[exact Paths|split;[exact Lo|split;[exact Lim|split;[exact Ks|split;[exact Le|]]]]]].
split;[apply YcJ;[congruence|exact K]|split;[apply YcJ;[congruence|exact Kl]|split;[apply YcJ;[congruence|exact Lv]|]]].
split;[apply YcJ;[congruence|exact Nd]|split;[apply YcJ;[congruence|exact Tp]|split;[exact Lc|split;[exact St|]]]].
split;[exact(Ydph t(YcX s0 t k)hp hp live kinds lo fs(fun _ _ X=>X)Ok)|].
exact(conj Tr(conj SP(conj FP(conj Rg(conj SS(conj SE(conj DS(conj TQ Ln)))))))).
Qed.
Lemma Ydpp {F}(s s0 t:state 64 F)k h hp out sec live kinds lo top fs:k<>strlit "go" ->k<>strlit "res" ->k<>YbB ->Ydpn s t h hp out sec live kinds lo top fs ->Ydpn s(YcX s0 t k)h hp out sec live kinds lo top fs.
Proof.
intros X1 X2 X3(hp' &more&ks&r&Step&Go&Rs&Lr&Tr&Tp&St&Ok).
exists hp',more,ks,r;split;[exact Step|split;[apply YcJ;[congruence|exact Go]|split;[apply YcJ;[congruence|exact Rs]|]]].
split;[exact Lr|split;[exact Tr|split;[apply YcJ;[congruence|exact Tp]|split;[exact St|]]]].
exact(Ydph t(YcX s0 t k)hp' hp more ks lo fs(fun _ _ X=>X)Ok).
Qed.
Lemma Ydpq {F}(t:state 64 F)k v h hp out sec live kinds lo key klen level node top sp fp fs qs:k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->k<>strlit "node" ->k<>YbB ->Ydpi t h hp out sec live kinds lo key klen level node top sp fp fs qs ->Ydpi(set_var k v t)h hp out sec live kinds lo key klen level node top sp fp fs qs.
Proof.
intros X1 X2 X3 X4 X5(Pool&Paths&Lo&Lim&Ks&Le&K&Kl&Lv&Nd&Tp&Lc&St&Ok&Tr&SP&FP&Rg&SS&SE&DS&TQ&Ln).
split;[exact Pool|split;[exact Paths|split;[exact Lo|split;[exact Lim|split;[exact Ks|split;[exact Le|]]]]]].
split;[apply Yat;[congruence|exact K]|split;[apply Yat;[congruence|exact Kl]|split;[apply Yat;[congruence|exact Lv]|]]].
split;[apply Yat;[congruence|exact Nd]|split;[apply Yat;[congruence|exact Tp]|split;[exact Lc|split;[exact St|]]]].
split;[exact(Ydph t(set_var k v t)hp hp live kinds lo fs(fun _ _ X=>X)Ok)|].
exact(conj Tr(conj SP(conj FP(conj Rg(conj SS(conj SE(conj DS(conj TQ Ln)))))))).
Qed.
Lemma Ydpr {F}(s:state 64 F)hp hp0 live kinds lo fs node r:dl_ok s hp hp0 live kinds lo fs ->YdpF fs node -> (r=n2w 0 \/r=node \/w2n hp0<=w2n r) ->YdpF fs r.
Proof.
intros Ok Tr Rr;destruct fs as[|(n,f)rest];[exact Logic.I|cbn in Tr|-*].
destruct Ok as(_&Nz&Lo&_);intro E0;subst r;destruct Rr as[Z|[Z|Z]];[exact(Nz Z)|exact(Tr(eq_sym Z))|lia].
Qed.
Import QZH Qamf QOv.
  Theorem Ydps {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level node top sp fp fs qs:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YiF s ->Ydpi s h hp out sec live kinds lo key klen level node top sp fp fs qs ->evaluate(YiF,s)=(None,t) ->Ydpn s t h hp out sec live kinds lo top fs \/exists level' node' top' sp' fs' qs',Ydpi t h hp out sec live kinds lo key klen level' node' top' sp' fp fs' qs' /\Ya t(strlit "go")(n2w 1) /\(forall a,w2n a+8<=w2n hp ->~YxJ live kinds a ->memory t a=memory s a).
Proof.
intros M B At Inv Run.
pose proof Inv as(Pool&Paths&Lo&Lim&Ks&Le&K&Kl&Lv&Nd&Tp&Lc&St&Ok&Tr&SP&FP&Rg&SS&SE&DS&TQ&Ln).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
assert(HLs:w2n Yy=scratchStart)by(vm_compute;reflexivity).
rewrite erase_reset_site in Run,At.
destruct(Ya5 _ _ _ _ Run)as(s0&A0&Tl).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A0))as AtT.
destruct(QaFk.assigned_value _ _ _ _ A0)as(v0&E0& ->);cbn in E0;injection E0 as<-.
set(s0:=set_var(strlit "go")(ValWord(n2w 0))s)in*.
assert(Inv0:Ydpi s0 h hp out sec live kinds lo key klen level node top sp fp fs qs)by(apply Ydpq;[discriminate..|exact Inv]).
assert(Go0:Ya s0(strlit "go")(n2w 0))by apply YaS.
rewrite Ydpe in Tl,AtT;unfold Ydpd in Tl,AtT.
assert(Nd0:Ya s0(strlit "node")node)by(apply Yat;[discriminate|exact Nd]).
assert(GN:eval s0(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(node=n2w 0)then n2w 1 else n2w 0)))by(pose proof Nd0 as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
destruct(bool_decide(node=n2w 0))eqn:Z.
-   left.
rewrite Yrw in Tl by exact GN.
destruct(QaFk.assigned_value _ _ _ _ Tl)as(vr&Er& ->);cbn in Er;injection Er as<-.
exists hp,live,kinds,(n2w 0);split;[exact(Ydol s _ h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)|].
split;[apply Yat;[discriminate|exact Go0]|split;[apply YaS|split;[now left|split]]].
+exact(Ydpr s hp hp live kinds lo fs node(n2w 0)Ok Tr(or_introl eq_refl)).
+split;[apply Yat;[discriminate|apply Yat;[discriminate|exact Tp]]|split;[exact St|]].
exact(Ydph s(set_var(strlit "res")(ValWord(n2w 0))s0)hp hp live kinds lo fs(fun _ _ X=>X)Ok).
- assert(Nz:node<>n2w 0)by(intro E1;apply(proj2(bool_decide_spec _))in E1;congruence).
assert(In:live node)by(destruct Lc as[E1|I];[contradiction|exact I]).
rewrite Ynk in Tl by exact GN.
pose proof(reached_child _ _ _ _ _ _ AtT(branch_run _ _ _ s0 _ GN))as AtK;cbn in AtK.
unfold Ydpc in Tl,AtK.
destruct(Yd3 _ _ _ _ _ _ Tl)as(vk&u&Ek&Body& ->).
destruct(Y5J s0(strlit "node")node 0 vk Nd0 Ek)as(tag& -> &Mt).
pose proof(reached_child _ _ _ _ _ _ AtK(dec_run _ _ _ _ s0 _ Ek eq_refl))as At1.
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=Ynl(kinds node)).
{ destruct Mem as((Graph&_) &_);destruct(Graph node In)as(T&_);change(memory s0 node)with(memory s node)in Mt;rewrite Mt in T;exact T. }
subst tag.
set(s1:=set_var(strlit "k")(ValWord(Ynl(kinds node)))s0)in*.
assert(Inv1:Ydpi s1 h hp out sec live kinds lo key klen level node top sp fp fs qs)by(apply Ydpq;[discriminate..|exact Inv0]).
assert(K1:Ya s1(strlit "k")(Ynl(kinds node)))by apply YaS.
assert(C1:code s1=Yi)by exact C.
destruct(Ya5 _ _ _ _ Body)as(u1&Gd&Rest1).
assert(G0:eval s1(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(Ynl(kinds node)=n2w 0)then n2w 1 else n2w 0)))by(pose proof K1 as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
assert(NH:kinds node<>hashed_block).
{ intro Hk;rewrite Hk in G0;cbn in G0.
refine(YdmP(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))[panLang.Const(n2w 2)]s1 u1(n2w 1)C _ _ Gd); [exact G0|intro E1;apply(f_equal w2n)in E1;vm_compute in E1;discriminate E1]. }
pose proof(YIy _ _ s1 u1 C Gd)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Gd))as At2.
destruct(Ya5 _ _ _ _ Rest1)as(s2&Iv&Disp).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Iv))as AtD.
pose proof Inv1 as(_&_&_&_&_&_&_&_&_&Nd1&_).
destruct(Ybiw s1 s2 node C Nd1 Iv)as(Gl2&_).
destruct(YdpX s1 s2 h hp out sec live kinds lo node C Pool Paths In Nd1 Iv)as(P2&Q2&L2&D2&B2&Chg2&K2).
assert(Hi2:forall a,w2n hp<=w2n a ->memory s2 a=memory s a).
{ intros a A;destruct(decide(memory s2 a=memory s1 a))as[E1|X];[exact E1|exfalso].
destruct(Chg2 a X)as(n&I&Lw&Up);pose proof(proj1 Blocks n I);lia. }
assert(Step01:Ydoh s s2 h hp out sec live kinds lo hp live kinds).
{ split;[exact P2|split;[exact Q2|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact K2|split;[constructor;[exact Hi2|intros a _ Clear;destruct(decide(memory s2 a=memory s1 a))as[Yes|No];[exact Yes|exact(False_rect _(Clear(Chg2 a No)))]]|split;[exact D2|split;[exact B2|exact Lim]]]]]]]]]. }
assert(Inv2:Ydpi s2 h hp out sec live kinds lo key klen level node top sp fp fs qs).
{ destruct Inv1 as(_&_&_&_&Ks1&_&K' &Kl' &Lv' &_&Tp' &_&St' &Ok' &_&SP' &FP' &_).
split;[exact P2|split;[exact Q2|split;[exact Lo|split;[exact Lim|split;[exact(K2 _ _ Ks1)|split;[exact Le|]]]]]].
unfold Ya in K',Kl',Lv',Nd1,Tp'.
split;[unfold Ya;rewrite L2;exact K'|split;[unfold Ya;rewrite L2;exact Kl'|split;[unfold Ya;rewrite L2;exact Lv'|]]].
split;[unfold Ya;rewrite L2;exact Nd1|split;[unfold Ya;rewrite L2;exact Tp'|split;[exact Lc|split]]].
- exact(YdpG(memory s)(memory s2)top fs(fun a A=>Hi2 a ltac:(lia))St).
- split;[exact(Ydph s1 s2 hp hp live kinds lo fs K2 Ok')|split;[exact Tr|]].
split;[rewrite Gl2;exact SP'|split;[rewrite Gl2;exact FP'|split;[exact Rg|split;[exact SS|split;[exact SE|]]]]].
split;[exact(Yb94(memory s)(memory s2)qs(w2n sp)DS(fun a A=>Hi2 a ltac:(lia)))|exact(conj TQ Ln)]. }
pose proof Inv2 as(_&_&_&_&_&_&_&_&_&Nd2&Tp2&_&St2&Ok2&_).
assert(Go2:Ya s2(strlit "go")(n2w 0))by(unfold Ya;rewrite L2;exact(Yat s0(strlit "k")_(strlit "go")(n2w 0)ltac:(discriminate)Go0)).
assert(K2w:Ya s2(strlit "k")(Ynl(kinds node)))by(unfold Ya;rewrite L2;exact K1).
assert(G1:eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(Ynl(kinds node)=n2w 1)then n2w 1 else n2w 0)))by(pose proof K2w as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
assert(G2:eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(Ynl(kinds node)=n2w 2)then n2w 1 else n2w 0)))by(pose proof K2w as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
  assert(StopSame:forall t',memory t'=memory s2 ->globals t'=globals s2 ->memaddrs t'=memaddrs s2 ->be t'=be s2 ->forall r,Ya t'(strlit "res")r ->(r=node \/r=n2w 0) ->Ya t'(strlit "go")(n2w 0) ->Ya t' YbB top ->Ydpn s t' h hp out sec live kinds lo top fs).
{ intros t' Mm Gg Dd Bb r Rs Rv Gt Tt.
destruct(Ydok s2 t' h hp out sec live kinds lo Mm Gg Dd Bb P2 Q2)as(P3&Q3&K3).
exists hp,live,kinds,r;split;[exact(Ydoj s s2 t' h hp out sec live kinds lo hp live kinds hp live kinds Step01(Ydol s2 t' h hp out sec live kinds lo Mm Gg Dd Bb P2 Q2 Lim))|].
split;[exact Gt|split;[exact Rs|split;[destruct Rv as[->| ->];[right;exact In|now left]|split]]].
- exact(Ydpr s hp hp live kinds lo fs node r Ok Tr ltac:(destruct Rv as[->| ->];[now right;left|now left])).
- split;[exact Tt|split;[rewrite Mm;exact St2|exact(Ydph s2 t' hp hp live kinds lo fs K3 Ok2)]]. }
destruct(kinds node)eqn:Kn;[contradiction| | |].
+left.
assert(G1':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(n2w 1)))by(rewrite G1;vm_compute;reflexivity).
rewrite Yrw in Disp by exact G1'.
assert(C2:code s2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Iv);exact C).
destruct(Ydpf s2 _ node C2 Nd2 Disp)as(Mm&Gg&Dd&Bb& (r&Rs&Rv) &Kp).
apply Ydpp;[discriminate..|].
apply(StopSame _ Mm Gg Dd Bb r Rs Rv);[apply Kp;[discriminate|discriminate|exact Go2]|apply Kp;[discriminate|discriminate|exact Tp2]].
+assert(G1':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(n2w 0)))by(rewrite G1;vm_compute;reflexivity).
assert(G2':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(n2w 1)))by(rewrite G2;vm_compute;reflexivity).
rewrite Ynk in Disp by exact G1';rewrite Yrw in Disp by exact G2'.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ s2 _ G1'))as AtE1;cbn in AtE1.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ s2 _ G2'))as AtE;cbn in AtE.
destruct(Ydpl start s2 _ h hp out sec live kinds lo key klen level node top sp fp fs qs M B AtE Inv2 In Nz Kn Disp)as[(Mm&Gg&Dd&Bb&Rs&Kp)|(q&child&seg&sl&Inv3&Go3&Stay)].
*left;apply Ydpp;[discriminate..|].
apply(StopSame _ Mm Gg Dd Bb node Rs(or_introl eq_refl));[apply Kp;[discriminate..|exact Go2]|apply Kp;[discriminate..|exact Tp2]].
*right;exists(level+sl)%w,child,q,q,((node,DExt seg sl)::fs),(q::qs).
split;[apply Ydpo;[discriminate..|exact Inv3]|split;[apply YcJ;[discriminate|exact Go3]|]].
intros a Low Clear;pose proof Step01 as(_&_&_&_&_&_&Frame&_);exact(eq_trans(Stay a Low)(deletion_older Frame a Low Clear)).
+assert(G1':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(n2w 0)))by(rewrite G1;vm_compute;reflexivity).
assert(G2':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))by(rewrite G2;vm_compute;reflexivity).
rewrite Ynk in Disp by exact G1';rewrite Ynk in Disp by exact G2'.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ s2 _ G1'))as AtE1;cbn in AtE1.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ s2 _ G2'))as AtB;cbn in AtB.
destruct(Ydpm start s2 _ h hp out sec live kinds lo key klen level node top sp fp fs qs M B AtB Inv2 In Nz Kn Disp)as[(hp' &more&ks&r&Step&Lr&Rr&Rs&Kp)|(q&child&i&Inv3&Go3&Stay)].
*left;apply Ydpp;[discriminate..|].
pose proof Step as(_&_&Gh&_&_&_&Above&_&_&Lim').
exists hp',more,ks,r;split;[exact(Ydoj s s2 _ h hp out sec live kinds lo hp live kinds hp' more ks Step01 Step)|].
split;[apply Kp;[discriminate|discriminate|exact Go2]|split;[exact Rs|split;[exact Lr|split]]].
-- exact(Ydpr s hp hp live kinds lo fs node r Ok Tr ltac:(destruct Rr as[->|R];[now right;left|now right;right])).
-- split;[apply Kp;[discriminate|discriminate|exact Tp2]|split].
++exact(YdpG(memory s2)_ top fs(fun a A=>Above a ltac:(lia))St2).
++exact(YdpH s2 _ h hp out sec live kinds lo hp' more ks hp fs Step Ok2).
*right;exists(level+n2w 1)%w,child,q,q,((node,DBranch i)::fs),(q::qs).
split;[apply Ydpo;[discriminate..|exact Inv3]|split;[apply YcJ;[discriminate|exact Go3]|]].
intros a Low Clear;pose proof Step01 as(_&_&_&_&_&_&Frame&_);exact(eq_trans(Stay a Low)(deletion_older Frame a Low Clear)).
Qed.
Lemma Ydpt {F}(s:state 64 F)h hp out sec live kinds lo key klen level node top sp fp fs qs:Ydpi s h hp out sec live kinds lo key klen level node top sp fp fs qs ->Ydpi(dec_clock s)h hp out sec live kinds lo key klen level node top sp fp fs qs.
Proof.
intros(Pool&Paths&Lo&Lim&Ks&Le&K&Kl&Lv&Nd&Tp&Lc&St&Ok&Tr&R).
exact(conj Pool(conj Paths(conj Lo(conj Lim(conj Ks(conj Le(conj K(conj Kl(conj Lv(conj Nd(conj Tp(conj Lc(conj St(conj(Ydph s(dec_clock s)hp hp live kinds lo fs(fun _ _ X=>X)Ok)(conj Tr R))))))))))))))).
Qed.
  Theorem Ydpu {F}(start:state 64 F)h out sec lo key klen:mapped start ->base_addr start=n2w sourceBase ->forall s t hp live kinds level node top sp fp fs qs,reached QG.entry_call start YOM s ->Ydpi s h hp out sec live kinds lo key klen level node top sp fp fs qs ->Ya s(strlit "go")(n2w 1) ->evaluate(YOM,s)=(None,t) ->exists hp' more ks r top' fs',YnO t h hp' out sec more ks/\YhG t(w2n hp')lo more ks/\ w2n hp<=w2n hp' /\w2n hp'<=w2n Yy/\(forall n,live n ->more n/\ks n=kinds n) /\(forall n,more n ->live n \/w2n hp<=w2n n) /\ Ya t(strlit "res")r/\YfX more r/\YdpF fs' r/\Ya t YbB top' /\dl_stack(memory t)top' fs' /\dl_ok t hp' hp more ks lo fs' /\(forall a,w2n a+8<=w2n hp ->~YxJ live kinds a ->memory t a=memory s a).
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds level node top sp fp fs qs At Inv Go E.
unfold YOM in At,E.
assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(YiF,dec_clock s))as[[o|]u]eqn:Row.
- assert(Q:ordinary_with_bytes YiF=true)by(vm_compute;reflexivity).
pose proof(YfU YiF Q _ _ _ Row)as Qo;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start YiF(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
destruct(Ydps start(dec_clock s)u h hp out sec live kinds lo key klen level node top sp fp fs qs M B Site(Ydpt s h hp out sec live kinds lo key klen level node top sp fp fs qs Inv)Row)as[(hp' &more&ks&r&Step&Go0&Rs&Lr&Tr&Tp&St&Ok)|(level' &node' &top' &sp' &fs' &qs' &Inv' &Go1&Stay)].
+assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(cbn[Yd1 Yvt eval];rewrite Go0;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-.
destruct Step as(P&Q&Gh&Fr&Sm&_&Frame&_&_&Lim').
exists hp',more,ks,r,top,fs;split;[exact P|split;[exact Q|split;[exact Gh|split;[exact Lim'|split;[exact Sm|split;[exact Fr|split;[exact Rs|split;[exact Lr|split;[exact Tr|split;[exact Tp|split;[exact St|exact(conj Ok(deletion_older Frame))]]]]]]]]]]].
+assert(Next:reached QG.entry_call start(While Yd1 YiF)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(IH(clock u)ltac:(lia)u eq_refl t hp live kinds level' node' top' sp' fp fs' qs' Next Inv' Go1 E)as(hp' &more&ks&r&tp&records&P&Q&Rise&L&Same&Born&R&Ch&Tr&Tp&Stack&Ok&Rest).
exists hp',more,ks,r,tp,records;split;[exact P|split;[exact Q|split;[exact Rise|split;[exact L|split;[exact Same|split;[exact Born|split;[exact R|split;[exact Ch|split;[exact Tr|split;[exact Tp|split;[exact Stack|split;[exact Ok|]]]]]]]]]]]];intros a Low Clear;exact(eq_trans(Rest a Low Clear)(Stay a Low Clear)).
Qed.
Import QaKl Qb6.
Definition Ydpv:prog 64:=Dec YbB One(panLang.Const(n2w 0))(Dec(strlit "res")One(panLang.Const(n2w 0))(Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq YOM(Seq(While Yig YoJ)(panLang.Return(lv "res")))))).
Lemma Ydpw:Yh guestFn__mpt_delete_node_body=Ydpv.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydpx {F}(a b:state 64 F)w:evaluate(YOM,a)<>(Some(panSem.Return w),b).
Proof. intro R;assert(Q:ordinary_with_bytes YOM=true)by(vm_compute;reflexivity);exact(YfU YOM Q _ _ _ R). Qed.
Lemma Ydpy {F}(a b:state 64 F)w:evaluate(While Yig YoJ,a)<>(Some(panSem.Return w),b).
Proof. intro R;assert(Q:ordinary_with_bytes(While Yig YoJ)=true)by(vm_compute;reflexivity);exact(YfU _ Q _ _ _ R). Qed.
  Theorem Ydpz {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level node ret:mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YUF lo<=w2n hp ->YrH s(w2n hp)lo live kinds key klen ->w2n level<=w2n klen ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "klen")klen ->Ya s(strlit "level")level ->YfX live node ->evaluate(Yh guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->exists hp2 more ks r,ret=ValWord r/\YnO t h hp2 out sec more ks/\YhG t(w2n hp2)lo more ks/\ w2n hp<=w2n hp2/\(forall n,live n ->more n/\ks n=kinds n) /\(forall n,more n ->live n \/w2n hp<=w2n n) /\YfX more r/\(forall a,w2n a+8<=w2n hp ->~YxJ live kinds a ->memory t a=memory s a).
Proof.
intros M B Sites At Pool Paths Lo Ks Le Nd K Kl Lv Lc Run.
destruct(YcH8 start s M B Sites At)as(hp1&fp&sp& (Hp1&Fp&Sp) &Ord).
pose proof Pool as(Hp&_).
unfold Yn in Hp;rewrite Hp in Hp1;injection Hp1 as<-.
destruct Ord as(OB&OH&OF&OS&OE&_).
assert(HLs:w2n Yy=scratchStart)by(vm_compute;reflexivity).
rewrite Ydpw in Run,At;unfold Ydpv in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(We:forall k w,k<>YbB ->k<>strlit "res" ->k<>strlit "go" ->Ya s k w ->Ya entry k w).
{ intros k w X1 X2 X3 W;unfold entry;apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]. }
assert(Inv:Ydpi entry h hp out sec live kinds lo key klen level node(n2w 0)sp fp[][]).
{ split;[exact Pool|split;[exact Paths|split;[exact Lo|split;[lia|split;[exact Ks|split;[exact Le|]]]]]].
split;[apply We;[discriminate..|exact K]|split;[apply We;[discriminate..|exact Kl]|split;[apply We;[discriminate..|exact Lv]|]]].
split;[apply We;[discriminate..|exact Nd]|].
split;[unfold entry;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]|].
split;[exact Lc|split;[reflexivity|split;[exact Logic.I|split;[exact Logic.I|]]]].
split;[exact Sp|split;[exact Fp|split;[change scratchStart with 2952790016 in OF;lia|split;[exact OF|split;[exact OE|]]]]].
split;[exact Logic.I|split;[reflexivity|reflexivity]]. }
assert(Go:Ya entry(strlit "go")(n2w 1))by(unfold entry;apply YaS).
destruct(YdO _ _ _ _ _(fun a b w=>Ydpx a b w)Run)as(m&Lp&R2).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as AtL.
destruct(Ydpu start h out sec lo key klen M B entry m hp live kinds level node(n2w 0)sp fp[][]AtL Inv Go Lp)as(hp' &more&ks&r&top' &fs' &P&Q&Gh&Lim' &Sm&Fr&Rs&Lr&Tr&Tp&St&Ok&Descent).
destruct(YdO _ _ _ _ _(fun a b w=>Ydpy a b w)R2)as(m2&Uw&Ret).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Lp))as AtR.
pose proof(reached_child _ _ _ _ _ _ AtR(seq_left_run _ _ _))as AtU.
destruct(YdpN start h out sec lo hp M B m m2 hp' more ks top' fs' r AtU P Q ltac:(lia)Gh Lim' Tp Rs St Ok Lr Tr Uw)as(hp2&more2&ks2&r2& (P2&Q2&G2&F2&S2&_&Unwind&_) &R2' &L2&_).
destruct(YmR m2 _(lv "res")r2 ret R2' Ret)as(-> & ->).
exists hp2,more2,ks2,r2;split;[reflexivity|split;[exact P2|split;[exact Q2|split;[lia|split]]]].
- intros n I;destruct(Sm n I)as(Mn&Kn);destruct(S2 n Mn)as(Mn2&Kn2);split;[exact Mn2|congruence].
- split;[|split;[exact L2|]].
2:{ intros a Low Clear;change(memory m2 a=memory s a);rewrite(deletion_older Unwind a ltac:(lia));[exact(Descent a Low Clear)|].
intros(n&I&Cell);destruct(Fr n I)as[Old|New];[apply Clear;exists n;rewrite<-(proj2(Sm n Old));auto|lia]. }
intros n I;destruct(F2 n I)as[J|J];[destruct(Fr n J)as[X|X];[now left|right;lia]|right;lia].
Qed.
End QanQ.
Module QanR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qan2 Qan0 Qamz QanE Qamw Qan1 Qamo QanL QanK QanI Q3G QRN Qali Qalh QanQ QamA Qai QJ SiteTracker QQ QG QT QeS QU Qca.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.Qamw.scalar_site.
Definition Ydq0 {F}(start:state 64 F):Prop:=forall en s h out buf,reached QG.entry_call start replay en ->lreach replay en Yva s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->YUA Yva s(fun st=>YdnP st h out(n2w 1)buf)YdnT.
Lemma Ydq1 {F}(start en caller:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YdoR start ->Ydq0 start ->reached QG.entry_call start replay en ->lreach replay en p caller ->(p=scalar \/p=YdnT) ->exists h out buf,Ya caller(strlit "mpt")h/\Ya caller(strlit "vbuf")buf/\w2n buf+96<dimword 64/\ w2n h+16<=w2n buf/\YdnP caller h out(n2w 1)buf.
Proof.
intros M B P S Registry Delete Outer At Mark.
assert(Target:Ydne p=true/\ProofBatch0064.Qan0.YdnV p=true)by(destruct Mark as[->| ->];split;reflexivity).
destruct(Registry en Outer)as(ws&hp&lo&hi&Floor&Space&Heap&Lim&Fit&Hi&Ws&Layout&Frames).
destruct(YdoB start en caller ws hp lo hi p M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At(proj1 Target))as(s&h&out&buf&Visit&Tail&H&Buf&Cap&Room&Init).
destruct ProofBatch0064.Qan0.pass_checked as(_&MH&VH&_).
exists h,out,buf;split;[unfold Ya;rewrite(YjI _ _ _ _ _ MH Tail);exact H|].
split;[unfold Ya;rewrite(YjI _ _ _ _ _ VH Tail);exact Buf|split;[exact Cap|split;[exact Room|]]].
exact(YdnZ start en s caller h out(n2w 1)buf p M B Outer Visit H Buf Cap Room(Delete en s h out buf Outer Visit H Buf Cap Room)Init Tail(proj2 Target)).
Qed.
Local Definition storage_set(p:prog 64):=match p with|Call _ f(Var Local m::_)=>bool_decide(f=strlit "mpt_set") &&bool_decide(m=strlit "mpt")|_=>false end.
Local Example actual_setters:List.filter storage_set(subs replay)=[storage_insert_site;YdnT].
Proof. vm_compute;reflexivity. Qed.
Theorem Ydq2 {F}(start en caller:state 64 F)kind a b c d:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YdoR start ->Ydq0 start ->reached QG.entry_call start replay en ->lreach replay en(Call kind(strlit "mpt_set")[Var Local(strlit "mpt");a;b;c;d])caller ->exists h hp out root live kinds ptr len,Ya caller(strlit "mpt")h/\ eval caller c=Some(ValWord ptr) /\eval caller d=Some(ValWord len) /\ YnN caller h hp out root(n2w 1)live kinds/\YB1 hp h kinds live ptr len.
Proof.
intros M B P S Registry Delete Outer At.
pose proof(lreach_sub _ _ _ _ At)as In.
match type of In with List.In ?p _=>assert(Seen:List.In p(List.filter storage_set(subs replay)))by(apply filter_In;split;[exact In|reflexivity])end.
rewrite actual_setters in Seen;destruct Seen as[Eq|[Eq|[]]];injection Eq as<- <- <- <- <-.
- destruct(YdnM start en caller M B Outer At)as(st&Scalar&Info).
destruct(Ydq1 start en st scalar M B P S Registry Delete Outer Scalar(or_introl eq_refl))as(h&out&buf&H&Buf&Cap&Room&hp&root&live&kinds&Fit&Graph&Paths&Away).
destruct(Info h hp out root(n2w 1)live kinds buf _ H Buf Cap Graph Paths Away)as(n&_&Ptr&Len&Handle&End&_&Value).
do 8 eexists;exact(conj Handle(conj Ptr(conj Len(conj End Value)))).
- destruct(Ydq1 start en caller YdnT M B P S Registry Delete Outer At(or_intror eq_refl))as(h&out&buf&H&_&_&_&hp&root&live&kinds&_&Graph&_).
do 8 eexists;exact(conj H(conj eq_refl(conj eq_refl(conj Graph(YdpW hp h kinds live))))).
Qed.
Definition Ydq3 {F}(start:state 64 F):Prop:=forall en caller kind a b c d,reached QG.entry_call start replay en ->lreach replay en(Call kind(strlit "mpt_set")[Var Local(strlit "state_mpt");a;b;c;d])caller ->exists h,Ya caller(strlit "state_mpt")h/\YcIM caller h.
Theorem Ydq4 {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YdoR start ->Ydq0 start ->Ydq3 start ->YcIm start.
Proof.
intros M B P S Registry Delete Accounts kind key a b c d caller Which At.
destruct(YdoP start caller kind key a b c d(proj1 M)Which At)as(en&Outer&Site).
destruct Which as[->| ->];[exact(Accounts en caller kind a b c d Outer Site)|].
destruct(Ydq2 start en caller kind a b c d M B P S Registry Delete Outer Site)as(h&hp&out&root&live&kinds&ptr&len&H&_&_&Graph&_).
exists h;split;[exact H|apply YdoQ;exists hp,out,root,(n2w 1),live,kinds;exact Graph].
Qed.
End QanR.
Module QanS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbg QQ.
Import lemmas.
Import QoR Qpt.
Import Parameters.
Import QNL QvA Qvb QaQ Qr9 QgM QaP QdH Qb6 Qa1 Qgh.
Import QR5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qak QaM1 QaB QAT QZs QanQ Qami QanO QanP Qamh Qali Qam7 QamA QaLx.
Definition Ydq5:prog 64:=match Y9R with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Ydq6:Y9R=DecCall(strlit "mark")One(strlit "scratch_mark")[]Ydq5.
Proof. vm_compute;reflexivity. Qed.
Import QLW Qae.
Import alignment.
Lemma Y2O {F} kind f args(s t:state 64 F):evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|];[rewrite Z in E|];discriminate E.
Qed.
  Lemma Ydq7 {F}(s t:state 64 F)h hp out sec live kinds lo:memory t=memory s ->(forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YnO t h hp out sec live kinds/\YhG t(w2n hp)lo live kinds.
Proof.
intros Mm G D Be(P&O&R&K&Kn&Ap&Blocks&Fl&Mem&Sec)Paths.
split.
- split;[unfold Yn in*;rewrite G by discriminate;exact P|split;[rewrite G by discriminate;exact O|]].
split;[exact R|split;[exact K|split;[exact Kn|split;[exact Ap|split;[exact Blocks|split;[exact Fl|split;[rewrite Mm;exact Mem|rewrite Mm;exact Sec]]]]]]].
- apply(YdkZ s t(w2n hp)lo live kinds(w2n_lt hp)D Be);[intros a X;exfalso;apply X;rewrite Mm;reflexivity|intros;rewrite Mm;split;reflexivity|exact Paths].
Qed.
  Theorem Ydq8 {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level node ret:mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start Y9R s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YUF lo<=w2n hp ->YrH s(w2n hp)lo live kinds key klen ->w2n level<=w2n klen ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "klen")klen ->Ya s(strlit "level")level ->YfX live node ->evaluate(Y9R,s)=(Some(panSem.Return ret),t) ->exists hp2 more ks r,ret=ValWord r/\YnO t h hp2 out sec more ks/\YhG t(w2n hp2)lo more ks/\ w2n hp<=w2n hp2/\(forall n,live n ->more n/\ks n=kinds n) /\(forall n,more n ->live n \/w2n hp<=w2n n) /\YfX more r/\(forall a,w2n a+8<=w2n hp ->~YxJ live kinds a ->memory t a=memory s a).
Proof.
intros M B Sites At Pool Paths Lo Ks Le Nd K Kl Lv Lc E.
pose proof(YN _ _(proj1 M)_ _ At)as C.
rewrite Ydq6 in E,At.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&mark&z&last&Args&Look&_&Mark&_&Next&Tail& ->).
cbn in Args;injection Args as<-.
pose proof(Yal _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->.
apply return_state in Mark;subst z.
unfold Ydq5 in Next,Tail;cbn in Next,Tail.
do 2(lazymatch type of Tail with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ Next(dec_run k One e q en _ eq_refl eq_refl))as Next2;clear Tail Next;rename BodyRun into Tail;rename Next2 into Next end).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;destruct(YdO a b caller end_ ret ltac:(intros x y v R;destruct(YcKj _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
pose proof(reached_child _ _ _ _ _ _ Next(seq_left_run _ _ _))as AtT.
pose proof(Y2O _ _ _ caller mid Try)as Ck.
destruct(YcKj _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Wc:forall k w,k<>strlit "mark" ->k<>strlit "e" ->k<>strlit "res" ->Ya s k w ->Ya caller k w).
{ intros k w X1 X2 X3 W;unfold caller,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _);[congruence|]);exact W. }
assert(Visit:reached QG.entry_call start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact AtT|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact Ck]]]. }
cbn[extra.OPT_MMAP eval]in A.
assert(Nc:Ya caller(strlit "node")node)by(apply Wc;[discriminate..|exact Nd]).
assert(Kc:Ya caller(strlit "key")key)by(apply Wc;[discriminate..|exact K]).
assert(Klc:Ya caller(strlit "klen")klen)by(apply Wc;[discriminate..|exact Kl]).
assert(Lvc:Ya caller(strlit "level")level)by(apply Wc;[discriminate..|exact Lv]).
rewrite Nc,Kc,Klc,Lvc in A.
injection A as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YPB,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
assert(Cc:code caller=Yi)by exact C.
unfold lookup_code in L;rewrite Cc,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Hw:Ya entry(strlit "node")node/\Ya entry(strlit "key")key/\Ya entry(strlit "klen")klen/\Ya entry(strlit "level")level).
{ unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N1&K1&Kl1&Lv1).
destruct(Ydpz start entry finish h hp out sec live kinds lo key klen level node rv M B Sites Visit Pool Paths Lo Ks Le N1 K1 Kl1 Lv1 Lc Inner)as(hp2&more&ks&r& -> &P&Q&Gh&Sm&Fr&Lr&Keep).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in*;destruct(YaG a b done_ last ret eq_refl End)as(u&Release&Return)end.
assert(Cf:code done_=Yi)by(change(code finish=Yi);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcKk done_ u _ Cf Release)as(Loc&Memory&Globals).
destruct(evaluate_invariants _ _ _ _ Release)as(Dom&_&Endian&_).
assert(Res:Ya u(strlit "res")r)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YmR u _(Var Local(strlit "res"))r ret Res Return)as(-> & ->).
destruct(Ydq7 done_ u h hp2 out sec more ks lo Memory Globals Dom Endian P Q)as(P' &Q').
exists hp2,more,ks,r;split;[reflexivity|split;[exact P'|split;[exact Q'|split;[exact Gh|split;[exact Sm|split;[exact Fr|split;[exact Lr|]]]]]]].
intros a Low Clear;change(memory u a=memory s a);rewrite Memory;exact(Keep a Low Clear).
Qed.
  Theorem Ydq9 {F}(start s t:state 64 F)h hp out node sec live kinds key len region:mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start YzH s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YnN s h hp out node sec live kinds ->FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) ->YhG s(w2n hp)region live kinds ->YUF region<=w2n hp ->YUF region<=w2n key ->aligned 3 key ->YcKX s(w2n hp)live kinds key len ->evaluate(YzH,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\exists next more ks,YnO t h next out sec more ks/\YhG t(w2n next)region more ks/\Ydmk hp live kinds next more ks/\YfX more r/\(forall a,w2n a+8<=w2n hp ->~YxJ live kinds a ->memory t a=memory s a).
Proof.
intros M B Sites At H Old G Pair Region LoH KLo KAl Buf E.
destruct G as(Hp&Out&Room&Low&Above&Apart&Blocks&Floor&Mem&Handle&Valid&SP&PA).
destruct Handle as(_&Sec).
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
pose proof(YN _ _(proj1 M)_ _ At)as C.
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0)]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Hw:Ya entry(strlit "node")node/\Ya entry(strlit "key")key/\Ya entry(strlit "klen")len/\Ya entry(strlit "level")(n2w 0)).
{ unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N&K&Kl&Lv).
assert(Fit:w2n key+w2n len<dimword 64).
{ destruct(proj1 Buf)as[->|(F1&_)];[pose proof(w2n_lt key);change(w2n(@n2w 64 0))with 0;lia|pose proof(w2n_lt hp);lia]. }
assert(Pool:YnO entry h hp out sec live kinds)by exact(conj Hp(conj Out(conj Room(conj Low(conj Above(conj Apart(conj Blocks(conj Floor(conj Mem Sec))))))))).
assert(Ks:YrH entry(w2n hp)region live kinds key len)by(split;[exact(proj1 Buf)|split;[exact(proj2 Buf)|intros a Ca;apply YdkW;exact(Ydmr key len _ a KAl KLo Fit Ca)]]).
destruct(Ydq8 start entry z h hp out sec live kinds region key len(n2w 0)node v M B Sites Visit Pool Region LoH Ks ltac:(change(w2n(@n2w 64 0))with 0;lia)N K Kl Lv Valid Run)as(hp2&more&ks&r& -> &P2&Q2&Rise&Same&Born&L2&Keep).
exists r;split;[apply Yat;[discriminate|exact H]|split;[apply YaS|]].
exists hp2,more,ks;exact(conj P2(conj Q2(conj(conj Rise(conj Same Born))(conj L2 Keep)))).
Qed.
End QanS.
Module QanT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QMe QQY QQ2 Qan QaQ QgF QKX.
Import Parameters.
Import Qwi QoR QgM.
Import QaX QAT QbX QvA QGF Qwi QAr.
Import alignment.
Import Qae.
Theorem YdqA {F}(start st before:state 64 F)handle hp out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")handle ->Yn st hp ->FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+32<=w2n hp ->child_run setter_body st YQ2 before ->forall a,Yg2 out<=w2n a ->w2n a+8<=w2n hp ->memory before a=memory st a.
Proof.
intros M B Site Hm Hp Out Room Edge.
destruct(YcFV start st M B Site)as(h&n&Ptr&Lim&K&Fit);unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YcFq start st setter_body M B eq_refl Site)as(Layout&o&_&Output&x&X&Span).
rewrite Out in Output;injection Output as<-;rewrite Hp in X;injection X as<-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YcFt entry z hp n val YcZ YcY YG out)as Transfer.
assert(Window:forall a,Yg2 out<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=Yjx a(memory st a)).
assert(Foot:owned_below frame hp)by(intros x0 ->;exact Hi).
assert(Safe:YzR frame YcZ YcY out).
{ apply YcGN;intros x0 ->;exact Lo. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
exact Window.
Qed.
End QanT.
Module QanU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qali Qama QamA Qami Qamk QJ Qaf QG QQ QKX QvA QaX QU QN QT QGF QZr QaL8 QaM QaB Qa1 Qwi QbN QgX QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QanS QanQ Qb6 QanT Q0k QZs.
Theorem YdqB {F}(start s t:state 64 F)h hp out root sec live kinds end_ ret low:Yg2 out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")(n2w 0) ->Ya s(strlit "vlen")(n2w 0) ->YnN s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->YhG s(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists next r more ks,YnN t h next out r sec more ks/\ YhG t(w2n next)(OutsideInterval low(w2n h)end_)more ks/\ Ydmk hp live kinds next more ks/\ forall w,Yg2 out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~YxJ live kinds w ->memory t w=memory s w.
Proof.
intros FloorBound Below M B Sites At H P L Graph Gap Room Paths Run.
set(region:=OutsideInterval low(w2n h)end_)in*.
assert(Fit:YUF region<=w2n hp).
{ unfold region;cbn[YUF];destruct Graph as(_&_&_&Low&_);lia. }
destruct(YcIr _ _ _ _ _ _ _ _ Run)as(en&last&Edge&Tail& ->).
pose proof Graph as(_&Hash&_&Above&_).
pose proof(YdqA start s en h hp out M B At H(proj1 Graph)Hash ltac:(unfold Yg2 in Above;lia)Edge)as Older.
destruct(Ydlb start s en h hp out root sec live kinds(n2w 0) (n2w 0)region M B At H Graph(YdpW hp h kinds live)Paths Fit Edge)as(Hm&top&len&Data&Value&Key&Fresh&Al&Buf&Grow&Region).
assert(Locs:Ya en(strlit "vptr")(n2w 0) /\Ya en(strlit "vlen")(n2w 0)).
{ destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr&Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&endstate&Read&Rest& ->).
destruct(YDA _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcGL en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_&_&_&_&_&_&_&_&_& (R&_) &_);exact R. }
rewrite Cell in Stored;injection Stored as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in*;destruct(YaG p q caller endstate ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h/\Ya caller(strlit "root")old/\Ya caller(strlit "vptr")(n2w 0) /\Ya caller(strlit "vlen")(n2w 0) /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah&Ar&Ap&An&Ak).
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YzH Ys5,caller)=(None,before))in Step;assert(G:eval caller guard=Some(ValWord(n2w 1)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(Yrw _ _ _ _ G)in Step.
destruct(Ydq9 start caller before h top out old sec live kinds hp len region M B Sites Visit Ah Ar Data Ak Region ltac:(lia)Fresh Al Buf Step)as(r&Hret&Rret&next&more&ks&Pool&New& (Rise&Same&Born) &Child&Outside).
destruct(Ydmu before endstate h next out r sec more ks ret end_ low FloorBound Hret Rret Pool New Child Gap Store)as(Done&Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|split;[|]]].
2:{ intros w Lo Hi Away Clear;destruct(YcIo before endstate h r ret Hret Rret Store)as(_&_&Writes).
change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite(Outside w ltac:(lia)Clear);exact(Older w Lo Hi). }
split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]].
Qed.
End QanU.
Module QanV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QanU Qb6 Qali QamA Qami Qr8 QJ Qaf QG QQ QvA QaX QU QN QT QGF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example setter_decl:FLOOKUP Yi(strlit "mpt_set")=Some( [(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(setter_body,One)).
Proof. vm_compute;reflexivity. Qed.
Import QZs.
Theorem YdqC {F}(start caller last:state 64 F)kind m address keylen body ls rt ret h hp out root sec live kinds end_ low:let args:=[Var Local m;address;keylen;panLang.Const(n2w 0);panLang.Const(n2w 0)]in Yg2 out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->Ya caller m h ->YnN caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->YhG caller(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->exists next r more ks,YnN last h next out r sec more ks/\ YhG last(w2n next)(OutsideInterval low(w2n h)end_)more ks/\ Ydmk hp live kinds next more ks/\ forall w,Yg2 out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~YxJ live kinds w ->memory last w=memory caller w.
Proof.
intros args FloorBound Below M B Sites At Enter Run H Graph Gap Fit Paths.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YdG caller _ args body ls rt _ _ _ 0%nat _ _ C Enter setter_decl eq_refl eq_refl)as(handle& -> &Handle&Hm).
destruct(YdG caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter setter_decl eq_refl eq_refl)as(ptr&_&Pointer&Vp).
destruct(YdG caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter setter_decl eq_refl eq_refl)as(size&_&Size&Vn).
change(FLOOKUP(locals caller)m=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as<-.
injection Pointer as<-. injection Size as<-.
refine(YdqB start(set_locals ls(dec_clock caller))last h hp out root sec live kinds end_ ret low FloorBound Below M B Sites _ Hm Vp Vn Graph Gap Fit Paths Run).
exact(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)).
Qed.
Theorem YdqD {F}(start caller last:state 64 F)kind m address keylen body ls rt ret h hp out root sec live kinds end_ low:let args:=[Var Local m;address;keylen;panLang.Const(n2w 0);panLang.Const(n2w 0)]in Yg2 out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->Ya caller m h ->YnN caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->YhG caller(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->exists next r more ks,YnN last h next out r sec more ks/\ YhG last(w2n next)(OutsideInterval low(w2n h)end_)more ks/\ Ydmk hp live kinds next more ks.
Proof.
intros args Floor Below M B Sites At Enter Run H Graph Gap Fit Paths.
destruct(YdqC start caller last kind m address keylen body ls rt ret h hp out root sec live kinds end_ low Floor Below M B Sites At Enter Run H Graph Gap Fit Paths)as(n&r&l&k&G&P&Growth&_).
exists n,r,l,k;auto.
Qed.
Theorem YdqE {F}(start caller last:state 64 F)kind m address keylen body ls rt ret h hp out root sec live kinds end_:let args:=[Var Local m;address;keylen;panLang.Const(n2w 0);panLang.Const(n2w 0)]in mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->Ya caller m h ->YnN caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->YhG caller(w2n hp)(OutsideInterval(Yg2 out)(w2n h)end_)live kinds ->exists next r more ks,YnN last h next out r sec more ks/\ YhG last(w2n next)(OutsideInterval(Yg2 out)(w2n h)end_)more ks/\ Ydmk hp live kinds next more ks.
Proof.
intros args M B Sites At Enter Run H Graph.
pose proof Graph as(_&_&Room&Low&_).
exact(YdqD start caller last kind m address keylen body ls rt ret h hp out root sec live kinds end_ _(N.le_refl _)ltac:(lia)M B Sites At Enter Run H Graph).
Qed.
End QanV.
Module QanW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QanD Qamr Qamq Qamp QamG QamE QanR Qan2 Qan0 Qamz QanE Qamw Qan1 Qamo QamA QJ SiteTracker QQ QG QY QT QeS QU.
Import QanV Qb6 Qjy.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem YdqF {F}(start en s:state 64 F)h out sec:mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->YUA account_tail s(fun st=>YRf st h out sec)Ydn7.
Proof.
intros M B Sites Outer Visit H caller t At(hp&root&live&kinds&Graph&Paths)Run.
destruct(call_none _ _ _ _ Run)as(body&ls&rt&ret&last&Enter&Exec& ->).
assert(Reached:reached QG.entry_call start Ydn7 caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply Y8;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "state_mpt")h).
{ unfold Ya;rewrite(YjI _ _ _ _ _(proj2 ProofBatch0064.Qamq.account_checked)At);exact H. }
pose proof(proj1(proj2(proj2 Graph)))as Room.
destruct(YdqE start caller last(Some(None,None))(strlit "state_mpt")(Var Local(strlit "addr3"))(panLang.Const(n2w 20))body ls rt ret h hp out root sec live kinds(w2n h+16)M B Sites Reached Enter Exec Handle Graph ltac:(lia)Room Paths)as(next&r&more&ks&End&Safe&_).
exists next,r,more,ks;exact(conj End Safe).
Qed.
End QanW.
Module QanX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaWh QaC Qaj Qaf QJ Qab QsX Qalc QY QN QaVX Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Abbreviation YdqG:=(Yh guestFn_cache_get_root).
Local Definition read_cached_root:prog 64:=DecCall(strlit "r")One(strlit "ws_storage_root_of")[loc "addr"](panLang.Return(loc "r")).
Local Definition cache_root_tail:prog 64:=Seq(If(Cmp Equal(loc "has")(Const(n2w 0)))(panLang.Return(Var Global(strlit "empty_trie_root")))Skip)read_cached_root.
Local Example storage_root_frame_shape:Y8Y=DecCall(strlit "a")One(strlit "ws_get_account_optional")[loc "addr"]YcjP.
Proof. reflexivity. Qed.
Local Example cache_root_frame_shape:YdqG=DecCall(strlit "has")One(strlit "htab_has")[loc "cache";loc "addr"]cache_root_tail.
Proof. reflexivity. Qed.
Local Example storage_frame_decls:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YD8,One)) /\ FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Y8Y,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YdqH {F}(s t:state 64 F)p r:YmY(fun _=>false)p=true ->code s=Yi ->evaluate(p,s)=(r,t) ->Yj t=Yj s.
Proof.
intros Checked Code Run.
exact(YFJ p Checked s t r Code Run).
Qed.
Definition optional_account_frame {F}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop):Prop:=forall en fin ret,reached root start YD8 en ->evaluate(YD8,en)=(Some(panSem.Return ret),fin) ->P en ->P fin.
Theorem YdqI {F}(s t:state 64 F)ret(P:state 64 F->Prop):code s=Yi -> (forall a b,Yj b=Yj a ->P a ->P b) ->optional_account_frame Y8Y s P ->P s ->evaluate(Y8Y,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite storage_root_frame_shape in Run.
destruct(YTq _ _ _ _ _ Y8Y s s t ret ltac:(rewrite<-storage_root_frame_shape;apply reached_root)Run)as(vs&body&ls&rt&value&mid&last&_&Lookup&Enter&Body&Later&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ Code(proj1 storage_frame_decls)Lookup)as ->.
pose proof(Optional _ mid value Enter Body(Frame s(set_locals ls(dec_clock s))eq_refl Own))as Keep.
pose proof(YN _ _ Code _ _ Later)as C.
lazymatch type of Tail with evaluate(_,?next)=_=>set(z:=next)in*end.
pose proof(YdqH z last YcjP _ eq_refl C Tail)as Pure.
exact(Frame mid(YcX s last(strlit "a"))Pure Keep).
Qed.
Theorem YdqJ {F}(s t:state 64 F)ret(P:state 64 F->Prop):code s=Yi -> (forall a b,Yj b=Yj a ->P a ->P b) ->optional_account_frame YdqG s P ->P s ->evaluate(YdqG,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite cache_root_frame_shape in Run.
destruct(YTq _ _ _ _ _ YdqG s s t ret ltac:(rewrite<-cache_root_frame_shape;apply reached_root)Run)as(vs&body&ls&rt&value&mid&last&_&Lookup&Enter&Body&Later&Tail& ->).
set(z:=set_var(strlit "has")value(set_locals(locals s)mid))in*.
rewrite Code in Lookup.
pose proof(ProofBatch0064.Qalc.YdhD(strlit "htab_has")eq_refl vs body ls rt Lookup(set_locals ls(dec_clock s))mid(Some(panSem.Return value))Code Body)as Read.
assert(OwnZ:P z)by(exact(Frame s z Read Own)).
assert(CodeZ:code z=Yi)by exact(YN _ _ Code _ _ Later).
unfold cache_root_tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(If ?guard ?left ?right,z)] =>set(q:=If guard left right)in*end.
destruct(evaluate(q,z))as[[out|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(Frame z(YcX s u(strlit "has")) (YdqH z u q _ eq_refl CodeZ Guard)OwnZ).
- assert(Next:reached YdqG s read_cached_root u).
{ change(reached YdqG s(Seq q read_cached_root)z)in Later.
exact(reached_child _ _ _ _ _ _ Later(seq_right_run _ _ _ _ Guard)). }
pose proof(YdqH z u q _ eq_refl CodeZ Guard)as G.
pose proof(YN _ _ Code _ _ Next)as CodeU.
unfold read_cached_root in Tail.
destruct(YTq _ _ _ _ _ YdqG s u last ret Next Tail)as(vs' &callee&ls' &rt' &result&post&fin&_&L&At&Body' &Later' &Tail' & ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ CodeU(proj2 storage_frame_decls)L)as ->.
set(inner:=set_locals ls'(dec_clock u))in*.
assert(Inner:P inner)by exact(Frame z inner G OwnZ).
assert(Local:optional_account_frame Y8Y inner P).
{ intros a b v Visit E OwnA;exact(Optional a b v(reached_trans _ _ _ _ _ _ At Visit)E OwnA). }
pose proof(YdqI inner post result P CodeU Frame Local Inner Body')as Post.
lazymatch type of Tail' with evaluate(?phrase,?state)=_=>set(next:=state)in*end.
pose proof(YN _ _ Code _ _ Later')as CodeNext.
exact(Frame post(YcX s(YcX u fin(strlit "r"))(strlit "has")) (YdqH next fin(panLang.Return(loc "r"))_ eq_refl CodeNext Tail')Post).
Qed.
End QanX.
Module QanY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QanD Qamr Qamq Qamp QamG QamE QanR Qan2 Qan0 Qamz QanE Qamw Qan1 Qamo QamA QJ Qaf SiteTracker QQ QG QY QN QT QU Qca.
Import Qb6 Qjy QanW QanX QgM QR5 Qak Qab.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition Y04:=Call(Some(None,None))(strlit "htab_set")[loc "cache";RField 1(loc "s2");Const(n2w 1)].
Definition YdqK:=Call(Some(Some(Local,strlit "sr2"),None))(strlit "cache_get_root")[loc "cache";loc "addr3"].
Local Example cached_root_decl:FLOOKUP Yi(strlit "cache_get_root")=Some([(strlit "cache",One);(strlit "addr",One)],(Yh guestFn_cache_get_root,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example writers:List.filter ProofBatch0064.Qamq.Ydn9(subs account_tail)=[Y04;Ydn7;YdqK].
Proof. vm_compute;reflexivity. Qed.
Theorem YdqL {F}(start en s:state 64 F)h out sec:mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->YUA account_tail s(fun st=>YRf st h out sec)Y04 ->QanX.optional_account_frame account_tail s(fun st=>YRf st h out sec) ->YdnA s h out sec/\YdnB s h out sec.
Proof.
intros M B Sites Outer Visit H Table Optional.
assert(Code:code s=Yi)by exact(Ydb _ _ _ _(YN _ _(proj1 M)_ _ Outer)Visit).
split.
- intros p Mark caller t At Own Run.
assert(In:List.In p(List.filter ProofBatch0064.Qamq.Ydn9(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite writers in In;destruct In as[<-|[<-|[<-|[]]]].
+exact(Table caller t At Own Run).
+exact(YdqF start en s h out sec M B Sites Outer Visit H caller t At Own Run).
+destruct(YqI _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&Args&Lookup&Body& ->).
pose proof(Ydb _ _ _ _ Code At)as C.
pose proof(Yal _ _ _ _ _ _ _ _ _ C cached_root_decl Lookup)as ->.
assert(R:reached account_tail s(Yh guestFn_cache_get_root)(set_locals ls(dec_clock caller))).
{ eapply reached_child;[exact(Y8 _ _ _ _ At)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Lookup|eapply YB6;exact Run]]]. }
apply(YdqJ(set_locals ls(dec_clock caller))z val(fun st=>YRf st h out sec)C).
*intros a b Eq;exact(ProofBatch0064.Qamq.account_frame a b h out sec Eq).
*intros a b v Reach;exact(Optional a b v(reached_trans _ _ _ _ _ _ R Reach)).
*exact Own.
*exact Body.
- intros key sh args tail caller u At Edge Own.
pose proof(Ydb _ _ _ _ Code At)as C.
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>pose proof Enter as(vs&_&Lookup&_)end.
pose proof(Yal _ _ _ _ _ _ _ _ _ C(proj1 QanX.storage_frame_decls)Lookup)as Eq;subst.
match goal with Enter:QJ.entry_call caller _ _ _ _ ?rt|- _=>pose proof(reached_child _ _ _ _ _ _(Y8 _ _ _ _ At) (bound_run key(shape_of val)_ args tail caller _ ls rt Enter))as Inner end.
exact(Optional _ u0 val Inner H9 Own).
Qed.
End QanY.
Module QanZ.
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
Import QN QT Qab Qa1.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Import Q86.
Lemma YdqM {F}(s t:state 64 F)ret:evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);key;value].
Proof.
change(evaluate(Seq(If YblZ Ybla Skip)YblV,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);key;value]).
intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body]in Run;destruct(eval s YblZ)as[[[test]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body Ybla eval extra.OPT_MMAP]in Run;injection Run as<- _;now left.
- rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
do 4(let v:=fresh "v" in let u:=fresh "u" in let R:=fresh "R" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&_&R& ->);clear Run;rename R into Run).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in Run;rewrite !FLOOKUP_UPDATE in Run;cbn in Run.
destruct(_<=?_)in Run;[injection Run as<- _;right;do 2 eexists;reflexivity|discriminate Run].
Qed.
End QanZ.
Module Qana.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qab.
Import Parameters.
Import QsI Qale QanY Qamq QamF Qca Qc0 Qe0 SiteTracker QeS Qr8 QJ Q86 QanZ QaJ Qat QalO QalV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation args:=([Var Local(strlit "sw");Var Local(strlit "i")]:list(exp 64)).
Definition YdqN:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "cache");Var Local(strlit "addr");Const(n2w 1)].
Local Definition YdqO(p:prog 64):=match p with Call _ f[_;Var Local k;_]=>bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "addr")|_=>false end.
Local Definition YdqP(p:prog 64):=match p with Dec k _(RField 1(Var Local x))_=>bool_decide(k=strlit "addr") &&bool_decide(x=strlit "s")|_=>false end.
Local Definition YdqQ(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "s") &&bool_decide(f=strlit "htab_item")|_=>false end.
Definition YdqR:=Eval vm_compute in List.hd Skip(List.filter YdqQ(subs replay)).
Definition YdqS:=Eval vm_compute in List.hd Skip(List.filter YdqP(subs replay)).
Definition YdqT:=match YdqR with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YdqU:=match YdqS with Dec _ _ _ q=>q|_=>Skip end.
Local Example key_origin_checks:inside_mark YdqP YdqO replay=true/\List.filter YdqP(subs replay)=[YdqS] /\ inside_mark YdqQ YdqP replay=true/\List.filter YdqQ(subs replay)=[YdqR] /\ keeps_local(strlit "s")YdqT&&nobind(strlit "s")YdqT=true/\ keeps_local(strlit "addr")YdqU&&nobind(strlit "addr")YdqU=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example item_proto:FLOOKUP Yi(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(Yh guestFn_htab_item,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YdqV:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "new_roots");Var Local(strlit "addr");Var Local(strlit "root")].
Import QaI.
Theorem YdqW(roots:bool){F}(en caller:state 64 F)fence key:mapped en ->lreach replay en(if roots then YdqV else YdqN)caller ->Ya caller(strlit "addr")key -> (forall s,lreach replay en YdqR s ->clock caller<=clock s ->exists row,Ya s(strlit "sw")(Yo row) /\Ybl s fence row/\Yaw row=20) ->w2n key+20+7<=w2n fence.
Proof.
intros M Site Key Source;destruct key_origin_checks as(EncA&SitesA&EncI&SitesI&KeepS&KeepA).
destruct(Y5H YdqP YdqO replay en caller _ EncA Site ltac:(destruct roots;reflexivity))as(q&a&Mark&A&Path).
assert(In:List.In q(List.filter YdqP(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ A)|exact Mark]).
rewrite SitesA in In;destruct In as[<-|[]].
destruct(lreach_dec(strlit "addr")One(RField 1(Var Local(strlit "s")))YdqU a _ caller Path)as[(Bad&_)|(v&Read&Rest)];[destruct roots;discriminate Bad|].
unfold Ya in Key;rewrite(YjI _ _ _ _ _ KeepA Rest)in Key;cbn[set_var set_locals locals]in Key;rewrite FLOOKUP_UPDATE in Key;injection Key as ->.
destruct(Y5H YdqQ YdqP replay en a YdqS EncI A eq_refl)as(q&s&MarkI&At&PathI).
assert(In:List.In q(List.filter YdqQ(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact MarkI]).
rewrite SitesI in In;destruct In as[<-|[]].
destruct(Source s At ltac:(pose proof(Yas _ _ _ _(Y8 _ _ _ _ PathI))as Earlier;pose proof(Yas _ _ _ _(Y8 _ _ _ _ Path))as Later;lia))as(row&R&Ready&Size);pose proof(Ydb _ _ _ _(proj1 M)At)as Code.
destruct(YmD(strlit "s")(Comb[One;One;One])(strlit "htab_item")args YdqT s _ a PathI)as[(Bad&_)|(body&ls&rt&val&z&Enter&Body&_&Tail)];[discriminate Bad|].
destruct(YdG s _ args body ls rt _ _ _ 0%nat _ _ Code Enter item_proto eq_refl eq_refl)as(tab& -> &Addr&T);change(Ya s(strlit "sw")tab)in Addr;unfold Ya in Addr,R;rewrite R in Addr;injection Addr as<-.
destruct(YdG s _ args _ ls rt _ _ _ 1%nat _ _ Code Enter item_proto eq_refl eq_refl)as(idx&_&_&I).
pose proof(YjI _ _ _ _ _ KeepS Tail)as Same.
cbn[eval]in Read;rewrite Same in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(YdqM _ _ _ Body)as[->|(k&v&Eq)];subst.
- cbn[empty_item]in Read;injection Read as<-;destruct Ready as(Base&_&_&_&_&_&_&End&pos&nx&live&slots& ((Tn&No&Eo) &_) &_).
change sourceBase with 2701131776 in Base;change(w2n(n2w 0:word 64))with 0;lia.
- change(Some k=Some(ValWord key))in Read;injection Read as ->.
set(entry:=set_locals ls(dec_clock s));assert(Re:Ybl entry fence row)by exact(Ydgd s entry fence row Ready eq_refl eq_refl eq_refl).
pose proof(YdhI entry z fence row idx key v Re T I Body)as Bound;now rewrite Size in Bound.
Qed.
Theorem YdqX(roots:bool){F}(en caller:state 64 F)fence key:mapped en ->lreach replay en(if roots then YdqV else YdqN)caller ->Ya caller(strlit "addr")key -> (forall s,lreach replay en YdqR s ->exists row,Ya s(strlit "sw")(Yo row) /\Ybl s fence row/\Yaw row=20) ->w2n key+20+7<=w2n fence.
Proof. intros M At K Source;exact(YdqW roots en caller fence key M At K(fun s Reach _=>Source s Reach)). Qed.
End Qana.
Module Qanb.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qab.
Import Parameters.
Import Qale QanY Qamq QamF Qca Qc0 Qe0 SiteTracker QeS Qr8 QJ Q86 QanZ QaJ Qat QalO QalV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation args:=([Var Local(strlit "sw");Var Local(strlit "i")]:list(exp 64)).
Local Definition YdqY(p:prog 64):bool:=match p with DecCall key _ f _ _=>bool_decide(key=strlit "s2") &&bool_decide(f=strlit "htab_item")|_=>false end.
Local Definition cache_site(p:prog 64):bool:=match p with Call _ f[_;RField 1(Var Local k);_] =>bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "s2")|_=>false end.
Definition YdqZ:=Eval vm_compute in List.hd Skip(List.filter YdqY(subs replay)).
Definition Ydqa:=match YdqZ with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example item_encloses:inside_mark YdqY cache_site replay=true/\List.filter YdqY(subs replay)=[YdqZ] /\ keeps_local(strlit "s2")Ydqa&&nobind(strlit "s2")Ydqa=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example item_proto:FLOOKUP Yi(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(Yh guestFn_htab_item,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QaI.
Theorem Ydqb {F}(en caller:state 64 F)fence key:mapped en ->lreach replay en Y04 caller ->eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord key) -> (forall s,lreach replay en YdqZ s ->clock caller<=clock s ->exists row,Ya s(strlit "sw")(Yo row) /\Ybl s fence row/\Yaw row=20) ->w2n key+20+7<=w2n fence.
Proof.
intros M Site Key Source.
destruct(Y5H YdqY cache_site replay en caller Y04(proj1 item_encloses)Site eq_refl)as(q&s&Mark&At&Path).
assert(In:List.In q(List.filter YdqY(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 item_encloses))in In;destruct In as[<-|[]].
destruct(Source s At ltac:(exact(Yas _ _ _ _(Y8 _ _ _ _ Path))))as(row&R&Ready&Size);pose proof(Ydb _ _ _ _(proj1 M)At)as Code.
destruct(YmD(strlit "s2")(Comb[One;One;One])(strlit "htab_item")args Ydqa s _ caller Path)as[(Bad&_)|(body&ls&rt&val&z&Enter&Body&_&Tail)];[discriminate Bad|].
destruct(YdG s _ args body ls rt _ _ _ 0%nat _ _ Code Enter item_proto eq_refl eq_refl)as(tab& -> &Addr&T);change(Ya s(strlit "sw")tab)in Addr;unfold Ya in Addr,R;rewrite R in Addr;injection Addr as<-.
destruct(YdG s _ args _ ls rt _ _ _ 1%nat _ _ Code Enter item_proto eq_refl eq_refl)as(idx&_&_&I).
pose proof(YjI _ _ _ _ _(proj2(proj2 item_encloses))Tail)as Same.
cbn[eval]in Key;rewrite Same in Key;cbn[set_var set_locals locals]in Key;rewrite FLOOKUP_UPDATE in Key.
destruct(YdqM _ _ _ Body)as[->|(k&v&Eq)];subst.
- cbn[empty_item]in Key;injection Key as<-;destruct Ready as(Base&_&_&_&_&_&_&End&pos&nx&live&slots& ((Tn&No&Eo) &_) &_).
change sourceBase with 2701131776 in Base;change(w2n(n2w 0:word 64))with 0;lia.
- change(Some k=Some(ValWord key))in Key;injection Key as ->.
set(entry:=set_locals ls(dec_clock s));assert(Re:Ybl entry fence row)by exact(Ydgd s entry fence row Ready eq_refl eq_refl eq_refl).
pose proof(YdhI entry z fence row idx key v Re T I Body)as Bound;now rewrite Size in Bound.
Qed.
Theorem Ydqc {F}(en caller:state 64 F)fence key:mapped en ->lreach replay en Y04 caller ->eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord key) -> (forall s,lreach replay en YdqZ s ->exists row,Ya s(strlit "sw")(Yo row) /\Ybl s fence row/\Yaw row=20) ->w2n key+20+7<=w2n fence.
Proof. intros M At K Source;exact(Ydqb en caller fence key M At K(fun s Reach _=>Source s Reach)). Qed.
End Qanb.
Module Qanc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QanD Qamr Qamq Qamp QamG QamE QanR Qae Qan2 Qan0 Qamz QanE Qamw Qan1 QanL QanK QamA Qai QJ SiteTracker QQ QG QT QeS Qc0 QU Qca.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydqd {F}(start:state 64 F):Prop:=forall en s h out,reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->YdnA s h out(n2w 1) /\ YdnB s h out(n2w 1).
Lemma Ydqe {F}(start en caller:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YdoR start ->Ydqd start ->reached QG.entry_call start replay en ->lreach replay en p caller ->YdnD p=true ->exists h out,Ya caller(strlit "state_mpt")h/\YRf caller h out(n2w 1).
Proof.
intros M B P S Registry Frames Outer At Target.
destruct(Registry en Outer)as(ws&hp&lo&hi&Floor&Space&Heap&Lim&Fit&Hi&Ws&Layout&Calls).
destruct(YdoA start en caller ws hp lo hi p M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Calls At Target)as(s&h&out&Visit&Tail&H&Init).
destruct(Frames en s h out Outer Visit H)as(Plain&Optional).
exists h,out;split.
- unfold Ya;assert(K:keeps_local(strlit "state_mpt")account_tail&&nobind(strlit "state_mpt")account_tail=true)by(vm_compute;reflexivity);rewrite(YjI _ _ _ _ _ K Tail);exact H.
- exact(YdnF start en s caller h out(n2w 1)p M B Outer Visit H Plain Optional Init Tail Target).
Qed.
Local Definition Ydqf(p:prog 64):=match p with|Call _ f(Var Local m::_)=>bool_decide(f=strlit "mpt_set") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Example actual_accounts:List.filter Ydqf(subs replay)= [account_insert_site(RField 1(loc "s2"))(strlit "enc")(strlit "n");Ydn7;account_insert_site(loc "addr3")(strlit "enc2")(strlit "n2")].
Proof. vm_compute;reflexivity. Qed.
Theorem Ydqg {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YdoR start ->Ydqd start ->Ydq3 start.
Proof.
intros M B P S Registry Frames en caller kind a b c d Outer At.
pose proof(lreach_sub _ _ _ _ At)as In.
match type of In with List.In ?p _=>assert(Seen:List.In p(List.filter Ydqf(subs replay)))by(apply filter_In;split;[exact In|reflexivity])end.
rewrite actual_accounts in Seen;destruct Seen as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <- <- <- <-.
2:{ destruct(Ydqe start en caller _ M B P S Registry Frames Outer At eq_refl)as(h&out&H&hp&root&live&kinds&G&_).
exists h;split;[exact H|apply YdoQ;do 6 eexists;exact G]. }
all:destruct(Ydku start en caller _ _ _ M B Outer At)as(st&site&hp&Parent&Heap&Value);destruct(Ydqe start en st _ M B P S Registry Frames Outer Parent eq_refl)as(h&out&H&ptr&root&live&kinds&G&_);pose proof(proj1 G)as Hp;unfold Yn in Hp,Heap;rewrite Hp in Heap;injection Heap as<-;destruct(Value h out root(n2w 1)live kinds H G)as(n&_&_&_&Handle&End&_);exists h;split;[exact Handle|apply YdoQ;do 6 eexists;exact End].
Qed.
End Qanc.
Module Qand.
Import Base.
Import words.
Import panSem.
Import Qalj Qali Qalg QaQ Qwp Q84 QAr Qaa Qae QGF.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import Qamp QamZ QamA QT.
Theorem Ydqh {F}(s t:state 64 F)h hp out root sec live kinds next p r:YnN s h hp out root sec live kinds ->YhG s(w2n hp)(OutsideInterval(Yg2 out)(w2n h)(w2n h+16))live kinds ->aligned 3 hp ->Yn t next ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->evaluate(p,s)=(r,t) -> (forall a,Yg2 out<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YRf t h out sec.
Proof.
intros Graph Paths Al Next Rise Hash Run Keep.
pose proof Graph as(_&_&Room&Low&Above&_&Blocks&_&_&_&_&Stored&_).
set(writes:=fun a:word 64=>~(Yg2 out<=w2n a/\w2n a+8<=w2n hp)).
assert(Nodes:YiR(cells(YQk h hp kinds live))writes).
{ intros a(n&In&L&R)W;apply W;specialize(Above n In);pose proof(proj1 Blocks n In);lia. }
assert(Head:YiR(cells(YcGF h root sec))writes).
{ intros a[->| ->]W;apply W;[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Slices:YiR(Ydig s live kinds)writes).
{ intros a At W;apply W;split;[exact(proj1(YdlZ _ _ _ _ _ _ _ _ Paths At))|].
destruct At as(n&key&len&In&K&P&L&Cell).
destruct(Stored n In K)as(k&l&P' &L' &Sl&_).
rewrite P in P';injection P' as<-;rewrite L in L';injection L' as<-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i&Bound&_);change(i<0)in Bound;lia|].
pose proof(YcFw key len _ a Fit(w2n_lt hp)Cell)as Small.
destruct Cell as(i&_& ->);unfold byte_align in*;rewrite w2n_align in*.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(key+n2w i)%w/8*8+8<=w2n hp);change(w2n(key+n2w i)%w/8*8<w2n hp)in Small;lia. }
assert(Change:Ywz writes(memory s)(memory t)).
{ intros a Off;apply Keep;unfold writes in Off;lia. }
pose proof(Ydih s t h hp next out root sec live kinds p r writes Graph Next Rise Hash Run Change Nodes Head Slices)as End.
exists next,root,live,kinds;split;[exact End|split;[destruct End as(_&_&_&_&_&_&_&_&_&_&_&E&_);exact E|]].
intros n In K key len P L a Cell.
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;refine(Nodes(n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;cbn[Yc6]in Fit|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L.
exact(proj2 Paths n In K key len P L a Cell).
Qed.
End Qand.
Module Qane.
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
Import alignment.
Import QT QN Qae Qad QcB QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKd Qa4.
Import QaKe ProtectedGlobal Qdc QaS.
Import Qc1.
Theorem Ydqi {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists buf hash,FLOOKUP(globals t)YaF=Some(ValWord buf) /\ FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord hash) /\w2n buf+64<=w2n hash/\YaJ(w2n buf+64)(globals t).
Proof.
intros C H Hi E;change(evaluate(allocation_prefix YcTs(Seq(Ymm YaF 64)YcTt),s)=(Some(panSem.Return ret),t))in E.
pose proof(YcFd YcTs _ s t hp ret eq_refl C H Hi E)as First.
destruct(allocation_result YcTs hp(globals s))as[buf gs].
destruct First as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaG(Ymm YaF 64)YcTt u t ret eq_refl Tail)as(b&Alloc&Rest).
destruct(Ytu u b YaF 64 buf Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(nh:=Yac buf(n2w 64))in*.
assert(Hb:Yn b nh)by(unfold Yn;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaG YcFg _ b t ret eq_refl Rest)as(v&Hash&Next).
destruct(Ytu b v _ 40 nh Cb Hb High eq_refl Hash)as(Rh&Vh&_&Gv).
set(kh:=Yac nh(n2w 40))in*.
assert(Hv:Yn v kh)by(unfold Yn;rewrite Gv,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cb)as Cv.
destruct(YaG YcFh _ v t ret eq_refl Next)as(z&Key&End).
destruct(Ytu v z _ 16 kh Cv Hv Vh eq_refl Key)as(Rk&Zk&_&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cv)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcFf=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k)by(intros k Q;exact(YbU k _(YbM k 6)_ Q z t _ Cz End)).
exists buf,nh;split;[rewrite(G _ eq_refl),Gz,Gv,Gb,!FLOOKUP_UPDATE;reflexivity|].
split;[rewrite(G _ eq_refl),Gz,Gv,!FLOOKUP_UPDATE;reflexivity|split;[exact Room|]].
exists(Yac kh(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qane.
Module Qanf.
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
Import alignment.
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QmQ Qav Qdc Qci Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG Qak Qd4 Qc1 Qane.
Import QaVX QxW Qlc Qf7.
Local Definition leaf_call(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_account_leaf")|_=>false end.
Local Example leaf_heap_checks:forallb(YaD leaf_call writer_family)(functions guestAst)=true/\ forallb(YaD leaf_call Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydqj {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YD8 s ->YgZ s.
Proof. intros M B At;destruct leaf_heap_checks as(W&I);exact(YCP leaf_call W I eq_refl eq_refl eq_refl start s YD8 M B eq_refl At). Qed.
Lemma Ydqk {F} a b(s u:state 64 F):List.forallb(YaD leaf_call YI1)(functions guestAst)=true ->code s=Yi ->leaf_call(Seq a b)=false ->excludes_site leaf_call YI1 a=true ->reached(Seq a b)s YD8 u ->exists t,evaluate(a,s)=(None,t) /\reached b t YD8 u.
Proof.
intros Early C Off Clean Path;assert(Mark:leaf_call YD8=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaR _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem Ydql {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YD8 u ->forall out,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) ->forall nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) ->w2n nib+64<=w2n out.
Proof.
intros M Base Path.
assert(Early:List.forallb(YaD leaf_call YI1)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry YD8 u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Ydqk YgO _ entry u Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(Ydqk YnI _ a u Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Ydqk Yn3 _ b u Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(Ydqk mpt_ssz_start _ c u Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(Ydqk YD5 _ d u Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf hash,FLOOKUP(globals e)YaF=Some(ValWord buf) /\FLOOKUP(globals e)(strlit "mpt_hash_scratch")=Some(ValWord hash) /\w2n buf+64<=w2n hash).
{ destruct(YbP _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
destruct(Ydqi(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval)as(buf&hash&N&H&Order&_).
exists buf,hash;auto. }
destruct Init as(buf&hash&Nib&Hash&Order).
intros out Out nib N;destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ce Safe T5)),Hash in Out;injection Out as<-.
unfold YcC in N;cbn[List.fold_left]in N;fold entry in N;rewrite Mem in N;cbn[snd]in N;rewrite Sha in N;cbn[snd]in N;rewrite Sponge in N;cbn[snd]in N;rewrite SSZ in N;cbn[snd]in N;rewrite Mpt in N;cbn[snd]in N;rewrite Nib in N;injection N as<-;exact Order.
Qed.
End Qanf.
Module QcK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QG QJ Qaq Qkz FrameIterationWork.
Open Scope N_scope.
  Inductive ep_lchild {F}:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:= |ep_l_dec x sh e p s val:eval s e=Some val ->sh=shape_of val ->ep_lchild(Dec x sh e p)s p(set_var x val s) |ep_l_seql p q s:ep_lchild(Seq p q)s p s|ep_l_seqr p q s u:evaluate(p,s)=(None,u) ->ep_lchild(Seq p q)s q u|ep_l_branch g p q s w:eval s g=Some(ValWord w) ->ep_lchild(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s|ep_l_wbody g p s w:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->ep_lchild(While g p)s p(dec_clock s) |ep_l_wnext g p s w r u:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->ep_lchild(While g p)s(While g p)u|ep_l_handler dst tag key h f args s body ls rt exn u sh:entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->FLOOKUP(eshapes s)tag=Some sh ->shape_of exn=sh ->is_valid_value s Local key exn=true ->ep_lchild(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s h(set_var key exn(set_locals(locals s)u)) |ep_l_cont key sh f args q s body ls rt val u:entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->ep_lchild(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).
Lemma Ydqm {F} p(s:state 64 F)q u:child_run p s q u ->ep_lchild p s q u \/exists f args ls rt,YJ p f args/\entry_call s f args q ls rt/\u=set_locals ls(dec_clock s).
Proof.
destruct 1;try(left;econstructor;eassumption).
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
Qed.
Inductive ep_lreach {F}(root:prog 64)(start:state 64 F):prog 64 ->state 64 F ->Prop:= |ep_lr0:ep_lreach root start root start|ep_lrs p s q u:ep_lreach root start p s ->ep_lchild p s q u ->ep_lreach root start q u.
Fixpoint ep_subs(p:prog 64):list(prog 64):=p::match p with|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>ep_subs b|Seq a b|If _ a b=>ep_subs a++ep_subs b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>ep_subs h|_=>[]end.
Lemma Ydqn p:In p(ep_subs p).
Proof. destruct p;left;reflexivity. Qed.
Lemma Ydqo:forall p q r,In q(ep_subs p) ->In r(ep_subs q) ->In r(ep_subs p).
Proof.
fix IH 1;intros p q r Iq Ir;destruct p;cbn[ep_subs]in Iq|-*;destruct Iq as[<-|Iq];try exact Ir;right;try match goal with o:option _|- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-*end;first[exact(IH _ _ _ Iq Ir)|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ Iq Ir))].
Qed.
Lemma Ydqp {F} p(s:state 64 F)q u:ep_lchild p s q u ->In q(ep_subs p).
Proof.
destruct 1;cbn[ep_subs];try(right;apply Ydqn);try(right;apply in_app_iff;left;apply Ydqn);try(right;apply in_app_iff;right;apply Ydqn).
- destruct(negb _);right;apply in_app_iff;[left|right];apply Ydqn.
- left;reflexivity.
Qed.
Fixpoint ep_callees(p:prog 64):list funname:=match p with|Dec _ _ _ b|While _ b=>ep_callees b|Seq a b|If _ a b=>ep_callees a++ep_callees b|DecCall _ _ g _ b=>g::ep_callees b|panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>ep_callees h|_=>[]end|_=>[]end.
Lemma Ydqq:forall p q f args,In q(ep_subs p) ->YJ q f args ->In f(ep_callees p).
Proof.
fix IH 1;intros p q f args Iq Here;destruct p;cbn[ep_subs]in Iq;cbn[ep_callees];destruct Iq as[<-|Iq];try(cbn[YJ]in Here;try contradiction;destruct Here as[->_];left;reflexivity);try match goal with o:option _|- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-*end;first[exact(IH _ _ _ _ Iq Here)|(right;exact(IH _ _ _ _ Iq Here))|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ _ Iq Here))].
Qed.
Definition Ypj(f:funname):prog 64:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Lemma YF6 {F}(s:state 64 F)f args b ls rt:code s=Yi ->entry_call s f args b ls rt ->b=Ypj f.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L;unfold Ypj.
destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_&&_)%bool;[injection L as<- _ _;reflexivity|discriminate L].
Qed.
  Theorem reached_split {F} root(start:state 64 F)q u:reached root start q u ->ep_lreach root start q u \/exists p x f args body ls rt,ep_lreach root start p x/\YJ p f args/\ QJ.entry_call x f args body ls rt/\reached body(set_locals ls(dec_clock x))q u.
Proof.
induction 1 as[|p s q u R IH Step];[left;apply ep_lr0|].
destruct IH as[A|(p0&x&f&args&body&ls&rt&A&Here&En&Rb)].
- destruct(Ydqm p s q u Step)as[L|(f&args&ls&rt&Here&En& ->)].
+left;exact(ep_lrs _ _ _ _ _ _ A L).
+right;exists p,s,f,args,q,ls,rt;split;[exact A|split;[exact Here|split;[exact En|apply reached_root]]].
- right;exists p0,x,f,args,body,ls,rt;split;[exact A|split;[exact Here|split;[exact En|exact(reached_child _ _ _ _ _ _ Rb Step)]]].
Qed.
Lemma Ybz {F} root(s:state 64 F)p x f args body ls rt:reached root s p x ->YJ p f args ->QJ.entry_call x f args body ls rt ->reached root s body(set_locals ls(dec_clock x)).
Proof.
intros R H E;destruct p;try contradiction H;destruct H as[-> ->]; (eapply reached_child;[exact R|econstructor;exact E]).
Qed.
  Local Opaque Yi evaluate Ypj.
    End QcK.
Module Qang.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SiteTracker Qc0 QJ QN QT QU QaS Qad Qax Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ydqr span f(args:list(exp 64)):bool:=bool_decide(f=strlit "alloc") &&match args with[Const n]=>bool_decide(w2n n=span)|_=>false end.
Fixpoint retains_allocated_buffer(key:varname)span(target:prog 64->bool)live(p:prog 64):bool:= (negb(target p) ||live) &&match p with|Seq a b|If _ a b=>retains_allocated_buffer key span target live a&&retains_allocated_buffer key span target live b|While _ b=>retains_allocated_buffer key span target live b|Dec k _ _ b=>negb(bool_decide(k=key)) &&retains_allocated_buffer key span target live b|DecCall k _ f args b=>if bool_decide(k=key)then retains_allocated_buffer key span target(Ydqr span f args)b else retains_allocated_buffer key span target live b|Call(Some(_,Some(_,(k,b))))_ _=>negb(bool_decide(k=key)) &&retains_allocated_buffer key span target live b|_=>true end.
Definition YQR {F}(s:state 64 F)key span floor:Prop:=exists addr,Ya s key addr/\floor<=w2n addr/\w2n addr+span<=w2n Yy.
Local Lemma Ydqs {F}(s t:state 64 F)floor span f args body ls sh ret key:code s=Yi ->YaJ floor(globals s) ->Ydqr span f args=true ->entry_call s f args body ls sh ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YQR(set_var key ret(set_locals(locals s)t))key span floor.
Proof.
intros Code(hp&Heap&Fit&Limit)Check(vs&Args&Lookup&_)Run.
apply andb_true_iff in Check as(Name&Size);apply bool_decide_spec in Name;subst f.
destruct args as[|a rest];[discriminate Size|destruct rest;[|destruct a;discriminate Size]].
destruct a;try discriminate Size;apply bool_decide_spec in Size.
cbn[OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Code,Yey in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct(Yd8 entry t w ret Code eq_refl Run)as(old&Old&Grow&Max& -> &_&_).
change(Yn s old)in Old;unfold Yn in Old;rewrite Heap in Old;injection Old as<-.
exists hp;split.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact Fit|specialize(Grow Limit);lia].
Qed.
Theorem Ydqt {F}(root:prog 64)(start:state 64 F)key span floor target p s:code start=Yi ->keeps_local key root=true ->retains_allocated_buffer key span target false root=true -> (forall p' s',lreach root start p' s' ->match p' with DecCall k _ f args _=>k=key ->Ydqr span f args=true ->YaJ floor(globals s')|_=>True end) ->lreach root start p s ->target p=true ->YQR s key span floor.
Proof.
intros Code Safe Check Heaps At Target.
assert(Track:exists live,retains_allocated_buffer key span target live p=true/\ keeps_local key p=true/\(live=true ->YQR s key span floor)).
{ clear Target;induction At as[|p0 s0 p1 s1 At(live&Q&Keep&Buffer)Edge].
- exists false;split;[exact Check|split;[exact Safe|discriminate]].
- pose proof(Ydb root start p0 s0 Code At)as C.
assert(Frame:forall(u:state 64 F),FLOOKUP(locals u)key=FLOOKUP(locals s0)key ->live=true ->YQR u key span floor).
{ intros u Eq Live;destruct(Buffer Live)as(addr&Val&Lo&Hi).
exists addr;split;[unfold Ya;rewrite Eq;exact Val|exact(conj Lo Hi)]. }
pose proof(Heaps p0 s0 At)as Bounded.
destruct Edge;cbn[retains_allocated_buffer keeps_local]in Q,Keep;apply andb_true_iff in Q as[Watch Q];repeat rewrite andb_true_iff in Q;repeat rewrite andb_true_iff in Keep.
+destruct Q as[Ne Next];exists live;split;[exact Next|split;[exact Keep|]].
apply Frame;apply Yhx;intro Eq;apply(YcMO x key Ne);symmetry;exact Eq.
+exists live;exact(conj(proj1 Q)(conj(proj1 Keep)Buffer)).
+exists live;split;[exact(proj2 Q)|split;[exact(proj2 Keep)|]].
apply Frame;exact(YeO key(p,s) (proj1 Keep)_ _ H(or_introl eq_refl)).
+destruct(negb(bool_decide(w=n2w 0)));exists live;[exact(conj(proj1 Q)(conj(proj1 Keep)Buffer))|exact(conj(proj2 Q)(conj(proj2 Keep)Buffer))].
+exists live;split;[exact Q|split;[exact Keep|exact(Frame(dec_clock s)eq_refl)]].
+exists live;split.
*cbn[retains_allocated_buffer];apply andb_true_iff;exact(conj Watch Q).
*split;[exact Keep|].
apply Frame;apply(YeO key(p,dec_clock s)Keep _ _ H2).
destruct H3 as[L|R];[now left|right;now right].
+destruct Q as[Ne Next];exists live;split;[exact Next|split;[tauto|]].
apply Frame;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key0=key))as[Eq|Other];[exfalso;apply(YcMO key0 key Ne);symmetry;exact Eq|reflexivity].
+destruct(bool_decide(key0=key))eqn:Is.
*apply bool_decide_spec in Is;subst key0.
destruct(Ydqr span f args)eqn:Allocation.
-- exists true;split;[exact Q|split;[exact Keep|intros _]].
exact(Ydqs s u floor span f args body ls rt val key C(Bounded eq_refl eq_refl)Allocation H H0).
-- exists false;split;[exact Q|split;[exact Keep|discriminate]].
*exists live;split;[exact Q|split;[exact Keep|]].
apply Frame;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key0=key))as[Eq|Other];[rewrite(proj2(bool_decide_spec _)Eq)in Is;discriminate Is|reflexivity]. }
destruct Track as(live&Q&_&Owned).
destruct p;cbn[retains_allocated_buffer]in Q;apply andb_true_iff in Q as[Needed _];rewrite Target in Needed;exact(Owned Needed).
Qed.
End Qang.
Module Qanh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav Qdc Qce Qqp QbH Qe3 Qfd Qaq QaS QJ QN QT Qd7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Definition Ydqu(p:prog 64):=List.existsb(fun f=>invokes_name(strlit f)p) ["alloc";"htab_new";"htab_copy";"mpt_from_witness";"htab_set";"ws_storage_root_of";
"ws_get_account_optional";"cache_get_root";"mpt_set";"mpt_root";
"u256_to_be_min";"rlp_encode_bytes";"memcpy";"encode_account"].
Local Example replay_heap_observers_checked:check_marks[]replay_body=true/\Yg8 replay_body=true/\ excludes_site Ynb Yno replay_body=true/\ List.forallb(YaD Ydqu writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydqv {F}(en s:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->reached replay_body en p s ->Ydqu p=true ->YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct replay_heap_observers_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached replay_body en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Yom replay_body en floor Code NoReset Ydqu Table Marks Pure Alloc p s Site Observer).
Qed.
End Qanh.
Module Qani.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QCr QDJ QT Qc0 Qang Qaf QJ QaS Qanh QY QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Lemma Ydqw {F}(en entry caller:state 64 F)root p floor span key target:code en=Yi ->YaJ floor(globals en) ->reached replay_body en root entry ->keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->lreach root entry p caller ->target p=true ->YQR caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YN _ _ Code _ _ From)as EntryCode.
refine(Ydqt root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(Ydqv en state floor _ Code Alloc(reached_trans _ _ _ _ _ _ From(Y8 _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.
Theorem Ydqx {F}(en entry caller:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->reached replay_body en(Yh guestFn_ws_account_leaf)entry ->lreach(Yh guestFn_ws_account_leaf)entry p caller ->hash_site p=true ->YQR caller(strlit "h")32 floor.
Proof.
intros Code Alloc From Here Mark.
exact(Ydqw en entry caller _ p floor 32(strlit "h")hash_site Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.
Theorem Ydqy {F}(en entry caller:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->reached replay_body en(Yh guestFn_ws_get_account_optional)entry ->lreach(Yh guestFn_ws_get_account_optional)entry p caller ->YJK p=true ->YQR caller(strlit "a")56 floor.
Proof.
intros Code Alloc From Here Mark.
exact(Ydqw en entry caller _ p floor 56(strlit "a")YJK Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.
End Qani.
Module Qanj.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QCr QDJ QT Qc0 Qang Qaf QJ QaS Qanh QY QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_body:=(Yh guestFn_ws_get_account_optional).
Import Qav Qdc Qce Qqp QbH Qe3 Qfd Qaq.
Local Example optional_checks:check_marks[]optional_body=true/\Yg8 optional_body=true/\ excludes_site Ynb Yno optional_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydqz {F}(en s:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->reached optional_body en p s ->Ydqu p=true ->YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct optional_checks as(Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached optional_body en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Yom optional_body en floor Code NoReset Ydqu(proj2(proj2(proj2 Qanh.replay_heap_observers_checked)))Marks Pure Alloc p s Site Observer).
Qed.
Local Lemma Ydr0 {F}(en entry caller:state 64 F)root p floor span key target:code en=Yi ->YaJ floor(globals en) ->reached optional_body en root entry ->keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->lreach root entry p caller ->target p=true ->YQR caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YN _ _ Code _ _ From)as EntryCode.
refine(Ydqt root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(Ydqz en state floor _ Code Alloc(reached_trans _ _ _ _ _ _ From(Y8 _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.
Theorem Ydr1 {F}(en entry caller:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->reached optional_body en(Yh guestFn_ws_account_leaf)entry ->lreach(Yh guestFn_ws_account_leaf)entry p caller ->hash_site p=true ->YQR caller(strlit "h")32 floor.
Proof.
intros Code Alloc From Here Mark.
exact(Ydr0 en entry caller _ p floor 32(strlit "h")hash_site Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.
Theorem Ydr2 {F}(en entry caller:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->reached optional_body en(Yh guestFn_ws_get_account_optional)entry ->lreach(Yh guestFn_ws_get_account_optional)entry p caller ->YJK p=true ->YQR caller(strlit "a")56 floor.
Proof.
intros Code Alloc From Here Mark.
exact(Ydr0 en entry caller _ p floor 56(strlit "a")YJK Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.
End Qanj.
Module Qank.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QDJ Qr8 QT Qa4 Qan QaQ QaY Qfe QgF Qang QQ Qaf QJ QaS QalX Qani QY QN SiteTracker QG Qad QDB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Abbreviation account_leaf_body:=(Yh guestFn_ws_account_leaf).
Local Example replay_leaf_keccak_decl:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)).
Proof. vm_compute;reflexivity. Qed.
Import Qala Qanj.
Theorem Ydr3 {F}(local:bool)(start en entry caller fin:state 64 F)ws hi body ls rt ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Ydh3 local)en ->YaJ(w2n ws)(globals en) ->reached(Ydh3 local)en account_leaf_body entry ->lreach account_leaf_body entry YMO caller ->w2n YG<=hi ->QJ.entry_call caller(strlit "keccak256")Ybq9 body ls rt ->Yrt en ws hi caller ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),fin) ->Yrt en ws hi fin.
Proof.
intros Map Base From Alloc Scope Visit Low Enter((hp&Heap&Ws&Limit) &Keep)Run.
pose proof(YN _ _(proj1 Map)_ _ From)as Code.
pose proof(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _ Scope(Y8 _ _ _ _ Visit)))as Actual.
pose proof(YN _ _(proj1 Map)_ _ Actual)as CallerCode.
assert(Placed:YQR caller(strlit "h")32(w2n ws)).
{ destruct local;[exact(Ydr1 en entry caller _ _ Code Alloc Scope Visit eq_refl)|exact(Ydqx en entry caller _ _ Code Alloc Scope Visit eq_refl)]. }
destruct Placed as(out&At&Fresh&Extent).
destruct(YbqH start caller YMO Map Base eq_refl Actual)as(St&Pad&AlignedSt&AlignedPad&StRoom&PadRoom).
destruct(YdG caller(strlit "keccak256")Ybq9 body ls rt _ _ _ 2%nat(strlit "out")(Var Local(strlit "h"))CallerCode Enter replay_leaf_keccak_decl eq_refl eq_refl)as(dst& -> &Addr&Destination).
change(eval caller(Var Local(strlit "h"))=Some(ValWord out))in At.
rewrite At in Addr;injection Addr as<-.
destruct(YdG caller(strlit "keccak256")Ybq9 _ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 20))CallerCode Enter replay_leaf_keccak_decl eq_refl eq_refl)as(n&_& [= <-] &Len).
set(z:=set_locals ls(dec_clock caller))in*.
assert(Width:w2n YG<dimword 64)by apply w2n_lt.
split.
- exists hp;split;[|lia].
rewrite(YbU(strlit "heap_ptr")_(@YbM F _ 6)hash_body ltac:(vm_compute;reflexivity)z fin _ CallerCode Run).
exact Heap.
- intros a Above Below.
set(frame:=Yjx a(memory en a)).
assert(Own:holds frame(memory z))by exact(Keep a Above Below).
refine(Ybnf z fin YcZ YcY out 20 ret CallerCode St Pad Destination Len ltac:(vm_compute;reflexivity)AlignedSt AlignedPad ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)Run frame _ Own).
unfold YzR,YiR,Yok;repeat split;intros cell Member Over;change(cell=a)in Member;subst cell;lia.
Qed.
End Qank.
Module Qanl.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qag Qav Qbs Qd4 QQ Qd7 Qaq QJ QmQ QkH QN QG Qmo.
Local Opaque evaluate Yi.
Local Definition Ydr4(p:prog 64):=invokes_name(strlit "encode_account")p||invokes_name(strlit "key_to_nibbles")p.
Local Definition Ydr5:=[YgO;YnI;Yn3;mpt_ssz_start;YD5].
Local Definition Ydr6 stages tail:=List.fold_right(@Seq 64)tail stages.
Local Example workspace_use_after_initializers:forallb(YaD Ydr4 YI1)(functions guestAst)=true/\ forallb(excludes_site Ydr4 YI1)Ydr5=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma Ydr7 {F}(en caller:state 64 F)stages tail p:code en=Yi ->forallb(excludes_site Ydr4 YI1)stages=true ->Ydr4 p=true ->reached(Ydr6 stages tail)en p caller ->let ready:=List.fold_left(fun s q=>snd(evaluate(q,s)))stages en in code ready=Yi/\reached tail ready p caller.
Proof.
revert en;induction stages as[|q rest IH];[auto|].
intros en Code Checks Mark At;cbn[forallb]in Checks;apply andb_true_iff in Checks as(Q&Rest).
change(reached(Seq q(Ydr6 rest tail))en p caller)in At.
destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(body&u&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _(proj1 workspace_use_after_initializers)_ _ _ _ Code Q Within)as Impossible.
rewrite Mark in Impossible;discriminate Impossible.
- cbn[List.fold_left];lazymatch goal with H:evaluate(q,en)=(None,u)|-_=>rewrite H;exact(IH u(eq_trans(evaluate_code_invariant _ _ _ _ H)Code)Rest Mark Within)end.
Qed.
Local Lemma Ydr8 {F}(start caller:state 64 F)p:mapped start ->reached QG.entry_call start p caller ->Ydr4 p=true ->code(YcC start)=Yi/\ reached YGr(YcC start)p caller.
Proof.
intros Map At Mark.
destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(body&entry&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Map),entry_declaration in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
change(reached(Ydr6 Ydr5 YGr)(set_locals FEMPTY(dec_clock start))p caller)in Within.
destruct(Ydr7(set_locals FEMPTY(dec_clock start))caller Ydr5 YGr p(proj1 Map)(proj2 workspace_use_after_initializers)Mark Within)as(Code&Rest).
change(reached YGr(YcC start)p caller)in Rest.
change(code(YcC start)=Yi)in Code.
exact(conj Code Rest).
Qed.
Theorem Ydr9 {F}(start caller:state 64 F)p args:mapped start ->reached QG.entry_call start p caller ->YJ p(strlit "encode_account")args ->FLOOKUP(globals caller)(strlit "mpt_hash_scratch")=FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch").
Proof.
intros Map At Here.
assert(Mark:Ydr4 p=true).
{ unfold Ydr4;apply orb_true_iff;left.
unfold invokes_name;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ydr8 start caller p Map At Mark)as(Code&Rest).
destruct mpt_scratch_checks as(Closed&Safe&_).
exact(proj2(Yaf _ _ Closed _ _ _ _ Code Safe Rest)).
Qed.
Local Example nibble_workspace_kept:forallb(entry_ok(strlit "mpt_nib_scratch")YsS)(functions guestAst)=true/\ keeps_key(strlit "mpt_nib_scratch")YsS YGr=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdrA {F}(start caller:state 64 F)p args:mapped start ->reached QG.entry_call start p caller ->YJ p(strlit "key_to_nibbles")args ->FLOOKUP(globals caller)(strlit "mpt_nib_scratch")=FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch").
Proof.
intros Map At Here.
assert(Mark:Ydr4 p=true).
{ unfold Ydr4;apply orb_true_iff;right.
unfold invokes_name;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ydr8 start caller p Map At Mark)as(Code&Rest).
destruct nibble_workspace_kept as(Closed&Safe).
exact(proj2(Yaf _ _ Closed _ _ _ _ Code Safe Rest)).
Qed.
End Qanl.
Module Qanm.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB Qr8 QT Qjy Qd4 QQ Qbe Qaf Qaq QJ Qab Qanl QalX QN QG QMo Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition YdrB:=Var Global(strlit "mpt_nib_scratch"):exp 64.
Local Definition nibble_args:=[loc "key_hash32";Const(n2w 32);YdrB].
Local Definition YdrC:=Call(Some(None,None))(strlit "key_to_nibbles")nibble_args.
Local Definition YdrD:=Call None(strlit "trie_walk")[loc "root";YdrB;Const(n2w 64)].
Local Example replay_lookup_checked:Yh guestFn_trie_lookup=Seq YdrC YdrD.
Proof. reflexivity. Qed.
Local Example replay_nibble_decl:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)], (Yh guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.
Local Definition YdrE f:=bool_decide(f=strlit "trie_walk").
Local Lemma YdrF {F}:@Ya8e F _(fun s=>s)YdrE.
Proof.
unfold YdrE;intros f Name;apply bool_decide_spec in Name;subst f.
eapply(YaIB _[(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)] (Yh guestFn_trie_walk)(Comb[One;One;One])).
- vm_compute;reflexivity.
- exact(@YCM F _(fun s=>s)YaIA YaID(Yh guestFn_trie_walk)ltac:(vm_compute;reflexivity)).
Qed.
Local Lemma YdrG {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YdrD,s)=(Some(panSem.Return ret),t) ->Yj t=Yj s.
Proof.
intros Code Run;unfold YdrD in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]in Run;[|discriminate Run].
rewrite Code in Run;destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:E in Run; [destruct r|];try discriminate Run.
destruct(negb _)in Run;[discriminate Run|].
injection Run as _<-.
exact(@YdrF F(strlit "trie_walk")eq_refl vs body ls rt Lookup(set_locals ls(dec_clock s))mid(Some(panSem.Return v))Code E).
Qed.
Theorem YdrH {F}(start en s t:state 64 F)ws hi ret:mapped start ->reached QG.entry_call start(Yh guestFn_trie_lookup)s -> (forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=hi) ->hi<=w2n ws ->Yrt en ws hi s ->evaluate(Yh guestFn_trie_lookup,s)=(Some(panSem.Return ret),t) ->Yrt en ws hi t.
Proof.
intros Map Scope Workspace Hi((hp&Heap&Ws&Limit) &Keep)Run.
pose proof(YN _ _(proj1 Map)_ _ Scope)as Code.
rewrite replay_lookup_checked in Scope,Run.
destruct(YaG YdrC YdrD s t ret eq_refl Run)as(u&Fill&Walk).
assert(Here:YJ YdrC(strlit "key_to_nibbles")nibble_args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Scope(seq_left_run _ _ _))as Site.
pose proof(YdrA start s YdrC nibble_args Map Site Here)as Binding.
destruct(call_none _ _ _ _ Fill)as(body&ls&rt&value&mid&Enter&Body& ->).
destruct(YdG s(strlit "key_to_nibbles")nibble_args body ls rt _ _ _ 2%nat(strlit "out")YdrB Code Enter replay_nibble_decl eq_refl eq_refl)as(dst& -> &Addr&Dst).
change(FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord dst))in Addr.
rewrite Binding in Addr;pose proof(Workspace dst Addr)as End.
destruct(YdG s(strlit "key_to_nibbles")nibble_args _ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 32))Code Enter replay_nibble_decl eq_refl eq_refl)as(n&_& [= <-] &Len).
assert(Room:w2n dst+64<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(YaGK _ mid dst(n2w 32)value Dst Len ltac:(vm_compute;reflexivity)ltac:(change(w2n dst+64<=dimword 64);exact Room)Body)as(Globals&Outside).
pose proof(YN _ _(proj1 Map)_ _(reached_child _ _ _ _ _ _ Scope(seq_right_run _ _ _ _ Fill)))as MidCode.
pose proof(YdrG(set_locals(locals s)mid)t ret MidCode Walk)as Data.
assert(G:globals t=globals mid)by exact(f_equal(@globals 64 F)Data).
assert(M:memory t=memory mid)by exact(f_equal(@memory 64 F)Data).
split;[exists hp;rewrite G,Globals;auto|].
intros a L U;rewrite M,Outside;[exact(Keep a L U)|right;change(w2n dst+64<=w2n a);lia].
Qed.
End Qanm.
Module Qann.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QDJ QHh QaB QT QcK Qjy Qan Qex Qd4 QQ Qac QaC QaID Qaf QJ Qaj QaS Qalb Qank QalX Qanm QY QN SiteTracker QG Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Abbreviation leaf_body:=(Yh guestFn_ws_account_leaf).
Local Abbreviation lookup_body:=(Yh guestFn_trie_lookup).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition YdrI:prog 64:=Seq Yc5q(panLang.Return(loc "r")).
Local Definition YdrJ:prog 64:=DecCall(strlit "r")(Comb[One;One;One])(strlit "trie_lookup") [panLang.Load One(Op Add[Var Global(strlit "ws");Const(n2w 24)]);loc "h"]YdrI.
Local Definition YdrK:prog 64:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)](Seq YMO YdrJ).
Local Definition YdrL:prog 64:=DecCall(strlit "mark")One(strlit "heap_mark")[]YdrK.
Local Example replay_leaf_shape:leaf_body=YdrL.
Proof. reflexivity. Qed.
Local Example replay_leaf_trie_decl:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(lookup_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YdrM {F} key shape f args tail(s t:state 64 F)ret:evaluate(DecCall key shape f args tail,s)=(Some(panSem.Return ret),t) ->exists body ls rt value mid last,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) /\ let next:=set_var key value(set_locals(locals s)mid)in lchild(DecCall key shape f args tail)s tail next/\ evaluate(tail,next)=(Some(panSem.Return ret),last) /\t=YcX s last key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:S;[|discriminate];apply andb_true_iff in S as(X&Y);apply bool_decide_spec in X,Y.
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact R|]].
split;[exact(l_cont key shape f args tail s b ls rt v z Enter R X Y)|auto].
Qed.
Local Lemma YdrN {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_heap_mark,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
exact(YgH(fun _=>false)ltac:(intros f No;discriminate No) (Yh guestFn_heap_mark)eq_refl s t _).
Qed.
Import Qala.
Theorem YdrO {F}(local:bool)(start en s t:state 64 F)ws hi ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Ydh3 local)en ->reached(Ydh3 local)en leaf_body s ->YaJ(w2n ws)(globals en) ->w2n YG<=hi ->hi<=w2n ws -> (forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=hi) ->Yrt en ws hi s ->evaluate(leaf_body,s)=(Some(panSem.Return ret),t) ->Yrt en ws hi t.
Proof.
intros Map Base From Scope Alloc Sponge Hi Nibbles P0 Total.
pose proof(path_mapped _ _ _ _ Map From)as EntryMap.
pose proof(YN _ _(proj1 EntryMap)_ _ Scope)as Code.
assert(Preserve:forall a b:state 64 F,Yx b=Yx a ->Yrt en ws hi a ->Yrt en ws hi b)by(intros a b Frame Own;exact(Ydgv en a b ws hi Frame Own)).
pose proof Total as Run;rewrite replay_leaf_shape in Run.
destruct(YdrM _ _ _ _ _ s t ret Run)as(body&ls&rt&value&mid&last&Enter&Mark&AllocEdge&AllocRun&Output).
pose proof Enter as(vs&Args&Look&Time).
pose proof(Yal _ _ _ _ _ _ _ _ _ Code YPK Look)as ->.
lazymatch type of AllocRun with evaluate(_,?state)=_=>set(pre:=state)in*end.
assert(AtAlloc:lreach leaf_body s YdrK pre).
{ rewrite replay_leaf_shape;exact(lrs _ _ _ _ _ _(lr0 _ _)AllocEdge). }
pose proof(YdrN(set_locals ls(dec_clock s))mid value Code Mark)as Same.
assert(Ppre:Yrt en ws hi pre)by exact(Preserve s pre Same P0).
destruct(YdrM _ _ _ _ _ pre last ret AllocRun)as(callee&ls2&rt2&ptr&malloc&last2&Enter2&AllocBody&HashEdge&HashRun&Exit).
pose proof(Ydh8 local en ws hi YdrK(strlit "alloc")[Const(n2w 32)]EntryMap eq_refl pre callee ls2 rt2 _ malloc(reached_trans _ _ _ _ _ _ Scope(Y8 _ _ _ _ AtAlloc))Ppre Enter2 AllocBody Logic.I)as Palloc.
lazymatch type of HashRun with evaluate(_,?state)=_=>set(h:=state)in*end.
assert(HashPrefix:lreach leaf_body s(Seq YMO YdrJ)h)by exact(lrs _ _ _ _ _ _ AtAlloc HashEdge).
destruct(YaG YMO YdrJ h last2 ret eq_refl HashRun)as(read&Hash&TrieRun).
assert(HashSite:lreach leaf_body s YMO h)by exact(lrs _ _ _ _ _ _ HashPrefix(l_seql YMO YdrJ h)).
destruct(call_none _ _ _ _ Hash)as(hashfn&hls&hrt&hval&hashed&EntHash&HashBody& ->).
pose proof(Ydr3 local start en s h hashed ws hi hashfn hls hrt hval Map Base From Alloc Scope HashSite Sponge EntHash Palloc HashBody)as Phash.
set(lookup:=set_locals(locals h)hashed)in*.
assert(LookScope:reached(Ydh3 local)en YdrJ lookup).
{ apply(reached_trans _ _ _ _ _ _ Scope),Y8.
exact(lrs _ _ _ _ _ _ HashPrefix(l_seqr YMO YdrJ h lookup Hash)). }
destruct(YdrM _ _ _ _ _ lookup last2 ret TrieRun)as(trie&tls&trt&result&walked&last3&EntTrie&Walk&DropEdge&Drop&Return).
pose proof(Ybz _ _ _ _ _ _ _ _ _ LookScope(conj eq_refl eq_refl)EntTrie)as TrieAt.
pose proof(YN _ _(proj1 EntryMap)_ _ LookScope)as LookupCode.
pose proof EntTrie as(av&A&L&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _ LookupCode replay_leaf_trie_decl L)as ->.
pose proof(YdrH start en(set_locals tls(dec_clock lookup))walked ws hi result Map(reached_trans _ _ _ _ _ _ From TrieAt)Nibbles Hi Phash Walk)as(_&Words).
lazymatch type of Drop with evaluate(_,?state)=_=>set(done:=state)in*end.
assert(Done:reached(Ydh3 local)en YdrI done).
{ exact(reached_child _ _ _ _ _ _ LookScope(Ys6 _ _ _ _ DropEdge)). }
destruct(YaG Yc5q(panLang.Return(loc "r"))done last3 ret eq_refl Drop)as(after&Release&End).
pose proof(Yc5s done after(YN _ _(proj1 EntryMap)_ _ Done)Release)as Memory.
pose proof(YbW5 _ _ _ _ End)as Final.
destruct(P0)as((old&Heap&Room) &_).
split.
- exists old;split;[exact(YbW7 s t old ret Code Heap Total)|exact Room].
- intros a Above Below;rewrite Output,Exit,Return,Final.
change(memory after a=memory en a);rewrite Memory;exact(Words a Above Below).
Qed.
End Qann.
Module Qano.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav Qdc Qce Qqp QbH Qfd Qaq QaS QJ QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD Qlc.
Local Abbreviation decoder:=(Yh guestFn_decode_account_from_leaf).
Theorem YdrP {F}(s t:state 64 F)low ret:code s=Yi ->YaJ low(globals s) ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Init Run.
assert(Marks:check_marks[]decoder=true)by(vm_compute;reflexivity).
assert(Pure:Yg8 decoder=true)by(vm_compute;reflexivity).
assert(NoInit:forall q y args,reached decoder s q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed decoder s _ _ C eq_refl Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbeE decoder s low 0).
{ apply(YbeH decoder s low C Marks);intros lower Old k sh tail u Site Bound.
exact(YbeA decoder s lower(YlB low)C(Y33 decoder s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(Ybe7 decoder s 0(YlB low)C(Y33 decoder s low C NoInit 0 Saved) (decoder,s)(reached_root _ _)Pure _ _ Run Logic.I(N.le_0_l _)Init).
Qed.
End Qano.
Module Qanp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QCr QiZ Qr8 QT Qav QAl QbP QQ QHS Qai Qcc Qf7 Qaf QgV Qaq QJ QaS QalX Qani QY QN SiteTracker QG Qmo Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Abbreviation optional_body:=(Yh guestFn_ws_get_account_optional).
Local Example replay_decode_observer_checked:forallb(YaD YJK Ynx)(functions guestAst)=true/\ forallb(YaD YJK Ykd)(functions guestAst)=true/\ excludes_site YJK Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example replay_decoder_decl:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)], (Yh guestFn_decode_account_from_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Import Qala Qanj Qano.
Theorem YdrQ {F}(local:bool)(start en entry caller t final:state 64 F)ws hi lower args body ls rt ret outcome:mapped start ->base_addr start=n2w sourceBase -> (forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydh3 local)en ->evaluate(Ydh3 local,en)=(outcome,final) ->lower<=clock final ->YaJ(w2n ws)(globals en) ->8<=w2n ws ->reached(Ydh3 local)en optional_body entry ->lreach optional_body entry Yw0 caller ->QJ.entry_call caller(strlit "decode_account_from_leaf")args body ls rt ->args=decode_args ->Yrt en ws hi caller ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->Yrt en ws hi t.
Proof.
intros Map Base Constants Standalone Saved From Whole Low Alloc Ws Scope Visit Enter -> (Live&Keep)Run.
pose proof(reached_trans _ _ _ _ _ _ Scope(Y8 _ _ _ _ Visit))as Replay.
pose proof(reached_trans _ _ _ _ _ _ From Replay)as Actual.
pose proof(YN _ _(proj1 Map)_ _ From)as Code.
pose proof(YN _ _(proj1 Map)_ _ Actual)as CallerCode.
pose proof(Yxt _ _ _ _ Replay)as Seen;rewrite Whole in Seen.
destruct replay_decode_observer_checked as(ArenaTable&InitTable&First).
destruct(Yld YJK start caller Yw0 lower ArenaTable InitTable eq_refl eq_refl First ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)Map Base Standalone Saved eq_refl Actual(N.le_trans _ _ _ Low Seen))as(hp&fp&sp&Ptr&Arenas).
destruct Live as(actual&Heap&Live).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in Heap.
rewrite(proj1 Ptr)in Heap;injection Heap as<-.
assert(Placed:Qang.YQR caller(strlit "a")56(w2n ws)).
{ destruct local;[exact(Ydr2 en entry caller _ _ Code Alloc Scope Visit eq_refl)|exact(Ydqy en entry caller _ _ Code Alloc Scope Visit eq_refl)]. }
destruct Placed as(out&Out&Fresh&Extent).
destruct(YdG caller(strlit "decode_account_from_leaf")decode_args body ls rt _ _ _ 2%nat(strlit "acct_out")(Var Local(strlit "a"))CallerCode Enter replay_decoder_decl eq_refl eq_refl)as(dst&_&Address&Destination).
change(eval caller(Var Local(strlit "a"))=Some(ValWord out))in Out.
rewrite Out in Address;injection Address as<-.
assert(Here:YJ Yw0(strlit "decode_account_from_leaf")decode_args)by(split;reflexivity).
assert(Fit:w2n out+56<=dimword 64)by(pose proof(w2n_lt Yy);lia).
set(z:=set_locals ls(dec_clock caller))in*.
assert(Decl:body=Yh guestFn_decode_account_from_leaf).
{ pose proof Enter as(vs&_&Lookup&_).
exact(Qak.Yal _ _ _ _ _ _ _ _ _ CallerCode replay_decoder_decl Lookup). }
split.
- subst body;refine(YdrP z t(w2n ws)ret CallerCode _ Run).
exists hp;split;[exact(proj1 Ptr)|exact Live].
- intros a Above Below;rewrite<-(Keep a Above Below).
refine(YcvZ start caller t Yw0 decode_args body ls rt ret a out Map Base Actual Here Enter Constants Destination ltac:(lia)Fit _ Run).
exists hp,fp,sp;split;[exact Ptr|split;[exact Arenas|]];lia.
Qed.
End Qanp.
Module Qanq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QCr QHh QaB QT QcK Qjy Qan QAl QbP Qd4 QQ Qac Qai Qaf QJ Qaj QaS Qann Qalb QanX Qanp QalX QY QN SiteTracker QG QaVX Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Abbreviation leaf_body:=(Yh guestFn_ws_account_leaf).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition YdrR:prog 64:=If(Cmp Equal(RField 0(loc "leaf"))(Const(n2w 0)))(panLang.Return(Const(n2w 1)))Skip.
Local Definition YdrS:prog 64:=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)] (Seq Yw0(panLang.Return(loc "a"))).
Local Definition YdrT:=Seq YdrR YdrS.
Local Example replay_optional_shape:YD8=DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[loc "addr"]YdrT.
Proof. reflexivity. Qed.
Local Example replay_account_leaf_decl:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(leaf_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma YdrU {F}(en s t:state 64 F)ws hi r:code s=Yi ->Yrt en ws hi s ->evaluate(YdrR,s)=(r,t) ->Yrt en ws hi t.
Proof.
intros Code Own Run;apply(Ydgv en s t ws hi);[|exact Own].
exact(YgH(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)YdrR eq_refl s t r Code Run).
Qed.
Import Qala.
Theorem YdrV {F}(local:bool)(start en final:state 64 F)ws hi lower outcome:mapped start ->base_addr start=n2w sourceBase -> (forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydh3 local)en ->evaluate(Ydh3 local,en)=(outcome,final) ->lower<=clock final ->w2n YG<=hi -> (forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=hi) ->hi<=w2n ws ->YaJ(w2n ws)(globals en) ->optional_account_frame(Ydh3 local)en(Yrt en ws hi).
Proof.
intros Map Base Constants Standalone Saved From Whole Low Sponge Nibble Hi Alloc s t ret Scope Run Prior.
pose proof(path_mapped _ _ _ _ Map From)as EntryMap.
pose proof(YN _ _(proj1 EntryMap)_ _ Scope)as Code.
assert(Eight:8<=w2n YG)by(change(8<=2701132496);lia).
assert(Ws:8<=w2n ws)by lia.
rewrite replay_optional_shape in Run.
destruct(YdrM _ _ _ _ _ s t ret Run)as(body&ls&rt&value&mid&last&Enter&Leaf&Edge&Tail& ->).
pose proof Enter as(vs&Args&Lookup&Time).
pose proof(Yal _ _ _ _ _ _ _ _ _ Code replay_account_leaf_decl Lookup)as ->.
assert(LeafAt:reached(Ydh3 local)en leaf_body(set_locals ls(dec_clock s))).
{ refine(Ybz _ _ _ _ _ _ _ _ _ Scope _ Enter).
rewrite replay_optional_shape;split;reflexivity. }
assert(Nib:forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=hi)by exact Nibble.
pose proof(YdrO local start en(set_locals ls(dec_clock s))mid ws hi value Map Base From LeafAt Alloc Sponge Hi Nib Prior Leaf)as AfterLeaf.
lazymatch type of Tail with evaluate(_,?state)=_=>set(z:=state)in*end.
assert(Later:lreach YD8 s YdrT z).
{ rewrite replay_optional_shape;exact(lrs _ _ _ _ _ _(lr0 _ _)Edge). }
pose proof(YN _ _ Code _ _(Y8 _ _ _ _ Later))as CodeZ.
change(evaluate(Seq YdrR YdrS,z)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YdrR,z))as[[r|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(YdrU en z u ws hi _ CodeZ AfterLeaf Guard).
- assert(AtAlloc:lreach YD8 s YdrS u)by exact(lrs _ _ _ _ _ _ Later(l_seqr YdrR YdrS z u Guard)).
pose proof(YdrU en z u ws hi _ CodeZ AfterLeaf Guard)as PriorAlloc.
unfold YdrS in Tail.
destruct(YdrM _ _ _ _ _ u last ret Tail)as(alloc&als&art&record&allocated&last' &AllocEnter&Allocate&AllocEdge&Rest& ->).
pose proof(Ydh8 local en ws hi YdrS(strlit "alloc")[Const(n2w 56)]EntryMap eq_refl u alloc als art _ allocated(reached_trans _ _ _ _ _ _ Scope(Y8 _ _ _ _ AtAlloc))PriorAlloc AllocEnter Allocate Logic.I)as AfterAlloc.
lazymatch type of Rest with evaluate(_,?state)=_=>set(d:=state)in*end.
assert(DecodePrefix:lreach YD8 s(Seq Yw0(panLang.Return(loc "a")))d)by exact(lrs _ _ _ _ _ _ AtAlloc AllocEdge).
assert(DecodeSite:lreach YD8 s Yw0 d)by exact(lrs _ _ _ _ _ _ DecodePrefix(l_seql Yw0 _ d)).
destruct(YaG Yw0(panLang.Return(loc "a"))d last' ret eq_refl Rest)as(w&Decode&End).
destruct(call_none _ _ _ _ Decode)as(decoder&dls&drt&dval&decoded&DecoderEnter&Decoder& ->).
pose proof(YdrQ local start en s d decoded final ws hi lower decode_args decoder dls drt dval outcome Map Base Constants Standalone Saved From Whole Low Alloc Ws Scope DecodeSite DecoderEnter eq_refl AfterAlloc Decoder)as P.
pose proof(YbW5 _ _ _ _ End)as Final;subst last'.
exact P.
Qed.
End Qanq.
Module Qanr.
Import Base.
Import words.
Import panSem.
Import QaQ QAr Qae QGF.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import Qamp QamA QT Qaf.
Import finite_map.
Import Parameters.
Import Qand Qanf Qanq Qd4 QAl QbP Qai QaVX QalX QaS QJ QQ QG Qag ProtectedGlobal Qan QkH.
Theorem YdrW {F}(start s t:state 64 F)h out sec ret:mapped start ->base_addr start=n2w sourceBase -> (forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YD8 s ->YRf s h out sec ->evaluate(YD8,s)=(Some(panSem.Return ret),t) ->YRf t h out sec.
Proof.
intros M B Constants P S At(hp&root&live&kinds&Graph&Paths)Run.
pose proof(proj1 Graph)as Hp;pose proof(proj1(proj2 Graph))as Hash.
destruct(Ydqj start s M B At)as(old&Old&_&Lim&Al).
unfold Yn in Hp;rewrite Hp in Old;injection Old as<-.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact Hp|split;[lia|exact Lim]]).
set(lo:=Yg2 out).
assert(Front:w2n YG<=lo)by(unfold lo,Yg2;apply N.le_max_l).
assert(Nib:forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p N;pose proof(Ydql start s M B At out Hash p N);unfold lo,Yg2;pose proof(N.le_max_r(w2n YG)(w2n out+40));lia. }
assert(Fit:lo<=w2n hp)by(destruct Graph as(_&_&Size&Low&_);unfold lo;lia).
assert(Prior:Yrt s hp lo s)by(split;[exact Alloc|intros;reflexivity]).
pose proof(YdrV true start s t hp lo 0(Some(panSem.Return ret))M B Constants P S At Run(N.le_0_l _)Front Nib Fit Alloc s t ret(reached_root _ _)Run Prior)as((next&Next&Rise&_) &Words).
refine(Ydqh s t h hp out root sec live kinds next YD8 _ Graph Paths Al Next Rise _ Run Words).
exact(Yao _ _(proj1 mpt_scratch_checks)(YD8,s)(YN _ _(proj1 M)_ _ At)eq_refl _ _ Run).
Qed.
End Qanr.
Module Qans.
Import Base Classical.
Import words.
Import panSem.
Import Qalj Qalg QaQ Qwp QAr.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QamA QT.
Import Ast.
Import Qat QJ ProtectedGlobal.
Definition YEe {F}(s:state 64 F)h hp root sec live kinds a:Prop:=cells(YQk h hp kinds live)a \/cells(YcGF h root sec)a \/Ydig s live kinds a.
End Qans.
Module Qant.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QanD Qamr Qamq Qamp QamG QamE QanR Qan2 Qan0 Qamz QanE Qamw Qan1 QamA QJ SiteTracker QN QT.
Import Qjy QanW QgM Qab QanY Qanc Qat Qlc Qf7 Qav.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition YdrX(p:prog 64):=match p with Call _ f(Var Local m::_)=>bool_decide(f=strlit "htab_set") &&bool_decide(m=strlit "cache")|_=>false end.
Local Example cache_heap_checked:forallb(YaD YdrX writer_family)(functions guestAst)=true/\ forallb(YaD YdrX Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example table_decl:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
End Qant.
Module Qanu.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qab.
Import Qamo Qaq QJ SiteTracker QgM Qjy QR5 QbC Qe0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdrY(family:funname->bool)(p:prog 64):bool:=match p with Skip|Assign Local _ _|panLang.Return _=>true|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>family f|_=>false end.
Definition YdrZ {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)p f args:=forall s body ls rt ret t,lreach root en p s ->P s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->P t.
Theorem Ydra {F} root(en:state 64 F)(P:state 64 F->Prop)family:normal_region_check(YdrY family)family root=true -> (forall s t,Yj t=Yj s ->P s ->P t) -> (forall p f args,family f=true ->YJ p f args ->YdrZ root en P p f args) ->P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Same Calls Initial q s Site.
assert(Atom:forall p,YdrY family p=true ->YUA root en P p).
{ intros p Mark u t At Own Run;destruct p;cbn[YdrY]in Mark;try discriminate.
- rewrite evaluate_eqn in Run;injection Run as<-;exact Own.
- destruct v;try discriminate;destruct(Yc5 _ _ _ _ Run)as(x&_& ->);eapply(Same u);[reflexivity|exact Own].
- destruct o as[[dst handler]|];try discriminate;destruct dst as[[scope key]|];[destruct scope|];destruct handler;try discriminate.
+destruct(YqI _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&Args&Lookup&Body& ->).
eapply(Same z);[reflexivity|];eapply(Calls(Call(Some(Some(Local,key),None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own);[exists vs;exact(conj Args(conj Lookup(YB6 _ _ _ _ _ Run)))|exact Body].
+destruct(call_none _ _ _ _ Run)as(body&ls&rt&val&z&Enter&Body& ->).
eapply(Same z);[reflexivity|];exact(Calls(Call(Some(None,None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own Enter Body).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
assert(Bind:forall key sh f args tail(st u:state 64 F),family f=true ->lreach root en(DecCall key sh f args tail)st ->lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Name At Edge Own;inversion Edge;subst.
match goal with Body:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>eapply(Same z);[reflexivity|]end;eapply(Calls(DecCall key(shape_of val)f args tail)f args Name(conj eq_refl eq_refl));eassumption. }
destruct(Ydn2 root en P(YdrY family)family Same Atom Bind q s Check Initial Site)as[(_&Done)|(p&u&Leaf&At&Own&Last)];[exact Done|].
destruct(lreach_first _ _ _ _ Last)as[(_& ->)|(? & ? &Edge&_)];[exact Own|].
inversion Edge;subst;cbn[YdrY]in Leaf;try discriminate.
match type of Leaf with context[match ?dst with _=>_ end]=>destruct dst as[[sc k]|];[destruct sc|];discriminate end.
Qed.
End Qanu.
Module Qanv.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qab QalL Qac0 QuP QcU QCK Qa9 Qat QaS QjR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YBp {F} primary secondary(protect:word 64->Prop)(s:state 64 F):=exists hp r peer,Yn s hp/\w2n hp<=w2n Yy/\Yo r=primary/\Yo peer=secondary/\ Yaw r=20/\Yaw peer=20/\YaT s hp r/\YaT s hp peer/\Yau(YV peer)r/\ forall a,protect a ->Ydg2 hp r a/\Ydg2 hp peer a.
Lemma Ydrb {F} primary secondary protect(s:state 64 F):YBp primary secondary protect s ->YBp secondary primary protect s.
Proof.
intros(hp&r&peer&H&L&A&B&X&Y&R&Q&Apart&P).
exists hp,peer,r;split;[exact H|split;[exact L|split;[exact B|split;[exact A|split;[exact Y|split;[exact X|split;[exact Q|split;[exact R|split;[exact(YCx _ _ Apart)|]]]]]]]]].
intros a Hit;destruct(P a Hit);auto.
Qed.
Lemma Ydrc(hp stop:word 64)row a:w2n hp<=w2n stop ->Ydg2 hp row a ->Ydg2 stop row a.
Proof.
intros Grow(b&n&Low&Sz&Top&Apart&Own);exists b,n;split;[exact Low|split;[exact Sz|split;[lia|exact(conj Apart Own)]]].
Qed.
Theorem Ydrd {F}(s t:state 64 F)primary secondary protect key value ret:YBp primary secondary protect s ->(forall hp,Yn s hp ->aligned 3 hp) ->w2n key+20+7<=w2n primary ->mapped s ->Ya s(strlit "t")primary ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YBp primary secondary protect t/\forall a,protect a ->memory t a=memory s a.
Proof.
intros(hp&r&peer&H&Lim& <- & <- &Size&Bytes&Row&Peer&Apart&Protect)A Fit M T K V Run.
rewrite<-Size in Fit.
split;[|intros a Hit;exact(YJv s t hp r key value ret a(proj1 Row)H Lim M T K V Run(proj1(Protect a Hit)))].
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YIQ(w2n hp)s t _ M Alloc Run Logic.I)as(top&Ptr&Grow&Limit).
destruct(Yd60 s t hp r peer key value ret Row Peer Apart H(A hp H)Lim Fit M T K V Run)as(P& [Same|(nodes&ord&stop&S&Al&New&Siblings)]).
- exists top,r,peer;split;[exact Ptr|split;[exact Limit|split;[reflexivity|split;[reflexivity|split;[exact Size|split;[exact Bytes|split;[exact(Ydg4 _ hp top _ Same Grow)|split;[exact(Ydg4 _ hp top _ P Grow)|split;[exact Apart|]]]]]]]]].
intros a Hit;destruct(Protect a Hit)as(X&Y);split;apply(Ydrc hp top);assumption.
- unfold Yn in S;rewrite Ptr in S;injection S as<-.
exists top,(relocated_row r hp nodes ord),peer;split;[exact Ptr|split;[exact Limit|split;[reflexivity|split;[reflexivity|split;[exact Size|split;[exact Bytes|split;[exact New|split;[exact(Ydg4 _ hp top _ P Grow)|split;[exact Siblings|]]]]]]]]].
intros a Hit;destruct(Protect a Hit)as(X&Y);split;[exact(Ydg5 t hp top r nodes ord a(proj1 New)Grow X)|exact(Ydrc hp top peer a Grow Y)].
Qed.
End Qanv.
Module Qanw.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import QalV Qald Qcq Qbi Qbm QaT QgR Qa9 Qat QcU Qbh Qr8 QJ SiteTracker Qalb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yqj:prog 64:=match YCu with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example new_decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ydre {F}(en caller:state 64 F)hp cache target:mapped en ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaT en hp cache ->target<>YCu ->lreach YCu en target caller ->exists u last roots,Yo roots=hp/\Yaw roots=20/\Ya u(strlit "new_roots")hp/\ mapped u/\Yn u last/\aligned 3 last/\w2n hp+88<=w2n last<=w2n Yy/\ YaT u last cache/\YaT u last roots/\Yau(YV cache)roots/\ lreach YCu en Yqj u/\lreach Yqj u target caller.
Proof.
intros M H Al L Cache Diff At.
destruct(ProofBatch0063.QalV.Ydge _ _ _ _ Yqj en caller target Diff At)as(pc&ls&rt&val&z&Enter&Body&Step&Tail).
set(args:=[Const(n2w 20);Const(n2w 64)]:list(exp 64)).
destruct(YdG en _ args pc ls rt _ _ _ 0%nat _ _(proj1 M)Enter new_decl eq_refl eq_refl)as(size& -> &Sz&K);change(Some(ValWord(n2w 20:word 64))=Some(ValWord size))in Sz;injection Sz as<-.
destruct(YdG en _ args _ ls rt _ _ _ 1%nat _ _(proj1 M)Enter new_decl eq_refl eq_refl)as(cap&_&Cp&C);change(Some(ValWord(n2w 64:word 64))=Some(ValWord cap))in Cp;injection Cp as<-.
pose proof(proj1 Cache)as(Base&Width&Wide&Content).
assert(Top:w2n(Yo cache)+88<=w2n hp).
{ pose proof(YcE en hp _ _ _ _ Content Base Wide(Yo cache)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit);exact Fit. }
set(entry:=set_locals ls(dec_clock en))in*.
destruct(Y6v entry z hp 20 24 32 val M H ltac:(lia)L Al ltac:(vm_compute;reflexivity)K C Body)as(-> &stop&Ptr&Az&Ext&Empty).
destruct(YcmB z hp stop YaL ltac:(lia)ltac:(apply YcmA;apply in_or_app;right;left;reflexivity)Empty)as(row&Addr&Bytes&Stride&BaseR&WidthR&WideR&ContentsR).
assert(New:YaT z stop row).
{ split;[exact(conj BaseR(conj WidthR(conj WideR(YL9 _ _ _ _ _ _ ContentsR))))|].
left;rewrite Addr;destruct Empty as(ks&ns&ord&half&_&_&E&_);exact E. }
destruct Enter as(vs&_&Lookup&_);rewrite(proj1 M)in Lookup.
destruct(Ydh7 en z(strlit "htab_new")vs _ ls rt hp(ValWord hp)eq_refl M H L Lookup Body)as(_&Old).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
assert(Updated:YaT z stop cache)by exact(YdhH en z hp cache stop Cache ltac:(lia)D Byte Old).
set(u:=set_var(strlit "new_roots")(ValWord hp)(set_locals(locals en)z))in*.
exists u,stop,row;split;[exact Addr|split;[exact Bytes|split]].
- unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact(YI _ _ _ _ Body M)|split;[exact Ptr|split;[exact Az|split;[exact Ext|split;[exact(Yh6 z u stop cache eq_refl eq_refl eq_refl Updated)|split;[exact(Yh6 z u stop row eq_refl eq_refl eq_refl New)|split;[|exact(conj Step Tail)]]]]]]].
intros b len d n Seg Target;pose proof(YcE en hp _ _ _ _ Content Base Wide b len Seg)as(_&_&Bound).
destruct(proj1 New)as(_&_&_&_&_&_&_&_&pos&next&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_).
destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;rewrite<-Addr in Bound;lia.
Qed.
End Qanw.
Module Qanx.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qab.
Import Qanw QalV Qanv QcU Qat Qau SiteTracker QeS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YHV(fence a:word 64):Prop:=exists b n,88<=w2n b/\24<=n/\w2n b+n<=w2n fence/\YD b n a.
Lemma Ydrf {F}(en caller:state 64 F)roots target:Ya en(strlit "new_roots")roots ->lreach Yqj en target caller ->Ya caller(strlit "new_roots")roots.
Proof.
intros R S;unfold Ya;rewrite(YjI(strlit "new_roots")Yqj en target caller ltac:(vm_compute;reflexivity)S);exact R.
Qed.
Theorem Ydrg {F}(en caller:state 64 F)hp row bs target:mapped en ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaT en hp row ->Yaw row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yo row) ->target<>replay ->target<>YCu ->lreach replay en target caller ->exists copied u roots,lreach replay en YCu copied/\lreach YCu copied Yqj u/\ Ya copied(strlit "cache")hp/\Ya u(strlit "new_roots")roots/\w2n hp+88<=w2n roots/\ mapped u/\YBp hp roots(YHV hp)u/\lreach Yqj u target caller.
Proof.
intros M H Al L Row Size Bs Slot Diff D2 Visit.
destruct(Ydgf true en caller hp row bs target(proj2 Row)M H Al L(proj1 Row)Bs Slot Diff Visit)as(copied&c&next&Addr&Bytes&Cache&Mc&Hc&Ac&Lc&Rc&Jc&Old&Step&Rest).
pose proof Rc as(_&_&_&_&_&_&_&End&pos&nx&live&slots& ((Tn&No&Eo) &_) &_).
assert(Edge:w2n hp+88<=w2n next)by(rewrite<-Addr;lia).
destruct(Ydre copied caller next c target Mc Hc Ac Lc(conj Rc Jc)D2 Rest)as(u&stop&roots&RootAddr&RootSize&Root&Mu&Hu&Au&Cap&C&R&Apart&Route&Tail).
exists copied,u,next;split;[exact Step|split;[exact Route|split;[exact Cache|split;[exact Root|split;[exact Edge|split;[exact Mu|split;[|exact Tail]]]]]]].
exists stop,c,roots;split;[exact Hu|split;[exact(proj2 Cap)|split;[exact Addr|split;[exact RootAddr|split;[congruence|split;[exact RootSize|split;[exact C|split;[exact R|split;[apply YCx;exact Apart|]]]]]]]]].
intros a(b&n&Low&Sz&Top&Own);split.
- eapply(Ydgh u stop c b n a(proj1 C)Low Sz);[now rewrite Addr|exact Own].
- eapply(Ydgh u stop roots b n a(proj1 R)Low Sz);[rewrite RootAddr;lia|exact Own].
Qed.
End Qanx.
Module Qany.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT Qab.
Import Parameters.
Import Qana Qanb QanY Qant Qat QaJ QJ SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition cache_site:=Qant.YdrX.
Definition Ydrh {F}(en:state 64 F)cache:Prop:=forall p s,(p=YdqZ \/p=YdqR) ->lreach replay en p s ->exists row,Ya s(strlit "sw")(Yo row) /\Ybl s cache row/\Yaw row=20.
Local Lemma YOU {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.
End Qany.
Module Qanz.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qang Qanh Qd7 SiteTracker Qc0 QT QN QJ QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Definition Ydri(p:prog 64):=invokes_name(strlit "u256_to_be_min")p||invokes_name(strlit "rlp_encode_bytes")p.
Definition Ydrj:=invokes_name(strlit "memcpy").
Definition Ydrk key(p:prog 64):=match p with|DecCall _ _ name[_;_;_;_;Var Local output]_=>bool_decide(name=strlit "encode_account") &&bool_decide(output=key) |_=>false end.
Local Lemma Ydrl {F}(en:state 64 F)floor key span p s:code en=Yi ->YaJ floor(globals en) ->lreach replay_body en p s ->match p with|DecCall k _ f args _=>k=key ->Ydqr span f args=true ->YaJ floor(globals s) |_=>True end.
Proof.
intros Code Alloc Site;destruct p;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_).
apply bool_decide_spec in Name;subst m0.
refine(Ydqv en s floor _ Code Alloc(Y8 _ _ _ _ Site)_).
vm_compute;reflexivity.
Qed.
Theorem Ydrm {F}(en s:state 64 F)key span floor p target:code en=Yi ->YaJ floor(globals en) ->keeps_local key replay_body=true ->retains_allocated_buffer key span target false replay_body=true ->lreach replay_body en p s ->target p=true ->YQR s key span floor.
Proof.
intros Code Alloc Keep Check Site Mark.
exact(Ydqt replay_body en key span floor target p s Code Keep Check(fun p0 s0 At=>Ydrl en floor key span p0 s0 Code Alloc At)Site Mark).
Qed.
Theorem Ydrn {F}(en s:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->lreach replay_body en p s ->Ydri p=true ->YQR s(strlit "vbuf")96 floor.
Proof.
intros Code Alloc At Site.
exact(Ydrm en s(strlit "vbuf")96 floor p Ydri Code Alloc ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
Qed.
Theorem Ydro {F}(en s:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->lreach replay_body en p s ->Ydrj p=true ->YQR s(strlit "enc")40 floor.
Proof.
intros Code Alloc At Site.
exact(Ydrm en s(strlit "enc")40 floor p Ydrj Code Alloc ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
Qed.
Theorem Ydrp {F}(en s:state 64 F)floor p key:code en=Yi ->YaJ floor(globals en) ->lreach replay_body en p s ->(key=strlit "enc" \/key=strlit "enc2") ->Ydrk key p=true ->YQR s key 128 floor.
Proof.
intros Code Alloc At[First|Second]Site;subst key.
- exact(Ydrm en s(strlit "enc")128 floor p(Ydrk(strlit "enc"))Code Alloc ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
- exact(Ydrm en s(strlit "enc2")128 floor p(Ydrk(strlit "enc2"))Code Alloc ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Site).
Qed.
End Qanz.
Module Qao0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeS QT QU Qc0 Qdc Qang Qaq QJ QaS Qanz QN SiteTracker Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation Yjs:=(Yh guestFn_execute_block).
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Definition Ydrq(p:prog 64):=match p with DecCall k _ f args _=>bool_decide(k=strlit "root") &&Ydqr 32 f args|_=>false end.
Local Example replay_output_decl:FLOOKUP Yi(strlit "compute_state_root")=Some([(strlit "out",One)],(replay_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Definition Ydrr(p:prog 64):=match p with|panLang.Call _ f[Var Local k;Var Local dst] |DecCall _ _ f[Var Local k;Var Local dst]_=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "mpt") &&bool_decide(dst=strlit "root") |_=>false end.
Local Example root_output_routes:keeps_local(strlit "root")replay_body=true/\ retains_allocated_buffer(strlit "root")32 Ydrr false replay_body=true/\ keeps_local(strlit "out")replay_body&&nobind(strlit "out")replay_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydrs {F}(en caller:state 64 F)floor p args:code en=Yi ->YaJ floor(globals en) ->YQR en(strlit "out")32 floor ->lreach replay_body en p caller ->YJ p(strlit "mpt_root")args ->exists out expr,List.nth_error args 1=Some expr/\eval caller expr=Some(ValWord out) /\ floor<=w2n out/\w2n out+32<=w2n Yy.
Proof.
intros Code Alloc External At Here.
destruct root_output_routes as(Keep&Track&Output).
pose proof(Ygi _ _ _ _ _ _ At Here)as Shape.
change(In args[[Var Local(strlit "mpt");Var Local(strlit "root")]; [Var Local(strlit "state_mpt");Var Local(strlit "out")]])in Shape.
destruct Shape as[<-|[<-|[]]].
- assert(Mark:Ydrr p=true).
{ unfold Ydrr;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[Name Arguments];subst;reflexivity. }
destruct(Ydrm en caller(strlit "root")32 floor p Ydrr Code Alloc Keep Track At Mark)as(out&Val&Low&High).
exists out,(Var Local(strlit "root"));auto.
- destruct External as(out&Val&Low&High).
assert(OutWord:Ya caller(strlit "out")out).
{ unfold Ya;rewrite(YjI _ _ _ _ _ Output At);exact Val. }
exists out,(Var Local(strlit "out"));auto.
Qed.
End Qao0.
Module QdG.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qgj.
Import Qfc Qaq SiteTracker.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F ->Prop).
Definition Ydrt p:=forall s t r,lreach root start p s ->evaluate(p,s)=(r,t) ->YXt r ->P(Yj s) ->P(Yj t).
Definition YlE(allow:mlstring->bool) :=forall site caller f args body ls rt,lreach root start site caller ->YJ site f args ->allow f=true ->entry_call caller f args body ls rt ->forall z v,evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->P(Yj caller) ->P(Yj z).
Hypothesis Code:code start=Yi.
Lemma Ydru g b:Ydrt b ->Ydrt(While g b).
Proof.
intros Body s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r R E Good Initial;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact Initial].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact Initial].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;exact Initial|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B.
pose proof(Body _ _ _(lrs _ _ _ _ _ _ R(l_wbody _ _ _ _ G Nz C))B)as D.
pose proof(evaluate_clock _ _ _ _ B)as L;change(clock u<=clock s-1)in L.
destruct o as[[]|];try solve[injection E as<- <-;first[exact(D I Initial)|exact(D Good Initial)]].
all:refine(IH(clock u)ltac:(lia)u eq_refl t r _ E Good(D I Initial));eapply lrs;[exact R|eapply l_wnext;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma Y2S special allow:YlE allow -> (forall p,special p=true ->Ydrt p) ->forall p,checked_frame_control special allow p=true ->Ydrt p.
Proof.
intros Env Special p;induction p;cbn[checked_frame_control];intros Q;match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;try solve[apply Ydru,IHp,Q].
all:intros st t r R E Good Initial;pose proof(Ydb _ _ _ _ Code R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;exact Initial.
- destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;exact Initial];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;exact Initial].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(IHp Q _ _ _(lrs _ _ _ _ _ _ R(l_dec _ _ _ _ _ _ V S))B Good Initial).
- destruct v;try discriminate Q;destruct(eval st e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact Initial.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o u]eqn:L.
pose proof(IHp1 A _ _ _(lrs _ _ _ _ _ _ R(l_seql _ _ _))L)as D.
destruct o;[injection E as<- <-;exact(D Good Initial)|];apply(IHp2 B _ _ _(lrs _ _ _ _ _ _ R(l_seqr _ _ _ _ L))E Good);exact(D I Initial).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact Initial].
pose proof(lrs _ _ _ _ _ _ R(l_branch _ p1 p2 _ _ G))as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good Initial)|exact(IHp2 B _ _ _ BR E Good Initial)].
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact Initial].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact Initial].
all:destruct(clock st=?0)eqn:Cl;[injection E as<- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:B.
all:destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ _ _ _ _ _ _ R(conj eq_refl eq_refl)Q Entry _ v B)as D.
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact(D Initial).
- apply Bool.andb_true_iff in Q as[A B].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|injection E as<- <-;exact Initial].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact Initial].
destruct(clock st=?0)eqn:Cl;[injection E as<- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:Run.
destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
pose proof(Env _ _ _ _ _ _ _ R(conj eq_refl eq_refl)A Entry _ v Run)as D.
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(D Initial)];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as<- <-.
exact(IHp B _ _ _(lrs _ _ _ _ _ _ R(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Run S T))Body Good(D Initial)).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;exact Initial];destruct(_&&_)%bool;injection E as<- <-;exact Initial.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;exact Initial.
Qed.
End NormalEffects.
Import Qh0.
Lemma Ydrv {F} root(start:state 64 F)P p:YHg root start P p ->Ydrt root start P p.
Proof. intros All s t r Site;exact(All s t r(Y8 _ _ _ _ Site)). Qed.
Lemma Ydrw {F} root(start:state 64 F)P allow site u f args body ls rt:code start=Yi ->Yyp root start P allow ->lreach root start site u ->YJ site f args ->allow f=true ->entry_call u f args body ls rt ->forall z v,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P(Yj u) ->P(Yj z).
Proof.
intros C All Visit Here A Entry;pose proof(Y8 _ _ _ _ Visit)as At.
pose proof(YeF root start site u f args body ls rt At Here Entry)as Body.
destruct Entry as(vs&_&L&_);rewrite(Ydb _ _ _ _ C Visit)in L.
intros z v E;exact(All _ _ _ _ _ A L _ _ _ Body E).
Qed.
Import QQV QaM QaQ.
Theorem Ydrx {F} root(start:state 64 F)frame special mark allow q u p s:code start=Yi ->(forall p,special p=true ->Ydrt root start(fun st=>holds frame(memory st))p) ->YlE root start(fun st=>holds frame(memory st))allow ->caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->lreach root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply lrs;[exact At|apply l_dec;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head&Rest);apply(IHTrail Rest);[eapply lrs;[exact At|apply l_seqr;assumption]|].
exact(Y2S root start _ C special allow Calls Special a Head s mid None(lrs _ _ _ _ _ _ At(l_seql _ _ _))H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+eapply lrs;[exact At|eapply l_cont;eassumption].
+exact(Calls _ _ _ _ _ _ _ At(conj eq_refl eq_refl)Allowed H0 mid v H1 Held).
Qed.
End QdG.
Module Qao1.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import SiteTracker.
Import string.
Import Ast.
Import QdG QQV QaM QrM QnG Qb8.
Theorem Y70 {F} root(start:state 64 F)(P:state 64 F->Prop)special mark allow q u p s:code start=Yi ->(forall p,special p=true ->Ydrt root start P p) ->YlE root start P allow ->caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->lreach root start p s ->P(Yj s) ->P(Yj u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply lrs;[exact At|apply l_dec;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head&Rest);apply(IHTrail Rest);[eapply lrs;[exact At|apply l_seqr;assumption]|].
exact(Y2S root start _ C special allow Calls Special a Head s mid None(lrs _ _ _ _ _ _ At(l_seql _ _ _))H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+eapply lrs;[exact At|eapply l_cont;eassumption].
+exact(Calls _ _ _ _ _ _ _ At(conj eq_refl eq_refl)Allowed H0 mid v H1 Held).
Qed.
Definition Ydry f:=List.existsb(fun n=>bool_decide(f=n)) (List.map strlit["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";"decode_transaction";
"process_transaction";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit"]).
Definition Ydrz(p:prog 64):=match p with Assign Global key _=>bool_decide(key=strlit "bal_index")|_=>false end.
Definition Yds0:=YvV(strlit "root").
Definition Yds1:=Eval vm_compute in match first_mark_before_call Yds0(strlit "compute_state_root")YaM with Some p=>p|None=>Skip end.
End Qao1.
Module Qao2.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qaq SiteTracker.
Import string.
Import Ast.
Import QaM QrM Qb8 Qao1 Qd5 QPJ Qdi QaA Qak QQ.
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation system:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yds2 {F}(en caller:state 64 F)site args:mapped en ->lreach block en site caller ->YJ site(strlit "compute_state_root")args ->exists b sys before,reached block en YaM b/\reached YaM b system sys/\ caller_path Yds0 Yds1 before YaM b/\lreach Yds1 before site caller.
Proof.
intros M At Here.
destruct(YsW YK1(strlit "compute_state_root")block YaM en caller site args eq_refl At Here)as(b&Prefix&Rest).
pose proof(Y8 _ _ _ _(YAH _ _ _ _ _ Prefix))as Beacon.
destruct(YsW Yds0(strlit "compute_state_root")YaM Yds1 b caller site args eq_refl Rest Here)as(before&Trail&End).
pose proof Trail as Copy;rewrite(proj1 beacon_call_shape)in Copy.
inversion Copy;subst;try discriminate.
match goal with Run:evaluate(YjF,b)=(None,?mid) |- _=>rewrite(proj2 beacon_call_shape)in Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_)end.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(system,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ Beacon)Fn Look)as ->.
exists b,(set_locals ls(dec_clock b)),before;split;[exact Beacon|split;[|exact(conj Trail End)]].
rewrite(proj1 beacon_call_shape);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
rewrite(proj2 beacon_call_shape);apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YkD;eassumption]].
Qed.
End Qao2.
Module Qao3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import Qana Qanb QanY Qant Qat Qr8 QG Qaq QJ SiteTracker Qca.
Open Scope N_scope.
Import Qanx Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao0 QamF Qe0 QeS Qan1 QQ Qd7.
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation mark:=Qao0.Ydrq.
Local Abbreviation target:=(invokes_name(strlit "compute_state_root")).
Definition Yds3:=Eval vm_compute in List.hd Skip(List.filter mark(subs block)).
Local Definition following:=match Yds3 with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Definition Yds4:prog 64:=Call(Some(None,None))(strlit "compute_state_root")[Var Local(strlit "root")].
Local Example allocation_scan:inside_mark mark target block=true/\List.filter mark(subs block)=[Yds3] /\ allcalls(strlit "compute_state_root")following=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yds5 {F}(before caller:state 64 F)p args body ls rt:mapped before ->lreach Yds3 before p caller ->YJ p(strlit "compute_state_root")args ->QJ.entry_call caller(strlit "compute_state_root")args body ls rt ->exists upper,Yn before upper/\ let entry:=set_locals ls(dec_clock caller)in body=replay/\Ya entry(strlit "out")upper/\Yn entry(Yac upper(n2w 32)) /\ memory entry=memory before/\memaddrs entry=memaddrs before/\be entry=be before/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals before)k) /\ (w2n upper<=w2n Yy ->w2n upper+32<=w2n(Yac upper(n2w 32))) /\w2n(Yac upper(n2w 32))<=w2n Yy.
Proof.
intros M Path Here Enter.
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq Yds4 following))before p caller)in Path.
destruct(YmD _ _ _ _ _ _ _ _ Path)as[(-> &_)|(pc&al&ar&value&last&Allocation&Run&_&Tail)];[discriminate(proj1 Here)|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> &_)|[Direct|(mid&_&After)]];[contradiction Here| |].
2:{ pose proof(Ygi _ _ _ _ _ _ After Here)as Bad;rewrite(proj2(proj2 allocation_scan))in Bad;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(-> & ->)|(q&u&E&_)];[|inversion E].
destruct Here as[_<-].
pose proof(proj1 M)as Code.
destruct(YdG before _ _ pc al ar _ _ _ 0%nat _ _ Code Allocation ProofBatch0064.Qan1.alloc_decl eq_refl eq_refl)as(bytes& -> &Eq&Narg).
change(Some(ValWord(n2w 32))=Some(ValWord bytes))in Eq;injection Eq as<-.
destruct(Yd8(set_locals al(dec_clock before))last _ value Code Narg Run)as(upper&Hp&Grow&Lim& -> &Mem&G).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
match type of Enter with QJ.entry_call ?st _ _ _ _ _=>set(callstate:=st)in*end.
assert(C:code callstate=Yi)by(exact(proj1(YI _ _ _ _ Run M))).
destruct(YdG callstate _ _ body ls rt _ _ _ 0%nat _ _ C Enter Qao0.replay_output_decl eq_refl eq_refl)as(ptr& -> &Local&Out).
change(FLOOKUP(locals callstate)(strlit "root")=Some(ValWord ptr))in Local;unfold callstate in Local;cbn[set_var set_locals locals]in Local;try rewrite FLOOKUP_UPDATE in Local;injection Local as<-.
exists upper;split;[exact Hp|split;[reflexivity|split;[exact Out|split;[|split;[exact Mem|split;[exact D|split;[exact Byte|split;[|exact(conj Grow Lim)]]]]]]]].
- unfold Yn;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(Yac upper(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intros k Diff;change(FLOOKUP(globals last)k=FLOOKUP(globals before)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.
End Qao3.
Module Qao4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaf Qab.
Import Parameters.
Import Qana Qanb QanY Qant Qat QG Qaq QJ SiteTracker Qav.
Open Scope N_scope.
Import Qanx Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao3 Qao0 QafC QcT QS9 QeS QcK.
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition shape(p:prog 64):bool:=match p with DecCall _ _ f _(DecCall _ _ g _ _)=>bool_decide(f=strlit "htab_copy") &&bool_decide(g=strlit "htab_new")|_=>false end.
Local Definition named(f:funname):=bool_decide(f=strlit "compute_state_root").
Local Example origin_checked:forallb(Yrq shape named)(functions guestAst)=true/\ forallb(YaD(Yiw shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\ guest_callers(strlit "compute_state_root")=[strlit "execute_block"].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst.
Theorem Yds6 {F}(start entry:state 64 F):code start=Yi ->reached QG.entry_call start replay entry ->exists en site caller args ls rt,reached QG.entry_call start block en/\lreach block en site caller/\ YJ site(strlit "compute_state_root")args/\QJ.entry_call caller(strlit "compute_state_root")args replay ls rt/\entry=set_locals ls(dec_clock caller).
Proof.
intros C At;destruct origin_checked as(D&Parents&Names).
destruct(Ygm shape(fun _=>false)named D Parents QG.entry_call start entry replay C eq_refl eq_refl At eq_refl)as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(YOu _ _ _ _ Path)as[Local|(p&s&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(Ygi _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
pose proof(Ybz _ _ _ _ _ _ _ _ _ Earlier Call Act)as Visited.
pose proof(Ygi _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdPG(functions guestAst)name params pc r(strlit "compute_state_root")args DF A)as Owner.
change(List.In name(guest_callers(strlit "compute_state_root")))in Owner;rewrite Names in Owner;destruct Owner as[<-|[]].
rewrite(proj2 ProofBatch0060.QS9.declarations)in Decl;injection Decl as _<- _.
exists(set_locals bindings(dec_clock s)),q,u,args,ls,sh;auto.
Qed.
End Qao4.
Module Qao5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qaf Qab.
Import Parameters.
Import Qana Qanb QanY Qant Qat Qac QY QG QJ SiteTracker.
Open Scope N_scope.
Import Qanx Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao0 Qe0 Qan1 QQ QrM Qao1 Qao2 Qb8 Qao4 QQV QaM QdG Qao3.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation system:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yds7 {F}(start entry:state 64 F)(P:state 64 F->Prop):mapped start ->reached QG.entry_call start replay entry -> (forall b sys,reached QG.entry_call start YaM b ->reached YaM b system sys ->P(Yj b)) -> (forall b,reached QG.entry_call start YaM b ->forall p,Ydrz p=true ->Ydrt YaM b P p) -> (forall b,reached QG.entry_call start YaM b ->YlE YaM b P Ydry) ->exists before upper,P(Yj before) /\Yn before upper/\Ya entry(strlit "out")upper/\ Yn entry(Yac upper(n2w 32)) /\memory entry=memory before/\memaddrs entry=memaddrs before/\be entry=be before/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals before)k) /\ (w2n upper<=w2n Yy ->w2n upper+32<=w2n(Yac upper(n2w 32))) /\w2n(Yac upper(n2w 32))<=w2n Yy.
Proof.
intros M Visit Seed Index Calls.
destruct(Yds6 start entry(proj1 M)Visit)as(en&p&caller&args&ls&rt&Block&At&Here&Enter& ->).
destruct(Yds2 en caller p args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before&Beacon&First&Prefix&End).
pose proof(reached_trans _ _ _ _ _ _ Block Beacon)as Global.
pose proof(YAH _ _ _ _ _ Prefix)as Path.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Global(Y8 _ _ _ _ Path)))as Before.
assert(Checked:contextual_prefix_check Ydrz Yds0 Ydry YaM=true)by(vm_compute;reflexivity).
pose proof(Y70 YaM b P Ydrz Yds0 Ydry _ _ _ _(YN _ _(proj1 M)_ _ Global)(Index b Global)(Calls b Global)Prefix Checked(lr0 _ _)(Seed b sys Global First))as Held.
destruct(Yds5 before caller p args replay ls rt Before End Here Enter)as(upper&Hp&_&Facts).
exists before,upper;exact(conj Held(conj Hp Facts)).
Qed.
End Qao5.
Module Qao6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qad Qan QaJ Qgo QxQ Qat.
Open Scope N_scope.
Definition Y65 {F}(start before:state 64 F)upper ws lo hi bs storage:Prop:=w2n upper<=w2n Yy/\w2n YG<=lo/\w2n YG+16<=hi/\hi<=w2n ws/\w2n ws+8<=w2n upper/\ FLOOKUP(globals before)(strlit "ws")=Some(ValWord ws) /\Yot start before ws lo hi/\ FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=w2n upper/\YcB before bs/\ Yan before bs 32(Yo storage) /\Ybl before upper storage/\Yaw storage=20/\hi<=w2n(Yo storage).
End Qao6.
Module Qao7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qad QxQ Qat Qao4 Qao3 QT QJ QU QcU QalL QalV QZ Qae Qang Qao6.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Yds8 {F}(start s entry:state 64 F)upper:Yn s upper ->Ya entry(strlit "out")upper ->Yn entry(Yac upper(n2w 32)) ->memory entry=memory s ->memaddrs entry=memaddrs s ->be entry=be s -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals s)k) -> (w2n upper<=w2n Yy ->w2n upper+32<=w2n(Yac upper(n2w 32))) ->w2n(Yac upper(n2w 32))<=w2n Yy -> (exists ws lo hi bs storage,Y65 start s upper ws lo hi bs storage) ->exists ws lo hi bs storage upper cache,Yn entry cache/\aligned 3 cache/\w2n cache<=w2n Yy/\ Ya entry(strlit "out")upper/\YQR entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache/\Y65 start entry upper ws lo hi bs storage.
Proof.
intros H Out Hp Mem D Byte Globals Grow Cap(ws&lo&hi&bs&storage&Lim&Floor&Room&Hi&Fit&Ws&Layout&Bs&BsFit&Index&Slot&Ready&Width&Low).
specialize(Grow Lim);set(cache:=Yac upper(n2w 32))in*.
exists ws,lo,hi,bs,storage,upper,cache;split;[exact Hp|split;[apply aligned_align|split;[exact Cap|split;[exact Out|split;[exists upper;split;[exact Out|lia]|split;[exact Grow|]]]]]].
unfold Y65;split;[exact Lim|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[rewrite Globals by discriminate;exact Ws|split;[exact(YGK start s entry ws lo hi Layout D Byte ltac:(now rewrite Mem)ltac:(intros;now rewrite Mem))|]].
split;[rewrite Globals by discriminate;exact Bs|split;[exact BsFit|]].
assert(Slots:forall off tab,Yan s bs off tab ->Yan entry bs off tab).
{ intros off tab(Dom&V);split;[now rewrite D|unfold Yl in*;now rewrite Mem]. }
split.
- destruct Index as(old&row&Old&Field&Row&Size);unfold Yn in H,Old;rewrite H in Old;injection Old as<-.
exists cache,row;split;[exact Hp|split;[exact(Slots _ _ Field)|split;[|exact Size]]].
exact(Ydg4 entry upper cache row(Yh6 s entry upper row Mem D Byte Row)ltac:(lia)).
- exact(conj(Slots _ _ Slot)(conj(Ydgd s entry upper storage Ready D Byte Mem)(conj Width Low))).
Qed.
End Qao7.
Module Qao8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab QaJ QxQ Qat.
Open Scope N_scope.
Import Qao6 Qpl QcU Qae QZ.
Definition Yds9 {F}(start s:state 64 F):Prop:=exists hp ws lo hi bs storage,Yn s hp/\Y65 start s hp ws lo hi bs storage.
Lemma YdsA {F}(start s t:state 64 F):memory t=memory s ->memaddrs t=memaddrs s ->be t=be s -> (forall key,key<>strlit "bal_index" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Yds9 start s ->Yds9 start t.
Proof.
intros M D B G(hp&ws&lo&hi&bs&storage&H&Limit&Floor&Room&Hi&Fit&Ws&Layout&Bs&BsFit&Index&Slot&Ready&Width&Bound).
assert(Heap:forall top,Yn s top ->Yn t top)by(intros top;unfold Yn;rewrite G by discriminate;auto).
assert(Slots:forall off tab,Yan s bs off tab ->Yan t bs off tab).
{ intros off tab(Dom&V);split;[now rewrite D|unfold Yl in*;now rewrite M]. }
exists hp,ws,lo,hi,bs,storage;split;[exact(Heap _ H)|].
unfold Y65;split;[exact Limit|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[rewrite G by discriminate;exact Ws|split;[exact(YGK start s t ws lo hi Layout D B ltac:(now rewrite M)ltac:(intros;now rewrite M))|]].
assert(NewReady:Ybl t hp storage).
{ destruct Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ymt s t hp hp _ _ _(table_lanes storage)_ Content(N.le_refl _)W eq_refl D B);intros;now rewrite M. }
split;[rewrite G by discriminate;exact Bs|split;[exact BsFit|split;[|exact(conj(Slots _ _ Slot)(conj NewReady(conj Width Bound)))]]].
destruct Index as(top&row&Old&Field&Rep&Size);exists top,row;exact(conj(Heap _ Old)(conj(Slots _ _ Field)(conj(Yh6 s t top row M D B Rep)Size))).
Qed.
Lemma YdsB {F}(start s t:state 64 F)e r:evaluate(Assign Global(strlit "bal_index")e,s)=(r,t) ->Yds9 start s ->Yds9 start t.
Proof.
intros E Own;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;try exact Own.
lazymatch goal with|- Yds9 _ ?fin=>apply(YdsA start s fin eq_refl eq_refl eq_refl);[|exact Own]end.
intros key Ne;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YdsC {F}(start s t:state 64 F):Yj t=Yj s ->Yds9 start s ->Yds9 start t.
Proof.
intros E;apply(YdsA start s t(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
intros key _;change(FLOOKUP(globals(Yj t))key=FLOOKUP(globals(Yj s))key);now rewrite E.
Qed.
End Qao8.
Module Qao9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qad QaJ QxQ Qat.
Open Scope N_scope.
Import Qao6 Qpl QcU Qae QZ Qbh QlN Qao8 Qfu Qa9 Qau Qaa.
Lemma YdsD {F}(s t:state 64 F)hp row:Ybl s hp row -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->forall b n a,YV row b n ->YD b n a ->memory t a=memory s a.
Proof.
intros(Base&Width&Wide&Content)Old b n a Seg Cell.
destruct(YcE s hp _ _ _ _ Content Base Wide b n Seg)as(_&_&Top).
apply Old;unfold YD in Cell;lia.
Qed.
Theorem YdsE {F}(start s t:state 64 F)old next:Yn s old ->Yn t next ->w2n old<=w2n next ->w2n next<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall a,w2n a+8<=w2n old ->memory t a=memory s a) ->Yds9 start s ->Yds9 start t.
Proof.
intros H N Grow Max D Byte W B Old(hp&ws&lo&hi&bs&storage&Ptr&Lim&Floor&Room&Hi&Fit&Ws&Layout&Bs&BsFit&Index&Slot&Ready&Width&Low).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Slots:forall off tab,off+8<=80 ->Yan s bs off tab ->Yan t bs off tab).
{ intros off tab Bound(Dom&V);split;[now rewrite D|unfold Yl in*;rewrite Old;[exact V|rewrite Yq by(pose proof(w2n_lt old);lia);lia]]. }
assert(Rows:forall row,YaT s old row ->YaT t next row).
{ intros row R;apply(YrR t old next row Grow);apply(Yfc s t old row R D Byte);exact(YdsD s t old row(proj1 R)Old). }
exists next,ws,lo,hi,bs,storage;split;[exact N|]. unfold Y65.
split;[exact Max|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[lia|]]]]].
split;[now rewrite W|split;[exact(YGK start s t ws lo hi Layout D Byte(Old ws Fit)ltac:(intros a L U;apply Old;lia))|]].
split;[now rewrite B|split;[lia|split]].
- destruct Index as(top&row&Hp&Field&Rep&Size);unfold Yn in Hp;rewrite H in Hp;injection Hp as<-.
exists next,row;exact(conj N(conj(Slots 72 _ ltac:(lia)Field)(conj(Rows row Rep)Size))).
- split;[exact(Slots 32 _ ltac:(lia)Slot)|split;[|exact(conj Width Low)]].
pose proof(YdsD s t old storage Ready Old)as Equal.
destruct Ready as(Base&Wd&Wide&Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
exact(Ymt s t old next _ _ _(table_lanes storage)_ Content Grow Wd eq_refl D Byte Equal).
Qed.
End Qao9.
Module QaoA.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq SiteTracker QQ QaS QaQ Qdc QdD Qav Qab QiZ Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao9 Qao8 Qag Qo3 QaYY Qa6.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Import Qqp Qlc Qfd Qe3 QbH QahS Qce.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Lemma YdsF {F}(p:prog 64)(s t:state 64 F)low ret:code s=Yi ->check_marks[]p=true ->Yg8 p=true ->excludes_site Ynb Yno p=true ->YaJ low(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbeE p s low 0).
{ apply(YbeH p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbeA p s lower(YlB low)C(Y33 p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(Ybe7 p s 0(YlB low)C(Y33 p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.
Theorem YdsG {F}(start s t:state 64 F)ret:mapped s ->YZ s ->evaluate(decode,s)=(Some(panSem.Return ret),t) ->Yds9 start s ->Yds9 start t.
Proof.
intros M(hp&fp&sp&Ptr&Ord)Run Own.
assert(Cap:w2n hp<=w2n Yy)by exact(proj1(proj2 Ord)).
destruct(YdsF decode s t(w2n hp)ret(proj1 M)eq_refl eq_refl eq_refl ltac:(exists hp;exact(conj(proj1 Ptr)(conj(N.le_refl _)Cap)))Run)as(next&Pn&Grow&Max).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
exact(YdsE start s t hp next(proj1 Ptr)Pn Grow Max D Byte(Yao(strlit "ws")YmX(proj1 decoder_keeps_ws)(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run) (Yao(strlit "bs")YdE(proj2(proj2 fresh_call_visible))(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run) (fun a Low=>YdWh s t hp fp sp a ret M Ptr Ord Low Run)Own).
Qed.
End QaoA.
Module QaoB.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ SiteTracker QQ QmJ QaQ Qdc Qav Qab QiZ Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao9 Qao8 Qag Qo3 QaYY Qa6 QmJ.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Lemma YdsH {F}(start s t:state 64 F)ret:mapped s ->YZ s ->evaluate(fresh,s)=(Some(panSem.Return ret),t) ->Yds9 start s ->Yds9 start t.
Proof.
intros M(hp&fp&sp&Ptr&Ord)Run Own.
pose proof(YbDu s t ret(n2w 0)M Run hp fp sp Ptr Ord ltac:(pose proof(proj1 Ord);change(w2n(n2w 0:word 64))with 0;assert(8<=sourceBase)by(vm_compute;discriminate);lia))as(next&Pn&On&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YdsE start s t hp next(proj1 Ptr)(proj1 Pn)Grow ltac:(change(w2n Yy)with 2952790016;exact(proj1(proj2 On)))D Byte);[| | |exact Own].
- exact(Yao(strlit "ws")YmX(proj1 decoder_keeps_ws)(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yao(strlit "bs")YdE(proj2(proj2 fresh_call_visible))(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Low;destruct(YbDu s t ret a M Run hp fp sp Ptr Ord Low)as(q&_&_&_&Equal);exact Equal.
Qed.
End QaoB.
Module QaoC.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfc Qab QaXr Qqb QN QJ Qao1 QdG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint returning_frame_reader(depth:nat)f:bool:=if bool_decide(f=strlit "trap_with")then true else match depth with|O=>false|S d=>match FLOOKUP Yi f with|Some(_, (p,_))=>checked_frame_control YRz(returning_frame_reader d)p|None=>false end end.
Lemma YdsI {F} root(start:state 64 F)P depth:code start=Yi ->Yyp root start P(returning_frame_reader depth).
Proof.
intros C;induction depth as[|d IH];intros f vs p ls rt Safe L;cbn[returning_frame_reader]in Safe;destruct(bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply bool_decide_spec in Leaf;subst f;unfold lookup_code in L;rewrite YPi in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t ret R Run;exact(False_rect _(YRb _ _ _ Run)).
- discriminate Safe.
- destruct(FLOOKUP Yi f)as[[args[b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
intros s t ret R Run;exact(YNH root start P C YRz(returning_frame_reader d)IH(YcrB root start P)b Safe s t _ R Run Logic.I).
Qed.
Definition YdsJ f:=Ydry f&&negb(returning_frame_reader 8 f).
Example validation_preserves_block_state:returning_frame_reader 8(strlit "validate_block_access_list_gas_limit")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdsK {F} root(start:state 64 F)P:code start=Yi ->YlE root start P YdsJ ->YlE root start P Ydry.
Proof.
intros C Other site caller f args body ls rt At Here Mark Enter.
destruct(returning_frame_reader 8 f)eqn:Pure.
- exact(Ydrw root start P _ site caller f args body ls rt C(YdsI root start P 8 C)At Here Pure Enter).
- exact(Other site caller f args body ls rt At Here ltac:(unfold YdsJ;now rewrite Mark,Pure)Enter).
Qed.
End QaoC.
Module QaoD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ SiteTracker QaQ Qdc Qab QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Import QcK QaoB QaoC.
Definition YdsL f:=YdsJ f&&negb(bool_decide(f=strlit "state_fresh_tx")).
End QaoD.
Module QaoE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ SiteTracker QaQ Qdc Qab QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import QaoA QaoD QcK.
Definition YdsM f:=YdsL f&&negb(bool_decide(f=strlit "decode_transaction")).
End QaoE.
Module Q8v.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qat.
Open Scope N_scope.
Definition YdsN {F}(s:state 64 F)(ws bs:word 64)storage:Prop:=w2n ws+8<=w2n bs/\w2n bs+80<=w2n(Yo storage) /\ forall tab,Yan s bs 72 tab ->w2n bs+80<=w2n tab.
End Q8v.
Module QaoF.
Import Qlc Qf7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qae Qab.
Import Parameters.
Import Qald Qana Qanb Qalb Qant QcU Qat Qr8 Qac QG QJ SiteTracker Qav.
Open Scope N_scope.
Import Qanv QxW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YdsO {F} primary secondary protect(s t:state 64 F):Yj t=Yj s ->YBp primary secondary protect s ->YBp primary secondary protect t.
Proof.
intros Frame(hp&a&b&H&L&A&B&X&Y&R&Q&Apart&P).
exists hp,a,b;split;[unfold Yn;rewrite(f_equal(@globals 64 F)Frame:globals t=globals s);exact H|].
exact(conj L(conj A(conj B(conj X(conj Y(conj(YiZ s t hp a Frame R)(conj(YiZ s t hp b Frame Q)(conj Apart P)))))))).
Qed.
Lemma YdsP {F}(s t:state 64 F)primary secondary protect f args pc ls rt ret:mapped s ->Ydh4 f=true ->YBp primary secondary protect s ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YBp primary secondary protect t.
Proof.
intros M A(hp&a&b&H&L&X&Y&Sa&Sb&R&Q&Apart&P)(vs&_&Lookup&_)Run;rewrite(proj1 M)in Lookup.
destruct(Ydh7 s t f vs pc ls rt hp ret A M H L Lookup Run)as((top&Ptr&Grow&Limit) &Old).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
exists top,a,b;split;[exact Ptr|split;[exact Limit|split;[exact X|split;[exact Y|split;[exact Sa|split;[exact Sb|split;[exact(YdhH s t hp a top R Grow D Byte Old)|split;[exact(YdhH s t hp b top Q Grow D Byte Old)|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply Ydrc;eassumption.
Qed.
Definition YdsQ(p:prog 64):=match p with Call _ f(Var Local m::_)=>bool_decide(f=strlit "htab_set") &&bool_decide(m=strlit "new_roots")|_=>false end.
Local Example roots_heap_checked:forallb(YaD YdsQ writer_family)(functions guestAst)=true/\ forallb(YaD YdsQ Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YdsR name k v:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local name;k;v].
Lemma YdsS {F}(start caller t:state 64 F)primary secondary protect name k v pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YdsR name k v)caller -> (name=strlit "cache" \/name=strlit "new_roots") ->Ya caller name primary ->YBp primary secondary protect caller -> (forall key,eval caller k=Some(ValWord key) ->w2n key+20+7<=w2n primary) ->QJ.entry_call caller(strlit "htab_set")[Var Local name;k;v]pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->YBp primary secondary protect t/\forall a,protect a ->memory t a=memory caller a.
Proof.
intros M B At Names Table Pair Fit Enter Run.
pose proof(path_mapped _ _ _ _ M At)as Mc.
assert(Al:forall hp,Yn caller hp ->aligned 3 hp).
{ intros hp H;destruct Names as[->| ->].
- destruct Qant.cache_heap_checked as(W&I).
destruct(YCP _ W I eq_refl eq_refl eq_refl start caller(YdsR(strlit "cache")k v)M B eq_refl At)as(old&Ptr&_&_&A).
unfold Yn in H;rewrite H in Ptr;now injection Ptr as<-.
- destruct roots_heap_checked as(W&I).
destruct(YCP _ W I eq_refl eq_refl eq_refl start caller(YdsR(strlit "new_roots")k v)M B eq_refl At)as(old&Ptr&_&_&A).
unfold Yn in H;rewrite H in Ptr;now injection Ptr as<-. }
set(args:=[Var Local name;k;v]:list(exp 64))in*.
destruct(YdG caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Mc)Enter Qant.table_decl eq_refl eq_refl)as(tab& -> &Eq&T);change(Ya caller name tab)in Eq;unfold Ya in Eq,Table;rewrite Table in Eq;injection Eq as<-.
destruct(YdG caller _ args _ ls rt _ _ _ 1%nat _ _(proj1 Mc)Enter Qant.table_decl eq_refl eq_refl)as(key&_&Ev&K).
destruct(YdG caller _ args _ ls rt _ _ _ 2%nat _ _(proj1 Mc)Enter Qant.table_decl eq_refl eq_refl)as(value&_&_&V).
set(en:=set_locals ls(dec_clock caller))in*.
exact(Ydrd en t primary secondary protect key value ret(YdsO _ _ _ caller en eq_refl Pair)Al(Fit key Ev)Mc T K V Run).
Qed.
End QaoF.
Module QaoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaWh QaC Qaj Qaf QJ Qalc QY QN QaVX Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Abbreviation YdqG:=(Yh guestFn_cache_get_root).
Local Definition read_cached_root:prog 64:=DecCall(strlit "r")One(strlit "ws_storage_root_of")[loc "addr"](panLang.Return(loc "r")).
Local Definition cache_root_tail:prog 64:=Seq(If(Cmp Equal(loc "has")(Const(n2w 0)))(panLang.Return(Var Global(strlit "empty_trie_root")))Skip)read_cached_root.
Local Example storage_root_frame_shape:Y8Y=DecCall(strlit "a")One(strlit "ws_get_account_optional")[loc "addr"]YcjP.
Proof. reflexivity. Qed.
Local Example cache_root_frame_shape:YdqG=DecCall(strlit "has")One(strlit "htab_has")[loc "cache";loc "addr"]cache_root_tail.
Proof. reflexivity. Qed.
Local Example storage_frame_decls:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YD8,One)) /\ FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Y8Y,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YdsT {F}(s t:state 64 F)p r:YmY(fun _=>false)p=true ->code s=Yi ->evaluate(p,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Checked Code Run.
exact(YgH(fun _=>false)ltac:(intros f No;discriminate No)p Checked s t r Code Run).
Qed.
Definition optional_account_frame {F}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop):Prop:=forall en fin ret,reached root start YD8 en ->evaluate(YD8,en)=(Some(panSem.Return ret),fin) ->P en ->P fin.
Theorem YdsU {F}(s t:state 64 F)ret(P:state 64 F->Prop):code s=Yi -> (forall a b,Yx b=Yx a ->P a ->P b) ->optional_account_frame Y8Y s P ->P s ->evaluate(Y8Y,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite storage_root_frame_shape in Run.
destruct(YTq _ _ _ _ _ Y8Y s s t ret ltac:(rewrite<-storage_root_frame_shape;apply reached_root)Run)as(vs&body&ls&rt&value&mid&last&_&Lookup&Enter&Body&Later&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ Code(proj1 storage_frame_decls)Lookup)as ->.
pose proof(Optional _ mid value Enter Body(Frame s(set_locals ls(dec_clock s))eq_refl Own))as Keep.
pose proof(YN _ _ Code _ _ Later)as C.
lazymatch type of Tail with evaluate(_,?next)=_=>set(z:=next)in*end.
pose proof(YdsT z last YcjP _ eq_refl C Tail)as Pure.
exact(Frame mid(YcX s last(strlit "a"))Pure Keep).
Qed.
Theorem YdsV {F}(s t:state 64 F)ret(P:state 64 F->Prop):code s=Yi -> (forall a b,Yx b=Yx a ->P a ->P b) ->optional_account_frame YdqG s P ->P s ->evaluate(YdqG,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite cache_root_frame_shape in Run.
destruct(YTq _ _ _ _ _ YdqG s s t ret ltac:(rewrite<-cache_root_frame_shape;apply reached_root)Run)as(vs&body&ls&rt&value&mid&last&_&Lookup&Enter&Body&Later&Tail& ->).
set(z:=set_var(strlit "has")value(set_locals(locals s)mid))in*.
pose proof(YdhE s mid(strlit "htab_has")vs body ls rt(Some(panSem.Return value))Code eq_refl Lookup Body)as Read.
assert(OwnZ:P z)by(exact(Frame s z Read Own)).
assert(CodeZ:code z=Yi)by exact(YN _ _ Code _ _ Later).
unfold cache_root_tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(If ?guard ?left ?right,z)] =>set(q:=If guard left right)in*end.
destruct(evaluate(q,z))as[[out|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(Frame z(YcX s u(strlit "has")) (YdsT z u q _ eq_refl CodeZ Guard)OwnZ).
- assert(Next:reached YdqG s read_cached_root u).
{ change(reached YdqG s(Seq q read_cached_root)z)in Later.
exact(reached_child _ _ _ _ _ _ Later(seq_right_run _ _ _ _ Guard)). }
pose proof(YdsT z u q _ eq_refl CodeZ Guard)as G.
pose proof(YN _ _ Code _ _ Next)as CodeU.
unfold read_cached_root in Tail.
destruct(YTq _ _ _ _ _ YdqG s u last ret Next Tail)as(vs' &callee&ls' &rt' &result&post&fin&_&L&At&Body' &Later' &Tail' & ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ CodeU(proj2 storage_frame_decls)L)as ->.
set(inner:=set_locals ls'(dec_clock u))in*.
assert(Inner:P inner)by exact(Frame z inner G OwnZ).
assert(Local:optional_account_frame Y8Y inner P).
{ intros a b v Visit E OwnA;exact(Optional a b v(reached_trans _ _ _ _ _ _ At Visit)E OwnA). }
pose proof(YdsU inner post result P CodeU Frame Local Inner Body')as Post.
lazymatch type of Tail' with evaluate(?phrase,?state)=_=>set(next:=state)in*end.
pose proof(YN _ _ Code _ _ Later')as CodeNext.
exact(Frame post(YcX s(YcX u fin(strlit "r"))(strlit "has")) (YdsT next fin(panLang.Return(loc "r"))_ eq_refl CodeNext Tail')Post).
Qed.
End QaoG.
Module QaoH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QcK Qf2 QdF Qaq QJ Qfz QaoG QalX QY QN SiteTracker QaVX Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Definition YdsW f:bool:=bool_decide(f=strlit "ws_get_account_optional") ||bool_decide(f=strlit "ws_storage_root_of") ||bool_decide(f=strlit "cache_get_root").
Local Example replay_optional_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YD8,One)) /\ YeU(strlit "ws_get_account_optional")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example replay_storage_root_decl:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Y8Y,One)) /\ YeU(strlit "ws_storage_root_of")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example replay_cache_root_decl:FLOOKUP Yi(strlit "cache_get_root")=Some([(strlit "cache",One);(strlit "addr",One)],(Yh guestFn_cache_get_root,One)) /\ YeU(strlit "cache_get_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdsX {F}(en:state 64 F)ws hi p f args:code en=Yi ->YdsW f=true ->YJ p f args ->optional_account_frame replay_body en(Yrt en ws hi) ->Yhc replay_body en(Yrt en ws hi)p f args.
Proof.
intros Code Reader Here Optional s body ls rt r t At Own Enter Run Flow.
pose proof(Ydb _ _ _ _ Code At)as C.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here Enter)as Visit.
destruct Enter as(vs&Args&Lookup&Time).
assert(Enter:QJ.entry_call s f args body ls rt)by(exists vs;auto).
set(ready:=set_locals ls(dec_clock s))in*.
set(P:=Yrt en ws hi)in*.
assert(In:P ready)by exact Own.
assert(Frame:forall a b,Qaj.Yx b=Qaj.Yx a ->P a ->P b)by(intros a b Change Preserve;exact(Ydgv en a b ws hi Change Preserve)).
unfold YdsW in Reader;repeat rewrite orb_true_iff in Reader.
destruct Reader as[[Op|Storage]|Cache];apply bool_decide_spec in Op||apply bool_decide_spec in Storage||apply bool_decide_spec in Cache.
- subst f.
destruct(YcD s t _ _ _ _ _ r C(proj2 replay_optional_decl)Enter Run Flow)as(ret& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C(proj1 replay_optional_decl)Lookup)as ->.
exact(Optional ready t ret Visit Run In).
- subst f.
destruct(YcD s t _ _ _ _ _ r C(proj2 replay_storage_root_decl)Enter Run Flow)as(ret& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C(proj1 replay_storage_root_decl)Lookup)as ->.
refine(YdsU ready t ret P C Frame _ In Run).
intros a b v Reached;exact(Optional a b v(reached_trans _ _ _ _ _ _ Visit Reached)).
- subst f.
destruct(YcD s t _ _ _ _ _ r C(proj2 replay_cache_root_decl)Enter Run Flow)as(ret& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C(proj1 replay_cache_root_decl)Lookup)as ->.
refine(YdsV ready t ret P C Frame _ In Run).
intros a b v Reached;exact(Optional a b v(reached_trans _ _ _ _ _ _ Visit Reached)).
Qed.
End QaoH.
Module QaoI.
Import Qa9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ Qad QN QT Qae Qaf Qab.
Import Parameters.
Import Qald Qana Qanb QalX QcU Qau Qat QaJ QY QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qanv QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoF Qanq QanX QaVX QAl QbP Qai Qan Qd4.
Lemma YdsY {F}(s:state 64 F)hp row b n a:Ybl s hp row ->YV row b n ->YD b n a ->w2n(Yo row)<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_)Seg Cell.
unfold YD in Cell;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yde in*;lia.
Qed.
Lemma YdsZ {F}(s t:state 64 F)cache roots protect:w2n cache<=w2n roots ->YBp cache roots protect s ->memaddrs t=memaddrs s ->be t=be s -> (forall hp,Yn s hp ->w2n hp<=w2n Yy ->w2n cache<=w2n hp ->Yrt s hp(w2n cache)t) ->YBp cache roots protect t.
Proof.
intros Order(hp&a&b&H&L&A&B&X&Y&R&Q&Apart&P)D Byte Preserve.
assert(End:w2n cache<=w2n hp).
{ destruct(proj1 R)as(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);rewrite<-A;lia. }
destruct(Preserve hp H L End)as((top&Ptr&Grow&Limit) &Words).
assert(Keep:forall row,YaT s hp row ->w2n cache<=w2n(Yo row) ->YaT t top row).
{ intros row Row Lo;apply(YdhG s t hp row top Row Grow D Byte).
intros base bytes addr Seg Cell;destruct(YdsY s hp row base bytes addr(proj1 Row)Seg Cell);apply Words;lia. }
exists top,a,b;split;[exact Ptr|split;[exact Limit|split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[apply Keep;[exact R|rewrite A;lia]|split;[apply Keep;[exact Q|now rewrite B]|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply Ydrc;eassumption.
Qed.
Theorem Ydsa {F}(start s t:state 64 F)cache roots protect ret:mapped start ->base_addr start=n2w sourceBase -> (forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YD8 s ->w2n YG<=w2n cache -> (forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->w2n cache<=w2n roots ->YBp cache roots protect s ->evaluate(YD8,s)=(Some(panSem.Return ret),t) ->YBp cache roots protect t.
Proof.
intros M B Constants P S At Floor Scratch Order Own Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YdsZ s t cache roots protect Order Own D Byte).
intros hp H Lim End.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|split;lia]).
exact(YdrV true start s t hp(w2n cache)0(Some(panSem.Return ret))M B Constants P S At Run(N.le_0_l _)Floor Scratch End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl))).
Qed.
Import QaoH QcK Qak.
Theorem Ydsb {F}(start s t:state 64 F)cache roots protect p f args pc ls rt ret:mapped start ->base_addr start=n2w sourceBase -> (forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->w2n YG<=w2n cache -> (forall ptr,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->w2n cache<=w2n roots ->YdsW f=true ->reached QG.entry_call start p s ->YJ p f args ->YBp cache roots protect s ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YBp cache roots protect t.
Proof.
intros M B Constants P S Floor Nib Order Read At Here Own Enter Run.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Enter as(vs&_&Lookup&_).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
set(ready:=set_locals ls(dec_clock s))in*.
pose proof(YdsO cache roots protect s ready eq_refl Own)as Initial.
assert(Optional:optional_account_frame pc ready(YBp cache roots protect)).
{ intros a b v V E OwnA;exact(Ydsa start a b cache roots protect v M B Constants P S(reached_trans _ _ _ _ _ _ Visit V)Floor Nib Order OwnA E). }
unfold YdsW in Read;repeat rewrite orb_true_iff in Read.
destruct Read as[[N|N]|N];apply bool_decide_spec in N;subst f.
- pose proof(Yal _ _ _ _ _ _ _ _ _ Code(proj1 QaoH.replay_optional_decl)Lookup)as ->.
exact(Optional ready t ret(reached_root _ _)Run Initial).
- pose proof(Yal _ _ _ _ _ _ _ _ _ Code(proj1 QaoH.replay_storage_root_decl)Lookup)as ->.
exact(YdqI ready t ret _ Code(YdsO _ _ _)Optional Initial Run).
- pose proof(Yal _ _ _ _ _ _ _ _ _ Code(proj1 QaoH.replay_cache_root_decl)Lookup)as ->.
exact(YdqJ ready t ret _ Code(YdsO _ _ _)Optional Initial Run).
Qed.
End QaoI.
Module QsD.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qaa QaK QaO QaZ QaB QU.
Open Scope N_scope.
Local Opaque evaluate.
Import QOl.
Definition Ydsc(p:prog 64):=forall F(s t:state 64 F)bs offset a,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset ->w2n bs+80<dimword 64 -> (w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(p,s)=(None,t) ->globals t=globals s/\ locals t=locals s/\ memory t a=memory s a.
Lemma Ydsd off e:56<=off<=64 -> (forall F(s:state 64 F)offset,Ya s(strlit "offset")offset ->exists w,eval s e=Some(ValWord w)) ->Ydsc(panLang.Store(Ycus off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Limit Room Run.
assert(A:eval s(Ycus off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[Ycus eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w&V).
destruct(Ybr _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite Yq in E by lia;lia.
Qed.
Lemma Ydse g p q:Ydsc p ->Ydsc q ->Ydsc(If g p q).
Proof.
intros P Q F s t bs off a B O Limit Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma Ydsf p q:Ydsc p ->Ydsc q ->Ydsc(Seq p q).
Proof.
intros P Q F s t bs off a B O Limit Room Run;destruct(Ya5 _ _ _ _ Run)as(u&X&Y).
destruct(P _ s u bs off a B O Limit Room X)as(G&L&M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Limit Room Y)as(H&J&K).
split;[congruence|split;congruence].
Qed.
Lemma Ydsg:Ydsc Ycux.
Proof.
apply Ydse;[apply Ydsf|apply Ydse].
- apply(Ydsd 56);[lia|intros;eexists;reflexivity].
- apply(Ydsd 64);[lia|intros;eexists;eassumption].
- apply(Ydsd 64);[lia|intros;eexists;eassumption].
- intros F s t bs offset a B O Limit Room Run;rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Lemma YYn {F}(s t:state 64 F)bs off a v:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off ->w2n bs+80<dimword 64 -> (w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->globals t=globals s/\ memory t a=memory s a.
Proof.
intros B O Limit Room Run.
destruct(YaG Ycux(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u&Stores&Tail).
destruct(Ydsg _ s u bs off a B O Limit Room Stores)as(G&L&M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-;auto.
Qed.
End QsD.
Module QaoJ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab QaJ QxQ Qat.
Open Scope N_scope.
Import Qao6 Qpl Qae QZ QU Qfu Qa9 Qau Qaa QaoI QsD QT Q8v.
Theorem Ydsh {F}(start s t:state 64 F)hp ws lo hi bs storage off ret:Yn s hp ->Y65 start s hp ws lo hi bs storage ->YdsN s ws bs storage ->Ya s(strlit "offset")off ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return ret),t) ->Yn t hp/\Y65 start t hp ws lo hi bs storage/\YdsN t ws bs storage.
Proof.
intros Hp(Lim&Floor&Room&Hi&Fit&Ws&Layout&Bs&BsFit&Index&Slot&Ready&Width&Low)(Earlier&Storage&Idx)Offset Run.
assert(Extent:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
set(away:=fun a:word 64=>w2n a<w2n bs+56 \/w2n bs+72<=w2n a).
assert(Word:forall a,away a ->memory t a=memory s a)by(intros a Good;exact(proj2(YYn s t bs off a ret Bs Offset Extent Good Run))).
assert(G:globals t=globals s)by(exact(proj1(YYn s t bs off bs ret Bs Offset Extent ltac:(left;lia)Run))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Slots:forall i,i=32 \/i=72 ->forall tab,Yan t bs i tab<->Yan s bs i tab).
{ intros i Is tab;unfold Yan,Yl;rewrite D,Word;[reflexivity|unfold away;rewrite Yq by(destruct Is as[->| ->];lia);destruct Is as[->| ->];lia]. }
assert(Rows:forall row,Ybl s hp row ->w2n bs+80<=w2n(Yo row) ->forall b n a,YV row b n ->YD b n a ->memory t a=memory s a).
{ intros row R Bg b n a Seg Cell;apply Word;right;destruct(YdsY s hp row b n a R Seg Cell);lia. }
assert(Heap:Yn t hp)by(unfold Yn;now rewrite G).
split;[exact Heap|split].
- unfold Y65;split;[exact Lim|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[now rewrite G|split;[apply(YGK start s t ws lo hi Layout D Byte);[apply Word;left;lia|intros a _ End;apply Word;left;lia]|]].
split;[now rewrite G|split;[exact BsFit|split]].
+destruct Index as(top&row&Old&Field&Rep&Size);unfold Yn in Hp,Old;rewrite Hp in Old;injection Old as<-.
exists hp,row;split;[exact Heap|split;[now apply(Slots 72(or_intror eq_refl)_)|split;[|exact Size]]].
exact(Yfc s t hp row Rep D Byte(Rows row(proj1 Rep)(Idx _ Field))).
+split;[now apply(Slots 32(or_introl eq_refl)_)|split;[|exact(conj Width Low)]].
pose proof(Rows storage Ready Storage)as Equal;destruct Ready as(Base&W&Wide&Content).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp hp _ _ _(table_lanes storage)_ Content(N.le_refl _)W eq_refl D Byte Equal).
- split;[exact Earlier|split;[exact Storage|intros tab Ts;apply Idx;now apply(Slots 72(or_intror eq_refl)tab)]].
Qed.
End QaoJ.
Module Qgy.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qat.
Open Scope N_scope.
Import Qao6 Qae QU Qao8 Qa9 Q8v QaoJ QT.
Definition Ydsi {F}(s:state 64 F):Prop:=forall ws bs storage,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s bs 32(Yo storage) ->YdsN s ws bs storage.
Definition YjA {F}(start s:state 64 F):=Yds9 start s/\Ydsi s.
Lemma Ydsj {F}(s:state 64 F)ws bs storage:FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s bs 32(Yo storage) ->YdsN s ws bs storage ->Ydsi s.
Proof.
intros W B(_&S)(Early&St&Index)ws' bs' r W' B' (_&S').
rewrite W in W';injection W' as<-;rewrite B in B';injection B' as<-.
rewrite S in S';injection S' as Eq;unfold YdsN;now rewrite<-Eq.
Qed.
Lemma Ydsk {F}(start s:state 64 F)hp ws lo hi bs storage:Yn s hp ->Y65 start s hp ws lo hi bs storage ->YdsN s ws bs storage ->YjA start s.
Proof.
intros H Layout O;split;[exists hp,ws,lo,hi,bs,storage;exact(conj H Layout)|].
destruct Layout as(_&_&_&_&_&Ws&_&Bs&_&_&Slot&_).
exact(Ydsj s ws bs storage Ws Bs Slot O).
Qed.
Theorem Ydsl {F}(start s t:state 64 F)off ret:YjA start s ->Ya s(strlit "offset")off ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return ret),t) ->YjA start t.
Proof.
intros((hp&ws&lo&hi&bs&r&H&Layout) &O)Arg E.
pose proof Layout as(_&_&_&_&_&Ws&_&Bs&_&_&Slot&_).
destruct(Ydsh start s t hp ws lo hi bs r off ret H Layout(O _ _ _ Ws Bs Slot)Arg E)as(Ht&L&Order).
exact(Ydsk start t hp ws lo hi bs r Ht L Order).
Qed.
End Qgy.
Module QaoK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qat.
Open Scope N_scope.
Import Qae QZ Qao8 Qa9 Qaa QT Qgy.
Lemma Ydsm {F}(s t:state 64 F):FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall bs off tab,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->(off=32 \/off=72) ->Yan t bs off tab ->Yan s bs off tab) ->Ydsi s ->Ydsi t.
Proof.
intros W B Slots O ws bs storage Ws Bs S;rewrite W in Ws;rewrite B in Bs.
destruct(O ws bs storage Ws Bs(Slots _ _ _ Bs(or_introl eq_refl)S))as(Early&St&Idx).
split;[exact Early|split;[exact St|intros tab T;exact(Idx tab(Slots _ _ _ Bs(or_intror eq_refl)T))]].
Qed.
Lemma Ydsn {F}(start s t:state 64 F)hp:Yn s hp ->memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YjA start s ->Yds9 start t ->YjA start t.
Proof.
intros H D W B Old((p&ws&lo&hi&bs&r&Ptr&L) &O)Final;split;[exact Final|].
destruct L as(_&_&_&_&_&_&_&Bs&Fit&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
apply(Ydsm s t W B);[|exact O].
intros base off tab K Off(Dom&V);rewrite Bs in K;injection K as<-.
split;[now rewrite<-D|unfold Yl in*;rewrite Old in V;[exact V|rewrite Yq by(destruct Off as[->| ->];pose proof(w2n_lt hp);lia);destruct Off as[->| ->];lia]].
Qed.
Lemma Yu3 {F}(start s t:state 64 F):Yj t=Yj s ->YjA start s ->YjA start t.
Proof.
intros E(L&O);split;[exact(YdsC start s t E L)|].
apply(Ydsm s t);[rewrite(f_equal(@globals 64 F)E:globals t=globals s);reflexivity|rewrite(f_equal(@globals 64 F)E:globals t=globals s);reflexivity| |exact O].
intros bs off tab _ _ T;change(Yan(Yj s)bs off tab);rewrite<-E;exact T.
Qed.
Lemma Ydso {F}(start s t:state 64 F)e r:evaluate(Assign Global(strlit "bal_index")e,s)=(r,t) ->YjA start s ->YjA start t.
Proof.
intros E(L&O);split;[exact(YdsB start s t e r E L)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;try exact O.
Qed.
End QaoK.
Module QaoL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ SiteTracker QQ QmJ QaQ Qdc Qav Qab QiZ Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qag Qo3 QaYY Qa6 QmJ.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Import Qlc QahS.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import Qgy QaoK QaoA QaoB.
Theorem Ydsp {F}(start s t:state 64 F)ret:mapped s ->YZ s ->evaluate(decode,s)=(Some(panSem.Return ret),t) ->YjA start s ->YjA start t.
Proof.
intros M A Run Own;pose proof(YdsG start s t ret M A Run(proj1 Own))as Live.
destruct A as(hp&fp&sp&Ptr&Ord).
apply(Ydsn start s t hp(proj1 Ptr)(proj1(evaluate_invariants _ _ _ _ Run)));[| | |exact Own|exact Live].
- exact(Yao(strlit "ws")YmX(proj1 decoder_keeps_ws)(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yao(strlit "bs")YdE(proj2(proj2 fresh_call_visible))(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(fun a Low=>YdWh s t hp fp sp a ret M Ptr Ord Low Run).
Qed.
Theorem Ydsq {F}(start s t:state 64 F)ret:mapped s ->YZ s ->evaluate(fresh,s)=(Some(panSem.Return ret),t) ->YjA start s ->YjA start t.
Proof.
intros M A Run Own;pose proof(YdsH start s t ret M A Run(proj1 Own))as Live.
destruct A as(hp&fp&sp&Ptr&Ord).
apply(Ydsn start s t hp(proj1 Ptr)(proj1(evaluate_invariants _ _ _ _ Run)));[| | |exact Own|exact Live].
- exact(Yao(strlit "ws")YmX(proj1 decoder_keeps_ws)(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yao(strlit "bs")YdE(proj2(proj2 fresh_call_visible))(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Low;destruct(YbDu s t ret a M Run hp fp sp Ptr Ord Low)as(q&_&_&_&Equal);exact Equal.
Qed.
End QaoL.
Module Qot.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QG QN QT QJ Qaf SiteTracker Qac QQ Qai Qcc QaQ Qdc Qab Qak QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahL.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import QaoA QaoD QahT QcK QaoB QaoC QdG Qao1 QaoE QaoL Qgy QaoK Qbt.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(Yh guestFn_track_ancestor_access).
Definition Y8g f:=QaoE.YdsM f&&negb(bool_decide(f=strlit "track_ancestor_access")).
Lemma Ydsr {F}(start b:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YaM b ->YlE YaM b(YjA start)Y8g ->YlE YaM b(YjA start)Ydry.
Proof.
intros M Base Prior Saved Outer Other;pose proof(YN _ _(proj1 M)_ _ Outer)as C.
apply(YdsK _ _ _ C).
intros p caller f args body ls rt At Here Mark Enter t ret Run Own.
pose proof(reached_trans _ _ _ _ _ _ Outer(Y8 _ _ _ _ At))as Site.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Site Here Enter)as Act.
pose proof(YN _ _(proj1 M)_ _ Site)as Code.
assert(Pre:YjA start(set_locals ls(dec_clock caller)))by exact(Yu3 start(Yj caller)(set_locals ls(dec_clock caller))eq_refl Own).
destruct(bool_decide(f=strlit "state_fresh_tx"))eqn:freshTest.
{ apply bool_decide_spec in freshTest;subst f;destruct Enter as(vs&_&Found&_).
assert(Decl:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(fresh,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Code Decl Found)as ->.
apply(Yu3 start t(Yj t)eq_refl).
apply(Ydsq start _ t ret(path_mapped _ _ _ _ M Act));[|exact Run|exact Pre].
destruct ProofBatch0061.QahL.fresh_tx_exclusions as(A&I&W).
refine(Yld ProofBatch0061.QahL.YdWN start _ fresh 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl Act(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(bool_decide(f=strlit "decode_transaction"))eqn:decodeTest.
{ apply bool_decide_spec in decodeTest;subst f;destruct Enter as(vs&_&Found&_).
assert(Decl:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decode,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Code Decl Found)as ->.
apply(Yu3 start t(Yj t)eq_refl).
apply(Ydsp start _ t ret(path_mapped _ _ _ _ M Act));[|exact Run|exact Pre].
destruct ProofBatch0061.QahT.tx_decode_exclusions as(A&I&W).
refine(Yld ProofBatch0061.QahT.YdWi start _ decode 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl Act(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(bool_decide(f=strlit "track_ancestor_access"))eqn:Anc.
{ apply bool_decide_spec in Anc;subst f;destruct Enter as(vs&_&Found&_).
assert(Decl:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(ancestor,One)))by(vm_compute;reflexivity).
rewrite Code in Found.
destruct(Yed _ _ _ _ _ _ _ _ Decl Found)as(off&_&Arg& ->).
apply(Yu3 start t(Yj t)eq_refl).
exact(Ydsl start _ t off ret Pre Arg Run). }
exact(Other p caller f args body ls rt At Here ltac:(unfold Y8g,YdsM,YdsL;now rewrite Mark,freshTest,decodeTest,Anc)Enter t ret Run Own).
Qed.
End Qot.
Module QaoM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcr Qfq QaNU QHC Qo3 QaNY QcA Qbl QaM QfX Qo8 QaB Qbq Qar Qad Qae QcB QaS Qa4z Qfv Qfn QJ Qab QQ QN QT Qag Qat Qa9 Qac Qbk Qaj QaO QZ QbV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation root:=(Yh guestFn_state_init).
Definition Ydss:=match root with Seq _ tail=>tail|_=>Skip end.
Lemma Ydst:root=Seq(Ymm(strlit "ws")40)Ydss/\ prefix_target YcRn[]Ydss=Some root_binding.
Proof. split;reflexivity. Qed.
Local Lemma Ydsu {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YRl,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord hp).
Proof.
intros M H Limit Run.
destruct(YaG(Ymm(strlit "bs")80)YB7 s t ret eq_refl Run)as(mid&Alloc&Fields).
destruct(Ytu s mid(strlit "bs")80 hp(proj1 M)H Limit eq_refl Alloc)as(_&_&_&Globals).
pose proof(YI _ _ _ _ Alloc M)as Mm.
rewrite(Yao _ _ block_state_unchanged_by_tables(YB7,mid)(proj1 Mm)ltac:(vm_compute;reflexivity)_ _ Fields).
change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord hp)).
rewrite Globals,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Ydsv {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(root,s)=(Some(panSem.Return ret),t) ->exists hp ws bs item,Yn t hp/\w2n hp<=w2n Yy/\ sourceBase<=w2n ws/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Yn s ws/\YbY t hp ws item.
Proof.
intros M A Run;pose proof A as(ws&fp&sp&Ptr&Geo).
pose proof Geo as(Low&Limit&_).
destruct(YaG(Ymm(strlit "ws")40)Ydss s t ret eq_refl Run)as(mid&Alloc&Tail).
destruct(Ytu s mid(strlit "ws")40 ws(proj1 M)(proj1 Ptr)Limit eq_refl Alloc)as(Room&Top&Al&Globals).
set(next:=Yac ws(n2w 40))in*.
assert(H:Yn mid next)by(unfold Yn;rewrite Globals,!FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws))by(rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(YI _ _ _ _ Alloc M)as Mm.
pose proof(Qa4z.Yan9 s mid M A Alloc)as Am.
destruct(Yhh _ _ _ _(proj2 Ydst)_ mid mid t ret(reached_root _ _)Tail)as(pre&last&Path&At&_&Decode).
destruct(YfS _ _ _ _ _ Path)as(cut&Cut&Data).
set(prefix:=before_mark YcRn Ydss)in Cut.
pose proof(f_equal snd Data)as G;change(globals cut=globals pre)in G.
assert(Ar:YZ pre).
{ destruct(YwS _ YcRp prefix ltac:(vm_compute;reflexivity)mid cut _ Mm Am Cut Logic.I)as(h&f&p&Ps&O).
exists h,f,p;split;[unfold YaH in*;now rewrite<-G|exact O]. }
assert(Funded:YaJ(w2n ws+40)(globals pre)).
{ rewrite<-G.
exact(Y4D mid cut prefix _ _ ltac:(vm_compute;reflexivity)Mm(ex_intro _ next(conj H(conj Room Top)))Cut(or_introl eq_refl)). }
assert(Placed:FLOOKUP(globals pre)(strlit "ws")=Some(ValWord ws)).
{ rewrite<-G, (Yao _ _ world_state_unchanged_by_tables(before_mark YcRn Ydss,mid)(proj1 Mm)ltac:(vm_compute;reflexivity)_ _ Cut).
exact Ws. }
pose proof(path_mapped _ _ _ _ Mm At)as Mp.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Decode)as(vs&body&ls&rt&rv&fin&end_&Args&Lookup&Enter&Get&Post&Initialise&End&_).
rewrite(proj1 Mp)in Lookup.
pose proof(YcRp(strlit "decode_witness_to_mpt")eq_refl vs body ls rt Lookup(dec_clock pre)fin rv Mp Ar Get)as Af.
assert(Decl:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct Ar as(h&f&p&Arenas&Order).
destruct Funded as(h' &P&Bound&Max).
rewrite(proj1 Arenas)in P;injection P as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YcRa entry fin h f p rv Mp Arenas Order Get)as(upper&U&Ug&Um).
destruct Af as(tab&f' &p' &AP&O).
unfold Yn in U;rewrite(proj1 AP)in U;injection U as<-.
destruct O as(TabLow&TabMax&_&_&_&TabAl&_).
lazymatch type of Initialise with evaluate(_,?st)=_=>set(fields:=st)in*end.
change(evaluate(YcRR,fields)=(Some(panSem.Return ret),end_))in Initialise.
rewrite witness_cache_initializer_shape in Initialise.
set(install_root:=Store(YRF(strlit "ws")(n2w 24))(Var Local(strlit "root")))in Initialise.
destruct(YaG install_root YcmJ fields end_ ret eq_refl Initialise)as(cache&Store&RunCache).
destruct(Ybr _ _ _ _ Store)as(_&StoreG).
assert(CacheWs:FLOOKUP(globals cache)(strlit "ws")=Some(ValWord ws)).
{ destruct decoder_keeps_ws as(C&Checked).
rewrite StoreG;change(FLOOKUP(globals fin)(strlit "ws")=Some(ValWord ws)).
rewrite(Yao _ _ C(Yh guestFn_decode_witness_to_mpt,entry)(proj1 Mp)Checked _ _ Get).
exact Placed. }
assert(Mcache:mapped cache).
{ exact(YI _ _ _ _ Store(YI _ _ _ _ Get Mp)). }
destruct(YcmK cache end_ ws tab ret Mcache ltac:(unfold Yn;rewrite StoreG;exact(proj1 AP))TabAl TabLow TabMax CacheWs ltac:(lia)RunCache)as(z&heap&item&Where& (final&Block&Efinal) &HZ&AZ&Span&Zws&Slot&Address&Size&Ready).
pose proof(path_mapped _ _ _ _ Mcache Where)as Mz.
assert(Witness:YbY z heap ws item).
{ unfold YbY;rewrite Address.
split;[exact Zws|split;[exact Slot|split;[exact Size|split;[|exact Ready]]]].
eapply N.le_trans;[exact Bound|exact Ug]. }
destruct(YcmL z final heap ws item ret Mz HZ(proj2 Span)Witness Block)as(hp&Hf&Hg&Cache).
destruct(YsJ _ _ _ _ _ Path _ _ Decode)as(done&Whole&Last).
rewrite Tail in Whole;injection Whole as<-.
assert(Transfer:Yx t=Yx final).
{ transitivity(Yx last);[exact Last|].
change(Yx(Yj last)=Yx(Yj final)).
rewrite End,Efinal;reflexivity. }
assert(Dom:memaddrs t=memaddrs final).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as At0.
pose proof(proj1(evaluate_invariants _ _ _ _ Block))as At1.
rewrite At0,At1,(proj2 Mz),(proj2 M);reflexivity. }
assert(Byte:be t=be final).
{ pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as WholeByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Alloc))))as AllocByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Get))))as DecodeByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Store))))as StoreByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Block))))as BlockByte.
change(be cache=be fin)in StoreByte;change(be fin=be pre)in DecodeByte.
rewrite WholeByte,BlockByte,(reached_byte_order _ _ _ _ Where),StoreByte,DecodeByte, (reached_byte_order _ _ _ _ At),AllocByte;reflexivity. }
pose proof(f_equal fst Transfer)as Mem;change(memory t=memory final)in Mem.
pose proof(f_equal snd Transfer)as Gl;change(globals t=globals final)in Gl.
pose proof(Ydsu z final heap ret Mz HZ(proj2 Span)Block)as Bs.
destruct Cache as(Fws& (D&W) &Width&Older&Base&Key&Wide&Layout).
exists hp,ws,heap,item;split;[unfold Yn;now rewrite Gl|split;[exact(proj2 Hg)|]].
split;[exact Low|split;[now rewrite Gl|split;[|]]].
{ intros b len Seg;exact(proj2(Ydw z heap item b len Ready Seg)). }
split;[exact(proj1 Ptr)|].
split;[now rewrite Gl|split;[split;[now rewrite Dom|unfold Yl;now rewrite Mem]|]].
split;[exact Width|split;[exact Older|split;[exact Base|split;[exact Key|split;[exact Wide|]]]]].
apply(Ygu final t hp hp _ _ _(table_lanes item)_ Layout(N.le_refl _)Key eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End QaoM.
Module QBq.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QeI Qmf Qd4 Qfd Qqp Qav Qbs QG QJ QN QT QmQ QQ Qad Qae QaS Qmo QkH Qlc Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ydsw(f:funname):=YI1 f||bool_decide(f=strlit "u256_ws_init").
Definition Ydsx:= [YgO;YnI;Yn3;mpt_ssz_start;YD5;YbfS].
Fixpoint digit_startup_prefix_checked observer prefix:=match prefix with| []=>true|p::tail=>negb(observer(List.fold_right Seq after_workspace prefix)) &&excludes_site observer Ydsw p&&digit_startup_prefix_checked observer tail end.
Definition Ydsy observer:=negb(observer QG.entry_call) &&List.forallb(YaD observer Ydsw)(functions guestAst) &&digit_startup_prefix_checked observer Ydsx&&List.forallb(YaD observer writer_family)(functions guestAst).
Local Lemma Ydsz {F} mark a b(s u:state 64 F)p:List.forallb(YaD mark Ydsw)(functions guestAst)=true ->code s=Yi ->mark(Seq a b)=false ->excludes_site mark Ydsw a=true ->mark p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\ reached b t p u.
Proof.
intros Closed C Off Excluded At Visit.
destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst.
- pose proof(YaR _ _ Closed _ _ _ _ C Excluded Rest);congruence.
- eauto.
Qed.
Theorem Ydt0 {F}(start u:state 64 F)observer p:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->Ydsy observer=true ->observer p=true ->reached QG.entry_call start p u ->exists digits,Yn(YcC start)digits/\ FLOOKUP(globals u)Yiu=Some(ValWord digits) /\ YaJ(w2n digits+640)(globals u).
Proof.
intros M Base Zero Checked Mark Visit.
unfold Ydsy in Checked.
repeat rewrite andb_true_iff in Checked.
destruct Checked as(((Entry&Early) &Prefix) &Writers).
apply negb_true_iff in Entry.
destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(List.fold_right Seq after_workspace Ydsx)entry p u)in Tail.
cbn[List.fold_right Ydsx]in Tail.
cbn[digit_startup_prefix_checked Ydsx List.fold_right]in Prefix.
repeat rewrite andb_true_iff in Prefix.
destruct Prefix as((O1&X1) & (O2&X2) & (O3&X3) & (O4&X4) & (O5&X5) & (O6&X6) &_).
apply negb_true_iff in O1,O2,O3,O4,O5,O6.
assert(Me:mapped entry)by exact M.
destruct(Ydsz observer YgO _ entry u p Early(proj1 Me)O1 X1 Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem Me)as Ma.
destruct(Ydsz observer YnI _ a u p Early(proj1 Ma)O2 X2 Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Ydsz observer Yn3 _ b u p Early(proj1 Mb)O3 X3 Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(Ydsz observer mpt_ssz_start _ c u p Early(proj1 Mc)O4 X4 Mark T3)as(d&Ssz&T4).
pose proof(YI _ _ _ _ Ssz Mc)as Md.
destruct(Ydsz observer YD5 _ d u p Early(proj1 Md)O5 X5 Mark T4)as(e&Mpt&T5).
pose proof(YI _ _ _ _ Mpt Md)as Mm.
destruct(Ydsz observer YbfS _ e u p Early(proj1 Mm)O6 X6 Mark T5)as(f&Init&Rest).
assert(Before:evaluate(Y2M,a)=(None,e)).
{ unfold Y2M;eapply normal_sequence;[exact Sha|].
eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption. }
destruct(YbfW _ _ None Ma(Yzy entry a Me Base Mem)Before Logic.I)as(digits&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yiu=Some(ValWord(n2w 0))).
{ rewrite(YbfX Y2M _ _(proj1 Ma)eq_refl Before), (YbfX YgO entry a(proj1 Me)eq_refl Mem);exact Zero. }
destruct(YbfU e f digits(proj1 Mm)H Hi Ze Init)as(Room&Max&Ptr&Stable).
exists digits;split.
- unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u Rest)|].
pose proof(YI _ _ _ _ Init Mm)as Mf.
refine(Yom after_workspace f(w2n digits+640)(proj1 Mf)_ observer Writers ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yac digits(n2w 640));auto)p u Rest Mark).
intros q y args Path Call.
pose proof(YaR _ _(proj1 permanent_sponge_checks)after_workspace f _ _(proj1 Mf)ltac:(vm_compute;reflexivity)Path)as Bad.
destruct q;cbn[YJ]in Call;try contradiction;destruct Call as[->_];discriminate Bad.
Qed.
Example state_init_digit_observer:Ydsy YAA=true.
Proof. vm_compute;reflexivity. Qed.
End QBq.
Module QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import QaoM Qcr Qg8 QQ Qae Qad Qat QJ QN QT QaY QaA Qa6 Qdi QcW QbG QbW QG Qaf Qac Qah Qak QaX Qab Qa9 QZ Q21 Qd4 Qan Qaw QBq Qmf Qav Qc1.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Definition Ya1 {F}(start:state 64 F)(ws:word 64):=w2n YG<=w2n ws/\ (forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n ws) /\ (exists digits,Yn(YcC start)digits/\w2n digits+640<=w2n ws) /\ (exists nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) /\w2n nib+64<=w2n ws).
Theorem Y7S input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->exists hp ws bs item,Yn st hp/\w2n hp<=w2n Yy/\sourceBase<=w2n ws/\ FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\YbY st hp ws item/\ (forall nib digits,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) ->Yn(YcC start)digits ->w2n nib+64<=w2n digits).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:Yev<>discard "state_init" YFS)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
pose proof(YN _ _(proj1 M)_ _ P)as C.
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkD _ _ _ _ Returned). }
destruct(Ydsv(set_locals ls(dec_clock pre))last v(path_mapped _ _ _ _ M At) (YbLb input ctxt s0 k D _ At)Run)as(hp&ws&bs&item&Ptr&Bound&Low&Named&Older&Incoming&Own).
destruct(Yd7i start(set_locals ls(dec_clock pre))M(Yaa _ _ _ D)At)as(base&Frame&Sponge&Key& (nib&StartupNib&_&NibRoom&NibBeforeDigits)).
unfold Yn in Frame,Incoming;rewrite Incoming in Frame;injection Frame as<-.
destruct(Ydt0 start(set_locals ls(dec_clock pre))YAA(Yh guestFn_state_init)M(Yaa _ _ _ D) (YHD _ _ D)state_init_digit_observer state_init_signature At)as(digits&Origin&_& (ptr&Here&Room&_)).
rewrite Incoming in Here;injection Here as<-.
assert(Workspace:Ya1 start ws).
{ split;[exact Sponge|split;[exact Key|split]].
- exists digits;exact(conj Origin Room).
- exists nib;exact(conj StartupNib NibRoom). }
exists hp,ws,bs,item;split;[exact Ptr|split;[exact Bound|split;[exact Low|split;[exact Named|split;[exact Older|]]]]].
split;[exact Workspace|split;[exact Own|]].
intros buf first Binding First;rewrite StartupNib in Binding;injection Binding as<-.
exact(NibBeforeDigits first First).
Qed.
Lemma Ydt1 {F}(s t:state 64 F)hp ws item:memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->globals t=globals s ->YbY s hp ws item ->YbY t hp ws item.
Proof.
intros Dom Byte Mem Globals(Ws& (Domain&Pointer) &Width&Older&Base&Key&Wide&Layout).
split;[now rewrite Globals|split;[split;[now rewrite Dom|unfold Yl;now rewrite Mem]|]].
split;[exact Width|split;[exact Older|split;[exact Base|split;[exact Key|split;[exact Wide|]]]]].
apply(Ygu s t hp hp _ _ _(table_lanes item)_ Layout(N.le_refl _)Key eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End QbR.
Module QaoN.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qcr QaZH Qcw Qep QcN QfN Qii Qd4 QaZ5 Qan Qai QJ Qaf Qab QN QT QU Qae Qad QZ Qat Qa9 Qau QbV Qag Qo3 Qav QG QaXC Qaa Qdf.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example payload_header_keeps_witness_pointer:keeps_key(strlit "ws")YmX YgG=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydt2 input ctxt s0 k en fin hdr si pl arr n ret lower floor ws(bs:word 64)item lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcO en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoT en arr hdr n ->YbY en hdr ws item ->YsU en ws bs lo hi ->w2n YG<=floor ->floor<=w2n ws -> (forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=floor) -> (forall b len,YV item b len ->w2n b+len<=w2n bs) ->w2n bs+8<=w2n hdr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists hp,Yn fin hp/\w2n hdr<=w2n hp<=w2n Yy/\YbY fin hp ws item/\ YsU fin ws bs lo hi/\ (forall a,floor<=w2n a ->w2n a+8<=w2n hdr ->memory fin a=memory en a).
Proof.
intros D start Site Hp Limit Table Si Obj PlLo PlHi Arr Count Bound Order Room Indexed(Ws& (Domain&Pointer) &Size&Older&Ready)Forest Floor WsFloor KeyFloor SegBelow Below Prior Saved Run Time.
assert(Code:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YN _ _ Code _ _ Site)as C.
assert(Header:YV item(Yo item)88)by(left;auto).
pose proof(SegBelow _ _ Header)as End.
assert(Pair:forall a first second,floor<=w2n a ->w2n a+16<=w2n hdr ->YMv en a first second ->YMv fin a first second).
{ intros a first second Lo Hi Values.
assert(Placement:YyM start hdr a)by(right;intros key H;specialize(KeyFloor key H);lia).
exact(Ycx4 input ctxt s0 k en fin hdr si pl arr n ret lower a first second D Site Hp Limit Table Si Obj PlLo PlHi Arr Count Bound Order Room Indexed Values ltac:(lia)Hi Placement Prior Saved Run Time). }
assert(Keep:forall a,floor<=w2n a ->w2n a+8<=w2n hdr ->memory fin a=memory en a).
{ intros a Lo Hi;destruct(N.leb_spec(w2n a+16)(w2n hdr))as[Fits|Last].
- destruct(memory en a)as[first]eqn:A;destruct(memory en(a+n2w 8)%w)as[second]eqn:B.
exact(proj1(Pair a first second Lo Fits(conj A B))).
- set(prev:=(a-n2w 8)%w).
assert(Offset:w2n prev=w2n a-8).
{ unfold prev;rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(8<=w2n a);lia]. }
assert(Next:(prev+n2w 8)%w=a).
{ apply w2n_11;rewrite Yq by(pose proof(w2n_lt hdr);lia);lia. }
destruct(memory en prev)as[first]eqn:A;destruct(memory en a)as[second]eqn:B.
assert(Values:YMv en prev first second).
{ split;[exact A|rewrite Next;exact B]. }
pose proof(proj2(Pair prev first second ltac:(lia)ltac:(lia)Values))as LastWord.
change(memory fin(prev+n2w 8)%w=Word second)in LastWord.
rewrite Next in LastWord;exact LastWord. }
destruct(YcpA en fin(w2n hdr)ret C(ex_intro _ hdr(conj Hp(conj(N.le_refl _)Limit)))Run)as(hp&Ptr&Grow&Max).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yao _ _(proj1 decoder_keeps_ws) (YgG,en)C payload_header_keeps_witness_pointer _ _ Run)as Key.
exists hp;split;[exact Ptr|split;[exact(conj Grow Max)|split;[|]]].
2:{ split;[|exact Keep].
pose proof(Yao _ _(proj1 block_pointer_after_init) (YgG,en)C eq_refl _ _ Run)as KeepBlock.
exact(Y4Z en fin ws bs hdr lo hi Forest Hp(ex_intro _ hp(conj Ptr(conj Grow Max)))KeepBlock Key(fun a Lower Upper=>Keep a ltac:(lia)Upper)). }
split;[now rewrite Key|].
split.
- split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Pointer| |]].
+rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
+rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
- split;[exact Size|split;[exact Older|]].
pose proof Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ygu en fin hdr hp _ _ _(table_lanes item)_ Contents Grow Width eq_refl Dom Byte _).
intros b len a Part Cell.
pose proof(proj1(Ydw en hdr item b len Ready Part))as L.
pose proof(SegBelow b len Part)as R.
unfold YD in Cell;apply Keep;lia.
Qed.
End QaoN.
Module QaoO.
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
Import QN QT QU Qaa QaM QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qac QaB Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR QjN QaHn Qah Qaw QaHs Qag QaZ QaUv QaUw QaI9 QaS.
Local Opaque guestAst evaluate_decls.
Import QaUx QaHq QaV0 QcB Qan Qar QaV5 QkH Qag QaB QaVR QaVL QaVS QaVT Qbd Qd4 QaHQ QaVu QaVw Qmf.
Theorem Ydt3 input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yf4 d ->evaluate(Yf4,d)=(None,c) ->reached Ynw c p u ->Yeg p=true ->exists si pl fin key b,reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YciV b pl fin/\YZ b/\Yb5 b YcZ YcY YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\ (exists n m,Yl b si 48=Word(n2w n) /\n<1073741824/\Yl b si 64=Word(n2w m) /\m<1073741824) /\ w2n si+96<=w2n fin/\ (forall digits,Yn(YcC start)digits ->w2n digits+640<=w2n si) /\ (exists lo arr count,w2n YG+16<=lo/\Ycl2 b si arr count lo/\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycio input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(YchF input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yciv c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaf _ _ Post Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YchI h t si root(Yac root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac root(n2w 32)));lia)ltac:(rewrite Mem;apply(YchG _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc4F input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(YchY start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc41 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAF si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(YcjB _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(YciW c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold YZ,YaH in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcFo start d Yf4 M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Yf4,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yaf _ _(proj1 mpt_scratch_checks)Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+split.
*destruct(Ychl input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ychl input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yl in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
*split;[lia|split].
{ intros digits Before.
destruct(YclC start d Yf4 M Base(YHD _ _ D)eq_refl At)as(w&Startup&_&limit&DigitHeap&Fits&_).
unfold Yn in Before,Startup;rewrite Before in Startup;injection Startup as<-.
rewrite Hp in DigitHeap;injection DigitHeap as<-;lia. }
destruct(Ycl8 input ctxt s0 k d c D At Dec)as(original&Origin&_&arr&count&Rows&top&Top&Fit).
unfold Yn in Origin;rewrite Hp in Origin;injection Origin as<-.
rewrite Hfin in Top;injection Top as<-;fold si in Rows.
exists(w2n base),arr,count;split.
{ lia. }
split;[|lia].
apply(Ycl4 c b si arr fin count(w2n base)ltac:(lia)ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.
Qed.
End QaoO.
Module QaoP.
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
Import QN QT QU Qaa QaM QJ QQ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR Qah Qbs QaS.
Local Opaque guestAst evaluate_decls.
Import Qan QaVL QaVS Qbd Qd4 QaW1 QaW0 QaWJ QaWK QaWL Qa6 QaNS QaVu QaXI QaVs QaXG QaWd QaXC QaoO.
Theorem Ydt4 input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev u ->exists si pl fin key,Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n si+96<=w2n pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YaJ(w2n fin)(globals u) /\YciV u pl fin/\ (exists lo ws bs,w2n YG+16<=lo/\YsU u ws bs lo(w2n si) /\ exists tab arr count,memory u ws=panSem.Word tab/\YoM u tab arr count lo(w2n si) /\ w2n arr+16*count<=w2n ws/\sourceBase<=w2n tab/\(0<count ->sourceBase<=w2n arr) /\ YcoV u ws tab arr(w2n si)count lo(w2n si) /\ (forall digits,Yn(YcC start)digits ->w2n digits+640<=w2n si) /\ (forall hash,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si)).
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yeg Yev=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yciu HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(Ydt3 input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YclF b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yqp v(w2n fin)YcZ YcY out)by(unfold Yqp;change(Yqp b(w2n fin)YcZ YcY out);unfold Yqp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YclH v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Yclt h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
pose proof(Ycl4 b db si arr fin count lo ltac:(lia)Extent Slots Rows)as(Small&RowPtr&RowCount&RowData&RowOrder).
destruct(Ycoa db u si arr YcZ YcY out count m lo(w2n si) (w2n fin)Yev Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)as(tab&z0&finish&en&last0&hash&decoded&_&Route&Code&_&_&_&_&_&_&ws&bs&Forest&Pointer&Registry&RegistryRange&RegistryLow&RowsLow&Protect).
pose proof(Yclw finish u Code Route)as Equal;subst finish.
destruct(Yclu db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Yclv z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Yclw last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,key;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[exact Gap|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Fl|]]]]].
split.
- apply(YciW b u pl fin fin Desc(N.le_refl _));intros;apply Keep;lia.
- exists lo,ws,bs;split;[exact Lo|split;[exact Forest|]].
exists tab,arr,count.
assert(HashFit:forall hash,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si).
{ intros YHL Binding.
change(FLOOKUP(globals(YcC(set_clock k s0)))(strlit "mpt_hash_scratch")=Some(ValWord YHL))in Binding.
rewrite OutStart in Binding;injection Binding as<-;exact OutRoom. }
exact(conj Pointer(conj Registry(conj RegistryRange(conj RegistryLow(conj RowsLow(conj Protect(conj DigitFit HashFit))))))).
Qed.
End QaoP.
Module QaoQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import QaoM Qcr QQ Qae Qad Qat QJ QN QT QG Qac Qah QaZI QaX QeT QcA Qg1 Qdb Qaj Qab Qbk Qa9 Qd4 Qan QaXC QaXB QxQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Import QbR QaoP.
Theorem reached_header_witness_workspace input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->exists hp ws bs item,Yn h hp/\w2n hp<=w2n Yy/\sourceBase<=w2n ws/\ FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\YbY h hp ws item/\ (exists lo hi,w2n YG+16<=lo/\w2n YG+16<=hi/\YsU h ws bs lo hi/\Yot start h ws lo hi).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
destruct header_scan_checked as(U&Check&Read).
destruct(YeX _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(Y7S input ctxt s0 k st D Origin)as(hp&ws&bs&item&Ptr&Bound&Low&Bs&Older&Workspaces&Own&NibOrder).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t&Run&Mg).
pose proof(YgH _(@Yh3 _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite<-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
assert(Dom:memaddrs h=memaddrs st)by(rewrite(proj2(path_mapped _ _ _ _ M Site)),(proj2 Ms);reflexivity).
assert(Byte:be h=be st)by(rewrite(reached_byte_order _ _ _ _ Site),(reached_byte_order _ _ _ _ Origin);reflexivity).
exists hp,ws,bs,item;split;[unfold Yn;now rewrite Gl|split;[exact Bound|split;[exact Low|]]].
split;[now rewrite Gl|split;[exact Older|split;[exact Workspaces|]]].
split;[exact(Ydt1 st h hp ws item Dom Byte Mem Gl Own)|].
destruct(Ydt4 input ctxt s0 k st D Origin)as(si&pl&fin&key&_&_&_&_&StartKey&Sponge&KeyEnd&_&_&lo&world&block&Lo&Forest&tab&arr&count&Db&_&Extent&_&_&Registry&DigitFit&HashFit).
assert(Where:FLOOKUP(globals st)(strlit "ws")=Some(ValWord world)).
{ destruct(YcoR st world block lo(w2n si)Forest)as(bound&kinds&live&root&W&_);exact W. }
rewrite(proj1 Own)in Where;injection Where as<-.
assert(Block:FLOOKUP(globals st)(strlit "bs")=Some(ValWord block))by exact(proj1 Forest).
rewrite Bs in Block;injection Block as<-.
exists lo,(w2n si);split;[exact Lo|split;[lia|split]].
- unfold YsU,YHj in*;rewrite Mem,Gl;exact Forest.
- assert(Layout:Yot start st ws lo(w2n si)).
{ split;[lia|split].
- intros ptr Named.
change(FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key))in StartKey.
change(FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord ptr))in Named.
rewrite StartKey in Named;injection Named as<-;exact KeyEnd.
- split;[exact DigitFit|split].
+intros nib Binding;destruct(proj1(proj2(proj2 Workspaces)))as(digits&StartupDigits&_).
pose proof(NibOrder nib digits Binding StartupDigits);pose proof(DigitFit digits StartupDigits);lia.
+split;[exact HashFit|exists tab,arr,count;exact(conj Db(conj Extent Registry))]. }
exact(YGK start st h ws lo(w2n si)Layout Dom Byte ltac:(now rewrite Mem) (fun a _ _=>ltac:(now rewrite Mem))).
Qed.
End QaoQ.
Module QaoR.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbR QaoN Qcr QiY QeV Qep Qhp QcN Qdf Qag Qi6 Qai QaI Qav Qbs Qaf QJ QN QT QU Qae Qad Qat Qak QG QaXC.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Import QxQ Qat QaoQ Qan.
Definition Ydt5(lo hi:N):Prop:=w2n YG+16<=lo/\w2n YG+16<=hi.
Theorem Ydt6 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out hp ws bs item,reached QG.entry_call start constructor_tail out/\ reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn out hp/\w2n hp<=w2n Yy/\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\YbY out hp ws item/\YcO out hp/\ (exists lo hi,Ydt5 lo hi/\YsU out ws bs lo hi/\Yot start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(Code:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(Ycor input ctxt s0 k sys D Sys)as(h&hdr&si&pl&arr&n&Site&Route&H&Max&Table&Si&Obj&PlLo&PlHi&Arr&Count&Bound&Order&Room&Values).
destruct(reached_header_witness_workspace input ctxt s0 k h D Site)as(heap&ws&bs&item&Ptr&_&_&Bs&Older&Workspaces&Cache&lo&hi&Low&High&Forest&Registry).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Table as(bs' &read&Block&_&_&Below&Fit&_).
rewrite Bs in Block;injection Block as<-.
assert(C:code h=Yi)by exact(YN _ _ Code _ _ Site).
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Route.
destruct(Ya3 _ _ _ _ Route)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->end.
pose proof(YaR _ _(proj1 header_excludes_system)YgG(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys C(proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&Lookup&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_&&_)%bool in Lookup; [injection Lookup as PC Binds Res;subst;try clear Res|discriminate Lookup].
lazymatch goal with Run:evaluate(YgG,?entry)=(Some(panSem.Return ?rv),?fin) |- _=>set(en:=entry)in*;set(ret:=rv)in*;set(last:=fin)in*;rename Run into Main end.
assert(At:reached QG.entry_call start YgG en)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(Arg:Ya en(strlit "si")si)by reflexivity.
pose proof(Yas _ _ _ _ Tail)as Time;change(clock sys<=clock last)in Time.
pose proof(proj2(proj2(proj2 Forest)))as RegistryCeiling.
destruct(Ydt2 input ctxt s0 k en last hdr si pl arr n ret lower hi ws bs item lo hi D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Cache Forest(proj1 Registry)RegistryCeiling(proj1(proj2 Registry))Older ltac:(lia)Prior Saved Main ltac:(lia))as(hp&Hp&Span&New&Graph&Keep).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)last)).
exists out,hp,ws,bs,item;split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[exact Hp|split;[exact(proj2 Span)|]].
split.
+change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
rewrite(Yao _ _(proj1 block_pointer_after_init)(YgG,en)C eq_refl _ _ Main);exact Bs.
+split;[exact Older|split;[exact Workspaces|split;[exact New|]]].
pose proof(Ycp9 input ctxt s0 k en last hdr si pl arr n ret lower D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Prior Saved Main ltac:(lia))as BlockTable.
split.
*change(YcO last hp).
exact(YqT last last hdr hp BlockTable(proj1 Span)eq_refl eq_refl(fun _ _ _=>eq_refl)).
*exists lo,hi;split;[exact(conj Low High)|split;[exact Graph|]].
assert(WsFit:w2n ws+8<=w2n hdr).
{ pose proof Cache as(_&_&_&Record&_).
pose proof(Older(Yo item)88(or_introl(conj eq_refl eq_refl)))as Space;lia. }
destruct(evaluate_invariants _ _ _ _ Main)as(Domain&_&Endian&_).
change(Yot start last ws lo hi).
exact(YGK start en last ws lo hi Registry Domain Endian(Keep ws RegistryCeiling WsFit) (fun a Low High=>Keep a Low ltac:(lia))).
Qed.
End QaoR.
Module QQF.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaoR QbR Qcr Qjg Qjh QaB Qhp QcN Qai QQ QG QJ Qaf Qbs Qac Qae Qad Qat Qa9 Qau QbV Qaa QZ Qbk Qah Qaw Qag Qdf Qav Qo3 QN QT Qar QhL Q71 Qa6 QaXC.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Lemma YA4 {F}(s t:state 64 F)hp stop ws item:YbY s hp ws item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YbY t stop ws item.
Proof.
intros(Ws& (D&W) &Size&Older&Ready)Grow Dom Byte Same Keep.
assert(Header:YV item(Yo item)88)by(left;auto).
pose proof(proj2(Ydw s hp item _ _ Ready Header))as End.
split;[now rewrite Same|split].
- split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact W| |]].
+rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
pose proof Ready as(B&K&S&R).
split;[exact B|split;[exact K|split;[exact S|]]].
refine(Ygu s t hp stop _ _ _(table_lanes item)_ R Grow K eq_refl Dom Byte _).
intros b len a Part Cell;pose proof(Ydw s hp item b len Ready Part)as Span.
unfold YD in Cell;apply Keep;lia.
Qed.
Local Example constructor_hash_shape:Qhp.constructor_tail=Seq Skip YqJ.
Proof. vm_compute;reflexivity. Qed.
Local Lemma constructor_route_after_skip {F}(s sys:state 64 F):reached Qhp.constructor_tail s(Yh guestFn_process_unchecked_system_transaction)sys ->reached YqJ s(Yh guestFn_process_unchecked_system_transaction)sys.
Proof.
rewrite constructor_hash_shape.
intros Visit;destruct(Ya3 _ _ _ _ Visit)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(p&u&SkipStep&_)];[discriminate Bad|inversion SkipStep].
- match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<-;exact Tail end.
Qed.
Local Example hash_prefix_retains_witness_pointer:keeps_key(strlit "ws")YmX YqJ=true.
Proof. vm_compute;reflexivity. Qed.
Local Example hash_prefix_retains_block_pointer:keeps_key(strlit "bs")YdE YqJ=true.
Proof. vm_compute;reflexivity. Qed.
Import QxQ.
Theorem Ydt7 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start YsF t/\ reached YsF t(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ t/\Yn t hp/\w2n hp<=w2n Yy/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\YbY t hp ws item/\YcO t hp/\ (exists lo hi,Ydt5 lo hi/\YsU t ws bs lo hi/\Yot start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(Ydt6 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(out&hp&ws&bs&item&Ctor&Desc&H&Max&Bs&Older&Workspace&Cache&Read&lo&hi&SourceLow&Forest&Registry).
assert(At:reached QG.entry_call start YqJ out).
{ rewrite constructor_hash_shape in Ctor.
eapply reached_child;[exact Ctor|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(constructor_route_after_skip out sys Desc)as Route.
destruct(YcrF start out sys hp lower M(Yaa _ _ _ D)At Route(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read Prior Saved Cut)as(t&Vvh&Prefix&End&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Dom:memaddrs t=memaddrs out).
{ rewrite(proj2(path_mapped _ _ _ _ M Vvh)),(proj2(path_mapped _ _ _ _ M At));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _ C hash_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C hash_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact Vvh|split;[exact End|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YA4 out t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(YqT t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+exists lo,hi;split;[exact SourceLow|split].
*refine(Y4Z out t ws bs hp lo hi Forest H(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(YWz _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YGK start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
Local Example versioned_prefix_retains_witness_pointer:keeps_key(strlit "ws")YmX YsF=true.
Proof. vm_compute;reflexivity. Qed.
Local Example versioned_prefix_retains_block_pointer:keeps_key(strlit "bs")YdE YsF=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydt8 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start Yn2 t/\ reached Yn2 t(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ t/\Yn t hp/\w2n hp<=w2n Yy/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\YbY t hp ws item/\YcO t hp/\ (exists lo hi,Ydt5 lo hi/\YsU t ws bs lo hi/\Yot start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(Ydt7 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(b&hp&ws&bs&item&Vvh&End&Ab&H&Max&Bs&Older&Workspace&Cache&Read&lo&hi&SourceLow&Forest&Registry).
destruct(YcrI start b sys hp M Vvh End Ab(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read)as(t&At&Prefix&Rest&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YN _ _(proj1 M)_ _ Vvh)as C.
assert(Dom:memaddrs t=memaddrs b).
{ rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2(path_mapped _ _ _ _ M Vvh));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _ C versioned_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C versioned_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact At|split;[exact Rest|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YA4 b t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(YqT t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+exists lo,hi;split;[exact SourceLow|split].
*refine(Y4Z b t ws bs hp lo hi Forest H(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(YWz _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YGK start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
End QQF.
Module QaoS.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQF Qjn Qcr Qo3 QaB QaXv QcN Qdf Qag Qav QQ Qar Qae Qad QcB Qan QN QT Qat QaXC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example validation_keeps_witness_pointer:keeps_key(strlit "ws")YmX YyA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydt9 {F}(en out:state 64 F)hp fp sp digits ws bs item lo hi rv:mapped en ->YaH en hp fp sp ->YbD hp fp sp ->Yb5 en YcZ YcY YG ->w2n YG<=w2n ws ->w2n digits+640<=w2n ws ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) -> (forall b len,YV item b len ->w2n b+len<=w2n bs) ->YbY en hp ws item ->YcO en hp ->YsU en ws bs lo hi ->YcrR en digits ->evaluate(YyA,en)=(Some(panSem.Return rv),out) ->exists stop,Yn out stop/\ w2n hp<=w2n stop/\ w2n stop<=w2n Yy/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ YbY out stop ws item/\ YcO out stop/\YsU out ws bs lo hi/\ (forall a,w2n digits+640<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory out a=memory en a).
Proof.
intros M Ptr Ord Scratch Sponge Digit Bs Older Cache Tab Forest Writes Run.
destruct(YcrS en out hp digits hp fp sp rv M Ptr Ord(N.le_refl _)Scratch Writes Run)as((stop&Stop&Grow&Max) &Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(W:w2n ws<=w2n bs).
{ pose proof Cache as(_&_&_&Low&_).
pose proof(Older(Yo item)88(or_introl(conj eq_refl eq_refl)))as End.
lia. }
pose proof(Yao _ _(proj1 decoder_keeps_ws) (YyA,en) (proj1 M)validation_keeps_witness_pointer _ _ Run)as RetWs.
pose proof(Yao _ _(proj1 block_pointer_after_init) (YyA,en) (proj1 M)eq_refl _ _ Run)as RetBs.
exists stop;split;[exact Stop|split;[exact Grow|split;[exact Max|split;[now rewrite RetBs|]]]].
split.
- refine(YA4 en out hp stop ws item Cache Grow Dom Byte RetWs _).
intros a A B;apply Keep;lia.
- split.
+refine(YcrQ en out bs hp stop Tab Bs Grow RetBs Dom _).
intros a A B;apply Keep;lia.
+split;[|exact Keep].
refine(Y4Z en out ws bs hp lo hi Forest(proj1 Ptr) (ex_intro _ stop(conj Stop(conj Grow Max)))RetBs RetWs _).
intros a Low High;apply Keep;lia.
Qed.
End QaoS.
Module QaoT.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaoS QQF QbR QBq Qmf QaYE QiO Qcr QaB QcN Qav QQ QG QJ QN QT Qbs Qac Qah Qaw Qae Qad Qai Qat QaA Qak QeV Qdi QaXC QaoR.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example validation_digit_observer:Ydsy(Ylo "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example validation_digit_mark:Ylo "validate_header" Yn2=true.
Proof. vm_compute;reflexivity. Qed.
Import QxQ.
Theorem YdtA input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out hp ws bs item,reached QG.entry_call start Ypi out/\ reached Ypi out(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn out hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\ YbY out hp ws item/\ YcO out hp/\ (exists lo hi,Ydt5 lo hi/\YsU out ws bs lo hi/\Yot start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yaa _ _ _ D)as Base.
destruct(Ydt8 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next& (h&fp&sp&P&O) &H&Max&Bs&Older&Workspace&Cache&Tab&lo&hi&SourceLow&Forest&Registry).
unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
destruct(Ydt0 start s(Ylo "validate_header")Yn2 M Base(YHD _ _ D)validation_digit_observer validation_digit_mark Visit)as(digits&DigitOrigin&W&_).
pose proof Workspace as(Sponge&_& (d&Orig&Below) &_).
unfold Yn in Orig,DigitOrigin.
pose proof(eq_trans(eq_sym DigitOrigin)Orig)as SameDigits;injection SameDigits as<-.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YcrW start s M Base Visit)as Scratch.
change(reached(Seq YKf Ypi)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaR _ _(proj1 header_excludes_system)YKf _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YKf,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Run&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YyA,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YyA en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkD _ _ _ _ Normal). }
pose proof(YctT start en digits M At W)as Writes.
destruct(Ydt9 en mid _ fp sp digits ws bs item lo hi rv Ms P O Scratch Sponge Below Bs Older Cache Tab Forest Writes Run)as(stop&Ptr&Grow&Limit&Record&Own&Read&Graph&Keep).
exists(set_locals(locals s)mid),stop,ws,bs,item.
split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[exact Record|split;[exact Older|split;[exact Workspace|]]]]].
split;[exact Own|split;[exact Read|]].
exists lo,hi;split;[exact SourceLow|split;[exact Graph|]].
pose proof(YWz _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
pose proof(proj1 Registry)as SpongeHi.
pose proof(proj1(proj2(proj2 Registry))digits DigitOrigin)as DigitsHi.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
change(Yot start mid ws lo hi).
refine(YGK start en mid ws lo hi Registry Domain Byte _ _).
{ apply Keep;lia. }
intros a Low High;apply Keep;lia.
Qed.
End QaoT.
Module QaoU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaoT QQF QbR Qcr Qo3 QaB Qiz Qi7 QiC Qbl QeT QcA QaX QbN Qbw QbY QeV Qdf Qag Qav QQ QG QJ Qaf QN QT Qbs Qac QY Qah Qaw Qae Qad QaS Qai QaI Qat Qak Qbk QcN Qc6 QaXC QaoR.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example environment_keeps_witness_pointer:keeps_key(strlit "ws")YmX(before_mark(Ylo "execute_block")Ypi)=true.
Proof. vm_compute;reflexivity. Qed.
Import QxQ.
Theorem YdtB input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start YAn t/\ reached YAn t(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn t hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\ YbY t hp ws item/\ YcO t hp/\ (exists lo hi,Ydt5 lo hi/\YsU t ws bs lo hi/\Yot start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yaa _ _ _ D)as Base.
destruct(YdtA input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&lo&hi&SourceLow&Forest&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(YctX start s lower M Base Prior Saved Visit ltac:(pose proof(Yas _ _ _ _ Next);lia))as(h&fp&sp&P&O).
unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
destruct(YctV _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdD _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Check&_).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Check(proj1 Ms)Path))as(last&Run&Mg).
pose proof(f_equal snd Mg:globals last=globals t)as G.
pose proof(f_equal fst Mg:memory last=memory t)as Data.
assert(Credit:YaJ(w2n h)(globals t)).
{ rewrite<-G;refine(Yqo _(Yts _)_(YbJo _) (before_mark(Ylo "execute_block")Ypi)_ s last None Ms _ Run Logic.I).
- vm_compute;reflexivity.
- exists h;exact(conj(proj1 P)(conj(N.le_refl _)Max)). }
destruct Credit as(stop&Ptr&Grow&Limit).
assert(WsKeep:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ rewrite<-G;exact(Yao _ _(proj1 decoder_keeps_ws) (_,s)(proj1 Ms)environment_keeps_witness_pointer _ _ Run). }
assert(BsKeep:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-G;exact(Yao _ _(proj1 block_pointer_after_init) (before_mark(Ylo "execute_block")Ypi,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;rewrite<-Data;exact(Ycpl s last h fp sp Ms P O Run a Low). }
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ At)as Byte.
exists t,stop,ws,bs,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- exact(YA4 s t h stop ws item Cache Grow Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split.
+exact(YqT s t h stop Tab Grow BsKeep Dom(fun a _ Low=>Keep a Low)).
+exists lo,hi;split;[exact SourceLow|split].
*exact(Y4Z s t ws bs h lo hi Forest(proj1 P) (ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep(fun a _ Low=>Keep a Low)).
*pose proof(YWz _ _ _ _ Cache)as Fit.
exact(YGK start s t ws lo hi Registry Dom Byte(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
Theorem YdtC input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists en hp ws bs item,reached QG.entry_call start Yjs en/\ reached Yjs en(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn en hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya1 start ws/\ YbY en hp ws item/\ YcO en hp/\ (exists lo hi,Ydt5 lo hi/\YsU en ws bs lo hi/\Yot start en ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
destruct(YdtB input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next&Facts).
assert(Cs:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YN _ _ Cs _ _ Visit)as C.
change(reached(Seq YpB YavI)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(p&en&Call&Rest)];[discriminate Bad|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjs,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(YaR _ _(proj1 header_excludes_system)YavI _ _ sys(YfE _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QaoU.
Module QaoV.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaoU QQF QbR Qcr Qo3 QbY Qb9 QaYH QhY QaZP Qi5 QjC Qcc Qai QaI QaS QeV Qag Qav QbN QQ QG QJ QN QT Qbs Qac QY Qah Qaw Qae Qar Qad Qat Qbk QcN QaXC QaoR.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example execute_block_keeps_witness_pointer:keeps_key(strlit "ws")YmX Yjs=true.
Proof. vm_compute;reflexivity. Qed.
Import QxQ.
Theorem YdtD input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b hp ws bs bo item,reached QG.entry_call start YwC b/\ reached YwC b(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn b hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ (forall p len,YV item p len ->w2n p+len<=w2n bs) /\ Ya1 start ws/\ YbY b hp ws item/\ YK3 b bo bo/\ (exists lo hi,Ydt5 lo hi/\YsU b ws bs lo hi/\Yot start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yaa _ _ _ D)as Base.
destruct(YdtC input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&lo&hi&SourceLow&Forest&Registry).
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya3 _ _ _ _ R1)as[(Bad&_)|(q&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
change(Yn s hp)in H.
change(YbY s hp ws item)in Cache.
change(YcO s hp)in Tab.
change(Yot start s ws lo hi)in Registry.
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs))in Bs.
assert(Begin:reached Yjs en Yaq s)by(eapply reached_child;[eapply reached_child;[constructor|exact E1]|exact E2]).
pose proof(reached_trans _ _ _ _ _ _ Visit Begin)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ M Visit)as Men.
assert(A:YZ s).
{ eapply(Yld YiI start s Yaq lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(Yas _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O).
unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
change(reached(Seq Yup(Seq Yq9 Ytm))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya3 _ _ _ _ R2)as[(Bad&_)|(q&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)Yup _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya3 _ _ _ _ R3)as[(Bad&_)|(q&out&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)Yq9 _ _ sys(YfE _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with Alloc:evaluate(Yup,s)=(None,?mid),Clear:evaluate(Yq9,?mid)=(None,?out) |- _=>set(output:=out)in*;destruct(Yctm s mid output bo bo fp sp Ms P O(N.le_refl _)Tab Alloc Clear)as(Out&Room&Pa&Oa&KeepTable);destruct(YcxP s mid output bo bo fp sp Ms P O(N.le_refl _)Alloc Clear)as(_&BsClear&KeepClear)end.
assert(Ready:YK3 output bo bo).
{ split;[exact Out|split;[apply N.le_refl|split;[|exact KeepTable]]].
exists(Yac bo(n2w 88));exact(conj(proj1 Pa)(conj Room(proj1(proj2 Oa)))). }
assert(After:reached Yjs en Ytm output)by(eapply reached_child;[eapply reached_child;[exact Begin|exact E3]|exact E4]).
pose proof(path_mapped _ _ _ _ Men After)as Mo.
destruct(YcxO _ output sys bo bo Mo Ready R4)as(b&Path&Tail&Layout& (_&BsFactory&KeepFactory)).
pose proof(reached_trans _ _ _ _ _ _ After Path)as Reached.
pose proof(Layout)as(_&_& (stop&Ptr&Grow&Limit) &_).
assert(Dom:memaddrs b=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Men Reached));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Reached)as Byte.
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Men)execute_block_keeps_witness_pointer Reached))as WsKeep.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact Reached]|split;[exact Tail|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsFactory,BsClear|split;[exact Older|split;[exact Workspace|]]]]].
assert(Keep:forall addr,w2n addr+8<=w2n bo ->memory b addr=memory s addr)by(intros addr Space;rewrite KeepFactory,KeepClear by exact Space;reflexivity).
split.
- exact(YA4 s b bo stop ws item Cache ltac:(lia)Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split;[exact Layout|].
exists lo,hi;split;[exact SourceLow|split].
+assert(Frontier:YaJ(w2n bo)(globals b))by(exists stop;split;[exact Ptr|lia]).
assert(Key:FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(now rewrite BsFactory,BsClear).
exact(Y4Z s b ws bs bo lo hi Forest(proj1 P)Frontier Key WsKeep(fun a _ Low=>Keep a Low)).
+pose proof(YWz _ _ _ _ Cache)as Fit.
exact(YGK start s b ws lo hi Registry Dom Byte(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End QaoV.
Module QaoW.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaoV QQF QbR Qcr Qo3 Qb8 Qi5 QhY QgC QfS Qai QaI QaS QeV Qag Qav QbN QQ QG QJ QN QT Qbs Qac QY Qah Qaw Qae Qad Qat QaXC QaoR.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Lemma builder_rows_before_buffer {F}(s:state 64 F) (rows:list builder_table)lo buf:initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof.
revert lo;induction rows as[|r rows IH];intros lo Init;[exact Init|].
destruct Init as(stop&_&Room&_&Rest);specialize(IH stop Rest);lia.
Qed.
Local Example builder_prefix_keeps_witness_pointer:keeps_key(strlit "ws")YmX YwC=true.
Proof. vm_compute;reflexivity. Qed.
Import QxQ.
Theorem YdtE input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b hp ws bs bo item,reached QG.entry_call start YaM b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn b hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ (forall p len,YV item p len ->w2n p+len<=w2n bs) /\ Ya1 start ws/\ YbY b hp ws item/\ YK3 b bo bo/\ YVT b(w2n bo+88) /\ (exists lo hi,Ydt5 lo hi/\YsU b ws bs lo hi/\Yot start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(YdtD input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&bo&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Layout&fLo&fHi&WitnessLow&Forest&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Yctu start s lower M(Yaa _ _ _ D)Prior Saved Visit ltac:(pose proof(Yas _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&ret&E&Tail)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)YPr _ _ _(proj1 Ms)eq_refl Tail)as Bad;discriminate Bad. }
destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(q&out&Sk&Rest)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfE _ _ _ _(proj1 Ms)E)eq_refl Rest)as Bad;discriminate Bad. }
match goal with Run:evaluate(panLang.Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
match goal with Run:evaluate(YPr,s)=(None,?st)|-_=>set(b:=st)in*;pose proof(Yctv s b bo bo Ms A Layout Run)as Out;destruct(YcxS s b(w2n hp)Ms A(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(Regions&lo&Low&_&BsKeep&Keep);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte end.
pose proof Regions as(origin&buf&stop&Front&Ptr&Align& (Room&Limit) &Key&Tables).
pose proof(builder_rows_before_buffer b builder_rows origin buf Tables)as Grow.
assert(At:reached YwC s YaM b).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact Sk]. }
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)builder_prefix_keeps_witness_pointer At))as WsKeep.
pose proof Layout as(_&_& (cursor&Current&End&_) &_).
unfold Yn in H;rewrite H in Current;injection Current as<-.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- refine(YA4 s b hp stop ws item Cache ltac:(lia)Dom Byte WsKeep _).
intros addr _ Bound;apply Keep;lia.
- split;[exact Out|].
split.
+exists origin,buf,stop;split;[lia|exact(conj Ptr(conj Align(conj(conj Room Limit)(conj Key Tables))))].
+exists fLo,fHi;split;[exact WitnessLow|split].
*assert(Frontier:YaJ(w2n hp)(globals b))by(exists stop;split;[exact Ptr|lia]).
refine(Y4Z s b ws bs hp fLo fHi Forest H Frontier BsKeep WsKeep _).
intros addr A0 B0;apply Keep;lia.
*pose proof(YWz _ _ _ _ Cache)as Fit.
exact(YGK start s b ws fLo fHi Registry Dom Byte(Keep ws ltac:(lia)) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End QaoW.
Module QaoX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qad Qab QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qaz QD1 Qhl Qat Qa9 QcU Qaj4 Qul QRH QlN Qbm Qbi Qei QeZ QUw Qgo QgT QgR.
Lemma YdtF {F}(s:state 64 F)owner lo hi hp rows row:sourceBase<=w2n lo ->w2n hi<=w2n hp ->YP3 row ->List.In row rows ->records_in_order s owner lo hi rows ->exists item,Yan s owner(record_offset row)(Yo item) /\ YaT s hp item/\Yaw item=record_key_size row/\w2n lo<=w2n(Yo item).
Proof.
intros Base Top Compat In Rs.
destruct(YcRs s owner lo hi rows row In Rs)as(tab&stop&Low& (Slot&Span&Empty) &Bound).
destruct(YcmB s tab stop row ltac:(lia)Compat Empty)as(item&Addr&Size&Str&B&W&Wide&Contents).
exists item;rewrite Addr;split;[exact Slot|split;[|auto]].
apply(YrR s stop hp item ltac:(lia)).
split;[split;[exact B|split;[exact W|split;[exact Wide|now apply YL9]]]|].
left;rewrite Addr;destruct Empty as(ks&ns&ord&half&_&_&Root&_);exact Root.
Qed.
Theorem YdtG {F}(s:state 64 F)bs hp:sourceBase<=w2n(Yac bs(n2w 80)) ->w2n(YE bs)<=w2n hp ->Yn s hp ->YsL s bs ->YcB s bs.
Proof.
intros Base Top Ptr(_&_&Rs).
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(YdtF s bs _ _ hp _ _ Base Top(YcmA _ In)In Rs)as(a&Slot&R&Width&Low).
exists hp,a;exact(conj Ptr(conj Slot(conj R Width))).
Qed.
End QaoX.
Module QaoY.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qae QN QJ QG QT Qad Qai Qbm Qbi Qb8 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import Qao6 QaoW QjA QaoR QkP QaoX Qaz QaT Q8v QZ.
Theorem YdtH input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b hp ws lo hi bs storage,reached QG.entry_call start YaM b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn b hp/\Y65 start b hp ws lo hi bs storage/\YdsN b ws bs storage.
Proof.
intros D start Sys Cut U P.
destruct(YdtE input ctxt s0 k sys lower D Sys Cut U P)as(b&hp&ws&bs&bo&item&At&Path&H&Limit&Bs&Older&Work&Cache&Layout&Builder&lo&hi& (Floor&High) &Forest&Reg).
destruct(Ycxv input ctxt s0 k sys lower D Sys Cut U P)as(b' &hdr&bo' &arr&pl&rows&n&bs' &At' &_& (_&Head& (top&Ptr&Amt) &_) &_&_& (_&Bs' &_&_&Low&End&_) &Key&Initial&_).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YeT start b b' C At At')as ->.
rewrite Bs in Bs';injection Bs' as<-. unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
pose proof Initial as(Base&KeyLow&Rs).
assert(Member:List.In(Build_record_table 32 20 24 32)(block_rows++[YaL]))by(cbn[block_rows List.app List.In];tauto).
destruct(YdtF b' bs(Yac bs(n2w 80))(YE bs)hp(block_rows++[YaL])(Build_record_table 32 20 24 32)ltac:(pose proof Base;lia)ltac:(lia) (YcmA _ Member)Member Rs)as(storage&Slot&Row&Width&Bound).
pose proof(proj2(proj2(proj2 Forest)))as Hi.
pose proof Cache as(Ws&_&_&Gap&_).
assert(WsBs:w2n ws+40<=w2n bs)by(specialize(Older _ _(or_introl(conj eq_refl eq_refl)));lia).
assert(StorageLow:hi<=w2n(Yo storage))by lia.
exists b',hp,ws,lo,hi,bs,storage;split;[exact At'|split;[exact Path|split;[exact H|]]].
split.
2:{ split;[lia|split;[lia|]].
assert(Ix:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(YdtF b' bs(Yac bs(n2w 80))(YE bs)hp _ _ ltac:(lia)ltac:(lia)(YcmA _ Ix)Ix Rs)as(index&Index&_&_&Order).
intros tab(_&Word);destruct Index as(_&Val);change(Yl b' bs 72=panSem.Word(Yo index))in Val;rewrite Word in Val;injection Val as ->;lia. }
unfold Y65;split;[exact Limit|split;[lia|split;[exact High|split;[exact Hi|split;[lia|split;[exact Ws|split;[exact Reg|split;[exact Bs|split;[lia|split;[|exact(conj Slot(conj(proj1 Row)(conj Width StorageLow)))]]]]]]]]]].
exact(YdtG b' bs hp ltac:(lia)ltac:(lia)H Initial).
Qed.
End QaoY.
Module QaoZ.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Qe0 QT QJ SiteTracker QalV Qanw.
Local Opaque evaluate.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Lemma YdtI {F} k sh f args tail(en u caller:state 64 F)target:lchild(DecCall k sh f args tail)en tail u ->target<>DecCall k sh f args tail ->lreach(DecCall k sh f args tail)en target caller ->lreach tail u target caller.
Proof.
intros Edge Ne At;destruct(lreach_first _ _ _ _ At)as[(Eq&_)|(q&v&Step&Rest)];[contradiction|].
inversion Edge;subst;inversion Step;subst.
repeat match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(? & ? & ? & ?)end.
match goal with R:lreach ?p ?x ?t ?c|- lreach ?p ?y ?t ?c=>replace y with x by congruence;exact R end.
Qed.
Theorem YdtJ {F}(en copied gate site:state 64 F)p:lchild replay en YCu copied ->lchild YCu copied Yqj gate ->p<>replay ->p<>YCu ->lreach replay en p site ->lreach Yqj gate p site.
Proof.
intros Copy New D1 D2 At.
apply(YdtI _ _ _ _ _ copied gate site p New D2).
exact(YdtI _ _ _ _ _ en copied site p Copy D1 At).
Qed.
Import Qca.
Local Lemma child_length {F} p(s:state 64 F)q u:lchild p s q u -> (List.length(subs q)<=List.length(subs p))%nat.
Proof.
destruct 1;cbn[subs List.length];try rewrite List.length_app;try lia.
destruct(negb _);lia.
Qed.
Local Lemma YdtK {F} p(s:state 64 F)q u:lreach p s q u -> (List.length(subs q)<=List.length(subs p))%nat.
Proof. induction 1;[lia|eapply Nat.le_trans;[eapply child_length;eassumption|assumption]]. Qed.
Local Lemma YdtL {F} p(s t:state 64 F): (p=YCu \/p=Yqj) ->lreach p s p t ->s=t.
Proof.
intros Is At;destruct(lreach_first _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Tail)];[congruence|].
pose proof(YdtK _ _ _ _ Tail)as Le.
assert(Lt:(List.length(subs q)<List.length(subs p))%nat)by(destruct Is as[->| ->];inversion Edge;subst;apply Nat.lt_succ_diag_r);lia.
Qed.
Theorem YdtM {F}(en copied gate:state 64 F):lreach replay en YCu copied ->lreach YCu copied Yqj gate ->lchild replay en YCu copied/\lchild YCu copied Yqj gate.
Proof.
intros First Second;split.
- destruct(lreach_first _ _ _ _ First)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(E:q=YCu)by(inversion Edge;reflexivity);subst q.
rewrite<-(YdtL _ u copied(or_introl eq_refl)Tail);exact Edge.
- destruct(lreach_first _ _ _ _ Second)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(E:q=Yqj)by(inversion Edge;reflexivity);subst q.
rewrite<-(YdtL _ u gate(or_intror eq_refl)Tail);exact Edge.
Qed.
End QaoZ.
Module Qaoa.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import QalV Qana Qanb Qalb QanY Qant Qau Qat QaJ QJ SiteTracker.
Open Scope N_scope.
Import Qanx Qanw Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import QsI Qaa QaoI Qak QalU Qa9 Qbt Qam Qe0 QZ Qalb Qanw Qa4 ProtectedGlobal Qc0 QeS QEV.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition sw_tail:=match Yqj with Dec _ _ _ p=>p|_=>Skip end.
Local Example read_checks:call_global_check(strlit "bs")(preserves_key(strlit "bs")6)(Yh guestFn_htab_copy)=true/\ call_global_check(strlit "bs")(preserves_key(strlit "bs")6)(Yh guestFn_htab_new)=true/\ keeps_local(strlit "sw")sw_tail&&nobind(strlit "sw")sw_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdtN {F}(en caller:state 64 F)cache row bs tab p:mapped en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ybl en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yo row) ->w2n bs+40<=w2n cache ->Yan en bs 32 tab -> (p=YdqZ \/p=YdqR) ->lreach replay en p caller ->Ya caller(strlit "sw")tab.
Proof.
intros M H Al L Row Bs[Dom Slot]Fit[D32 V32]Item Visit.
assert(Diff:p<>replay/\p<>YCu/\p<>Yqj)by(destruct Item as[->| ->];repeat split;discriminate).
destruct Diff as(D1&D2&D3).
assert(Arg:eval en(Ybc(strlit "bs")72)=Some(ValWord(Yo row))).
{ unfold Ybc;cbn[eval];rewrite(YdQ _ _ _ _ Bs);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[unfold Yl in Slot;rewrite Slot;reflexivity|contradiction]. }
destruct(ProofBatch0063.QalV.Ydge _ _ _ _ YCu en caller p D1 Visit)as(body&ls&rt&val&z& (vs&Args&Lookup&_) &Run&Step&Tail).
change(OPT_MMAP(eval en)[Ybc(strlit "bs")72]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as<-.
rewrite(proj1 M)in Lookup;destruct(Yed _ _ _ _ _ _ _ _ ProofBatch0063.QalV.copy_decl Lookup)as(q& [= <-] &T& ->).
set(entry:=set_locals ls(dec_clock en))in*.
destruct(Ydgc false entry z cache row val M(Ydgd en entry cache row Row eq_refl eq_refl eq_refl)H Al L T Run Logic.I)as(keys&nodes&ord&stop& -> &Hz&Az&Limit&Rc&J&Old).
set(copied:=set_var(strlit "cache")(ValWord cache)(set_locals(locals en)z))in*.
assert(Mc:mapped copied)by exact(YI _ _ _ _ Run M).
pose proof(YbU(strlit "bs")_(YbM _ 6)_(proj1 read_checks)entry z _(proj1 M)Run)as Bs1.
destruct(ProofBatch0063.QalV.Ydge _ _ _ _ Yqj copied caller p D2 Tail)as(body&ls2&rt2&v&last&Enter&Body&Step2&Rest).
pose proof Enter as(vs&_&Lookup2&_);rewrite(proj1 Mc)in Lookup2.
destruct(Ydh7 copied last(strlit "htab_new")vs body ls2 rt2 _ v eq_refl Mc Hz Limit Lookup2 Body)as(_&Older).
pose proof(Yal copied _ vs _ _ _ body ls2 rt2(proj1 Mc)Qanw.new_decl ltac:(rewrite(proj1 Mc);exact Lookup2))as ->.
set(gate:=set_var(strlit "new_roots")v(set_locals(locals copied)last))in*.
pose proof(YbU(strlit "bs")_(YbM _ 6)_(proj1(proj2 read_checks)) (set_locals ls2(dec_clock copied))last _(proj1 Mc)Body)as Bs2.
assert(Global:FLOOKUP(globals gate)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs));rewrite Bs2;change(FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs));rewrite Bs1;exact Bs).
assert(Top:w2n cache<=w2n stop).
{ pose proof(YdsY z stop(YdgY row cache keys nodes ord)cache 88 cache Rc(or_introl(conj eq_refl eq_refl))ltac:(unfold YD;lia))as(_&Bound);lia. }
assert(Adr:w2n(bs+n2w 32)%w=w2n bs+32)by(rewrite Yq by(pose proof(w2n_lt cache);lia);reflexivity).
assert(Cell:memory gate(bs+n2w 32)%w=panSem.Word tab).
{ change(memory last(bs+n2w 32)%w=panSem.Word tab);rewrite Older by lia;change(memory z(bs+n2w 32)%w=panSem.Word tab);rewrite Old by lia;exact V32. }
change(lreach(Dec(strlit "sw")One(Ybc(strlit "bs")32)sw_tail)gate p caller)in Rest.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Eq&_)|(value&Read&Path)];[contradiction D3|].
destruct(Y0j _ _ _ _(YdQ _ _ _ _ Global)Read)as(w& -> &Word).
rewrite Cell in Word;injection Word as<-.
unfold Ya;rewrite(YjI _ _ _ _ _(proj2(proj2 read_checks))Path);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qaoa.
Module Qaob.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import Qana Qanb QalX QanY Qant Qat QaJ QJ SiteTracker.
Open Scope N_scope.
Import Qanx Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaoa QUd Qpl Qa9 Qbb QaoI.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem YdtO {F}(en site:state 64 F)cache upper bs row storage hi p:mapped en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ybl en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yo row) ->w2n bs+40<=w2n cache ->Yan en bs 32(Yo storage) ->w2n upper<=w2n cache ->Ybl en upper storage ->hi<=w2n(Yo storage) -> (p=YdqZ \/p=YdqR) ->lreach replay en p site ->Yrt en upper hi site ->Ya site(strlit "sw")(Yo storage) /\Ybl site cache storage.
Proof.
intros M H Al L Row Bs Slot Fit Sw Upper Ready Floor It At(_&Frame).
split;[exact(YdtN en site cache row bs _ p M H Al L Row Bs Slot Fit Sw It At)|].
pose proof Ready as(Base&Key&Wide&Content);split;[exact Base|split;[exact Key|split;[exact Wide|]]].
pose proof(Y8 _ _ _ _ At)as Reach.
apply(Ymt en site upper cache _ _ _(table_lanes storage)_ Content Upper Key eq_refl(YbH _ _ _ _ Reach)(QUd.reached_byte_order _ _ _ _ Reach)).
intros b n w Seg C;destruct(YdsY en upper storage b n w Ready Seg C)as(Lo&Top).
exact(Frame w ltac:(lia)Top).
Qed.
End Qaob.
Module Qaoc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SiteTracker QJ Qd0 Qf0 Qab QaC QaZ.
Open Scope N_scope.
Local Opaque evaluate.
Import Qamo.
Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis monotone:forall s t,Yj t=Yj s ->clock t<=clock s ->P s ->P t.
Local Abbreviation YUA:= (Qamo.YUA root en P).
Hypothesis atomic:forall p,leaf p=true ->YUA p.
Hypothesis binding:forall key sh f args tail(s u:state 64 F),bound f=true ->lreach root en(DecCall key sh f args tail)s ->lchild(DecCall key sh f args tail)s tail u ->P s ->P u.
Local Lemma YdtP g b:ordinary_with_bytes b=true ->YUA b ->YUA(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(YfU b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(monotone s(dec_clock s)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcX];lia)Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in*;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.
Theorem YdtQ p:normal_region_check leaf bound p=true ->YUA p.
Proof.
induction p;cbn[normal_region_check];match goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Ev&Body& ->).
lazymatch type of At with lreach _ _(Dec _ ?sh _ _)_=>assert(Shape:sh=shape_of v)end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(monotone u(YcX st u _)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcX];lia)(IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(monotone st(set_var _ v st)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcX];lia)Own)Body)).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;destruct(Ya5 _ _ _ _ Run)as(u&Left&Right).
exact(IHp2 B _ _(lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _(lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O&B);apply YdtP;auto.
- rewrite andb_true_iff;intros(C&B)st t At Own Run.
destruct(Ydn0 _ _ _ _ _ _ _ Run)as(u&v&Edge&Body& ->).
exact(monotone v(YcX st v _)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcX];lia)(IHp B _ _(lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem YdtR q t:normal_region_check leaf bound root=true ->P en ->lreach root en q t -> (normal_region_check leaf bound q=true/\P t) \/exists mark s,leaf mark=true/\lreach root en mark s/\P s/\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe&Own)|(m&u&Hit&Start&Entry&Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(monotone s(set_var x val s)eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals YcX];lia)Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(YdtQ p(proj1 Safe)s u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(monotone s(dec_clock s)eq_refl ltac:(cbn[clock dec_clock set_clock];lia)Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+exact(YdtQ p Body(dec_clock s)u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1)) (monotone s(dec_clock s)eq_refl ltac:(cbn[clock dec_clock set_clock];lia)Own)H2).
+pose proof(YfU p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End Qaoc.
Module Qaod.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qab.
Import Qamo Qaq QJ SiteTracker QgM Qjy QR5 QbC Qe0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanu Qaoc QaI.
Lemma YdtS {F} root(en:state 64 F)(P:state 64 F->Prop)family:normal_region_check(YdrY family)family root=true -> (forall s t,Yj t=Yj s ->clock t<=clock s ->P s ->P t) -> (forall p f args,family f=true ->YJ p f args ->YdrZ root en P p f args) ->P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Same Calls Initial q s Site.
assert(Atom:forall p,YdrY family p=true ->YUA root en P p).
{ intros p Mark u t At Own Run;destruct p;cbn[YdrY]in Mark;try discriminate.
- rewrite evaluate_eqn in Run;injection Run as<-;exact Own.
- destruct v;try discriminate;destruct(Yc5 _ _ _ _ Run)as(x&_& ->);eapply(Same u);[reflexivity|apply N.le_refl|exact Own].
- destruct o as[[dst handler]|];try discriminate;destruct dst as[[scope key]|];[destruct scope|];destruct handler;try discriminate.
+destruct(YqI _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&Args&Lookup&Body& ->).
eapply(Same z);[reflexivity|apply N.le_refl|];eapply(Calls(Call(Some(Some(Local,key),None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own);[exists vs;exact(conj Args(conj Lookup(YB6 _ _ _ _ _ Run)))|exact Body].
+destruct(call_none _ _ _ _ Run)as(body&ls&rt&val&z&Enter&Body& ->).
eapply(Same z);[reflexivity|apply N.le_refl|];exact(Calls(Call(Some(None,None))m l)m l Mark(conj eq_refl eq_refl)u body ls rt val z At Own Enter Body).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
assert(Bind:forall key sh f args tail(st u:state 64 F),family f=true ->lreach root en(DecCall key sh f args tail)st ->lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Name At Edge Own;inversion Edge;subst.
match goal with Body:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>eapply(Same z);[reflexivity|apply N.le_refl|]end;eapply(Calls(DecCall key(shape_of val)f args tail)f args Name(conj eq_refl eq_refl));eassumption. }
destruct(YdtR root en P(YdrY family)family Same Atom Bind q s Check Initial Site)as[(_&Done)|(p&u&Leaf&At&Own&Last)];[exact Done|].
destruct(lreach_first _ _ _ _ Last)as[(_& ->)|(? & ? &Edge&_)];[exact Own|].
inversion Edge;subst;cbn[YdrY]in Leaf;try discriminate.
match type of Leaf with context[match ?dst with _=>_ end]=>destruct dst as[[sc k]|];[destruct sc|];discriminate end.
Qed.
  Theorem YdtT {F} root(en:state 64 F)(P:state 64 F->Prop)family:normal_region_check(YdrY family)family root=true -> (forall s t,Yj t=Yj s ->P s ->P t) -> (forall p f args,family f=true ->YJ p f args ->forall s pc ls rt ret t,lreach root en p s ->P s ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) -> (forall q prior,lreach root en q prior ->clock t<clock prior ->P prior) ->P t) ->P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Frame Calls Init.
assert(Sweep:forall used q s,lreach root en q s ->clock en-clock s<=used ->P s).
{ induction used as[used IH]using(well_founded_induction N.lt_wf_0).
intros q s Route Bound.
set(Cut:=fun t:state 64 F=>clock en-clock t<=used ->P t).
enough(C:Cut s)by(exact(C Bound)).
eapply(YdtS root en Cut family Check).
- intros x y Same Decl Own Limit;apply(Frame x y Same);apply Own;lia.
- intros p f args Family Here x pc ls rt ret t At Own Enter Run Limit.
pose proof(evaluate_clock _ _ _ _ Run)as Le;cbn[set_locals dec_clock clock set_clock]in Le.
apply(Calls p f args Family Here x pc ls rt ret t At ltac:(apply Own;lia)Enter Run).
intros target prior Visit Strict;pose proof(Yas _ _ _ _(Y8 _ _ _ _ Visit))as Top.
eapply(IH(clock en-clock prior));[lia|exact Visit|lia].
- exact(fun _=>Init).
- exact Route. }
intros q s At;exact(Sweep _ q s At(N.le_refl _)).
Qed.
End Qaod.
Module Qaoe.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qab.
Import Parameters.
Import QalV Qana Qanb Qalc Qalb QalX QanY Qant Qanu Qamo Qat Qac QY QG Qaq QJ SiteTracker Qca.
Open Scope N_scope.
Import Qanv Qanx Qanw Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoF.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition replay_setter_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")|_=>false end.
Local Example pair_sites_checked:normal_region_check(YdrY Ydgu)Ydgu Yqj=true/\ List.filter replay_setter_site(subs Yqj)=[YdqN;YdqV;Y04].
Proof. vm_compute;split;reflexivity. Qed.
Definition YdtU f:=Ydgu f&&negb(YdhA f||Ydh4 f||bool_decide(f=strlit "htab_set")).
Import Qaod.
Definition YdtV {F} root(en:state 64 F)(P:state 64 F->Prop)p f args:=forall s pc ls rt ret t,lreach root en p s ->P s ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) -> (forall q prior,lreach root en q prior ->clock t<clock prior ->P prior) ->P t.
Theorem YdtW {F}(start en copied u:state 64 F)cache roots protect:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en YCu copied ->lreach YCu copied Yqj u ->Ya copied(strlit "cache")cache ->Ya u(strlit "new_roots")roots ->w2n cache<=w2n roots ->YBp cache roots protect u ->Ydrh en cache -> (forall p f args,YdtU f=true ->YJ p f args ->YdtV Yqj u(YBp cache roots protect)p f args) ->forall q caller,lreach Yqj u q caller ->YBp cache roots protect caller.
Proof.
intros M B Outer Copy Root Cache Roots Order Init Items Writers.
apply(YdtT Yqj u _ Ydgu(proj1 pair_sites_checked));[exact(YdsO _ _ _)| |exact Init].
intros p f args Family Here s pc ls rt ret t At Own Enter Body History.
pose proof(Qany.YOU _ _ _ _ _ _ Root At)as Tail.
pose proof(Qany.YOU _ _ _ _ _ _ Copy Tail)as Route.
pose proof(reached_trans _ _ _ _ _ _ Outer(Y8 _ _ _ _ Route))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
pose proof(path_mapped _ _ _ _ M Outer)as Me.
destruct(YdhA f)eqn:Read.
{ destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup.
apply(YdsO _ _ _ s t);[exact(ProofBatch0064.Qalc.YdhD f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Body)|exact Own]. }
destruct(Ydh4 f)eqn:Alloc;[exact(YdsP s t cache roots protect f args pc ls rt ret Ms Alloc Own Enter Body)|].
destruct(bool_decide(f=strlit "htab_set"))eqn:Test.
2:{ assert(W:YdtU f=true)by(unfold YdtU;rewrite Family,Read,Alloc,Test;reflexivity).
exact(Writers p f args W Here s pc ls rt ret t At Own Enter Body History). }
apply bool_decide_spec in Test;subst f.
assert(In:List.In p(List.filter replay_setter_site(subs Yqj))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[E _];subst;reflexivity. }
rewrite(proj2 pair_sites_checked)in In;destruct In as[<-|[<-|[<-|[]]]];destruct Here as[_<-].
- eapply proj1;eapply(YdsS start s t cache roots protect(strlit "cache")(Var Local(strlit "addr"))(Const(n2w 1))pc ls rt ret M B Actual(or_introl eq_refl)(Ydgg copied s cache _ Cache Tail)Own);[|exact Enter|exact Body].
intros key V;exact(YdqX false en s cache key Me Route V(fun x Site=>Items _ x(or_intror eq_refl)Site)).
- apply Ydrb;eapply proj1;eapply(YdsS start s t roots cache protect(strlit "new_roots")(Var Local(strlit "addr"))(Var Local(strlit "root"))pc ls rt ret M B Actual(or_intror eq_refl)(Ydrf u s roots _ Roots At)(Ydrb _ _ _ _ Own));[|exact Enter|exact Body].
intros key V;pose proof(YdqX true en s cache key Me Route V(fun x Site=>Items _ x(or_intror eq_refl)Site));lia.
- eapply proj1;eapply(YdsS start s t cache roots protect(strlit "cache")(RField 1(Var Local(strlit "s2")))(Const(n2w 1))pc ls rt ret M B Actual(or_introl eq_refl)(Ydgg copied s cache _ Cache Tail)Own);[|exact Enter|exact Body].
intros key V;exact(Ydqc en s cache key Me Route V(fun x Site=>Items _ x(or_introl eq_refl)Site)).
Qed.
End Qaoe.
Module Qaof.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qaf Qab.
Import Parameters.
Import Qana Qanb QalX QanY Qant Qau Qat QaJ Qac QY QG Qaq QJ SiteTracker Qca.
Open Scope N_scope.
Import Qanv Qanx Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaoe QaoF Qfz QdF.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Example YdtX:List.filter replay_setter_site(subs replay)=[YdqN;YdqV;Y04].
Proof. vm_compute;reflexivity. Qed.
Definition YdtY {F}(en:state 64 F)cache:Prop:=forall p caller args,lreach replay en p caller ->YJ p(strlit "htab_set")args ->exists roots,Ya caller(strlit "cache")cache/\Ya caller(strlit "new_roots")roots/\ w2n cache+88<=w2n roots/\YBp cache roots(YHV cache)caller.
Local Lemma YdtZ {F}(en caller last:state 64 F)ws hi cache roots:88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->Yrt en ws hi caller ->YBp cache roots(YHV cache)last -> (forall a,YHV cache a ->memory last a=memory caller a) ->Yrt en ws hi last.
Proof.
intros Low Enough Old(_&Saved)(hp&r&b&Ptr&Lim&A&_&_&_&R&_)Writes.
assert(End:w2n cache<=w2n hp).
{ destruct(proj1 R)as(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);rewrite<-A;lia. }
split;[exists hp;split;[exact Ptr|split;lia]|].
intros a L U;rewrite Writes;[exact(Saved a L U)|].
exists(n2w 88),(w2n cache-88);change(w2n(n2w 88:word 64))with 88;unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Import QaV.
Theorem Ydta {F}(start en caller t:state 64 F)cache ws hi roots p args pc ls rt r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->88<=hi ->112<=w2n cache ->w2n ws<=w2n cache -> (forall q x,(q=YdqZ \/q=YdqR) ->lreach replay en q x ->clock caller<=clock x ->exists row,Ya x(strlit "sw")(Yo row) /\Ybl x cache row/\Yaw row=20) ->Ya caller(strlit "cache")cache ->Ya caller(strlit "new_roots")roots ->w2n cache+88<=w2n roots ->YBp cache roots(YHV cache)caller ->YJ p(strlit "htab_set")args ->lreach replay en p caller ->Yrt en ws hi caller ->QJ.entry_call caller(strlit "htab_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(r,t) ->Yah r ->YBp cache roots(YHV cache)t/\Yrt en ws hi t.
Proof.
intros M B Scope Low Enough Older Items Cache Roots Order Pair Here At Prior Enter Run Flow.
pose proof(path_mapped _ _ _ _ M Scope)as Me.
pose proof(reached_trans _ _ _ _ _ _ Scope(Y8 _ _ _ _ At))as Actual.
destruct(YcD caller t(strlit "htab_set")args pc ls rt r(YN _ _(proj1 M)_ _ Actual)ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(In:List.In p(List.filter replay_setter_site(subs replay))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
rewrite YdtX in In;destruct In as[<-|[<-|[<-|[]]]];destruct Here as[_<-].
- destruct(YdsS start caller t cache roots(YHV cache)(strlit "cache")(Var Local(strlit "addr"))(Const(n2w 1))pc ls rt ret M B Actual(or_introl eq_refl)Cache Pair(fun key V=>YdqW false en caller cache key Me At V(fun x Site=>Items _ x(or_intror eq_refl)Site))Enter Run)as(New&Words).
exact(conj New(YdtZ en caller t ws hi cache roots Low Enough Older Prior New Words)).
- destruct(YdsS start caller t roots cache(YHV cache)(strlit "new_roots")(Var Local(strlit "addr"))(Var Local(strlit "root"))pc ls rt ret M B Actual(or_intror eq_refl)Roots(Ydrb _ _ _ _ Pair)ltac:(intros key V;pose proof(YdqW true en caller cache key Me At V(fun x Site=>Items _ x(or_intror eq_refl)Site));lia)Enter Run)as(New&Words).
pose proof(Ydrb _ _ _ _ New)as PairT;exact(conj PairT(YdtZ en caller t ws hi cache roots Low Enough Older Prior PairT Words)).
- destruct(YdsS start caller t cache roots(YHV cache)(strlit "cache")(RField 1(Var Local(strlit "s2")))(Const(n2w 1))pc ls rt ret M B Actual(or_introl eq_refl)Cache Pair(fun key V=>Ydqb en caller cache key Me At V(fun x Site=>Items _ x(or_introl eq_refl)Site))Enter Run)as(New&Words).
exact(conj New(YdtZ en caller t ws hi cache roots Low Enough Older Prior New Words)).
Qed.
Theorem Ydtb {F}(start en:state 64 F)cache ws hi:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->Ydrh en cache ->YdtY en cache ->forall p args,YJ p(strlit "htab_set")args ->Yhc replay en(Yrt en ws hi)p(strlit "htab_set")args.
Proof.
intros M B Scope Low Enough Older Items Tables p args Here caller pc ls rt r t At Prior Enter Run Flow.
destruct(Tables p caller args At Here)as(roots&Cache&Roots&Order&Pair).
exact(proj2(Ydta start en caller t cache ws hi roots p args pc ls rt r M B Scope Low Enough Older(fun q x It Reach _=>Items q x It Reach)Cache Roots Order Pair Here At Prior Enter Run Flow)).
Qed.
End Qaof.
Module Qaog.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import QalV Qana Qanb QalX QanY Qant Qat QaJ Qac QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qanv Qanx Qanw Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoZ Qaob Qaof Qaoe Qe0.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydtc {F}(en:state 64 F)cache roots upper hi(s:state 64 F):=YBp cache roots(YHV cache)s/\Yrt en upper hi s.
Theorem Ydtd {F}(start en copied gate:state 64 F)cache roots upper bs row storage hi p args:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ybl en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yo row) ->w2n bs+40<=w2n cache ->Yan en bs 32(Yo storage) ->w2n upper<=w2n cache ->Ybl en upper storage ->Yaw storage=20 ->88<=hi ->112<=w2n cache ->hi<=w2n(Yo storage) ->lchild replay en YCu copied ->lchild YCu copied Yqj gate ->Ya copied(strlit "cache")cache ->Ya gate(strlit "new_roots")roots ->w2n cache+88<=w2n roots ->YJ p(strlit "htab_set")args ->YdtV Yqj gate(Ydtc en cache roots upper hi)p(strlit "htab_set")args.
Proof.
intros M B Scope H Al Lim Row Bs Slot Fit Sw Upper Ready Width Hi Enough Floor Copy New Cache Roots Order Here s pc ls rt ret t At(Pair&Interval)Enter Run History.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(Qany.YOU _ _ _ _ _ _ Second At)as Tail.
pose proof(Qany.YOU _ _ _ _ _ _ First Tail)as All.
assert(Decl:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Lt;destruct Enter as(vs&_&_&Tick);cbn[set_locals dec_clock clock set_clock]in Lt;lia. }
refine(Ydta start en s t cache upper hi roots p args pc ls rt(Some(panSem.Return ret))M B Scope Hi Enough Upper _(Ydgg copied s cache p Cache Tail)(Ydrf gate s roots p Roots At)Order Pair Here All Interval Enter Run Logic.I).
intros q x Item Reach Old.
assert(Suffix:lreach Yqj gate q x).
{ apply(YdtJ en copied gate x q Copy New);[destruct Item as[->| ->];discriminate|destruct Item as[->| ->];discriminate|exact Reach]. }
pose proof(proj2(History q x Suffix ltac:(lia)))as Words.
destruct(YdtO en x cache upper bs row storage hi q(path_mapped _ _ _ _ M Scope)H Al Lim Row Bs Slot Fit Sw Upper Ready Floor Item Reach Words)as(Local&Data).
exists storage;exact(conj Local(conj Data Width)).
Qed.
End Qaog.
Module Qaoh.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qalr Qr8 QT Qca QaV QQ Qd7 Qf2 QdF Qaf Qaq QJ QaS QxQ Qanl Qanz QalX QY QN SiteTracker QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Definition Ydte p:=if invokes_name(strlit "encode_account")p then Ydrk(strlit "enc")p||Ydrk(strlit "enc2")p else true.
Local Example replay_account_calls_checked:forallb Ydte(Qca.subs replay_body)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Ydtf p key args:Ydrk key p=true ->YJ p(strlit "encode_account")args ->List.nth_error args 4=Some(Var Local key).
Proof.
destruct p;cbn[Ydrk];try discriminate.
lazymatch goal with|-context[match ?ops with _=>_ end] =>destruct ops as[|a[|b[|c[|d[|out[|extra more]]]]]]end;try discriminate.
destruct out;try discriminate;destruct v;try discriminate.
intros Check Here;cbn[YJ]in Here;destruct Here as(_& <-).
apply andb_true_iff in Check as(_&Name);apply bool_decide_spec in Name;subst;reflexivity.
all:destruct out;intro Impossible;cbn in Impossible;try discriminate Impossible.
all:match goal with kind:varkind|- _=>destruct kind;discriminate Impossible end.
Qed.
Local Example account_encoder_decl:FLOOKUP Yi(strlit "encode_account")=Some( [(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One); (strlit "code_hash",One);(strlit "out",One)], (Yh guestFn_encode_account,One)) /\YeU(strlit "encode_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydtg {F}(start en s t:state 64 F)ws lo hi upper p args body ls rt r:mapped start ->reached QG.entry_call start replay_body en ->Yot start en ws lo hi ->hi<=w2n upper ->YaJ(w2n upper)(globals en) ->lreach replay_body en p s ->YJ p(strlit "encode_account")args ->QJ.entry_call s(strlit "encode_account")args body ls rt ->Yrt en upper hi s ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->Yrt en upper hi t.
Proof.
intros Map Scope Layout Hi Alloc At Here Enter(Heap&Keep)Run Flow.
pose proof(YN _ _(proj1 Map)_ _ Scope)as EntryCode.
pose proof(Y8 _ _ _ _ At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Scope Reach)as Actual.
pose proof(YN _ _(proj1 Map)_ _ Actual)as Code.
pose proof(Ydr9 start s p args Map Actual Here)as HashBinding.
destruct(YcD s t(strlit "encode_account")args body ls rt r Code(proj2 account_encoder_decl)Enter Run Flow)as(ret& ->).
assert(Mark:invokes_name(strlit "encode_account")p=true).
{ unfold invokes_name;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(proj1(forallb_forall _ _)replay_account_calls_checked p(Qca.lreach_sub _ _ _ _ At))as SiteCheck.
unfold Ydte in SiteCheck;rewrite Mark in SiteCheck.
assert(Site:exists key,(key=strlit "enc" \/key=strlit "enc2") /\Ydrk key p=true).
{ apply orb_true_iff in SiteCheck as[First|Second];[exists(strlit "enc")|exists(strlit "enc2")];auto. }
destruct Site as(key&Key&Match).
destruct(Ydrp en s(w2n upper)p key EntryCode Alloc At Key Match)as(out&Out&Low&Extent).
destruct(YdG s(strlit "encode_account")args body ls rt _ _ _ 4%nat(strlit "out")(Var Local key)Code Enter(proj1 account_encoder_decl)eq_refl(Ydtf p key args Match Here))as(destination& -> &Eval&Bound).
change(eval s(Var Local key)=Some(ValWord out))in Out.
rewrite Out in Eval;injection Eval as<-.
destruct Layout as(_&_&_&_&HashRoom&_).
assert(Scratch:forall scratch,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch) ->w2n scratch+32<=hi).
{ intros scratch Pointer;rewrite HashBinding in Pointer;pose proof(HashRoom scratch Pointer);lia. }
assert(Width:w2n Yy+134<dimword 64)by(vm_compute;reflexivity).
destruct(Ydja(set_locals ls(dec_clock s))t out ret Code Bound ltac:(lia) (fun scratch Pointer=>ltac:(pose proof(Scratch scratch Pointer);lia))Run)as(scratch&Pointer&Globals&Words).
pose proof(Scratch scratch Pointer)as Below.
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Words by(first[left;lia|right;lia]);exact(Keep a L U).
Qed.
End Qaoh.
Module Qaoi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ Qad QN QT Qae Qaf Qab.
Import Parameters.
Import Qana Qanb Qat Qr8 QY QG Qaq QJ SiteTracker Qca.
Open Scope N_scope.
Import Qanv Qanw Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoI QamE QamD Qalr QxQ Qanl.
Local Example parents:forallb Ydkr(subs Yqj)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Ydth {F}(en caller:state 64 F)site xs:lreach Yqj en site caller ->YJ site(strlit "encode_account")xs ->exists s key a ls rt val t,lreach Yqj en(DecCall key One(strlit "alloc")[Const(n2w 128)]site)s/\ QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a ls rt/\ evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\ caller=set_var key val(set_locals(locals s)t) /\List.nth_error xs 4=Some(Var Local key).
Proof.
intros Path Here.
assert(E:Ydkm site=Some xs)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(Root:Ydkm Yqj=None)by reflexivity.
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
pose proof(proj1(forallb_forall _ _)parents p(lreach_sub _ _ _ _ Prior))as Check.
destruct Edge;cbn[Ydkr]in Check;unfold Ydkn in Check.
- rewrite E in Check;discriminate.
- rewrite E in Check;discriminate.
- apply andb_true_iff in Check as[_ R];rewrite E in R;discriminate.
- destruct(negb _)in E;apply andb_true_iff in Check as[L R];[rewrite E in L|rewrite E in R];discriminate.
- rewrite E in Check;discriminate.
- discriminate E.
- rewrite E in Check;discriminate.
- rewrite E in Check;apply andb_true_iff in Check as[Binding Arg].
apply Ydkp in Binding as(-> & -> & ->).
exists s,key,body,ls,rt,val,u;repeat split;try assumption;now apply Ydkq.
Qed.
Theorem Ydti {F}(start en u caller t:state 64 F)cache roots protect ws lo hi p args pc ls rt ret:mapped start ->reached QG.entry_call start(Yh guestFn_compute_state_root)en ->Yot start en ws lo hi ->hi<=w2n cache ->w2n cache<=w2n roots ->lreach(Yh guestFn_compute_state_root)en Yqj u ->lreach Yqj u p caller ->YJ p(strlit "encode_account")args ->QJ.entry_call caller(strlit "encode_account")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) -> (forall q prior,lreach Yqj u q prior ->clock t<clock prior ->YBp cache roots protect prior) ->YBp cache roots protect t.
Proof.
intros M Scope Layout Early Order Begin At Here Enter Run History.
pose proof(reached_trans _ _ _ _ _ _ Scope(Y8 _ _ _ _(Qany.YOU _ _ _ _ _ _ Begin At)))as Actual.
pose proof(Ydr9 start caller p args M Actual Here)as Hash.
pose proof(YN _ _(proj1 M)_ _ Actual)as C.
destruct(Ydth u caller p args At Here)as(s&key&a&als&art&val&mid&Parent&Alloc&Returns& -> &Operand).
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Scope(Y8 _ _ _ _(Qany.YOU _ _ _ _ _ _ Begin Parent))))as Cs.
pose proof Alloc as(_&_&_&Time).
assert(Lt:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in*;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(YdG s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.QamD.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(Yd8(set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp&Ptr&Grow&Limit& -> &Mem&Glob).
set(bound:=set_var key(ValWord hp)(set_locals(locals s)mid))in*.
destruct(YdG bound _ args pc ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.QamD.account_decl eq_refl Operand)as(dst& -> &Ev&Dst).
change(FLOOKUP(locals s|+ (key,ValWord hp))key=Some(ValWord dst))in Ev.
rewrite FLOOKUP_UPDATE in Ev;destruct(decide(key=key));[injection Ev as<-|contradiction].
destruct(evaluate_invariants _ _ _ _ Returns)as(D&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D2&_&Byte2&_).
apply(YdsZ s t cache roots protect Order Own ltac:(etransitivity;[exact D2|exact D])ltac:(etransitivity;[exact Byte2|exact Byte])).
intros top H Lim Bound;unfold Yn in H;change(Yn s hp)in Ptr;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct Layout as(_&_&_&_&HashRoom&_).
assert(Small:forall ptr,FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord ptr) ->w2n ptr+32<=w2n cache).
{ intros ptr V;rewrite Hash in V;pose proof(HashRoom ptr V);lia. }
assert(Width:w2n Yy+134<dimword 64)by(vm_compute;reflexivity).
destruct(Ydja(set_locals ls(dec_clock bound))t top ret C Dst ltac:(lia)ltac:(intros ptr V;pose proof(Small ptr V);pose proof(w2n_lt cache);lia)Run)as(buf&Buf&Globals&Words).
split.
- exists(Yac top(n2w 128));split.
+unfold Yn;rewrite Globals;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yac top(n2w 128))));rewrite Glob,FLOOKUP_UPDATE;reflexivity.
+split;[pose proof(Grow Lim);lia|exact Limit].
- intros w Above Below;rewrite Words by(first[left;lia|right;pose proof(Small buf Buf);lia]).
exact(f_equal(fun m=>m w)Mem).
Qed.
End Qaoi.
Module Qaoj.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QeS QT QU Qd7 QaV Qr8 Qa7u Qr7 Qeu QQ Qbe Qac QdF Qaq QJ QaS Qanz QalX QN SiteTracker Qvq Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Lemma Ydtj args:In args(allcalls(strlit "memcpy")replay_body) ->exists src len,args=[Var Local(strlit "enc");src;len].
Proof.
assert(Calls:allcalls(strlit "memcpy")replay_body= [[Var Local(strlit "enc");Op asm.Add[Var Local(strlit "vbuf");Const(n2w 40)];Var Local(strlit "w")]])by(vm_compute;reflexivity).
rewrite Calls;intros[<-|[]];do 2 eexists;reflexivity.
Qed.
Theorem Ydtk {F}(en s t:state 64 F)ws hi p args body ls rt r:mapped en ->YaJ(w2n ws)(globals en) ->lreach replay_body en p s ->YJ p(strlit "memcpy")args ->entry_call s(strlit "memcpy")args body ls rt ->Yrt en ws hi s ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->Yrt en ws hi t.
Proof.
intros Map Alloc At Here Enter(Heap&Keep)Run Flow.
pose proof(path_mapped _ _ _ _ Map(Y8 _ _ _ _ At))as SiteMap.
destruct(YcD s t(strlit "memcpy")args body ls rt r(proj1 SiteMap)ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
destruct(Ydtj args(Ygi _ _ _ _ _ _ At Here))as(src&len& ->).
assert(Mark:Ydrj p=true).
{ unfold Ydrj,invokes_name;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ydro en s(w2n ws)p(proj1 Map)Alloc At Mark)as(base&Buffer&Low&Extent).
destruct(YdG s(strlit "memcpy")[Var Local(strlit "enc");src;len]body ls rt _ _ _ 0%nat(strlit "dst")(Var Local(strlit "enc"))(proj1 SiteMap)Enter YdN7 eq_refl eq_refl)as(dst& -> &Addr&Destination).
change(eval s(Var Local(strlit "enc"))=Some(ValWord base))in Buffer.
rewrite Buffer in Addr;injection Addr as<-.
destruct(YdG s(strlit "memcpy")[Var Local(strlit "enc");src;len]_ ls rt _ _ _ 2%nat(strlit "n")len(proj1 SiteMap)Enter YdN7 eq_refl eq_refl)as(count&_&_&Length).
set(z:=set_locals ls(dec_clock s))in*.
change(mapped z)in SiteMap.
assert(Frontier:YZT base+32<dimword 64).
{ unfold YZT;pose proof(w2n_lt Yy).
assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Limit:w2n Yy+32<dimword 64)by(vm_compute;reflexivity).
lia. }
pose proof(YbHV z t base count ret SiteMap Destination Length ltac:(lia)Run)as Fits.
assert(Length':Ya z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Length).
pose proof(YYC z t base(w2n count)ret Destination Length' ltac:(lia)ltac:(lia)Run)as Outside.
pose proof(YOW z t _(proj1 SiteMap)Run)as Globals.
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
End Qaoj.
Module Qaok.
Import Qvq Qeu.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import Qana Qanb Qat Qr8 Qac QG Qaq QJ SiteTracker Qca.
Open Scope N_scope.
Import Qanv Qanw.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoI Qamw QamF Qe0 QamD Qa7u Qr7 Qbe.
Local Definition invoke(f:funname)(p:prog 64):=match p with Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Local Definition allocate(p:prog 64):=match p with DecCall _ _ _[Const n]_=>bool_decide(n=n2w 40)|_=>false end.
Local Example copy_shape:inside_mark allocate(invoke(strlit "memcpy"))Yqj=true/\ List.filter allocate(subs Yqj)=[ProofBatch0064.Qamw.alloc_site].
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma Ydtl {F}(en caller:state 64 F)site xs:lreach Yqj en site caller ->YJ site(strlit "memcpy")xs ->exists s a als art val mid,lreach Yqj en ProofBatch0064.Qamw.alloc_site s/\ QJ.entry_call s(strlit "alloc")[Const(n2w 40)]a als art/\ evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),mid) /\ caller=set_var(strlit "enc")val(set_locals(locals s)mid) /\xs=ProofBatch0064.Qamw.copy_args.
Proof.
intros Path Here.
assert(Mark:invoke(strlit "memcpy")site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(Y5H _ _ _ en caller site(proj1 copy_shape)Path Mark)as(q&s&M&Parent&Tail).
assert(In:List.In q(List.filter allocate(subs Yqj)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Parent)|exact M]).
rewrite(proj2 copy_shape)in In;destruct In as[<-|[]].
destruct(lreach_first _ _ _ _ Tail)as[(-> &_)|(k&v&Edge&Route)];[discriminate(proj1 Here)|].
inversion Edge;subst;destruct(lreach_seq _ _ _ _ _ Route)as[(-> &_)|[At|(w&_&At)]];[contradiction| |].
- destruct(YGb _ _ _ _ _ _ At)as(-> & ->);destruct Here as[_ ->];do 6 eexists;repeat split;eassumption.
- pose proof(lreach_plain _ _ _ _ _ _ At)as ->;discriminate(proj1 Here).
Qed.
Theorem Ydtm {F}(u caller t:state 64 F)cache roots protect p args pc ls rt ret:mapped u ->w2n cache<=w2n roots ->lreach Yqj u p caller ->YJ p(strlit "memcpy")args ->QJ.entry_call caller(strlit "memcpy")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) -> (forall q prior,lreach Yqj u q prior ->clock t<clock prior ->YBp cache roots protect prior) ->YBp cache roots protect t.
Proof.
intros M Order At Here Enter Run History.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mc.
destruct(Ydtl u caller p args At Here)as(s&a&als&art&val&mid&Parent&Alloc&Returns& -> & ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Parent))as Ms.
pose proof Alloc as(_&_&_&Time).
assert(Lt:clock t<clock s)by(pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in*;lia).
pose proof(History _ s Parent Lt)as Own.
destruct(YdG s _ _ a als art _ _ _ 0%nat _ _(proj1 Ms)Alloc ProofBatch0064.QamD.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 40))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(Yd8(set_locals als(dec_clock s))mid _ val(proj1 Ms)Narg Returns)as(hp&Ptr&Grow&Limit& -> &Mem&Glob).
set(bound:=set_var(strlit "enc")(ValWord hp)(set_locals(locals s)mid))in*.
destruct(YdG bound _ _ pc ls rt _ _ _ 0%nat _ _(proj1 Mc)Enter YdN7 eq_refl eq_refl)as(dst& -> &Ev&Dst).
change(FLOOKUP(locals s|+ (strlit "enc",ValWord hp))(strlit "enc")=Some(ValWord dst))in Ev;rewrite FLOOKUP_UPDATE in Ev;cbn in Ev;injection Ev as<-.
destruct(YdG bound _ _ _ ls rt _ _ _ 2%nat _ _(proj1 Mc)Enter YdN7 eq_refl eq_refl)as(count&_&_&Len).
destruct(evaluate_invariants _ _ _ _ Returns)as(D&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D2&_&Byte2&_).
apply(YdsZ s t cache roots protect Order Own ltac:(etransitivity;[exact D2|exact D])ltac:(etransitivity;[exact Byte2|exact Byte])).
intros top H Lim Bound;unfold Yn in H;change(Yn s hp)in Ptr;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
set(z:=set_locals ls(dec_clock bound))in*.
assert(Frontier:YZT top+32<dimword 64).
{ unfold YZT;assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Max:w2n Yy+32<dimword 64)by(vm_compute;reflexivity);lia. }
pose proof(YbHV z t top count ret Mc Dst Len ltac:(lia)Run)as Fits.
assert(Length:Ya z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Len).
pose proof(YYC z t top(w2n count)ret Dst Length ltac:(lia)ltac:(lia)Run)as Words.
pose proof(YOW z t _(proj1 Mc)Run)as Globals.
split.
- exists(Yac top(n2w 40));split.
+unfold Yn;rewrite Globals;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yac top(n2w 40))));rewrite Glob,FLOOKUP_UPDATE;reflexivity.
+split;[pose proof(Grow Lim);lia|exact Limit].
- intros w Above Below;rewrite Words by(left;lia);exact(f_equal(fun m=>m w)Mem).
Qed.
End Qaok.
Module Qaol.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import QalV Qana Qanb QalX QanY Qant QcU Qat Qac QY QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qanv Qanx Qanw Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoI Qaoe QaoH QxQ QAl QbP Qai Qan Qaoi Qaok Qan8 Qan4 Qak.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydtn f:=List.existsb(fun n=>bool_decide(f=n)) (List.map strlit["u256_to_be_min";"rlp_encode_bytes";"mpt_set";"mpt_root"]).
Local Lemma Ydto f:YdtU f=true ->YdsW f=true \/f=strlit "mpt_from_witness" \/f=strlit "encode_account" \/f=strlit "memcpy" \/Ydtn f=true.
Proof.
intros Check;pose proof Check as Family;unfold YdtU in Family;apply Bool.andb_true_iff in Family as[Family _].
unfold Ydgu in Family;apply existsb_exists in Family as(n&In&E);apply bool_decide_spec in E;subst f.
cbn[List.map]in In;repeat(destruct In as[<-|In];[vm_compute in Check|- *;intuition discriminate|]);contradiction.
Qed.
Theorem Ydtp {F}(start en u:state 64 F)cache roots ws lo hi:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->Yot start en ws lo hi ->hi<=w2n cache ->lreach replay en Yqj u ->w2n cache+88<=w2n roots ->forall p f args,Ydtn f=false ->YdtU f=true ->YJ p f args ->YdtV Yqj u(YBp cache roots(YHV cache))p f args.
Proof.
intros M B Constants P S En Layout Early Begin Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ En(Y8 _ _ _ _ Begin)))as Mu.
intros p f args Other Family Here;destruct(Ydto f Family)as[Reader|[Constructor|[Encode|[MemCopy|Writer]]]].
5:congruence.
4:{ subst f;intros s pc ls rt ret t Site Own Enter Run History.
exact(Ydtm u s t cache roots(YHV cache)p args pc ls rt ret Mu ltac:(lia)Site Here Enter Run History). }
3:{ subst f;intros s pc ls rt ret t Site Own Enter Run History.
exact(Ydti start en u s t cache roots(YHV cache)ws lo hi p args pc ls rt ret M En Layout Early ltac:(lia)Begin Site Here Enter Run History). }
2:{ subst f;intros s pc ls rt ret t Site Own Enter Run _.
pose proof(reached_trans _ _ _ _ _ _ En(Y8 _ _ _ _(Qany.YOU _ _ _ _ _ _ Begin Site)))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qan8.Ydo2 start s p args 0 M B P S Actual(N.le_0_l _)Here)as(hp&fp&sp&Ptr&Ord).
destruct Enter as(vs&_&Lookup&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qan8.witness_constructor_decl)Lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YdsZ s t cache roots(YHV cache)ltac:(lia)Own D Byte).
intros top Hp Cap Bound;unfold Yn in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
destruct(Ydno(set_locals ls(dec_clock s))t hp fp sp ret Ms Ptr Ord Run)as(Ht&Words).
split;[exact Ht|intros a Lo Hi;apply Words;[|exact Hi]].
destruct Layout as(Floor&_);change(w2n YG)with 2701132496 in Floor;lia. }
intros s pc ls rt ret t Site Own Enter Run _.
destruct Layout as(Floor&_&_&Nib&_).
apply(Ydsb start s t cache roots(YHV cache)p f args pc ls rt ret M B Constants P S ltac:(lia)ltac:(intros ptr Found;pose proof(Nib ptr Found);lia)ltac:(lia)Reader(reached_trans _ _ _ _ _ _ En(Y8 _ _ _ _(Qany.YOU _ _ _ _ _ _ Begin Site)))Here Own Enter Run).
Qed.
Theorem Ydtq {F}(start en u:state 64 F)cache roots ws lo hi:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->Yot start en ws lo hi ->hi<=w2n cache ->lreach replay en Yqj u ->w2n cache+88<=w2n roots -> (forall p f args,Ydtn f=true ->YJ p f args ->YdtV Yqj u(YBp cache roots(YHV cache))p f args) ->forall p f args,YdtU f=true ->YJ p f args ->YdtV Yqj u(YBp cache roots(YHV cache))p f args.
Proof.
intros M B Constants P S En Layout Early Begin Order Writers p f args Family Here.
destruct(Ydtn f)eqn:Kind;[exact(Writers p f args Kind Here)|exact(Ydtp start en u cache roots ws lo hi M B Constants P S En Layout Early Begin Order p f args Kind Family Here)].
Qed.
Theorem Ydtr {F}(start en caller:state 64 F)cache row bs ws lo hi q:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->YaT en cache row ->Yaw row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yo row) ->Yot start en ws lo hi ->hi<=w2n cache ->Ydrh en cache -> (forall u roots p f args,lreach replay en Yqj u ->Ya u(strlit "new_roots")roots ->Ydtn f=true ->YJ p f args ->YdtV Yqj u(YBp cache roots(YHV cache))p f args) ->q<>replay ->q<>YCu ->lreach replay en q caller ->exists roots,Ya caller(strlit "cache")cache/\Ya caller(strlit "new_roots")roots/\ w2n cache+88<=w2n roots/\YBp cache roots(YHV cache)caller.
Proof.
intros M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items Writers D1 D2 At.
destruct(Ydrg en caller cache row bs q(path_mapped _ _ _ _ M En)H Al Lim Row Size Bs Slot D1 D2 At)as(copied&u&roots&Copy&Root&C&R&Order&Mu&Init&Tail).
pose proof(Qany.YOU _ _ _ _ _ _ Copy Root)as Begin.
exists roots;split;[exact(Ydgg copied caller cache _ C(Qany.YOU _ _ _ _ _ _ Root Tail))|split;[exact(Ydrf u caller roots _ R Tail)|split;[exact Order|]]].
eapply(YdtW start en copied u cache roots(YHV cache)M B En Copy Root C R ltac:(lia)Init Items);[|exact Tail].
exact(Ydtq start en u cache roots ws lo hi M B Constants P S En Layout Early Begin Order(fun p f args Mark Here=>Writers u roots p f args Begin R Mark Here)).
Qed.
End Qaol.
Module Qaom.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qanz QalX SiteTracker QeS Qsq Q3O Qbe Qaq QJ Qaf Qac Qad QaS QQ QT QN QU QbX Qaa QMS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Definition Ydts off:exp 64:=Op asm.Add[Var Local(strlit "vbuf");Const(n2w off)].
Local Lemma Ydtt {F}(s:state 64 F)base off:Ya s(strlit "vbuf")base ->eval s(Ydts off)=Some(ValWord(base+n2w off)%w).
Proof.
intro Buffer;cbn[Ydts eval OPT_MMAP];rewrite Buffer.
change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Local Definition Ydtu:exp 64:=Op asm.Add[Var Local(strlit "vbuf");Const(n2w 8);Const(n2w 32)].
Local Lemma Ydtv {F}(s:state 64 F)base:Ya s(strlit "vbuf")base ->eval s Ydtu=Some(ValWord(base+n2w 40)%w).
Proof.
intro Buffer;cbn[Ydtu eval OPT_MMAP];rewrite Buffer.
change(Some(ValWord(base+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord(base+n2w 40)%w)).
rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Local Example replay_value_destinations: (forall args,In args(allcalls(strlit "u256_to_be_min")replay_body) ->exists v,args=[v;Ydts 8]) /\ (forall args,In args(allcalls(strlit "rlp_encode_bytes")replay_body) ->exists n,args=[Ydtu;Ydts 8;n]).
Proof.
assert(Scalar:allcalls(strlit "u256_to_be_min")replay_body=[[Var Local(strlit "v");Ydts 8]])by(vm_compute;reflexivity).
assert(String:allcalls(strlit "rlp_encode_bytes")replay_body=[[Ydtu;Ydts 8;Var Local(strlit "n")]])by(vm_compute;reflexivity).
split;intros args Present.
- rewrite Scalar in Present;destruct Present as[<-|[]];eexists;reflexivity.
- rewrite String in Present;destruct Present as[<-|[]];eexists;reflexivity.
Qed.
Theorem Ydtw {F}(en s t:state 64 F)ws hi p args body ls sh ret:mapped en ->YaJ(w2n ws)(globals en) ->lreach replay_body en p s ->YJ p(strlit "u256_to_be_min")args ->entry_call s(strlit "u256_to_be_min")args body ls sh ->Yrt en ws hi s ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->Yrt en ws hi t.
Proof.
intros Map Alloc At Here(values&Values&Lookup&_) (Heap&Keep)Run.
pose proof(YN _ _(proj1 Map)_ _(Y8 _ _ _ _ At))as Code.
destruct(proj1 replay_value_destinations args(Ygi _ _ _ _ _ _ At Here))as(value& ->).
assert(Mark:Ydri p=true).
{ unfold Ydri;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ydrn en s(w2n ws)p(proj1 Map)Alloc At Mark)as(base&Buffer&Low&Extent).
cbn[OPT_MMAP]in Values;rewrite(Ydtt s base 8 Buffer)in Values.
destruct(eval s value)as[val|]in Values;[injection Values as<-|discriminate Values].
assert(Decl:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)], (Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
set(dst:=(base+n2w 8)%w)in*.
assert(Destination:Ya(set_locals(FEMPTY|+ (strlit "a",val) |+ (strlit "out",ValWord dst))(dec_clock s))(strlit "out")dst).
{ unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fit:w2n dst=w2n base+8).
{ unfold dst;apply Yq;pose proof(w2n_lt Yy);lia. }
lazymatch type of Run with evaluate(_,?z)=_=>set(entry:=z)in*end.
destruct(YbEj entry t dst ret Code Destination ltac:(pose proof(w2n_lt Yy);lia)Run)as(length&Word&Bnd&Globals&Outside).
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
Theorem Ydtx {F}(en s t:state 64 F)ws hi p args body ls sh ret:mapped en ->YaJ(w2n ws)(globals en) ->lreach replay_body en p s ->YJ p(strlit "rlp_encode_bytes")args ->entry_call s(strlit "rlp_encode_bytes")args body ls sh ->Yrt en ws hi s ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->Yrt en ws hi t.
Proof.
intros Map Alloc At Here(values&Values&Lookup&_) (Heap&Keep)Run.
pose proof(path_mapped _ _ _ _ Map(Y8 _ _ _ _ At))as M.
destruct(proj2 replay_value_destinations args(Ygi _ _ _ _ _ _ At Here))as(n& ->).
assert(Mark:Ydri p=true).
{ unfold Ydri;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ydrn en s(w2n ws)p(proj1 Map)Alloc At Mark)as(base&Buffer&Low&Extent).
cbn[OPT_MMAP]in Values;rewrite(Ydtv s base Buffer),(Ydtt s base 8 Buffer)in Values.
destruct(eval s n)as[val|]in Values;[injection Values as<-|discriminate Values].
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)], (Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Decl in Lookup.
destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
apply andb_true_iff in Shape as(_&Tests);apply bool_decide_spec in Tests;cbn[List.map]in Tests.
destruct(YdKd _ _ _ _ Tests)as(a&as0&Eq&_&Tail);injection Eq as<- <-.
destruct(YdKd _ _ _ _ Tail)as(b&bs0&Eq' &_&Rest);injection Eq' as<- <-.
destruct(YdKd _ _ _ _ Rest)as(c&cs0&Eq'' &LengthShape&_);injection Eq'' as<- <-.
cbn[snd]in LengthShape;destruct(YfI val(eq_sym LengthShape))as(length& ->).
lazymatch type of Run with evaluate(_,?z)=_=>set(entry:=z)in*end.
set(dst:=(base+n2w 40)%w)in*.
assert(Destination:Ya entry(strlit "dst")dst).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Length:Ya entry(strlit "n")length).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Fit:w2n dst=w2n base+40).
{ unfold dst;apply Yq;pose proof(w2n_lt Yy);lia. }
assert(Room:w2n Yy+128<dimword 64)by(vm_compute;reflexivity).
destruct(YbHq entry t dst length ret M Destination Length ltac:(lia)Run)as(bytes&Positive&Width&Value&Globals&Outside).
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
End Qaom.
Module Qaon.
Import QeS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qab.
Import Parameters.
Import Qana Qanb QanY Qant Qat Qr8 Qac QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qanx Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaom Qamv Qsq Q3O Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydty f:=bool_decide(f=strlit "u256_to_be_min") ||bool_decide(f=strlit "rlp_encode_bytes").
Local Example Ydtz:FLOOKUP Yi(strlit "u256_to_be_min")=Some( [(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example Ydj6:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some( [(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ydu0 {F}(en s t:state 64 F)base p f args pc ls rt ret:mapped en ->lreach replay en p s ->Ydty f=true ->YJ p f args ->Ya s(strlit "vbuf")base ->w2n base+96<=w2n Yy ->QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M At Writer Here Buf Room Enter Run.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Ms.
assert(Width:w2n Yy+168<dimword 64)by(vm_compute;reflexivity).
unfold Ydty in Writer;apply orb_true_iff in Writer as[N|N];apply bool_decide_spec in N;subst f.
- destruct(proj1 Qaom.replay_value_destinations args(Ygi _ _ _ _ _ _ At Here))as(value& ->).
destruct(YdG s _ _ pc ls rt _ _ _ 1%nat _ _(proj1 Ms)Enter Ydtz eq_refl eq_refl)as(dst& -> &E&D).
rewrite(Qaom.Ydtt s base 8 Buf)in E;injection E as<-.
pose proof(Yq base 8 ltac:(lia))as Fit.
destruct(YbEj(set_locals ls(dec_clock s))t _ ret(proj1 Ms)D ltac:(lia)Run)as(n&Val&Range&Globals&Words).
split;[exact Globals|intros a Bound;apply Words;left;lia].
- destruct(proj2 Qaom.replay_value_destinations args(Ygi _ _ _ _ _ _ At Here))as(n& ->).
destruct(YdG s _ _ pc ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter Ydj6 eq_refl eq_refl)as(dst& -> &E&D).
rewrite(Qaom.Ydtv s base Buf)in E;injection E as<-.
destruct(YdG s _ _ _ ls rt _ _ _ 2%nat _ _(proj1 Ms)Enter Ydj6 eq_refl eq_refl)as(count&_&_&Len).
pose proof(Yq base 40 ltac:(lia))as Fit.
destruct(YbHq(set_locals ls(dec_clock s))t _ count ret Ms D Len ltac:(lia)Run)as(bytes&Pos&End&Val&Globals&Words).
split;[exact Globals|intros a Bound;apply Words;left;lia].
Qed.
End Qaon.
Module Qaoo.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qae Qab.
Import Parameters.
Import QcU QCK Qau Qat QJ SiteTracker.
Open Scope N_scope.
Import Qanv QaS Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoI QalL.
  Definition Ydu1 {F} primary secondary(protect:word 64->Prop)fence(s:state 64 F):Prop:=exists r peer,Yo r=primary/\Yo peer=secondary/\Yaw r=20/\Yaw peer=20/\ YaT s fence r/\YaT s fence peer/\Yau(YV peer)r/\ forall a,protect a ->Ydg2 fence r a/\Ydg2 fence peer a.
Definition YIk {F} primary secondary protect fence(s:state 64 F):=YaJ(w2n fence)(globals s) /\Ydu1 primary secondary protect fence s.
Lemma Ydu2 {F} primary secondary protect fence(s:state 64 F):Yn s fence ->YBp primary secondary protect s ->YIk primary secondary protect fence s.
Proof.
intros Hp(hp&a&b&H&L&Rest);unfold Yn in Hp,H;rewrite Hp in H;injection H as<-.
split;[exists fence;exact(conj Hp(conj(N.le_refl _)L))|exists a,b;exact Rest].
Qed.
Lemma Ydu3 {F} primary secondary protect fence(s:state 64 F):YIk primary secondary protect fence s ->YBp primary secondary protect s.
Proof.
intros((top&H&Grow&Limit) &a&b&A&B&X&Y&R&Q&Apart&P).
exists top,a,b;split;[exact H|split;[exact Limit|split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[exact(Ydg4 _ fence top _ R Grow)|split;[exact(Ydg4 _ fence top _ Q Grow)|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply Ydrc;eassumption.
Qed.
Lemma Ydu4 {F} primary secondary protect fence(s t:state 64 F):Ydu1 primary secondary protect fence s ->memaddrs t=memaddrs s ->be t=be s -> (forall r,YaT s fence r ->(Yo r=primary \/Yo r=secondary) ->forall b n a,YV r b n ->YD b n a ->memory t a=memory s a) ->Ydu1 primary secondary protect fence t.
Proof.
intros(a&b&A&B&X&Y&R&Q&Apart&P)D Byte Frame.
exists a,b;split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[|split;[|exact(conj Apart P)]]]]]].
- exact(Yfc s t fence a R D Byte(Frame a R(or_introl A))).
- exact(Yfc s t fence b Q D Byte(Frame b Q(or_intror B))).
Qed.
Lemma Ydu5 {F} primary secondary protect fence(s t:state 64 F):YIk primary secondary protect fence s ->YaJ(w2n fence)(globals t) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->YIk primary secondary protect fence t.
Proof.
intros(_&R)H D B Keep;split;[exact H|apply(Ydu4 _ _ _ _ s t R D B)].
intros row Rdy Eq base size addr Seg Cell;apply Keep;exact(proj2(YdsY s fence row base size addr(proj1 Rdy)Seg Cell)).
Qed.
Lemma Ydu6 {F} primary secondary protect fence(s t:state 64 F):Yj t=Yj s ->YIk primary secondary protect fence s ->YIk primary secondary protect fence t.
Proof.
intros E Own;apply(Ydu5 _ _ _ _ s t Own).
- rewrite(f_equal(@globals 64 F)E:globals t=globals s);exact(proj1 Own).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros a _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Qaoo.
Module Qaop.
Import SiteTracker Qad QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav Qdc Qce Qqp QbH Qe3 Qfd Qaq QaS QJ QN QT Qd7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Parameters.
Import Qan0 Qanh Qaoj Qang Qanz QeS Qvq Qa7u Qeu Qr8 Qac Qr7 QQ.
Local Abbreviation replay_body:=Yva.
Local Example pass_heap_checks:check_marks[]replay_body=true/\Yg8 replay_body=true/\ excludes_site Ynb Yno replay_body=true/\ List.forallb(YaD Ydqu writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydu7 {F}(en s:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->reached replay_body en p s ->Ydqu p=true ->YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct pass_heap_checks as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached replay_body en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Yom replay_body en floor Code NoReset Ydqu Table Marks Pure Alloc p s Site Observer).
Qed.
Theorem Ydu8 {F}(en caller t:state 64 F)(fence:word 64)p args pc ls rt ret:mapped en ->YaJ(w2n fence)(globals en) ->lreach Yva en p caller ->YJ p(strlit "memcpy")args ->QJ.entry_call caller(strlit "memcpy")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->globals t=globals caller/\forall a,w2n a+8<=w2n fence ->memory t a=memory caller a.
Proof.
intros M H At Here Enter Run.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mc.
assert(Mark:Ydrj p=true)by(unfold Ydrj,invokes_name;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(Placed:YQR caller(strlit "enc")40(w2n fence)).
{ apply(Ydqt Yva en(strlit "enc")40(w2n fence)Ydrj p caller(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity));[|exact At|exact Mark].
intros q s Site;destruct q;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(Ydu7 en s(w2n fence)_(proj1 M)H(Y8 _ _ _ _ Site)_);vm_compute;reflexivity. }
destruct Placed as(base&Buf&Low&Extent).
assert(Args:List.nth_error args 0=Some(Var Local(strlit "enc"))).
{ pose proof(Ygi _ _ _ _ _ _ At Here)as Seen.
let xs:=eval vm_compute in(allcalls(strlit "memcpy")Yva)in change(List.In args xs)in Seen.
destruct Seen as[<-|[]];reflexivity. }
destruct(YdG caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Mc)Enter YdN7 eq_refl Args)as(dst& -> &E&D).
change(Ya caller(strlit "enc")dst)in E;unfold Ya in E,Buf;rewrite Buf in E;injection E as<-.
pose proof(Ygi _ _ _ _ _ _ At Here)as Seen.
let xs:=eval vm_compute in(allcalls(strlit "memcpy")Yva)in change(List.In args xs)in Seen.
destruct Seen as[<-|[]].
destruct(YdG caller _ _ _ ls rt _ _ _ 2%nat _ _(proj1 Mc)Enter YdN7 eq_refl eq_refl)as(count&_&_&Len).
set(z:=set_locals ls(dec_clock caller))in*.
assert(Frontier:YZT base+32<dimword 64).
{ unfold YZT;assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Max:w2n Yy+32<dimword 64)by(vm_compute;reflexivity);lia. }
pose proof(YbHV z t base count ret Mc D Len ltac:(lia)Run)as Fits.
assert(Length:Ya z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Len).
pose proof(YYC z t base(w2n count)ret D Length ltac:(lia)ltac:(lia)Run)as Words.
split;[exact(YOW z t _(proj1 Mc)Run)|intros a Bound;apply Words;left;lia].
Qed.
End Qaop.
Module Qaoq.
Import QeS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qab.
Import Parameters.
Import Qana Qanb Qalc Qalb QanY Qant Qanu Qamo Qat Qac Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qanx Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaon Qan0 Qaoo Qaop.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydu9 f:=YdhA f||Ydty f||bool_decide(f=strlit "alloc")||bool_decide(f=strlit "memcpy")||bool_decide(f=strlit "mpt_set").
Local Example checked_storage_calls:normal_region_check(YdrY Ydu9)Ydu9 Yva=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YduA {F}(en u:state 64 F)cache roots protect buf:mapped en ->lreach replay en Yva u ->Ya u(strlit "vbuf")buf ->w2n buf+96<=w2n Yy ->YIk cache roots protect buf u -> (forall p args,YJ p(strlit "mpt_set")args ->YdrZ Yva u(YIk cache roots protect buf)p(strlit "mpt_set")args) ->forall q caller,lreach Yva u q caller ->YIk cache roots protect buf caller.
Proof.
intros M Loop Buf Room Init Trie.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Loop))as Mu.
apply(Ydra Yva u _ Ydu9 checked_storage_calls);[exact(Ydu6 _ _ _ _)| |exact Init].
intros p f args Family Here s pc ls rt ret t At Own Enter Run.
pose proof(Qany.YOU _ _ _ _ _ _ Loop At)as Route.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Route))as Ms.
destruct(YdhA f)eqn:Read.
{ destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup;apply(Ydu6 _ _ _ _ s t); [exact(ProofBatch0064.Qalc.YdhD f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Run)|exact Own]. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(Ydty f)eqn:Encoder.
{ assert(HereBuf:Ya s(strlit "vbuf")buf).
{ unfold Ya;rewrite(YjI(strlit "vbuf")Yva u p s(proj1(proj2(proj2 ProofBatch0064.Qan0.pass_checked)))At);exact Buf. }
destruct(Ydu0 en s t buf p f args pc ls rt ret M Route Encoder Here HereBuf Room Enter Run)as(G&Old).
apply(Ydu5 _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old]. }
unfold Ydu9 in Family;rewrite Read,Encoder in Family;cbn in Family.
repeat rewrite orb_true_iff in Family.
destruct Family as[[A|C]|T];apply bool_decide_spec in A||apply bool_decide_spec in C||apply bool_decide_spec in T;subst f.
- destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup.
destruct(proj1 Own)as(hp&H&Bound&Lim).
destruct(Ydh7 s t(strlit "alloc")vs pc ls rt hp ret ltac:(vm_compute;reflexivity)Ms H Lim Lookup Run)as((top&Ptr&Grow&Limit) &Words).
apply(Ydu5 _ _ _ _ s t Own);[exists top;split;[exact Ptr|split;lia]|exact D|exact Byte|intros a Fit;apply Words;lia].
- destruct(Ydu8 u s t buf p args pc ls rt ret Mu(proj1 Init)At Here Enter Run)as(G&Old).
apply(Ydu5 _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old].
- exact(Trie p args Here s pc ls rt ret t At Own Enter Run).
Qed.
End Qaoq.
Module Qaor.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qab.
Import Parameters.
Import Qat QG QJ SiteTracker Qca.
Open Scope N_scope.
Import Qanw.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan0 Qan2 QamF Qe0 Qanz.
Local Definition YduB(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "vbuf") &&bool_decide(f=strlit "alloc")|_=>false end.
Local Example YduC:inside_mark YduB Ydri Yqj=true/\ List.filter YduB(subs Yqj)=[Ydnk] /\ List.filter Ydri(subs ProofBatch0064.Qan2.Ydnh)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YduD {F}(en caller:state 64 F)p:lreach Yqj en p caller ->Ydri p=true ->exists s a als art val t,lreach Yqj en Ydnk s/\QJ.entry_call s(strlit "alloc")[Const(n2w 96)]a als art/\ evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) /\ let loop_start:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals s)t))in lreach Yqj en Yva loop_start/\lreach Yva loop_start p caller.
Proof.
intros Site Target.
destruct(Y5H YduB Ydri Yqj en caller p(proj1 YduC)Site Target)as(q&s&Mark&At&Path).
assert(Seen:List.In q(List.filter YduB(subs Yqj)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 YduC))in Seen;destruct Seen as[<-|[]].
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q&v&Edge&From)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Pass;inversion Edge;subst.
do 6 eexists;split;[exact At|split;[eassumption|split;[eassumption|]]].
destruct(lreach_first _ _ _ _ From)as[(-> &_)|(q&st&E&Rest)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ Pass E)as Pair;inversion E;subst.
match goal with Eq:eval _(Const _) =Some _|- _=>cbn[eval]in Eq;injection Eq as<- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Inside|(v&Done&Wrong)]];[discriminate Target| |].
- split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|exact Inside].
- assert(Absent:List.In p(List.filter Ydri(subs ProofBatch0064.Qan2.Ydnh)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Wrong)|exact Target]).
rewrite(proj2(proj2 YduC))in Absent;contradiction.
Qed.
End Qaor.
Module Qaos.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qaf Qab.
Import Parameters.
Import Qana Qanb QanY Qant Qanu Qat Qr8 QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qanv Qanx Qanw Qany QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaon Qaoo Qaoq Qan0 Qan2 Qaor QamD QaI Qanz QeS.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem YduE {F}(en u caller t:state 64 F)cache roots protect p f args pc ls rt ret:mapped en ->lreach replay en Yqj u ->lreach Yqj u p caller ->Ydty f=true ->YJ p f args ->QJ.entry_call caller f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) -> (forall q prior,lreach Yqj u q prior ->clock t<clock prior ->YBp cache roots protect prior) -> (forall fence q args,YJ q(strlit "mpt_set")args ->YdrZ Yqj u(YIk cache roots protect fence)q(strlit "mpt_set")args) ->YBp cache roots protect t.
Proof.
intros M Begin At Encoder Here Enter Run History Trie.
pose proof(Qany.YOU _ _ _ _ _ _ Begin At)as Route.
assert(Mark:Ydri p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact Encoder. }
destruct(YduD u caller p At Mark)as(s&a&als&art&val&mid&Parent&Alloc&Returns&Visit&Tail).
pose proof(YN _ _(proj1 M)_ _(Y8 _ _ _ _(Qany.YOU _ _ _ _ _ _ Begin Parent)))as Cs.
pose proof Alloc as(_&_&_&Nz).
assert(Lt:clock t<clock s).
{ pose proof(Yas _ _ _ _(Y8 _ _ _ _ Tail));pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in*;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(YdG s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.QamD.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(Yd8(set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp&Ptr&Grow&Limit& -> &Mem&Glob).
change(Yn s hp)in Ptr.
set(beg:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")(ValWord hp)(set_locals(locals s)mid)))in*.
pose proof(Ydu2 cache roots protect hp s Ptr Own)as Before.
destruct(proj1 Before)as(old&H&_&Lim);unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
pose proof(Grow Lim)as Room;change(w2n(n2w 96:word 64))with 96 in Room.
assert(Hp:YaJ(w2n hp)(globals beg)).
{ exists(Yac hp(n2w 96));split;[change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 96))));rewrite Glob,FLOOKUP_UPDATE;reflexivity|split;lia]. }
destruct(evaluate_invariants _ _ _ _ Returns)as(D&_&Byte&_).
assert(Init:YIk cache roots protect hp beg)by(exact(Ydu5 _ _ _ _ s beg Before Hp D Byte(fun w _=>f_equal(fun m=>m w)Mem))).
assert(Buf:Ya beg(strlit "vbuf")hp)by(unfold beg,Ya;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Tables:YIk cache roots protect hp caller).
{ eapply(YduA en beg cache roots protect hp M(Qany.YOU _ _ _ _ _ _ Begin Visit)Buf ltac:(lia)Init);[|exact Tail].
intros q as0 Call st b ls0 rt0 r z Path Current In Exec;exact(Trie hp q as0 Call st b ls0 rt0 r z(Qany.YOU _ _ _ _ _ _ Visit Path)Current In Exec). }
assert(Local:Ya caller(strlit "vbuf")hp)by(unfold Ya;rewrite(YjI(strlit "vbuf")Yva beg p caller(proj1(proj2(proj2 ProofBatch0064.Qan0.pass_checked)))Tail);exact Buf).
destruct(Ydu0 en caller t hp p f args pc ls rt ret M Route Encoder Here Local ltac:(lia)Enter Run)as(G&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D2&_&B2&_).
apply(Ydu3 _ _ _ hp).
apply(Ydu5 _ _ _ _ caller t Tables);[rewrite G;exact(proj1 Tables)|exact D2|exact B2|exact W].
Qed.
End Qaos.
Module Qaot.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import QalV Qana Qanb QanY Qant Qanu QcU Qat Qac QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qanv Qanx Qanw Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaoe QxQ QAl QbP Qai Qan8.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaol Qaos Qaoo Qaon.
Theorem YduF {F}(en:state 64 F)cache:mapped en -> (forall u roots p f args,lreach replay en Yqj u ->Ya u(strlit "new_roots")roots -> (f=strlit "mpt_set" \/f=strlit "mpt_root") ->YJ p f args ->forall fence,YdrZ Yqj u(YIk cache roots(YHV cache)fence)p f args) ->forall u roots p f args,lreach replay en Yqj u ->Ya u(strlit "new_roots")roots ->Ydtn f=true ->YJ p f args ->YdtV Yqj u(YBp cache roots(YHV cache))p f args.
Proof.
intros M Trie.
intros u roots p f args Begin R Family Here s pc ls rt ret t At Own Enter Run History.
assert(Cases:Ydty f=true \/f=strlit "mpt_set" \/f=strlit "mpt_root").
{ unfold Ydtn in Family;apply existsb_exists in Family as(n&In&E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
repeat(destruct In as[<-|In];[vm_compute;tauto|]);contradiction. }
destruct Cases as[Encoder|Writer].
- apply(YduE en u s t cache roots(YHV cache)p f args pc ls rt ret M Begin At Encoder Here Enter Run History).
intros fence site operands Call;exact(Trie u roots site _ operands Begin R(or_introl eq_refl)Call fence).
- pose proof Own as(hp&a&b&Ptr&Rest).
apply(Ydu3 _ _ _ hp).
exact(Trie u roots p f args Begin R Writer Here hp s pc ls rt ret t At(Ydu2 _ _ _ hp s Ptr Own)Enter Run).
Qed.
Theorem YduG {F}(start en caller:state 64 F)cache row bs ws lo hi q:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->YaT en cache row ->Yaw row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yan en bs 72(Yo row) ->Yot start en ws lo hi ->hi<=w2n cache ->Ydrh en cache -> (forall u roots p f args,lreach replay en Yqj u ->Ya u(strlit "new_roots")roots -> (f=strlit "mpt_set" \/f=strlit "mpt_root") ->YJ p f args ->forall fence,YdrZ Yqj u(YIk cache roots(YHV cache)fence)p f args) ->q<>replay ->q<>YCu ->lreach replay en q caller ->exists roots,Ya caller(strlit "cache")cache/\Ya caller(strlit "new_roots")roots/\ w2n cache+88<=w2n roots/\YBp cache roots(YHV cache)caller.
Proof.
intros M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items Trie.
apply(Ydtr start en caller cache row bs ws lo hi q M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items).
exact(YduF en cache(path_mapped _ _ _ _ M En)Trie).
Qed.
End Qaot.
Module Qaou.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QQ Qac Qf2 Qai QdF Qaq QJ QaS Qfz QxQ Qaoh Qalb Qan8 Qaoj Qalc QalX QaoG Qaom QaoH QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Definition YduH(f:funname):bool:=List.existsb(fun name=>bool_decide(f=name))(List.map strlit["htab_set";"mpt_set";"mpt_root"]).
Definition YduI {F}(en:state 64 F)ws hi:Prop:=forall p f args,YduH f=true ->YJ p f args ->Yhc replay_body en(Yrt en ws hi)p f args.
Local Lemma YduJ f:Ydgu f=true ->YdhA f=true \/Ydh4 f=true \/f=strlit "mpt_from_witness" \/f=strlit "u256_to_be_min" \/f=strlit "rlp_encode_bytes" \/f=strlit "memcpy" \/f=strlit "encode_account" \/YdsW f=true \/YduH f=true.
Proof.
unfold Ydgu;intro Family.
apply existsb_exists in Family as(name&Seen&Equal);apply bool_decide_spec in Equal;subst f.
cbn[List.map]in Seen.
repeat(destruct Seen as[<-|Seen];[vm_compute;tauto|]);contradiction.
Qed.
Local Example replay_registry_encoders_quiet:YeU(strlit "u256_to_be_min")=true/\YeU(strlit "rlp_encode_bytes")=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YduK {F}(start en fin:state 64 F)ws lo hi upper lower outcome p f args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start replay_body en ->evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->Yot start en ws lo hi ->hi<=w2n upper ->YaJ(w2n upper)(globals en) ->optional_account_frame replay_body en(Yrt en upper hi) ->Ydgu f=true ->YJ p f args -> (YduH f=true ->Yhc replay_body en(Yrt en upper hi)p f args) ->Yhc replay_body en(Yrt en upper hi)p f args.
Proof.
intros Map Base Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc Optional Family Here Writers.
pose proof(path_mapped _ _ _ _ Map Scope)as EntryMap.
destruct(YduJ f Family)as[Reader|[Allocator|[Constructor|[Scalar|[Rlp|[Copy|[Account|[WitnessReader|Writer]]]]]]]].
- apply Ytz;exact(YdhF en upper hi p f args(proj1 EntryMap)Reader).
- apply Ytz;exact(Ydh9 en upper hi p f args EntryMap Allocator).
- subst f;apply Ytz.
exact(Ydo3 start en fin upper hi lower outcome p args Map Base Standalone Saved Scope Whole Low Hi Here).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
destruct(YcD s t(strlit "u256_to_be_min")args body ls rt r(Ydb _ _ _ _(proj1 EntryMap)At)(proj1 replay_registry_encoders_quiet)Enter Run Flow)as(ret& ->).
exact(Ydtw en s t upper hi p args body ls rt ret EntryMap Alloc At Here Enter Own Run).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
destruct(YcD s t(strlit "rlp_encode_bytes")args body ls rt r(Ydb _ _ _ _(proj1 EntryMap)At)(proj2 replay_registry_encoders_quiet)Enter Run Flow)as(ret& ->).
exact(Ydtx en s t upper hi p args body ls rt ret EntryMap Alloc At Here Enter Own Run).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
exact(Ydtk en s t upper hi p args body ls rt r EntryMap Alloc At Here Enter Own Run Flow).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
exact(Ydtg start en s t ws lo hi upper p args body ls rt r Map Scope Layout Ceiling Alloc At Here Enter Own Run Flow).
- exact(YdsX en upper hi p f args(proj1 EntryMap)WitnessReader Here Optional).
- exact(Writers Writer).
Qed.
Theorem YduL {F}(start en fin:state 64 F)ws lo hi upper lower outcome:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start replay_body en ->evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->Yot start en ws lo hi ->hi<=w2n upper ->YaJ(w2n upper)(globals en) ->optional_account_frame replay_body en(Yrt en upper hi) ->YduI en upper hi ->Ydgw en upper hi.
Proof.
intros M B P S At Run Low Hi Layout Ceiling Alloc Opt Writers p f args Family Here.
exact(YduK start en fin ws lo hi upper lower outcome p f args M B P S At Run Low Hi Layout Ceiling Alloc Opt Family Here(fun Writer=>Writers p f args Writer Here)).
Qed.
Theorem YduM {F}(start en fin:state 64 F)ws lo hi lower outcome:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start replay_body en ->evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->Yot start en ws lo hi ->hi<=w2n ws ->YaJ(w2n ws)(globals en) ->optional_account_frame replay_body en(Yrt en ws hi) ->YduI en ws hi ->Ydgw en ws hi.
Proof. exact(YduL start en fin ws lo hi ws lower outcome). Qed.
End Qaou.
Module Qaov.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QcK Qjy QAl QbP QQ Qai QJ QaS QxQ Qann Qalb QaoG Qanp Qaou QalX QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Abbreviation leaf_body:=(Yh guestFn_ws_account_leaf).
Import Qanq.
Theorem YduN {F}(start en final:state 64 F)ws lo hi lower outcome:mapped start ->base_addr start=n2w sourceBase -> (forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start replay_body en ->evaluate(replay_body,en)=(outcome,final) ->lower<=clock final ->Yot start en ws lo hi ->hi<=w2n ws ->YaJ(w2n ws)(globals en) ->optional_account_frame replay_body en(Yrt en ws hi).
Proof.
intros M B Constants P S At Run Low(Sponge&_&_&Nibble&_)Hi Alloc.
exact(YdrV false start en final ws hi lower outcome M B Constants P S At Run Low Sponge Nibble Hi Alloc).
Qed.
Theorem YduO {F}(start en final:state 64 F)ws lo hi lower outcome:mapped start ->base_addr start=n2w sourceBase -> (forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start replay_body en ->evaluate(replay_body,en)=(outcome,final) ->lower<=clock final ->88<=hi ->Yot start en ws lo hi ->hi<=w2n ws ->YaJ(w2n ws)(globals en) ->YduI en ws hi ->Ydgw en ws hi.
Proof.
intros Map Base Constants Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc Writers.
exact(YduM start en final ws lo hi lower outcome Map Base Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc(YduN start en final ws lo hi lower outcome Map Base Constants Standalone Saved Scope Whole Low Layout Ceiling Alloc)Writers).
Qed.
End Qaov.
Module Qaow.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QQ Qai QJ Qdx QxQ QanF QalX QN SiteTracker QG Qae Qad QanI.
Open Scope N_scope.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Opaque evaluate Yi.
Import Qan.
Import panProps.
Import SourceSemantics.
Import QanL Qaov Qaou QAl QbP QaS.
Definition YduP {F}(start:state 64 F):Prop:=forall en,reached QG.entry_call start replay_body en ->exists ws hp lo hi,w2n YG<=lo/\w2n YG+16<=hi/\ Yn en hp/\w2n hp<=w2n Yy/\w2n ws+8<=w2n hp/\hi<=w2n ws/\ FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\ Yot start en ws lo hi/\YduI en ws hi.
Theorem YduQ {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YduP start ->YdoR start.
Proof.
intros M B Constants Pr Sv Registry.
intros en At;destruct(Registry en At)as(ws&hp&lo&hi&Floor&Room&Heap&Limit&Fit&Hi&Ws&Layout&Frames).
exists ws,hp,lo,hi;split;[exact Floor|split;[lia|split;[exact Heap|split;[exact Limit|split;[exact Fit|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]].
destruct(evaluate(replay_body,en))as[res fin]eqn:Run.
assert(Small:88<=hi)by(change(w2n YG)with 2701132496 in Room;lia).
assert(Alloc:YaJ(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
exact(YduO start en fin ws lo hi 0 res M B Constants Pr Sv At Run(N.le_0_l _)Small Layout Hi Alloc Frames).
Qed.
End Qaow.
Module Qaox.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import Qana Qanb QalX QanY Qant Qanu QcU Qat QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qanx Qanw Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaot Qaof Qaoo Qaou QxQ QbP QAl Qai Qan Qfz Qaoe.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YduR f:=f=strlit "mpt_set" \/f=strlit "mpt_root".
Definition YduS {F}(en:state 64 F)cache:Prop:=forall u roots p f args,lreach replay en Yqj u ->Ya u(strlit "new_roots")roots ->YduR f ->YJ p f args ->forall fence,YdrZ Yqj u(YIk cache roots(YHV cache)fence)p f args.
Definition YduT {F}(en:state 64 F)cache:Prop:=exists bs row,YaT en cache row/\Yaw row=20/\FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\ Yan en bs 72(Yo row) /\Ydrh en cache.
Theorem YduU {F}(start en:state 64 F)ws cache lo hi:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->hi<=w2n ws ->w2n ws<=w2n cache ->Yot start en ws lo hi ->YduT en cache ->YduS en cache -> (forall p f args,YduR f ->YJ p f args ->Yhc replay en(Yrt en ws hi)p f args) ->YduI en ws hi.
Proof.
intros M B Constants P S En H Al Lim Hi Older Layout(bs&row&Row&Size&Bs&Slot&Items)Tables Trie.
assert(Setters:YdtY en cache).
{ intros p caller args At Here;eapply(YduG start en caller cache row bs ws lo hi p M B Constants P S En H Al Lim Row Size Bs Slot Layout ltac:(lia)Items Tables);[| |exact At];intros ->;discriminate(proj1 Here). }
intros p f args Family Here.
unfold YduH in Family;apply existsb_exists in Family as(n&In&E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
destruct In as[<-|[<-|[<-|[]]]];[|apply Trie;[left;reflexivity|exact Here]|apply Trie;[right;reflexivity|exact Here]].
pose proof(proj1 Layout)as Floor;change(w2n YG)with 2701132496 in Floor.
exact(Ydtb start en cache ws hi M B En ltac:(lia)ltac:(lia)Older Items Setters p args Here).
Qed.
End Qaox.
Module Qaoy.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import Qana Qanb QanY Qant Qat Qr8 Qaq QJ SiteTracker Qca.
Open Scope N_scope.
Import Qanx Qanw Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao0 QamF Qe0 QeS Qan1 QQ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation mark:=Qao0.Ydrq.
Local Definition YduV(p:prog 64):=match p with|Call _ f[Var Local k;Var Local arg] |DecCall _ _ f[Var Local k;Var Local arg]_=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "mpt") &&bool_decide(arg=strlit "root")|_=>false end.
Definition YduW:=Eval vm_compute in List.hd Skip(List.filter mark(subs replay)).
Local Definition following:=match YduW with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Definition call_root:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")].
Local Example allocation_scan:inside_mark mark YduV replay=true/\List.filter mark(subs replay)=[YduW] /\allcalls(strlit "mpt_root")following=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YduX {F}(origin:prog 64)(en caller:state 64 F)p:inside_mark mark YduV origin=true ->List.filter mark(subs origin)=[YduW] ->mapped en ->lreach origin en p caller ->YJ p(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")] ->exists before upper,lreach origin en YduW before/\clock caller<clock before/\Yn before upper/\ Ya caller(strlit "root")upper/\Yn caller(Yac upper(n2w 32)) /\ memory caller=memory before/\memaddrs caller=memaddrs before/\be caller=be before/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals caller)k=FLOOKUP(globals before)k) /\ (w2n upper<=w2n Yy ->w2n upper+32<=w2n(Yac upper(n2w 32))) /\w2n(Yac upper(n2w 32))<=w2n Yy.
Proof.
intros Check Marks M At Here.
assert(Mark:YduV p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(Y5H mark YduV origin en caller p Check At Mark)as(q&before&Is&Visit&Path).
assert(In:List.In q(List.filter mark(subs origin)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq call_root following))before p caller)in Path.
destruct(YmD _ _ _ _ _ _ _ _ Path)as[(-> &_)|(pc&al&ar&value&last&Allocation&Run&_&Tail)];[discriminate(proj1 Here)|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> &_)|[Direct|(mid&_&After)]];[contradiction Here| |].
2:{ pose proof(Ygi _ _ _ _ _ _ After Here)as Bad;rewrite(proj2(proj2 allocation_scan))in Bad;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(-> & ->)|(q&u&E&_)];[|inversion E].
pose proof(Ydb _ _ _ _(proj1 M)Visit)as Code.
destruct(YdG before _ _ pc al ar _ _ _ 0%nat _ _ Code Allocation ProofBatch0064.Qan1.alloc_decl eq_refl eq_refl)as(bytes& -> &Eq&Narg).
change(Some(ValWord(n2w 32))=Some(ValWord bytes))in Eq;injection Eq as<-.
destruct(Yd8(set_locals al(dec_clock before))last _ value Code Narg Run)as(upper&Hp&Grow&Lim& -> &Mem&G).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Earlier:clock last<clock before).
{ destruct Allocation as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_locals dec_clock set_clock]in*;lia. }
exists before,upper;split;[exact Visit|split;[exact Earlier|split;[exact Hp|split;[reflexivity|split;[|split;[exact Mem|split;[exact D|split;[exact Byte|split;[|exact(conj Grow Lim)]]]]]]]]].
- unfold Yn;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(Yac upper(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intros k Diff;change(FLOOKUP(globals last)k=FLOOKUP(globals before)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.
Theorem YduY {F}(en caller:state 64 F)p:mapped en ->lreach Yqj en p caller ->YJ p(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")] ->exists before upper,lreach Yqj en YduW before/\clock caller<clock before/\Yn before upper/\ Ya caller(strlit "root")upper/\Yn caller(Yac upper(n2w 32)) /\ memory caller=memory before/\memaddrs caller=memaddrs before/\be caller=be before/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals caller)k=FLOOKUP(globals before)k) /\ (w2n upper<=w2n Yy ->w2n upper+32<=w2n(Yac upper(n2w 32))) /\w2n(Yac upper(n2w 32))<=w2n Yy.
Proof. exact(YduX Yqj en caller p eq_refl eq_refl). Qed.
End Qaoy.
Module Qaoz.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa9 QaJ QZ Qat QaoI Qau.
Open Scope N_scope.
Lemma YduZ {F}(s t:state 64 F)hp top r old:Ybl s hp r ->Ybl t top old -> (forall off,off=48 \/off=80 ->memory s(Yo r+n2w off)%w=memory t(Yo old+n2w off)%w) ->Yo r=Yo old ->w2n(array_order(table_arrays_at r))+(Yde(table_arrays_at r)+1)*8<=w2n top.
Proof.
intros(_&_&_&_&_&_&_&Bound&p&next&live&slots&Lay&Header&_) (_&_&_&_&_&_&_&OldBound&p' &next' &live' &slots' &OldLay&OldHeader&_)Mem Same.
pose proof(proj2(Header 80 _ ltac:(right;right;left;reflexivity)))as Cap.
pose proof(proj2(OldHeader 80 _ ltac:(right;right;left;reflexivity)))as OldCap.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Lay))))))))))as End.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 OldLay))))))))))as OldEnd.
destruct End as(_&Cur);destruct OldEnd as(_&Prior).
unfold Yl in Cap,OldCap,Cur,Prior;rewrite(Mem 48(or_introl eq_refl)),Prior in Cur;injection Cur as Ord.
rewrite(Mem 80(or_intror eq_refl)),OldCap in Cap;injection Cap as Eq.
rewrite !N.mod_small in Eq by(pose proof(w2n_lt hp);pose proof(w2n_lt top);lia).
rewrite<-Eq;rewrite<-Ord;exact OldBound.
Qed.
Lemma Ydua {F}(s t:state 64 F)hp top r old:Ybl s hp r ->Ybl t top old ->memory s=memory t ->Yo r=Yo old ->w2n(array_order(table_arrays_at r))+(Yde(table_arrays_at r)+1)*8<=w2n top.
Proof.
intros R Old Mem Addr;apply(YduZ s t hp top r old R Old);[intros;now rewrite Mem,Addr|exact Addr].
Qed.
Theorem Ydub {F}(s t:state 64 F)hp top r old:Ybl s hp r ->Ybl t top old -> (forall off,off=48 \/off=80 ->memory s(Yo r+n2w off)%w=memory t(Yo old+n2w off)%w) ->Yo r=Yo old ->Ybl s top r.
Proof.
intros R Old Words Same;pose proof(YduZ s t hp top r old R Old Words Same)as Bound.
destruct R as(Base&Width&Stride&Half&Ak&An&Ao&End&Rows);repeat first[assumption|split].
Qed.
Theorem Yduc {F}(s t:state 64 F)hp top r old b n a:Ybl s hp r ->Ybl t top old ->memory s=memory t ->Yo r=Yo old ->YV r b n ->YD b n a ->w2n a+8<=w2n top.
Proof.
intros Row Old Mem Same Seg Cell. pose proof(Ydua s t hp top r old Row Old Mem Same)as Bound.
destruct Row as(Base&Width&Stride&Half&Ak&An&Ao&End&Rows).
assert(Ready:Ybl s top r)by(repeat first[assumption|split]).
exact(proj2(YdsY s top r b n a Ready Seg Cell)).
Qed.
End Qaoz.
Module Qap0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qae Qa9 QaJ Qat QaoI Qau.
Open Scope N_scope.
Import Qaoz Qanv.
Lemma Ydud {F}(s t:state 64 F)cache roots protect dst hp row b n a:YBp cache roots protect s ->Yn s dst ->memory t=memory s ->Ybl t hp row ->(Yo row=cache \/Yo row=roots) ->YV row b n ->YD b n a ->w2n a+8<=w2n dst.
Proof.
intros(top&primary&secondary&H&_&Prim&Sec&_&_&P&S&_)Hp Mem Row[Addr|Addr]Seg Cell;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
- exact(Yduc t s hp dst row primary b n a Row(proj1 P)Mem(eq_trans Addr(eq_sym Prim))Seg Cell).
- exact(Yduc t s hp dst row secondary b n a Row(proj1 S)Mem(eq_trans Addr(eq_sym Sec))Seg Cell).
Qed.
Lemma Ydue {F}(s:state 64 F)cache roots(dst:word 64)hp row b n a:w2n dst+32<=w2n cache ->w2n cache<=w2n roots ->Ybl s hp row -> (Yo row=cache \/Yo row=roots) ->YV row b n ->YD b n a ->w2n dst+32<=w2n a.
Proof.
intros Out Ord Row Addr Seg Cell;destruct(YdsY s hp row b n a Row Seg Cell)as(Low&_).
destruct Addr as[E|E];rewrite E in Low;lia.
Qed.
End Qap0.
Module Qap1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import Qana Qanb QanY Qant Qau Qat QaJ Qr8 Qac QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qanv Qanx Qanw Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao0 Qe0 QeS Qan1 QQ Qaoy Qap0 Qanv Qanw Qa9.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Example replay_digest_decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yduf {F}(en gate caller:state 64 F)cache roots external protect cut p args body ls rt:mapped en ->Ya en(strlit "out")external ->w2n external+32<=w2n cache ->w2n cache<=w2n roots ->lreach replay en Yqj gate ->lreach Yqj gate p caller ->YJ p(strlit "mpt_root")args ->QJ.entry_call caller(strlit "mpt_root")args body ls rt ->cut<=clock caller -> (forall q prior,lreach Yqj gate q prior ->cut<clock prior ->YBp cache roots protect prior) ->exists dst,body=Yh guestFn_mpt_root/\Ya(set_locals ls(dec_clock caller))(strlit "out")dst/\ w2n dst+32<=dimword 64/\ forall fence row b n a,Ybl caller fence row ->(Yo row=cache \/Yo row=roots) ->YV row b n ->YD b n a ->w2n a+8<=w2n dst \/w2n dst+32<=w2n a.
Proof.
intros M External ExtGap Order Begin At Here Enter Cut History.
pose proof(Qany.YOU _ _ _ _ _ _ Begin At)as Full.
pose proof(Ydb _ _ _ _(proj1 M)Full)as Code.
pose proof(Ygi _ _ _ _ _ _ Full Here)as Shape.
change(In args[[Var Local(strlit "mpt");Var Local(strlit "root")];[Var Local(strlit "state_mpt");Var Local(strlit "out")]])in Shape.
destruct Shape as[<-|[<-|[]]].
- destruct(YduY gate caller p(path_mapped _ _ _ _ M(Y8 _ _ _ _ Begin))At Here)as(before&upper&Path&Time&H&Out&Hp&Mem&D&Byte&Globals&Grow&Limit).
pose proof(History _ _ Path ltac:(lia))as Tables.
pose proof Tables as(top&r&peer&Old&Cap&_);unfold Yn in H,Old;rewrite H in Old;injection Old as<-.
destruct(YdG caller _ _ body ls rt _ _ _ 1%nat _ _ Code Enter replay_digest_decl eq_refl eq_refl)as(w& -> &Eval&Word);change(Ya caller(strlit "root")w)in Eval;unfold Ya in Eval,Out;rewrite Out in Eval;injection Eval as<-.
exists upper;split;[reflexivity|split;[exact Word|split;[specialize(Grow Cap);pose proof(w2n_lt(Yac upper(n2w 32)));lia|]]].
intros fence row b n a Row Addr Seg Cell;left;exact(Ydud before caller cache roots protect upper fence row b n a Tables H Mem Row Addr Seg Cell).
- assert(Out:Ya caller(strlit "out")external).
{ unfold Ya;rewrite(YjI(strlit "out")replay en p caller ltac:(vm_compute;reflexivity)Full);exact External. }
destruct(YdG caller _ _ body ls rt _ _ _ 1%nat _ _ Code Enter replay_digest_decl eq_refl eq_refl)as(w& -> &Eval&Word);change(Ya caller(strlit "out")w)in Eval;unfold Ya in Eval,Out;rewrite Out in Eval;injection Eval as<-.
exists external;split;[reflexivity|split;[exact Word|split;[pose proof(w2n_lt cache);lia|]]].
intros fence row b n a Row Addr Seg Cell;right;exact(Ydue caller cache roots external fence row b n a ExtGap Order Row Addr Seg Cell).
Qed.
End Qap1.
Module Qap2.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat.
Open Scope N_scope.
Import Qap1 QT SiteTracker Qaq Qaoe Qanw Qanx QJ Qa9.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qanx Qany QalV QeS Qanw.
Local Example no_table_constructor:allcalls(strlit "htab_copy")Yqj=[] /\allcalls(strlit "htab_new")Yqj=[].
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ydug {F}(gate prior:state 64 F)q:lreach Yqj gate q prior ->q<>replay/\q<>YCu.
Proof.
intros P;split;intros ->.
- pose proof(Ygi _ _ _ _ _ _ P(conj eq_refl eq_refl:YJ replay(strlit "htab_copy")_))as Bad.
rewrite(proj1 no_table_constructor)in Bad;exact Bad.
- pose proof(Ygi _ _ _ _ _ _ P(conj eq_refl eq_refl:YJ YCu(strlit "htab_new")_))as Bad.
rewrite(proj2 no_table_constructor)in Bad;exact Bad.
Qed.
Import Qanx.
End Qap2.
Module Qap3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ Qad QN QT Qae Qab.
Import Parameters.
Import QalV Qana Qanb Qalb QalX QanY Qant Qat QG QJ SiteTracker.
Open Scope N_scope.
Import Qanx Qanw Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoZ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Lemma Yduh {F}(en caller last:state 64 F)upper hi k sh f args tail:mapped en ->reached replay en(DecCall k sh f args tail)caller ->Ydh4 f=true ->lchild(DecCall k sh f args tail)caller tail last ->Yrt en upper hi caller ->Yrt en upper hi last.
Proof.
intros M At Name Edge Prior;inversion Edge;subst.
match goal with Run:evaluate(_,_)=(Some(panSem.Return _),?z),Enter:QJ.entry_call _ _ _ _ _ _|- _=>exact(Ydh9 en upper hi _ f args M Name caller _ _ _ _ z At Prior Enter Run Logic.I)end.
Qed.
Theorem Ydui {F}(en copied gate:state 64 F)cache hi:mapped en ->Yn en cache ->w2n cache<=w2n Yy ->lchild replay en YCu copied ->lchild YCu copied Yqj gate ->Yrt en cache hi gate.
Proof.
intros M H Lim Copy New.
assert(Init:Yrt en cache hi en)by(split;[exists cache;exact(conj H(conj(N.le_refl _)Lim))|intros;reflexivity]).
assert(First:Yrt en cache hi copied).
{ exact(Yduh en en copied cache hi _ _ _ _ _ M(reached_root _ _)eq_refl Copy Init). }
exact(Yduh en copied gate cache hi _ _ _ _ _ M(Y8 _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Copy))eq_refl New First).
Qed.
End Qap3.
Module Qap4.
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
Import QN QT QU QQ QaQ Qad Qaa QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qhk.
Import Qha QgV Qeg Qdr QdQ QeE Qae Qn3 Qkb Qab Qho.
Import alignment.
Import QiP.
Import QHF Qau.
Definition Yduj(base:word 64)bytes(a:word 64):=exists out:word 64,w2n base<=w2n out+80/\w2n out+96<=w2n base+bytes/\cells(Y2l out(n2w 0)(n2w 0))a.
Lemma Yduk {F}(s t:state 64 F)tab keys nodes ord pos size stride cap next heap key value ret base bytes:mapped s ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value -> ((YeB s tab/\Ydd s tab(n2w 0)next cap stride/\w2n next<=cap/\w2n pos<cap/\ YdN s tab keys nodes ord pos size stride cap) \/ (YlI size/\Yxu s tab keys nodes ord size stride cap pos next/\ 0<w2n next/\w2n next<=cap+1/\(w2n next<=cap ->w2n pos<cap))) ->88<=w2n base ->w2n base+bytes<=w2n heap ->YoY base bytes tab keys nodes ord cap stride ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,Yduj base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Fits(HT&KS&NS&OS)Run a Own.
destruct Own as(out&Low&End&Cell).
refine(Ybkp s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia)Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+intros c Includes;destruct Includes as[->| ->];unfold Yxq;rewrite Yq by(pose proof(w2n_lt heap);lia);unfold YU in KS,NS,OS;repeat split;lia.
+destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.
Lemma Ydul(base hp:word 64)a:88<=w2n base ->w2n base+16<=w2n hp ->(a=base \/a=(base+n2w 8)%w) ->Yduj base 16 a.
Proof.
intros Low Bound Cell;pose proof(w2n_lt hp)as Top.
exists(n2w(w2n base-80));assert(E:w2n(n2w(w2n base-80):word 64)=w2n base-80)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite E;lia|split;[rewrite E;lia|]].
destruct Cell as[->| ->];[left|right];apply w2n_11;rewrite !Yq,E;lia.
Qed.
End Qap4.
Module Qap5.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qa7 Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QwX QYY Qau Qho Qabw Qap4.
Theorem Ydum {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in let cap:=Yde a in Ybl s hp r ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,88<=w2n base ->Yduj base bytes cell ->w2n base+bytes<=w2n hp ->YoY base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qat.table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&pos&frontier&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Routed)].
- exact(Yd5k s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+assert(Room:w2n pos<cap)by(unfold YuK in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,Yde;lia).
assert(Rdy:Yxu s tab(array_keys a)(array_nodes a)(array_order a)size(Qat.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier/\w2n frontier<=cap+1/\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(Yduk s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qat.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V(or_intror(conj Width(conj Rdy Bounds)))LowBase Top Apart Run cell Len).
+refine(Yd5u s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
Definition YFW hp row w:Prop:=exists base bytes,88<=w2n base/\w2n base+bytes<=w2n(hp:word 64) /\ YoY base bytes(Yo row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row)) (array_order(table_arrays_at row))(Yde(table_arrays_at row))(Qat.table_stride row) /\ YD base bytes w/\Yduj base bytes w.
Theorem Ydun {F}(s t:state 64 F)hp row key value ret w:Ybl s hp row ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YFW hp row w ->memory t w=memory s w.
Proof.
intros R H L M T K V Run(b&n&Low&End&Apart&Cell&Packet).
exact(Ydum s t hp row key value ret R H L M T K V Run b n w Low Packet End Apart Cell).
Qed.
End Qap5.
Module Qap6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qab Qaby QuP QcU Qau Qa9 QaJ Qat QaS QjR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QalL Qap5.
Lemma Yduo {F}(t:state 64 F)hp stop row nodes ord w:Ybl t stop(relocated_row row hp nodes ord) ->w2n hp<=w2n stop ->YFW hp row w ->YFW stop(relocated_row row hp nodes ord)w.
Proof.
intros(_&_&_&_&_&_&_&_&pos&next&live&slots& ((_&NR&_) &_&KN&_) &_)Grow(base&bytes&Low&Top& (Header&_) &Own).
exists base,bytes;split;[exact Low|split;[lia|split;[|exact Own]]].
unfold YoY;split;[exact Header|].
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;unfold YU;repeat split;left;lia.
Qed.
Theorem Ydup {F}(s t:state 64 F)hp row key value ret:YaT s hp row ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+Yaw row+7<=w2n(Yo row) ->mapped s ->Ya s(strlit "t")(Yo row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop r,Yo r=Yo row/\Yaw r=Yaw row/\ Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\YaT t stop r/\ forall w,YFW hp row w ->memory t w=memory s w/\YFW stop r w.
Proof.
intros Row H Al Lim Older M T K V Run.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YIQ(w2n hp)s t _ M Alloc Run Logic.I)as(top&Ptr&Grow).
destruct(Yd5w s t hp row key(Word value)ret Row H Al Lim Older M T K V Run)as[Same|(ns&ord&stop&P&A&New)].
- exists top,row;split;[reflexivity|split;[reflexivity|split;[exact Ptr|split;[exact Grow|split;[exact(Ydg4 t hp top row Same(proj1 Grow))|]]]]].
intros w Sep;split;[exact(Ydun s t hp row key value ret w(proj1 Row)H Lim M T K V Run Sep)|].
destruct Sep as(b&n&Low&End&Apart&Own);exists b,n;split;[exact Low|split;[lia|exact(conj Apart Own)]].
- unfold Yn in P;rewrite Ptr in P;injection P as<-.
exists top,(relocated_row row hp ns ord);split;[reflexivity|split;[reflexivity|split;[exact Ptr|split;[exact Grow|split;[exact New|]]]]].
intros w Sep;split;[exact(Ydun s t hp row key value ret w(proj1 Row)H Lim M T K V Run Sep)|].
exact(Yduo t hp top row ns ord w(proj1 New)(proj1 Grow)Sep).
Qed.
End Qap6.
Module Qap7.
Import Base Classical.
Import words.
Import panSem.
Import Qalj Qali Qalg QaQ Qwp QAr Qaa Qae.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QamA QT.
Import Ast.
Import Qat QkH QU QQ QJ ProtectedGlobal Qag Qad.
Import Qans Qap6 Qap5 QcU QamB.
Theorem Yduq {F}(s t:state 64 F)h hp out root sec live kinds row key value ret region:YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds ->YaT s hp row ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+Yaw row+7<=w2n(Yo row) ->mapped s ->Ya s(strlit "t")(Yo row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value -> (forall a,YEe s h hp root sec live kinds a ->YFW hp row a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists next newrow,Yn t next/\w2n hp<=w2n next<=w2n Yy/\Yo newrow=Yo row/\ Yaw newrow=Yaw row/\YaT t next newrow/\YnN t h next out root sec live kinds/\ YhG t(w2n next)region live kinds/\ forall a,YEe t h next root sec live kinds a ->YFW next newrow a.
Proof.
intros Graph Paths Row Al Lim Fit M T K V Apart Run.
pose proof Graph as(H&_&_&_&_&_&Blocks&_).
destruct(Ydup s t hp row key value ret Row H Al Lim Fit M T K V Run)as(next&r&A&Z&Ptr&Grow&New&Kept).
set(writes:=fun a=>~YEe s h hp root sec live kinds a).
assert(Change:Ywz writes(memory s)(memory t)).
{ intros a Not;destruct(classic(YEe s h hp root sec live kinds a))as[In|Off];[exact(proj1(Kept a(Apart a In)))|contradiction]. }
assert(Nodes:YiR(cells(YQk h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:YiR(cells(YcGF h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:YiR(Ydig s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
assert(Hash:FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch"))by(exact(Yao _ _(proj1 mpt_scratch_checks)(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
pose proof(Ydih s t h hp next out root sec live kinds _ _ writes Graph Ptr(proj1 Grow)Hash Run Change Nodes Head Slices)as End.
exists next,r;split;[exact Ptr|split;[exact Grow|split;[exact A|split;[exact Z|split;[exact New|split;[exact End|split]]]]]].
- exact(Ydkj s t h hp next out root sec live kinds region writes Blocks Paths Change Nodes End).
- intros a In;enough(Old:YEe s h hp root sec live kinds a)by(exact(proj2(Kept a(Apart a Old)))).
destruct In as[Node|[Handle|(n&keyp&len&Member&Kind&P&L&Cell)]];[left;exact Node|right;left;exact Handle|right;right].
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;eapply(Nodes _);[|exact Hit];exists n;split;[exact Member|].
pose proof(proj1 Blocks n Member)as Room;destruct Kind as[Kind|Kind];rewrite Kind in Room|-*;cbn[Yc6]in Room|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists n,keyp,len;rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L;auto.
Qed.
End Qap7.
Module Qap8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaJ Qat Qap5 Qau Qap4 Qans Qali QaQ Qwp QWU QamA QaSw Qaa Qa9 Q84.
Open Scope N_scope.
Lemma Ydur {F}(s:state 64 F)fence row b size:Ybl s fence row ->w2n fence<=w2n b ->YoY b size(Yo row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row)) (array_order(table_arrays_at row))(Yde(table_arrays_at row))(Qat.table_stride row).
Proof.
intros(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_)Bound.
unfold YoY,YU;repeat split;right;lia.
Qed.
Theorem Ydus {F}(s t:state 64 F)fence row h hp out root sec live kinds:Ybl s fence row ->88<=w2n fence ->w2n fence<=w2n h ->aligned 3 hp ->YnN t h hp out root sec live kinds -> (forall n,live n ->w2n fence<=w2n n) ->Yx5 t(w2n fence)live kinds ->forall a,YEe t h hp root sec live kinds a ->YFW hp row a.
Proof.
intros R Low Handle Al Graph Nodes Paths a Cell.
pose proof Graph as(_&_&End&_&_&_&Blocks&_&_&_&_&Stored&_).
assert(Head:cells(YcGF h root sec)a ->YFW hp row a).
{ intros At;exists h,16;split;[lia|split;[exact End|split;[exact(Ydur s fence row h 16 R Handle)|split]]].
- destruct At as[->| ->];unfold YD;[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- apply(Ydul h hp a ltac:(lia)End);exact At. }
assert(Interior:forall n,live n ->w2n fence<=w2n a ->w2n a+8<=w2n hp ->YFW hp row a).
{ intros n In B E;pose proof(Nodes n In);pose proof(proj1 Blocks n In);pose proof(YkQ(kinds n)).
exists fence,(w2n hp-w2n fence);assert(C:YD fence(w2n hp-w2n fence)a)by(unfold YD;lia).
split;[exact Low|split;[lia|split;[apply(Ydur s fence row);[exact R|lia]|split;[exact C|]]]].
eapply(YbmX _ _ _ hp Low);[lia|lia|exact C]. }
destruct Cell as[(n&In&Start&Finish)|[H|Path]];[apply(Interior n In);pose proof(Nodes n In);pose proof(proj1 Blocks n In);lia|exact(Head H)|].
destruct Path as(n&k&l&In&K&Key&Len&C).
apply(Interior n In(Paths n In K k l Key Len a C)).
destruct(Stored n In K)as(key&len&E&Fld&Slice&_).
rewrite Key in E;injection E as<-;rewrite Len in Fld;injection Fld as<-.
destruct Slice as[->|[Fit _]];[destruct C as(i&Bound&_);change(i<0)in Bound;lia|].
pose proof(YcFw k l _ a Fit(w2n_lt hp)C)as Bound.
destruct C as(i&_& ->);unfold byte_align in*;rewrite w2n_align in*.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(k+n2w i)%w/8*8+8<=w2n hp);change(w2n(k+n2w i)%w/8*8<w2n hp)in Bound;lia.
Qed.
End Qap8.
Module Qap9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QxQ QJ QT QU QQ Qan Qar Qae QaS.
Open Scope N_scope.
Import QamY QamU QaWd Qr9 QWU QZs Qalf QAr QaNY QamX QFA.
Theorem Ydut {F}(start owner en t:state 64 F)ws lo hi hash ret(fence:word 64):Yn en fence ->mapped en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yot start owner ws lo hi ->hi<=w2n ws -> (forall db,memory owner ws=panSem.Word db ->Ya en(strlit "db")db) ->Ya en(strlit "root_hash")hash ->YZ en ->YaJ(w2n ws)(globals en) ->memaddrs en=memaddrs owner ->be en=be owner -> (forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory en a=memory owner a) ->evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return ret),t) ->exists top kinds live root,ret=ValWord root/\YM2 t top live kinds/\YfX live root/\ Yxa t(w2n top)live kinds/\ w2n fence<=w2n top/\(forall n,live n ->w2n fence<=w2n n) /\Yx5 t(w2n fence)live kinds.
Proof.
intros Fence M Low Room(Sponge&_&_&_&HashRoom&db&rows&count&Cell&Extent&Registry)Range Db Hash(hp&fp&sp&Arena&Order)Alloc Dom Byte Keep Run.
pose proof(proj1 Arena)as H;destruct Alloc as(top&Top&Fit&Cap);rewrite H in Top;injection Top as<-.
unfold Yn in Fence;rewrite H in Fence;injection Fence as<-.
assert(Credit:YaJ(w2n ws)(globals en))by(exists hp;auto).
destruct(YdlX en t hp fp sp db hash rows count lo hi ret M Arena Order(Registry en Credit Dom Byte Keep)ltac:(lia)ltac:(lia) (Db db Cell)Hash Run)as(bound&kinds&live&root&Result&Final&Forest&Sep&In&Extras&Paths&CA).
destruct Final as(last&Hlast&Bd&Limit).
destruct(YcRa en t hp fp sp ret M Arena Order Run)as(other&Ho&Up&_).
unfold Yn in Ho;rewrite Hlast in Ho;injection Ho as<-.
exists last,kinds,live,root;split;[exact Result|split;[|split;[exact In|split;[exact(YdlR t _ _ live kinds Bd Paths)|]]]].
- apply(YdlP t hp bound last lo hi kinds live Forest Sep Extras Hlast Bd Up Limit Low ltac:(lia)ltac:(lia)).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
- split;[exact Up|split;[|exact CA]].
intros node Member;destruct(Sep node Member)as[Bad|Above];[destruct(kinds node);cbn[Yc6]in Bad;lia|lia].
Qed.
End Qap9.
Module QapA.
Import Base.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QxQ QG QJ Qaf QT QN QU QQ Qd4 Qan Qar Qad Qae QaS Qac.
Open Scope N_scope.
Import Qam3 QamU Qali QGF QaWd QWU QZs Qalf QAr.
Import extra.
Import QanA QTk Qax QaM QY Qab Qak.
Local Opaque evaluate Yi.
Import Qap9 QanB Qwp.
Theorem Yduu {F}(start owner s t:state 64 F)ws lo hi hash sec ret(fence:word 64):Yn s fence ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_mpt_from_witness)s ->Ya s(strlit "secured")sec ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yot start owner ws lo hi ->hi<=w2n ws -> (forall db,memory owner ws=panSem.Word db ->Ya s(strlit "db")db) ->Ya s(strlit "root_hash")hash ->YZ s ->YaJ(w2n ws)(globals s) ->memaddrs s=memaddrs owner ->be s=be owner -> (forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory owner a) ->evaluate(Yh guestFn_mpt_from_witness,s)=(Some(panSem.Return ret),t) ->exists h out root live kinds,ret=ValWord h/\ FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YnN t h(Yac h(n2w 16))out root sec live kinds/\Yxa t(w2n h)live kinds/\w2n fence<=w2n h/\(forall n,live n ->w2n fence<=w2n n) /\Yx5 t(w2n fence)live kinds.
Proof.
intros Fence M B At Sec Low Room Registry Range Db Hash Arenas Alloc Dom Byte Keep E.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Run&Tail& ->).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(vs2&pc2&ls2&rt2&val2&z2&last2&A2&L2&First&R2&Second&_).
rewrite Args in A2;injection A2 as<-;rewrite Look in L2;injection L2 as<- <- <-;rewrite Run in R2;injection R2 as<- <-.
assert(Fn:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Operands:forall db hash,Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->Ya(set_locals ls(dec_clock s))(strlit "db")db/\ Ya(set_locals ls(dec_clock s))(strlit "root_hash")hash).
{ intros key row KeyArg HashArg.
cbn[OPT_MMAP eval]in Args;rewrite KeyArg,HashArg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as LocalShape _.
unfold Ya;cbn[set_locals locals];rewrite<-LocalShape,!FLOOKUP_FUPDATE_LIST;auto. }
pose proof Registry as Info;destruct Info as(_&_&_&_&_&db&rows&count&Cell&_).
destruct(Operands db hash(Db db Cell)Hash)as(DbEn&HashEn).
assert(Param:forall x,memory owner ws=panSem.Word x ->Ya(set_locals ls(dec_clock s))(strlit "db")x).
{ intros x Hx;rewrite Cell in Hx;injection Hx as<-;exact DbEn. }
destruct(Ydut start owner(set_locals ls(dec_clock s))z ws lo hi hash val fence Fence(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At First))Low Room Registry Range Param HashEn Arenas Alloc Dom Byte Keep Run)as(h&kinds&live&root& -> &Pool&Child&Paths&Up&Nodes&Keys).
lazymatch type of Tail with evaluate(_,?en)=_=>set(caller:=en)in*end.
pose proof(reached_trans _ _ _ _ _ _ At Second)as CallerAt.
pose proof(YN _ _(proj1 M)_ _ CallerAt)as Cc.
destruct(ProofBatch0064.QanB.Ydo7 _ _ _ _ _ Tail)as(body&pars&shape&end_&Enter&Make&Same).
assert(New:reached QG.entry_call start body(set_locals pars(dec_clock caller)))by(eapply reached_child;[exact CallerAt|apply called_run with(rt:=shape);exact Enter]).
destruct Enter as(us&A&L&_);cbn[OPT_MMAP eval]in A;unfold caller in A;cbn[set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE,Sec in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cc,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Make with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "root_node")root)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(S:Ya entry(strlit "secured")sec)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcIL start entry(Yh guestFn_mpt_new)M B eq_refl New)as(out&Installed&HashOut&base&Hbase&Work&Limit).
assert(H:Yn entry h)by(exact(proj1 Pool)).
unfold Yn in H;rewrite H in Hbase;injection Hbase as<-.
assert(Small:Yg2 out<=w2n fence).
{ destruct Registry as(Sp&_&_&_&HashRoom&_);destruct Alloc as(top&Pt&Floor&_);unfold Yn in Fence;rewrite Fence in Pt;injection Pt as<-;unfold Yg2;pose proof(HashRoom out Installed);lia. }
assert(Above:forall n,live n ->Yg2 out<=w2n n)by(intros n N';pose proof(Nodes n N');lia).
pose proof(Ydju z _ _ live kinds Small Keys)as Cells.
destruct(Ydo6 entry end_ h out root sec ret live kinds(path_mapped _ _ _ _ M New)H Limit HashOut Work N S Pool Child Above Paths Cells Make)as(Value&Graph&PathsBelow).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Installed|]].
destruct(YcGH entry end_ h root sec ret Cc H Limit N S Make)as((_&_&_&_&KeepOld) &_).
assert(After:Yx5 end_(w2n fence)live kinds).
{ exact(Ydjs entry end_ h _ live kinds kinds Keys(proj1(proj2 Pool))(fun a Fit=>KeepOld a ltac:(left;lia))(fun _ _=>eq_refl)). }
change(YnN(Yj last)h(Yac h(n2w 16))out root sec live kinds/\Yxa(Yj last)(w2n h)live kinds/\w2n fence<=w2n h/\(forall n,live n ->w2n fence<=w2n n) /\Yx5(Yj last)(w2n fence)live kinds);rewrite Same;exact(conj Graph(conj PathsBelow(conj Up(conj Nodes After)))).
Qed.
End QapA.
Module QapB.
Import QWU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QiZ QT Qan QUd Qd4 QQ Qac Qai QgV Qaq QJ QaS QxQ Qan7 QalX QY QG Qae Qad.
Open Scope N_scope.
Local Abbreviation replay:= (Yh guestFn_compute_state_root).
Local Abbreviation make_handle:= (Yh guestFn_mpt_from_witness).
Import Qan8 Qali QZs QapA.
Theorem Yduv {F}(start en caller last:state 64 F)site args body ls rt ret ws hp lo hi lower(fence:word 64):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en hp ->w2n hp<=w2n Yy ->w2n ws+8<=w2n hp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yot start en ws lo hi ->Yrt en ws hi caller ->Yn caller fence ->reached replay en site caller ->lower<=clock caller ->YJ site(strlit "mpt_from_witness")args ->QJ.entry_call caller(strlit "mpt_from_witness")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->exists h out root live kinds,ret=ValWord h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YnN last h(Yac h(n2w 16))out root(n2w 1)live kinds/\Yxa last(w2n h)live kinds/\w2n fence<=w2n h/\(forall n,live n ->w2n fence<=w2n n) /\Yx5 last(w2n fence)live kinds.
Proof.
intros Map Base Standalone Saved Visit Floor Room Heap Limit Fit Hi Ws Layout Interval Fence At Low Here Enter Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Men.
pose proof Layout as Info;destruct Info as(Sp&_&_&_&HashRoom&db&arr&count&Cell&Extent&Protected).
destruct(Ydo0 en caller site args body ls rt hp ws db Men Heap Limit Ws Cell Fit At Here Enter)as(-> &Entered&DB&Sec&hash&Hash).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Caller.
destruct(ProofBatch0064.Qan8.Ydo2 start caller site args lower Map Base Standalone Saved Caller Low Here)as(top&fp&sp&Pointers&Arena).
assert(Alloc:YaJ(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
destruct Interval as(Live&Keep).
destruct Live as(actual&H&Range).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in H.
rewrite(proj1 Pointers)in H;injection H as<-.
set(z:=set_locals ls(dec_clock caller))in*.
assert(Live:YaJ(w2n ws)(globals z))by(exists top;exact(conj(proj1 Pointers)Range)).
pose proof(path_mapped _ _ _ _ Men At)as Mc.
assert(Domain:memaddrs z=memaddrs en)by exact(eq_trans(proj2 Mc)(eq_sym(proj2 Men))).
assert(Endian:be z=be en)by exact(reached_byte_order _ _ _ _ At).
refine(Yduu start en z last ws lo hi hash(n2w 1)ret fence Fence Map Base(reached_trans _ _ _ _ _ _ Visit Entered)Sec Floor Room Layout Hi _ Hash(ex_intro _ top(ex_intro _ fp(ex_intro _ sp(conj Pointers Arena))))Live Domain Endian Keep Run).
intros key Eq;rewrite Cell in Eq;injection Eq as<-;exact DB.
Qed.
End QapB.
Module QapC.
Import QGF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ Qad QN QT Qae Qab.
Import Parameters.
Import Qana Qanb QalX QanY Qant QcU Qau Qat Qac QY QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qanx Qany Qbh Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap8 QapB Qan8 Qan4 QxQ Qan Qd4 Qai QamZ QamA Qali Qans Qap5 QalL Qak.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Yduw {F}(start en s t:state 64 F)(fence:word 64)site args pc ls rt ret ws hp lo hi:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en hp ->w2n hp<=w2n Yy ->w2n ws+8<=w2n hp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yot start en ws lo hi ->Yrt en ws hi s ->Yn s fence ->reached replay en site s ->YJ site(strlit "mpt_from_witness")args ->QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->exists h out root live kinds,ret=ValWord h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YnN t h(Yac h(n2w 16))out root(n2w 1)live kinds/\ YhG t(w2n(Yac h(n2w 16)))(OutsideInterval(Yg2 out)(w2n h)(w2n h+16))live kinds/\ (forall n,live n ->w2n fence<=w2n n) /\ forall row,YaT s fence row ->YaT t(Yac h(n2w 16))row/\ forall a,YEe t h(Yac h(n2w 16))root(n2w 1)live kinds a ->YFW(Yac h(n2w 16))row a.
Proof.
intros M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At Here Enter Run.
destruct(Yduv start en s t site args pc ls rt ret ws hp lo hi 0 fence M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At(N.le_0_l _)Here Enter Run)as(h&out&root&live&kinds&Value&Hash&Graph&Paths&Rise&Nodes&Slice).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Hash|split;[exact Graph|]]].
pose proof(reached_trans _ _ _ _ _ _ Outer At)as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qan8.Ydo2 start s site args 0 M B P S Actual(N.le_0_l _)Here)as(old&fp&sp&Arena&Ord).
unfold Yn in Ptr;rewrite(proj1 Arena)in Ptr;injection Ptr as<-.
destruct Enter as(vs&_&Lookup&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qan8.witness_constructor_decl)Lookup)as ->.
destruct(Ydno(set_locals ls(dec_clock s))t old fp sp ret Ms Arena Ord Run)as((top&End&Up&Limit) &Equal).
pose proof Graph as(Gp&_&Hroom&_&_&_&_&_&_&_&_&_&Above).
unfold Yn in Gp;rewrite Gp in End;injection End as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split.
- exact(YdlY t(Yac h(n2w 16))h(Yg2 out)(w2n h+16)live kinds ltac:(lia)Paths Above).
- split;[exact Nodes|]. intros row Row.
assert(Old:YaT t old row).
{ apply(Yfc s t old row Row D Byte).
intros base bytes addr Seg Cell;destruct(YcE s old _ _ _ _(proj2(proj2(proj2(proj1 Row))))(proj1(proj1 Row))(proj1(proj2(proj2(proj1 Row))))base bytes Seg)as(Low&Len&Extent).
apply Equal;unfold YD in Cell;lia. }
split;[exact(Ydg4 _ old _ _ Old Up)|].
destruct(proj1 Interval)as(bound&Ph&Raised&_);rewrite(proj1 Arena)in Ph;injection Ph as<-.
apply(Ydus t t old row h(Yac h(n2w 16))out root(n2w 1)live kinds(proj1 Old)ltac:(change(w2n YG)with 2701132496 in Space;lia)Rise(aligned_align _ _)Graph Nodes Slice).
Qed.
End QapC.
Module QapD.
Import QGF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ Qad QN QT Qae Qab.
Import Parameters.
Import Qana Qanb QalX QanY Qant QcU Qat QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qanv Qanx Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QapB Qan8 QxQ Qan Qd4 Qai QamA Qali Qans Qap5 QapC.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydux {F}(s:state 64 F)cache h out sec region:Prop:=exists hp row root live kinds,Yo row=cache/\Yaw row=20/\YaT s hp row/\ YnN s h hp out root sec live kinds/\YhG s(w2n hp)region live kinds/\ forall a,YEe s h hp root sec live kinds a ->YFW hp row a.
Theorem Yduy {F}(start en s t:state 64 F)cache roots protect site args pc ls rt ret ws hp lo hi:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en hp ->w2n hp<=w2n Yy ->w2n ws+8<=w2n hp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yot start en ws lo hi ->Yrt en ws hi s ->YBp cache roots protect s ->reached replay en site s ->YJ site(strlit "mpt_from_witness")args ->QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->exists h out,ret=ValWord h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ Ydux t cache h out(n2w 1)(OutsideInterval(Yg2 out)(w2n h)(w2n h+16)).
Proof.
intros M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval(fence&row&peer&Ptr&Bound&A&_&Z&_&Row&_)At Here Enter Run.
destruct(Yduw start en s t fence site args pc ls rt ret ws hp lo hi M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At Here Enter Run)as(h&out&root&live&kinds&Value&Hash&Graph&Paths&_&Rows).
destruct(Rows row Row)as(New&Away).
exists h,out;split;[exact Value|split;[exact Hash|]].
exists(Yac h(n2w 16)),row,root,live,kinds;exact(conj A(conj Z(conj New(conj Graph(conj Paths Away))))).
Qed.
End QapD.
Module QapE.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qae Qab.
Import Parameters.
Import Qald QcU Qau Qat QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QapD Qans Qap5 QamB Qalj Qali Qalg QaQ Qwp QamA Qaa Qa9.
Import Classical.
Import QAr.
Local Opaque evaluate.
Lemma Yduz {F}(s t:state 64 F)h hp top root sec live kinds:YjO(w2n hp)live kinds -> (forall a,cells(YQk h hp kinds live)a ->memory t a=memory s a) ->forall a,YEe t h top root sec live kinds a ->YEe s h hp root sec live kinds a.
Proof.
intros Blocks Same a[N|[Hdr|(n&key&len&In&K&P&L&C)]];[left;exact N|right;left;exact Hdr|right;right].
assert(Fields:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off O;apply Same;exists n;split;[exact In|];pose proof(proj1 Blocks n In)as Bound.
destruct K as[E|E];rewrite E in Bound|-*;cbn[Yc6]in Bound|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Fields 32(or_introl eq_refl))in P;rewrite(Fields 40(or_intror eq_refl))in L;exists n,key,len;auto.
Qed.
Lemma Ydv0 hp next row a:w2n(hp:word 64)<=w2n(next:word 64) ->YFW hp row a ->YFW next row a.
Proof. intros Rise(b&n&Low&End&Rest);exists b,n;split;[exact Low|split;[lia|exact Rest]]. Qed.
Theorem Ydv1 {F}(s t:state 64 F)cache h hp next out root sec row live kinds region p res:Yo row=cache ->Yaw row=20 ->YaT s hp row ->YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds -> (forall a,YEe s h hp root sec live kinds a ->YFW hp row a) ->Yn t next ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->evaluate(p,s)=(res,t) -> (forall b n a,YV row b n ->YD b n a ->memory t a=memory s a) -> (forall a,YEe s h hp root sec live kinds a ->memory t a=memory s a) ->Ydux t cache h out sec region.
Proof.
intros A Size Row G Paths Apart Hp Grow Hash Run Tables Words.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
set(writes:=fun a=>~YEe s h hp root sec live kinds a).
assert(Change:Ywz writes(memory s)(memory t)).
{ intros a Not;destruct(classic(YEe s h hp root sec live kinds a));[now apply Words|contradiction]. }
assert(Nodes:YiR(cells(YQk h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:YiR(cells(YcGF h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:YiR(Ydig s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
pose proof(Ydih s t h hp next out root sec live kinds p res writes G Hp Grow Hash Run Change Nodes Head Slices)as End.
pose proof G as(_&_&_&_&_&_&Blocks&_).
exists next,row,root,live,kinds;split;[exact A|split;[exact Size|split;[exact(YdhG s t hp row next Row Grow D Byte Tables)|split;[exact End|split]]]].
- exact(Ydkj s t h hp next out root sec live kinds region writes Blocks Paths Change Nodes End).
- intros a In;apply(Ydv0 hp next row a Grow),Apart.
exact(Yduz s t h hp next root sec live kinds Blocks(fun a N=>Words a(or_introl N))a In).
Qed.
End QapE.
Module QapF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QN QT Qae Qaf Qab.
Import Parameters.
Import Qat QG QJ SiteTracker.
Open Scope N_scope.
Import QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QapE QapD Qans QaoI Qanq QaVX QAl QbP Qai Qan Qd4 Qali QaQ QamA Qaa Qa9 Q84 QGF Qanf QkH Qag ProtectedGlobal.
Lemma Ydv2 {F}(s:state 64 F)h hp out root sec live kinds a:YnN s h hp out root sec live kinds ->aligned 3 hp ->YEe s h hp root sec live kinds a ->Yg2 out<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros(_&_&Room&Low&High&_&Blocks&_&_&_&_&Stored&Above)Al[(n&In&L&R)|[Hdr|(n&key&len&In&K&P&L&Cell)]].
- specialize(High n In);pose proof(proj1 Blocks n In);lia.
- destruct Hdr as[->| ->];[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[exact(Above n In K key len P L a Cell)|].
destruct(Stored n In K)as(k&l&P' &L' &Sl&_);rewrite P in P';injection P' as<-;rewrite L in L';injection L' as<-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i&Bound&_);change(i<0)in Bound;lia|].
pose proof(YcFw key len _ a Fit(w2n_lt hp)Cell)as Small.
destruct Cell as(i&_& ->);unfold byte_align in*;rewrite w2n_align in*.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(key+n2w i)%w/8*8+8<=w2n hp);change(w2n(key+n2w i)%w/8*8<w2n hp)in Small;lia.
Qed.
Theorem Ydv3 {F}(start s t:state 64 F)cache h out sec region ret:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YD8 s ->w2n YG<=w2n cache -> (forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->Ydux s cache h out sec region ->evaluate(YD8,s)=(Some(panSem.Return ret),t) ->Ydux t cache h out sec region.
Proof.
intros M B Constants P S At Floor Scratch(hp&row&root&live&kinds&Addr&Size&Row&G&Paths&Apart)Run.
destruct(Ydqj start s M B At)as(old&Ptr&_&Lim&Al).
pose proof(proj1 G)as H;unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|split;[lia|exact Lim]]).
set(lo:=N.min(w2n cache)(Yg2 out)).
assert(Sp:w2n YG<=lo)by(unfold lo,Yg2;lia).
assert(Nib:forall p,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p Found;pose proof(Ydql start s M B At out(proj1(proj2 G))p Found);pose proof(Scratch p Found);unfold lo,Yg2;lia. }
assert(End:lo<=w2n hp)by(destruct G as(_&_&Room&Low&_);unfold lo;lia).
destruct(YdrV true start s t hp lo 0(Some(panSem.Return ret))M B Constants P S At Run(N.le_0_l _)Sp Nib End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl)))as((top&Last&Grow&_) &Words).
eapply(Ydv1 s t cache h hp top out root sec row live kinds region YD8 _ Addr Size Row G Paths Apart Last Grow); [exact(Yao _ _(proj1 mpt_scratch_checks)(YD8,s)(YN _ _(proj1 M)_ _ At)eq_refl _ _ Run)|exact Run| |].
- intros b n a Seg Cell;destruct(YdsY s hp row b n a(proj1 Row)Seg Cell);apply Words;unfold lo;try rewrite<-Addr;lia.
- intros a In;destruct(Ydv2 s h hp out root sec live kinds a G Al In);apply Words;unfold lo;lia.
Qed.
End QapF.
Module QapG.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qae Qab.
Import Parameters.
Import Qana Qanb QanY Qant QcU Qat Qr8 Qac QY QG QJ SiteTracker.
Open Scope N_scope.
Import Qanx Qany QxW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap7 QapD Qans Qap5 Qali QaQ QamA Qa9 QxW Qlc.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Lemma Ydv4 {F}(s t:state 64 F)cache h out sec region:Yj t=Yj s ->Ydux s cache h out sec region ->Ydux t cache h out sec region.
Proof.
intros Frame(hp&row&root&live&kinds&A&Z&Row&G&Paths&P).
exists hp,row,root,live,kinds;split;[exact A|split;[exact Z|split;[exact(YiZ s t hp row Frame Row)|]]].
change(YnN(Yj t)h hp out root sec live kinds/\YhG(Yj t)(w2n hp)region live kinds/\ forall a,YEe(Yj t)h hp root sec live kinds a ->YFW hp row a).
rewrite Frame;exact(conj G(conj Paths P)).
Qed.
Theorem Ydv5 {F}(start en caller t:state 64 F)cache h out sec region pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en Y04 caller ->Ya caller(strlit "cache")cache ->Ydrh en cache ->Ydux caller cache h out sec region ->QJ.entry_call caller(strlit "htab_set")[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->Ydux t cache h out sec region.
Proof.
intros M B Outer At Tab Items Prior Enter Run.
pose proof(reached_trans _ _ _ _ _ _ Outer(Y8 _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct Qant.cache_heap_checked as(W&I).
destruct(YCP _ W I eq_refl eq_refl eq_refl start caller Y04 M B eq_refl Site)as(top&Ptr&_&Lim&Al).
set(args:=[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]:list(exp 64))in*.
destruct(YdG caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter Qant.table_decl eq_refl eq_refl)as(tab& -> &E&T).
change(Ya caller(strlit "cache")tab)in E;unfold Ya in E,Tab;rewrite Tab in E;injection E as<-.
destruct(YdG caller _ args _ ls rt _ _ _ 1%nat _ _(proj1 Ms)Enter Qant.table_decl eq_refl eq_refl)as(key&_&Ev&K).
destruct(YdG caller _ args _ ls rt _ _ _ 2%nat _ _(proj1 Ms)Enter Qant.table_decl eq_refl eq_refl)as(value&_&_&V).
pose proof(Ydqc en caller cache key(path_mapped _ _ _ _ M Outer)At Ev(fun x Site=>Items _ x(or_introl eq_refl)Site))as Fit.
set(z:=set_locals ls(dec_clock caller))in*.
destruct(Ydv4 caller z cache h out sec region eq_refl Prior)as(hp&row&root&live&kinds&A&Sz&R&G&Paths&Apart).
pose proof(proj1 G)as H;change(Yn caller hp)in H;unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yduq z t h hp out root sec live kinds row key value ret region G Paths R Al Lim ltac:(rewrite Sz,A;exact Fit)Ms ltac:(rewrite A;exact T)K V Apart Run)as(next&r&Ht&Grow&Addr&Size&New&Graph&Zone&Sep).
exists next,r,root,live,kinds;split;[congruence|split;[congruence|exact(conj New(conj Graph(conj Zone Sep)))]].
Qed.
End QapG.
Module QapH.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qab.
Import Parameters.
Import QanY Qant Qat QJ SiteTracker Qca.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qamq Qe0 QbC.
Local Definition reset_index:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition Ydv6:=match account_tail with Seq _(Seq loop _)=>loop|_=>Skip end.
Local Definition Ydv7:=match account_tail with Seq _(Seq _ later)=>later|_=>Skip end.
Local Example tail_shape:account_tail=Seq reset_index(Seq Ydv6 Ydv7) /\ List.filter Qant.YdrX(subs Ydv7)=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydv8 {F}(en caller:state 64 F):lreach account_tail en Y04 caller ->exists u,Yj u=Yj en/\lreach account_tail en Ydv6 u/\lreach Ydv6 u Y04 caller.
Proof.
intros Path;rewrite(proj1 tail_shape)in Path|-*.
destruct(lreach_seq _ _ _ _ _ Path)as[(Bad&_)|[Bad|(u&Assign&Inside)]];[discriminate Bad| |].
{ pose proof(lreach_first _ _ _ _ Bad)as[(E&_)|(child&st&Edge&Tail)];[discriminate E|inversion Edge]. }
destruct(lreach_seq _ _ _ _ _ Inside)as[(Bad&_)|[Loop|(z&_&Tail)]];[discriminate Bad| |].
- exists u;split;[destruct(Yc5 _ _ _ _ Assign)as(w&_& ->);reflexivity|split;[|exact Loop]].
eapply lrs;[eapply lrs;[apply lr0|exact(l_seqr _ _ _ _ Assign)]|apply l_seql].
- assert(In:List.In Y04(List.filter Qant.YdrX(subs Ydv7)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Tail)|reflexivity]).
rewrite(proj2 tail_shape)in In;contradiction.
Qed.
End QapH.
Module QapI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qaf Qab.
Import Parameters.
Import Qana Qanb Qalc QanY Qant Qamo Qat QY QG QJ SiteTracker Qca.
Open Scope N_scope.
Import Qanx Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qjy QapG QapF QapD QapH Qamq QamE Qamr Qant QeS QbC QgM QAl QbP Qai Qan Qd4 QanX Qak QcK Qe0.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition leaf(p:prog 64):=match p with Skip|Assign Local _ _=>true|_=>Y9g p||Qant.YdrX p end.
Local Definition bound f:=YdhA f||bool_decide(f=strlit "ws_get_account_optional").
Local Example loop_check:normal_region_check leaf bound Ydv6=true/\ List.filter Qant.YdrX(subs Ydv6)=[Y04] /\ forallb(fun p=>negb(leaf p)||match p with While _ _=>false|_=>forallb(fun x=>negb(Qant.YdrX x))(List.tl(subs p))end)(subs Ydv6)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydv9 {F}(start en u caller:state 64 F)cache h out sec region:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->lreach replay en Ydv6 u ->Ya u(strlit "cache")cache ->w2n YG<=w2n cache -> (forall ptr,FLOOKUP(globals(YcC start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->Ydrh en cache ->Ydux u cache h out sec region -> (forall p,Y9g p=true ->YUA Ydv6 u(fun s=>Ydux s cache h out sec region)p) ->lreach Ydv6 u Y04 caller ->Ydux caller cache h out sec region.
Proof.
intros M B Constants P S En Loop Cache Floor Nib Items Init Block Site.
set(Own:=fun s:state 64 F=>Ydux s cache h out sec region).
assert(Same:forall s t,Yj t=Yj s ->Own s ->Own t)by(intros;apply(Ydv4 s t);assumption).
assert(Atom:forall p,leaf p=true ->YUA Ydv6 u Own p).
{ intros p Mark;destruct(Y9g p)eqn:Alloc;[exact(Block p Alloc)|].
intros s t At Prior Run;destruct(Qant.YdrX p)eqn:Write.
- assert(In:List.In p(List.filter Qant.YdrX(subs Ydv6)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Write]).
rewrite(proj1(proj2 loop_check))in In;destruct In as[<-|[]].
destruct(call_none _ _ _ _ Run)as(pc&ls&rt&ret&last&Enter&Body& ->).
assert(C:Ya s(strlit "cache")cache)by(unfold Ya;rewrite(YjI(strlit "cache")Ydv6 u Y04 s ltac:(vm_compute;reflexivity)At);exact Cache).
apply(Same last);[reflexivity|exact(Ydv5 start en s last cache h out sec region pc ls rt ret M B En(Qany.YOU _ _ _ _ _ _ Loop At)C Items Prior Enter Body)].
- destruct p;cbn[leaf]in Mark;try solve[rewrite Alloc,Write in Mark;discriminate];try discriminate.
+rewrite evaluate_eqn in Run;injection Run as<-;exact Prior.
+destruct v;try discriminate;destruct(Yc5 _ _ _ _ Run)as(x&_& ->);apply(Same s);[reflexivity|exact Prior]. }
assert(Bind:forall key sh f args tail(s t:state 64 F),bound f=true ->lreach Ydv6 u(DecCall key sh f args tail)s ->lchild(DecCall key sh f args tail)s tail t ->Own s ->Own t).
{ intros key sh f args tail s t Name At Edge Prior;inversion Edge;subst.
pose proof(Qany.YOU _ _ _ _ _ _ Loop At)as Route.
pose proof(reached_trans _ _ _ _ _ _ En(Y8 _ _ _ _ Route))as Actual.
pose proof(YN _ _(proj1 M)_ _ Actual)as C.
match goal with E:QJ.entry_call s f args ?pc ?ls ?rt|- _=>pose proof(Ybz _ _ _ _ _ _ _ _ _ Actual(conj eq_refl eq_refl)E)as Visit;destruct E as(vs&_&Lookup&_)end.
unfold bound in Name;apply orb_true_iff in Name as[Read|Name].
- rewrite C in Lookup;match goal with R:evaluate(?p,set_locals ?ls(dec_clock s))=(Some(panSem.Return _),?z) |- _=>pose proof(ProofBatch0064.Qalc.YdhD f Read vs p ls _ Lookup(set_locals ls(dec_clock s))z _ C R)as Eq end.
apply(Same s);[exact Eq|exact Prior].
- apply bool_decide_spec in Name;subst f;pose proof(Yal _ _ _ _ _ _ _ _ _ C(proj1 QanX.storage_frame_decls)Lookup)as ->.
match goal with R:evaluate(_,?st)=(Some(panSem.Return ?ret),?z) |- _=>apply(Same z);[reflexivity|exact(Ydv3 start st z cache h out sec region ret M B Constants P S Visit Floor Nib(Same s st eq_refl Prior)R)]end. }
destruct(Ydn2 Ydv6 u Own leaf bound Same Atom Bind Y04 caller(proj1 loop_check)Init Site)as[(_&Done)|(p&s&Leaf&Reach&Prior&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&t&Edge&Route)];[exact Prior|].
pose proof(proj1(forallb_forall _ _)(proj2(proj2 loop_check))p(lreach_sub _ _ _ _ Reach))as Clear.
cbn beta in Clear;rewrite Leaf in Clear;cbn[negb orb]in Clear.
pose proof(lreach_sub _ _ _ _ Route)as In;exfalso;destruct Edge;try discriminate;match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In Y04 xs)end;try solve[cbn[subs List.tl];exact In|cbn[subs List.tl];apply in_app_iff;auto|destruct(negb _)in In;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear Y04 Incl)as Bad;discriminate Bad.
Qed.
End QapI.
Module QapJ.
Import Base Classical.
Import words.
Import panSem.
Import Qalj Qali Qalg QaQ Qwp QAr Qaa Qae QGF.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import Qamp QamA QT.
Import Ast.
Import Qat QaJ QjR QkH QU QaS QQ QJ ProtectedGlobal Qag Qad.
Import Qans Qap5.
Theorem YdvA {F}(s t:state 64 F)h hp out root sec live kinds row key value ret:YnN s h hp out root sec live kinds ->YhG s(w2n hp)(OutsideInterval(Yg2 out)(w2n h)(w2n h+16))live kinds ->mapped s ->w2n hp<=w2n Yy ->Ybl s hp row ->Ya s(strlit "t")(Yo row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value -> (forall a,YEe s h hp root sec live kinds a ->YFW hp row a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YRf t h out sec.
Proof.
intros Graph Paths M Lim Ready T KeyArg V Apart Run.
pose proof(proj1 Graph)as Hp;pose proof Graph as(_&_&_&_&_&_&Blocks&_).
assert(Alloc:YaJ(w2n hp)(globals s))by(exists hp;split;[exact Hp|lia]).
destruct(YIQ(w2n hp)s t _ M Alloc Run Logic.I)as(next&Next&Rise&_).
set(writes:=fun a=>~YEe s h hp root sec live kinds a).
assert(Change:Ywz writes(memory s)(memory t)).
{ intros a Off;apply(Ydun s t hp row key value ret a Ready Hp Lim M T KeyArg V Run),Apart.
destruct(classic(YEe s h hp root sec live kinds a));[assumption|contradiction]. }
assert(Nodes:YiR(cells(YQk h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:YiR(cells(YcGF h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:YiR(Ydig s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
assert(Hash:FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch")).
{ exact(Yao _ _(proj1 mpt_scratch_checks)(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run). }
pose proof(Ydih s t h hp next out root sec live kinds(Yh guestFn_htab_set) (Some(panSem.Return ret))writes Graph Next Rise Hash Run Change Nodes Head Slices)as End.
exists next,root,live,kinds;split;[exact End|split;[destruct End as(_&_&_&_&_&_&_&_&_&_&_&E&_);exact E|]].
intros n In K digits len P L a Cell.
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;refine(Nodes(n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;cbn[Yc6]in Fit|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L.
exact(proj2 Paths n In K digits len P L a Cell).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QanD Qamr Qamq Qamp QamG QamE QanR Qae Qan2 Qan0 Qamz QanE Qamw Qan1 Qali QamA QGF Qai QJ SiteTracker QQ QG QY QT QU Qad.
Import Qb6 Qjy QanW QgM Qab QanY Qanc Qanr Qans Qpl QaJ Qat Qr8 QAl QbP Qac QxW Qlc.
Open Scope N_scope.
Import Qant.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YdvB {F}(start:state 64 F):Prop:=forall en s caller h out,reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->lreach account_tail s Y04 caller ->YRf caller h out(n2w 1) ->exists hp root live kinds row,Ya caller(strlit "cache")(Yo row) /\ YnN caller h hp out root(n2w 1)live kinds/\ YhG caller(w2n hp)(OutsideInterval(Yg2 out)(w2n h)(w2n h+16))live kinds/\ Ybl caller hp row/\ forall a,YEe caller h hp root(n2w 1)live kinds a ->YFW hp row a.
Theorem YdvC {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Yhl start ->YdvB start ->Ydqd start.
Proof.
intros M B Constants P S Sites Rows en s h out Outer Visit H.
pose proof(reached_trans _ _ _ _ _ _ Outer(Y8 _ _ _ _ Visit))as Tail.
refine(YdqL start en s h out(n2w 1)M B Sites Outer Visit H _ _).
2:{ intros u t ret At Run Own;exact(YdrW start u t h out(n2w 1)ret M B Constants P S(reached_trans _ _ _ _ _ _ Tail At)Own Run). }
intros caller t At Own Run;destruct(Rows en s caller h out Outer Visit H At Own)as(hp&root&live&kinds&row&Tab&Graph&Paths&Ready&Apart).
pose proof(reached_trans _ _ _ _ _ _ Tail(Y8 _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as MC.
destruct Qant.cache_heap_checked as(W&I).
destruct(YCP _ W I eq_refl eq_refl eq_refl start caller Y04 M B eq_refl Site)as(old&Ptr&_&Lim&_).
pose proof(proj1 Graph)as Hp;unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(call_none _ _ _ _ Run)as(body&ls&rt&ret&last&Enter&Exec& ->).
let args:=eval hnf in Y04 in lazymatch args with Call _ _ ?xs=>set(av:=xs)end.
destruct(YdG caller _ av body ls rt _ _ _ 0%nat _ _(proj1 MC)Enter Qant.table_decl eq_refl eq_refl)as(tab& -> &Addr&T).
change(FLOOKUP(locals caller)(strlit "cache")=Some(ValWord tab))in Addr;rewrite Tab in Addr;injection Addr as<-.
destruct(YdG caller _ av _ ls rt _ _ _ 1%nat _ _(proj1 MC)Enter Qant.table_decl eq_refl eq_refl)as(key&_&_&K).
destruct(YdG caller _ av _ ls rt _ _ _ 2%nat _ _(proj1 MC)Enter Qant.table_decl eq_refl eq_refl)as(value&_&_&V).
set(entry:=set_locals ls(dec_clock caller)).
assert(Row:Ybl entry hp row).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Ymt caller entry hp hp _ _ _(table_lanes row)_ Content(N.le_refl _)Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
exact(YdvA(set_locals ls(dec_clock caller))last h hp out root(n2w 1)live kinds row key value ret Graph Paths MC Lim Row T K V Apart Exec).
Qed.
End QapJ.
