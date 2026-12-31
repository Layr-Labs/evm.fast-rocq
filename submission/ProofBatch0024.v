From Candidate Require Import ProofBatch0001 ProofBatch0000 ProofBatch0006 ProofBatch0004 ProofBatch0023 ProofBatch0007 ProofBatch0002 ProofBatch0009 ProofBatch0014 ProofBatch0010 ProofBatch0005 ProofBatch0012 ProofBatch0008 ProofBatch0013 ProofBatch0019 ProofBatch0003 ProofBatch0017 ProofBatch0018 ProofBatch0020 ProofBatch0021 ProofBatch0022.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations Parameters.
From InitE.Guest Require Ast GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
Module Qac.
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
Import QED QT QQ.
Open Scope N_scope.
Import asm.
Import QaZ QE6 QbY QaB.
Local Opaque evaluate.
Definition Yazm:exp 64:=Cmp Equal(local_arg "n") (panLang.Const(n2w 1)).
Definition Yazn:prog 64:=Assign Local(strlit "j") (local_arg "m").
Definition short_finish:prog 64:=Seq(panLang.Store(local_arg "r") (local_arg "k")) (panLang.Return(panLang.Const(n2w 0))).
Definition Yazo:prog 64:=Dec(strlit "d")One(panLang.Load One(local_arg "v")) (Dec(strlit "k")One(panLang.Const(n2w 0)) (Seq Yazn(Seq Ya7k short_finish))).
Definition Yazp:=match Yh guestFn_divmnu with Dec _ _ _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Definition Yazq:=Seq(If Yazm Yazo panLang.Skip)Yazp.
Example div_dispatch_shape:Yh guestFn_divmnu=Dec(strlit "i")One(panLang.Const(n2w 0)) (Dec(strlit "j")One(panLang.Const(n2w 0))Yazq).
Proof. reflexivity. Qed.
Fixpoint ends_with_return(p:prog 64) :=match p with|panLang.Return _=>true|Dec _ _ _ b|Seq _ b=>ends_with_return b|_=>false end.
Lemma Yazr {F} p:ends_with_return p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Check st fin E.
- destruct(YdV _ _ _ _ _ _ E)as(val&u&_&Body&_);exact(IHp Check _ _ Body).
- destruct(Ya1 _ _ _ _ E)as(u&_&Body);exact(IHp2 Check _ _ Body).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];discriminate.
Qed.
Import QJ.
Lemma path_mapped {F} root(s:state 64 F)p t:mapped s ->reached root s p t ->mapped t.
Proof.
intros M R;induction R;[exact M|];destruct H;try exact IHR;match goal with E:evaluate(_,?src)=(_,?dst) |- _=>exact(YI _ src dst _ E IHR)end.
Qed.
End Qac.
Module Qa6B.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT.
Open Scope N_scope.
Import Ast.
Import QmH QJ Qa2u QbQ QfV Qa3W Qa68.
Definition inverse_body:=Yh guestFn_fq12_inv.
Definition Yazs(post:N)(p:prog 64):option N:=match p with|While(panLang.Const _)_=>Some YazJ|While _ _=>Some post|_=>None end.
Definition Yazt:=match marked_regions(Yazs 0)inverse_body with _::(p,_)::_=>p|_=>panLang.Skip end.
Abbreviation final_loop_quote:= (YmK(YaN YAd)2 Yazt).
Definition Yazu:=37876.
Abbreviation inverse_quote:= (region_quote(Yazs Yazu) (fun _ _=>None) (YaN YAd)inverse_body).
Definition Yazv:=177627395532729877925206767894319362694054.
Local Opaque Yazt YOc YazJ region_quote YaN YAd inverse_body.
End Qa6B.
Module Qa6C.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QRh.
Open Scope N_scope.
Import Ast.
Import QJ Qa2v Qa3b Qa3d Qa3W QaN.
Import extra.
Import Qko QPl Qa2v Qa3W Qa3b Qa2Z Qa24 Qgt Qa2d.
Definition Yazw {F} (s:state 64 F)n:=exists a b qb x y tmp lead inv v,n<13/\lead<YhS/\YaUF lead inv/\YBl a b/\YBl qb a/\YBl qb b/\ YaX6 s a b qb n lead inv/\FLOOKUP(locals s)(strlit "d0")=Some v/\Y0Z s a 13 v/\ Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\ w2n tmp+416<dimword 64/\w2n a+416<dimword 64/\YL1 tmp a.
Definition Yazx(p:prog 64):Prop:=forall F(s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Lemma Yazy key sh f args p:Yazx p ->Yazx(DecCall key sh f args p).
Proof. intros Free F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z];[destruct r|];try discriminate E.
destruct(_&&_)%bool in E;[|discriminate E];destruct(evaluate(p,_))as[r u]eqn:Run;injection E as ->_;exact(Free _ _ _ Run).
Qed.
Lemma Yazz key sh e p:Yazx p ->Yazx(Dec key sh e p).
Proof. intros Free F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:Run;injection E as ->_;exact(Free _ _ _ Run).
Qed.
Lemma Yb00 a b:Yazx a ->Yazx b ->Yazx(Seq a b).
Proof. intros A B F;exact(@YaPR F a b(A F)(B F)). Qed.
Lemma Yb01:Yazx YFe.
Proof.
repeat first[apply Yazy|apply Yazz|apply Yb00|solve[intros F;apply YaIS]|solve[intros F;apply YEU;reflexivity]|solve[intros F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]|vs|nm vs]|];try discriminate E;destruct(negb _)in E;rewrite evaluate_eqn in E;discriminate E]].
Qed.
End Qa6C.
Module Qa6D.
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
Import QU QdP QT QaO Qmu QaB QaZ Qdc.
Open Scope N_scope.
Definition Yb02(i:nat)(p:prog 64):=List.nth i(outer_loops p) (Const(n2w 0),panLang.Skip).
Definition Yty:=Yb02 0(Yh guestFn_sort_elems).
Definition YPs:=Yb02 0(snd Yty).
Definition Y3K:=Yb02 0(snd YPs).
Definition Yb03:=Yb02 1(snd YPs).
Definition Yb04:=Yb02 2(snd YPs).
Definition cursor:=strlit "k".
Definition Yb05:=match snd Yty with Dec _ _ _(Seq p _) =>p|_=>panLang.Skip end.
Definition Yb06:=Assign Local(strlit "width") (Panop Mul[loc "width";Const(n2w 2)]).
Definition Yb07:=Dec(strlit "swap")One(loc "src") (Seq(Assign Local(strlit "src")(loc "dst"))(Seq(Assign Local(strlit "dst")(loc "swap"))Yb06)).
Lemma Yb08:snd Yty=Dec(strlit "left")One(Const(n2w 0)) (Seq Yb05 Yb07).
Proof. reflexivity. Qed.
Lemma kept_word {F} key p(s t:state 64 F)w:QaO.framed key p=true ->evaluate(p,s)=(None,t) ->Ya s key w ->Ya t key w.
Proof. intros Safe E W;unfold Ya;rewrite(Ybf _ _ Safe _ _ _ E I);exact W. Qed.
Lemma assigned_value {F} key e(s t:state 64 F)w:eval s e=Some(ValWord w) ->evaluate(Assign Local key e,s)=(None,t) ->Ya t key w.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite W in E.
destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate].
unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
Lemma Yb09 {F} (s t:state 64 F)width:Ya s(strlit "width")width ->evaluate(snd Yty,s)=(None,t) ->Ya t(strlit "width") (width*n2w 2)%w.
Proof.
intros W Run;rewrite Yb08 in Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&out&V&SeqRun& ->);apply Ycw;[discriminate|].
destruct(Ya1 _ _ _ _ SeqRun)as(mid&Pre&Tail).
assert(Wm:Ya mid(strlit "width")width).
{ eapply kept_word;[|exact Pre|];[vm_compute;reflexivity|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W. }
destruct(YdV _ _ _ _ _ _ Tail)as(tmp&end_&Tmp&Swaps& ->);apply Ycw;[discriminate|].
destruct(Ya1 _ _ _ _ Swaps)as(a&A&Next).
destruct(Ya1 _ _ _ _ Next)as(b&B&Double).
assert(Wb:Ya b(strlit "width")width).
{ eapply kept_word;[|exact B|];[reflexivity|];eapply kept_word;[|exact A|];[reflexivity|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Wm. }
eapply assigned_value;[|exact Double];cbn[loc eval extra.OPT_MMAP];rewrite Wb;reflexivity.
Qed.
Definition Yb0A key:=If(Cmp Lower(loc "n") (Var Local key)) (Assign Local key(loc "n"))panLang.Skip.
Definition Yb0B key x y tail:=Dec key One(Op Add[Var Local x;Var Local y]) (Seq(Yb0A key)tail).
Lemma Yb0C {F} key(s t:state 64 F)limit value:key<>strlit "n" ->Ya s(strlit "n")limit ->Ya s key value ->evaluate(Yb0A key,s)=(None,t) ->Ya t key(if w2n limit<? w2n value then limit else value) /\ (forall k,k<>key ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros Diff N V E;unfold Yb0A in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval loc]in E;rewrite N,V in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;destruct(w2n limit<?w2n value).
- change(evaluate(Assign Local key(loc "n"),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body loc eval]in E;rewrite N in E.
destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate].
unfold Ya;cbn[set_kvar set_var set_locals locals];split;rewrite FLOOKUP_UPDATE||idtac.
+destruct(decide(key=key));congruence.
+intros k K;rewrite FLOOKUP_UPDATE;destruct(decide(key=k));congruence.
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;auto.
Qed.
Lemma Yb0D {F} key x y body(s t:state 64 F)a b n:key<>strlit "n" ->Ya s x a ->Ya s y b ->Ya s(strlit "n")n ->evaluate(Yb0B key x y body,s)=(None,t) ->exists mid out,evaluate(body,mid)=(None,out) /\ t=YcU s out key/\ Ya mid key(if w2n n<?w2n(a+b)%w then n else(a+b)%w) /\ (forall k,k<>key ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
Proof.
intros Diff A B N E;destruct(YdV _ _ _ _ _ _ E)as(v&z&V&SQ&End).
cbn[eval extra.OPT_MMAP]in V;rewrite A,B in V.
change(Some(ValWord(a+(b+n2w 0))%w)=Some v)in V;rewrite(proj1 WORD_ADD_0)in V;injection V as<-.
destruct(Ya1 _ _ _ _ SQ)as(mid&C&Tail).
set(entry:=set_var key(ValWord(a+b)%w)s)in*.
assert(Kept:forall k,k<>key ->FLOOKUP(locals entry)k=FLOOKUP(locals s)k)by(intros k K;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=k));congruence).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Kept by congruence;exact N).
assert(Ve:Ya entry key(a+b)%w)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(Yb0C key entry mid n _ Diff Ne Ve C)as(Vm&Rest).
exists mid,z;split;[exact Tail|split;[exact End|split;[exact Vm|intros k K;rewrite Rest,Kept by exact K;reflexivity]]].
Qed.
Definition Yb0E:=match snd YPs with Dec _ _ _(Seq _(Dec _ _ _(Seq _ tail)))=>tail|_=>panLang.Skip end.
Lemma Yb0F:snd YPs=Yb0B(strlit "mid")(strlit "left")(strlit "width") (Yb0B(strlit "right")(strlit "mid")(strlit "width")Yb0E).
Proof. reflexivity. Qed.
Definition YAf(parts:exp 64*prog 64):=While(fst parts)(snd parts).
Definition Yb0G:=Assign Local(strlit "left")(loc "right").
Lemma Yb0H {F} (s t:state 64 F)right:Ya s(strlit "right")right ->evaluate(Yb0E,s)=(None,t) ->Ya t(strlit "left")right.
Proof.
intros R Run;change Yb0E with(Dec(strlit "i")One(loc "left") (Dec(strlit "j")One(loc "mid") (Dec(strlit "k")One(loc "left") (Seq(YAf Y3K)(Seq(YAf Yb03)(Seq(YAf Yb04)Yb0G))))))in Run.
do 3(lazymatch type of Run with evaluate(Dec ?key _ _ _,?st)=_=>let v:=fresh "v" in let out:=fresh "out" in let V:=fresh "V" in let Next:=fresh "Next" in destruct(YdV _ _ _ _ _ _ Run)as(v&out&V&Next& ->);apply Ycw;[discriminate|];assert(Rn:Ya(set_var key v st)(strlit "right")right)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R);clear R;rename Rn into R;clear Run;rename Next into Run end).
do 3(let mid:=fresh "middle" in destruct(Ya1 _ _ _ _ Run)as(mid&Pre&Tail);assert(Rn:Ya mid(strlit "right")right)by(eapply kept_word;[|exact Pre|exact R];vm_compute;reflexivity);clear R Pre;rename Rn into R;clear Run;rename Tail into Run).
eapply assigned_value;[|exact Run];exact R.
Qed.
Definition clipped n a b:word 64:=if w2n n<?w2n(a+b)%w then n else(a+b)%w.
Lemma Yb0I {F} (s t:state 64 F)left width n:Ya s(strlit "left")left ->Ya s(strlit "width")width ->Ya s(strlit "n")n ->evaluate(snd YPs,s)=(None,t) ->Ya t(strlit "left")(clipped n(clipped n left width)width).
Proof.
intros L W N Run;rewrite Yb0F in Run.
destruct(Yb0D(strlit "mid")_ _ _ _ _ _ _ _ ltac:(discriminate)L W N Run)as(a&b&Next& -> &Mid&Frame).
assert(Wa:Ya a(strlit "width")width)by(unfold Ya;rewrite Frame by discriminate;exact W).
assert(Na:Ya a(strlit "n")n)by(unfold Ya;rewrite Frame by discriminate;exact N).
destruct(Yb0D(strlit "right")_ _ _ _ _ _ _ _ ltac:(discriminate)Mid Wa Na Next)as(c&d&End& -> &Right&_).
apply Ycw;[discriminate|];apply Ycw;[discriminate|];exact(Yb0H _ _ _ Right End).
Qed.
Lemma Yb0J n a b:w2n a+w2n b<18446744073709551616 ->w2n(clipped n a b)=N.min(w2n n)(w2n a+w2n b).
Proof.
intro Fit;assert(V:w2n(a+b)%w=w2n a+w2n b)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;exact Fit).
unfold clipped;rewrite V;destruct(N.ltb_spec(w2n n)(w2n a+w2n b));rewrite ?V;lia.
Qed.
Theorem Yb0K {F} (s t:state 64 F)left width n:Ya s(strlit "left")left ->Ya s(strlit "width")width ->Ya s(strlit "n")n ->w2n left<w2n n ->0<w2n width<=4294967296 ->w2n n<=4294967296 ->evaluate(snd YPs,s)=(None,t) ->exists next,Ya t(strlit "left")next/\ w2n next=N.min(w2n n)(w2n left+2*w2n width) /\ w2n left<w2n next.
Proof.
intros L W N Less Width Size Run;eexists;split;[exact(Yb0I _ _ _ _ _ L W N Run)|].
assert(M:w2n(clipped n left width)=N.min(w2n n)(w2n left+w2n width))by(apply Yb0J;lia).
rewrite Yb0J by lia;rewrite M;lia.
Qed.
End Qa6D.
Module Qnz.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QQ QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX Qe7 QSX.
Import words.
Import QcZ QQ QaR.
Import Parameters.
Definition Yb0L {F} (g:exp 64)(s:state 64 F):=exists w,eval s g=Some(ValWord w) /\ w<>n2w 0.
Definition Yb0M {F} root(start:state 64 F)g p(next:state 64 F ->state 64 F->Prop):=forall s t,reached root start(While g p)s ->mapped s ->Yb0L g s ->clock s<>0 ->evaluate(p,dec_clock s)=(None,t) ->Yb0L g t ->next s t.
Definition Yb0N:=2^64.
Definition YNv {F} (s:state 64 F)key:=Yu0 w2n s(strlit key).
Definition address_rank {F} key(s:state 64 F):=Yb0N-YNv s key.
Definition scratch_index n:=N.min(scratchEnd-scratchStart)(n-scratchStart).
End Qnz.
Module QmA.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qbu QbQ Qbe QZd Qoa Qmu Qlx Qko Qdf Qap.
Open Scope N_scope.
Definition Yb0O:=List.map strlit["key_to_nibbles";"mpt_nibble_key";"mpt_fail";"scratch_mark";"scratch_release";"node_hash_cached"].
Definition Yb0P:=fold_left YQ2 Yb0O Yaux.
Definition Yb0Q tab extra f:=normal_quote_using(fun _ _=>Some extra) (YaN tab)(Yh f).
Import Qbu Qlx.
Definition Yb0R:=4621034552769848181339238339137038637334541.
Definition Yb0S:=9242069085572688670675209568354012160327698.
Definition Yb0T:=207414727900823564752229649694701785248421386722984913.
Definition Yb0U:=List.map strlit["_mpt_delete_node";"node_rlp";"node_hash";"mpt_set";"mpt_root"].
Import Qbq.
Local Opaque Yi Yb0R Yb0S Yb0T.
Lemma Yb0V {F} root(start:state 64 F):Yik root start(YaN Yb0P).
Proof.
apply(Ypf YQ2(fun m=>Yik root start(YaN m)) (YarX root start)).
intros f ps p sh n D Q;apply YdP;exact(Yauy _ _ _ _ _ D Q).
Qed.
Definition Ydw:=outer_step guestFn__mpt_insert_node.
Lemma Yb0W {F}:@Yb9 F YF Ydw(Ym9 Ydw YaDz).
Proof. apply Yaj5;[vm_compute;reflexivity|exact(proj1(@YaE4 F))]. Qed.
Lemma Yb0X {F}:@Yb9 F YF YjA(Ym9 YjA YaE0).
Proof. apply Yaj5;[vm_compute;reflexivity|exact(proj1(proj2(@YaE4 F)))]. Qed.
Lemma Yb0Y {F}:@Yb9 F YF YqU(Ym9 YqU YaE1).
Proof. apply Yaj5;[vm_compute;reflexivity|exact(proj1(proj2(proj2(@YaE4 F))))]. Qed.
Lemma Yb0Z {F}:@Yb9 F YF Yiw(Ym9 Yiw YaE2).
Proof. apply Yaj5;[vm_compute;reflexivity|exact(proj2(proj2(proj2(@YaE4 F))))]. Qed.
End QmA.
Module QYC.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import QN QT QyQ Qvv Qer FrameIterationWork QbU QaF Qab QU Qa6.
Open Scope N_scope.
Import extra.
Import panLang.
Import panProps.
Import QbY Qcn Qap QaA Qa5 QaR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qlg QaB QfC.
Lemma Yb0a {F} (s t:state 64 F)k:code s=Yi ->evaluate(Yz,s)=(None,t) ->source_work YF Yz s=Some k ->FLOOKUP(locals t)(strlit "go")=FLOOKUP(locals s)(strlit "go").
Proof.
intros C E W;destruct(YTW s t E)as(b&B).
destruct(YgS _ _ _ _ C B E W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- reflexivity.
- destruct(YCQ _ _ _ _ _ Handler H)as(vs&p&ls&sh&rv&fin&n&_&_&_&_& -> &_).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yb0b {F} (s t:state 64 F)key name:key<>name ->FLOOKUP(locals(YcU s t key))name=FLOOKUP(locals t)name.
Proof.
intro D;unfold YcU;cbn[set_locals locals];unfold res_var.
destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.
Lemma Yb0c {F} (s t:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->YbE s t k \/eval t Yaq=eval s Yaq.
Proof.
intros C E W.
destruct(YahQ _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YQv _ _ _ _ _ Body B)as(mid&j&h&Select&J&Finish&H& ->).
destruct(YahR _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- left;exists mid,fin,h;split;[exact Select|split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
- right;assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahW(Ybg(YaX s)pc)u n C Call N).
unfold Ybg,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last;apply Ycw;[discriminate|apply Ycw;[discriminate|exact D]]. }
destruct(YahV last fin h Dl Finish H)as(-> &_).
unfold Yaq;cbn[eval];rewrite Yb0b by discriminate;unfold last;rewrite !Yb0b by discriminate.
rewrite(Yb0a(Ybg(YaX s)pc)u n C Call N);unfold Ybg,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QYC.
Module Qa6E.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaN QaO QaB QJ Qgt QYC.
Open Scope N_scope.
Definition Yb0d(keys:list mlstring)name:=negb(existsb(fun x=>bool_decide(x=name))keys).
Fixpoint check_local_post(marks:prog 64->bool)keys(p:prog 64):bool:=if marks p then true else match p with|Seq a b|If _ a b=>check_local_post marks keys a&&check_local_post marks keys b|Dec k _ _ b|DecCall k _ _ _ b=>Yb0d keys k&&check_local_post marks keys b|_=>forallb(fun k=>framed k p)keys end.
Section LocalPost.
Context {F:Type} (root:prog 64) (start:state 64 F) (keys:list mlstring) (P:state 64 F->Prop) (keep:forall s t,YB0 keys s t->P s->P t) (marks:prog 64->bool) (marked:forall p s t,marks p=true->reached root start p s->evaluate(p,s)=(None,t)->P s->P t).
Lemma Yb0e k(s t:state 64 F):Yb0d keys k=true ->P t ->P(YcU s t k).
Proof.
intros K;apply keep;intros key In;apply Yb0b;intro Eq;subst key.
unfold Yb0d in K;apply Bool.negb_true_iff in K.
assert(existsb(fun x=>bool_decide(x=k))keys=true)by(apply existsb_exists;exists k;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Local Opaque evaluate.
Theorem Yb0f p:check_local_post marks keys p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;intro C;cbn[check_local_post]in C;match type of C with context[if ?test then true else _]=>destruct test eqn:Mark end;try solve[intros;eapply marked;eassumption].
all:try solve[intros st t R E;apply keep;intros k In;apply forallb_forall with(x:=k)in C;[exact(Ybf k _ C st t None E I)|exact In]].
all:apply Bool.andb_true_iff in C as[A B];intros st t R E Old.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[v|]eqn:Val;[|discriminate].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_))as[r z]eqn:T;injection E as -> <-.
apply(Yb0e m st z A);eapply(IHp B);[eapply reached_child;[exact R|eapply dec_run;[exact Val|exact Sh]]|exact T|].
apply(keep st);[exact(unshadowed keys m st st v(proj1(Bool.negb_true_iff _)A))|exact Old].
- destruct(Yqz _ _ _ _ E)as(u&L&T);eapply(IHp2 B);[eapply reached_child;[exact R|eapply seq_right_run;exact L]|exact T|].
apply(IHp1 A st u);[eapply reached_child;[exact R|constructor]|exact L|exact Old].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[w]| | ]|]eqn:Val;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R(branch_run e p1 p2 st w Val))as Here.
destruct(negb _)eqn:Which;[exact(IHp1 A st t Here E Old)|exact(IHp2 B st t Here E Old)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate];destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(pc,set_locals ls(dec_clock st)))as[[exit|]u]eqn:Call;[destruct exit|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Run;injection E as -> <-.
apply(Yb0e m st z A);eapply(IHp B);[eapply reached_child;[exact R|exact(continuation_run m s m0 l p st pc ls rt v u(ex_intro _ vs(conj Args(conj L Clock)))Call S T)]|exact Run|].
eapply(keep st);[eapply unshadowed;exact(proj1(Bool.negb_true_iff _)A)|exact Old].
Qed.
End LocalPost.
End Qa6E.
Module Qa6F.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA Qnz QaN QJ QcZ QU Qnt.
Open Scope N_scope.
Definition Yb0g(delta:exp 64):prog 64:=Seq(Assign Local(strlit "next_level")(Op Add[Var Local(strlit "level");delta])) (Assign Local(strlit "go")(panLang.Const(n2w 1))).
Definition advance_arg(p:prog 64):option(exp 64):=match p with|Seq(Assign Local k(Op Add[Var Local l;d])) (Assign Local g(panLang.Const w))=>if bool_decide(k=strlit "next_level" /\l=strlit "level" /\g=strlit "go" /\w=n2w 1)then Some d else None|_=>None end.
Definition Yb0h {F} (s:state 64 F):=inactive(strlit "go")s \/YNv s "level"<YNv s "next_level".
Definition Yb0i:=map strlit["go";"level";"next_level"].
Lemma Yb0j {F} (s t:state 64 F):YB0 Yb0i s t ->Yb0h s ->Yb0h t.
Proof.
intros Keep;unfold Yb0h,inactive,YNv,Yu0,Ya;rewrite(Keep(strlit "go")ltac:(left;reflexivity)),(Keep(strlit "level")ltac:(right;left;reflexivity)), (Keep(strlit "next_level")ltac:(right;right;left;reflexivity));tauto.
Qed.
Local Opaque evaluate.
Definition Yq5:=match Ydw with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq p _)))))=>p|_=>panLang.Skip end.
End Qa6F.
Module Qa6G.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA QaN QJ.
Open Scope N_scope.
Import QaR.
Local Opaque evaluate.
Definition YT2:=match Ydw with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq _ p)))))=>p|_=>panLang.Skip end.
Definition Yb0k:=Assign Local(strlit "level")(Var Local(strlit "next_level")):prog 64.
End Qa6G.
Module Qa6H.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QaO QJ QcZ QU QN.
Open Scope N_scope.
Import Ast.
Import QT Qa1 QaO Qdc Qa3D Qep Qax.
Definition Yb0l:=Cmp Lower(Var Local(strlit "i"))(Var Local(strlit "n")):exp 64.
Definition Yb0m:=match Yh guestFn_common_prefix_length with DecCall _ _ _ _(Dec _ _ _(Seq(While _ p)_))=>p|_=>panLang.Skip end.
Local Opaque evaluate Yi.
Lemma Yb0n {F} (s t:state 64 F)i v:Ya s(strlit "i")i ->evaluate(Yb0m,s)=(Some(panSem.Return v),t) ->v=ValWord i.
Proof.
intros I0 E;unfold Yb0m in E;cbn[Yh guestFn_common_prefix_length body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| | ]|];try discriminate;destruct(negb _).
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;rewrite I0 in E;destruct(_<=?_)in E;[injection E as ->_;reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];discriminate.
Qed.
Lemma Yb0o {F} (s t:state 64 F)n v:Ya s(strlit "n")n ->evaluate(While Yb0l Yb0m,s)=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\w2n w<w2n n.
Proof.
remember(clock s)as k eqn:K;revert s K;induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s ->N0 E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s _)as[[[w]| | ]|]eqn:G;try discriminate;destruct(bool_decide(w=n2w 0))eqn:Z;[discriminate|].
destruct(clock s=?0)eqn:K;[discriminate|apply N.eqb_neq in K].
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(lower_true _ _ _ _ G Nz)as(i&bound&I0&Upper&Less).
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord bound))in Upper;rewrite N0 in Upper;injection Upper as<-.
destruct(evaluate(Yb0m,dec_clock s))as[[exit|]u]eqn:R;[destruct exit|];try discriminate E.
all:try solve[injection E as<- _;exists i;split;[exact(Yb0n(dec_clock s)u i _ I0 R)|exact Less]].
all:pose proof(evaluate_clock _ _ _ _ R)as Clock;cbn[clock dec_clock set_clock]in Clock;apply(IH(clock u)ltac:(lia)u eq_refl);[unfold Ya;rewrite(Ybf(strlit "n")Yb0m eq_refl(dec_clock s)u _ R I);exact N0|exact E].
Qed.
Lemma Yb0p {F} (s t:state 64 F)n v:Ya s(strlit "n")n ->evaluate(Seq(While Yb0l Yb0m) (panLang.Return(Var Local(strlit "n"))),s)=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\w2n w<=w2n n.
Proof.
intros N0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Yb0l Yb0m,s))as[[r|]u]eqn:R.
- injection E as ->_;destruct(Yb0o _ _ _ _ N0 R)as(w&V&B);exists w;split;[exact V|lia].
- apply Yuw in E;cbn[eval]in E;rewrite(Ybf(strlit "n") (While Yb0l Yb0m)eq_refl s u None R I),N0 in E.
exists n;injection E as<-;split;reflexivity.
Qed.
Lemma Yb0q:FLOOKUP Yi(strlit "min")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_min,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yb0r {F} (s t:state 64 F)al bl out:code s=Yi ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->evaluate(Yh guestFn_common_prefix_length,s)=(Some(panSem.Return out),t) ->exists w,out=ValWord w/\w2n w<=w2n al/\w2n w<=w2n bl.
Proof.
intros Code Al Bl E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&end_&Args&Look&Call&Tail&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "al");Var Local(strlit "bl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Al,Bl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Code,Yb0q in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(A:Ya en(strlit "a")al/\Ya en(strlit "b")bl)by(unfold en,Ya;split;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
change(evaluate(Yh guestFn_min,en)=(Some(panSem.Return val),z))in Call.
rewrite(YadN en al bl(proj1 A)(proj2 A))in Call;injection Call as<- _.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i&u& [= <-] &Scan&_).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in Scan end.
assert(N0:Ya entry(strlit "n")(YTc true al bl))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yb0p entry u _ _ N0 Scan)as(w&Val&B);exists w;split;[exact Val|].
unfold YTc in B;destruct(N.ltb_spec(w2n al)(w2n bl));lia.
Qed.
End Qa6H.
Module Qa6I.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QJ QU QN.
Open Scope N_scope.
Import Ast.
Import QT Qa3D.
Import list.
Import Qa6H.
Definition Yb0s:list(exp 64):=[Var Local(strlit "seg");Var Local(strlit "sl");Op Add[Var Local(strlit "key");Var Local(strlit "level")];Op Sub[Var Local(strlit "klen");Var Local(strlit "level")]].
Example prefix_decl:FLOOKUP Yi(strlit "common_prefix_length")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_common_prefix_length,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma Yb0t {F} (s u:state 64 F)pc ls rt val seg sl key level klen:code s=Yi ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")klen ->QJ.entry_call s(strlit "common_prefix_length")Yb0s pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\w2n w<=w2n sl/\w2n w<=w2n(klen-level)%w.
Proof.
intros Code Seg Sl Key Level Len(vs&Args&L&Clock)Run.
unfold Yb0s in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Sl,Key,Level,Len in Args.
change(Some[ValWord seg;ValWord sl;ValWord(key+(level+n2w 0))%w;ValWord(klen-level)%w]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in L;rewrite Code,prefix_decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
apply(Yb0r en u sl(klen-level)%w val Code);[| |exact Run].
all:unfold en,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qa6I.
Module Qa6J.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QJ QN.
Open Scope N_scope.
Import Ast.
Import QT Qa3D.
Import list.
Import Qa6F.
Local Opaque evaluate Yi.
Definition Yb0u:=match Yq5 with|If _ _(Dec _ _ _(Seq _(Seq _(If _ _(If _ ext branch)))))=>(ext,branch) |_=>(panLang.Skip,panLang.Skip)end.
Definition Yb0v:=fst Yb0u.
Definition Yb0w:=snd Yb0u.
Definition Yb0x:=match Yb0v with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(If _ p _)))=>p|_=>panLang.Skip end.
Definition Yb0y:=match Yb0w with If _ _(Dec _ _ _ p)=>p|_=>panLang.Skip end.
End Qa6J.
Module Qsy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6E QaN QaO QaB QJ QYC QU QN.
Open Scope N_scope.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F QaZ.
Local Opaque evaluate Yi.
Import QaR.
Lemma Yb0z {F} p(s t:state 64 F):forallb(fun k=>framed k p)Yb0i=true ->evaluate(p,s)=(None,t) ->Yb0h s ->Yb0h t.
Proof.
intros C E;apply Yb0j;intros k H;apply forallb_forall with(x:=k)in C;[exact(Ybf k p C s t None E I)|exact H].
Qed.
Lemma Yb10 {F} k(s t:state 64 F):Yb0d Yb0i k=true ->Yb0h t ->Yb0h(YcU s t k).
Proof.
intros Good;apply Yb0j;intros key H;apply Yb0b;intros ->.
unfold Yb0d in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))Yb0i=true)by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Lemma Yb11 {F} (s:state 64 F)a b x y:Ya s a x ->Ya s b y ->eval s(Cmp Equal(Var Local a)(Var Local b))=Some(ValWord(if bool_decide(x=y)then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma Yw2 {F} (s:state 64 F)node off w val:Ya s(strlit "node")node ->memory s(node+n2w off)%w=panSem.Word w ->eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some val ->val=ValWord w.
Proof.
intros Node M E;cbn[eval]in E;rewrite(Ybh _ _ _ _ Node)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _);[rewrite M in E;now injection E|discriminate].
Qed.
Lemma YHV {F} k sh fn args p(s t:state 64 F):evaluate(DecCall k sh fn args p,s)=(None,t) ->clock s<>0.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
intros Z;rewrite Z in E;discriminate.
Qed.
End Qsy.
Module Qa6K.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qnz QaN QJ Qgt QcZ QU Qnt.
Open Scope N_scope.
Import Qa6F.
Local Opaque evaluate.
Definition Yq8 {F} (s:state 64 F)cursor:=let length:=n2w(YNv s "klen"):word 64 in Yu0(fun w=>w2n(length-w)%w)s(strlit cursor).
Definition Y8e {F} (s:state 64 F):=inactive(strlit "go")s \/Yq8 s "next_level"<Yq8 s "level".
Definition cursor_keys:=map strlit["go";"level";"next_level";"klen"].
Lemma remaining_frame {F} (s t:state 64 F)key:FLOOKUP(locals t)(strlit "klen")=FLOOKUP(locals s)(strlit "klen") ->FLOOKUP(locals t)(strlit key)=FLOOKUP(locals s)(strlit key) ->Yq8 t key=Yq8 s key.
Proof. intros L K;unfold Yq8,YNv,Yu0;now rewrite L,K. Qed.
Lemma Yb12 {F} (s:state 64 F)key:Yq8 s key<Yb0N.
Proof. unfold Yq8,Yu0;destruct(FLOOKUP(locals s)(strlit key))as[[[w]| | ]|];try reflexivity;exact(w2n_lt(_:word 64)). Qed.
Lemma Yb13 {F} (s t:state 64 F):YB0 cursor_keys s t ->Y8e s ->Y8e t.
Proof.
intros Keep[Off|Less];[left;unfold inactive,Ya in*;rewrite Keep;[exact Off|cbn;tauto]|right].
rewrite(remaining_frame s t "next_level"),(remaining_frame s t "level");try exact Less;apply Keep;cbn;tauto.
Qed.
Lemma Yb14(length level step:word 64):0<w2n step<=w2n(length-level)%w ->w2n(length-(level+step))%w<w2n(length-level)%w.
Proof. intros(Pos&Bound);rewrite WORD_SUB_PLUS,word_sub_w2n by(rewrite WORD_LS;exact Bound);lia. Qed.
Lemma Yb15 {F} d(s t:state 64 F)level length step:Ya s(strlit "level")level ->Ya s(strlit "klen")length ->eval s d=Some(ValWord step) ->0<w2n step<=w2n(length-level)%w ->evaluate(Yb0g d,s)=(None,t) ->Y8e t.
Proof.
intros L K D B E;destruct(Yqz _ _ _ _ E)as(u&A&Tail).
assert(V:eval s(Op Add[Var Local(strlit "level");d])=Some(ValWord(level+step)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite L,D;change(Some(ValWord(level+(step+n2w 0))%w)=Some(ValWord(level+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite V in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate].
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;destruct(is_valid_value _ _ _ _)in Tail;[injection Tail as<-|discriminate].
right;unfold Yq8,YNv,Yu0;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,K;change(w2n(n2w(w2n length)-(level+step))%w<w2n(n2w(w2n length)-level)%w);rewrite n2w_w2n;apply Yb14;exact B.
Qed.
End Qa6K.
Module Qa6L.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6E QaN QaO QaB QJ Qgt QYC QU QN.
Open Scope N_scope.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F Qgn.
Local Opaque evaluate Yi.
Import Qa6J QaR Qbc Qa6K Qsy.
Lemma Yb16 {F} p(s t:state 64 F):forallb(fun k=>framed k p)cursor_keys=true ->evaluate(p,s)=(None,t) ->Y8e s ->Y8e t.
Proof.
intros C E;apply Yb13;intros k H;apply forallb_forall with(x:=k)in C;[exact(Ybf k p C s t None E I)|exact H].
Qed.
Lemma Yb17 {F} k(s t:state 64 F):Yb0d cursor_keys k=true ->Y8e t ->Y8e(YcU s t k).
Proof.
intros Good;apply Yb13;intros key H;apply Yb0b;intros ->.
unfold Yb0d in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))cursor_keys=true)by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Lemma Yb18 {F} a b c d(s t:state 64 F)level length step:framed(strlit "level")(Seq a(Seq b c))=true ->framed(strlit "klen")(Seq a(Seq b c))=true -> (forall u:state 64 F,(forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->eval u d=Some(ValWord step)) ->Ya s(strlit "level")level ->Ya s(strlit "klen")length ->0<w2n step<=w2n(length-level)%w ->evaluate(Seq a(Seq b(Seq c(Yb0g d))),s)=(None,t) ->Y8e t.
Proof.
intros Fr Fk Delta Lv Kl B E;destruct(Yqz _ _ _ _ E)as(u&A&T).
destruct(Yqz _ _ _ _ T)as(v&B1&Rest);destruct(Yqz _ _ _ _ Rest)as(z&C&Run).
assert(Keep:forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k H;cbn[framed]in H;apply Bool.andb_true_iff in H as[Fa H];apply Bool.andb_true_iff in H as[Fb Fc].
rewrite(Ybf k c Fc v z None C I),(Ybf k b Fb u v None B1 I);exact(Ybf k a Fa s u None A I). }
apply(Yb15 d z t level length step);[unfold Ya;rewrite(Keep _ Fr);exact Lv|unfold Ya;rewrite(Keep _ Fk);exact Kl|exact(Delta z Keep)|exact B|exact Run].
Qed.
Lemma Yb19 {F} (s t:state 64 F)level length step:Ya s(strlit "level")level ->Ya s(strlit "klen")length ->Ya s(strlit "pl")step ->0<w2n step<=w2n(length-level)%w ->evaluate(Yb0x,s)=(None,t) ->Y8e t.
Proof.
intros L K P B E;eapply Yb18 in E;[exact E|reflexivity|reflexivity| |exact L|exact K|exact B].
intros u Keep;cbn[eval];rewrite(Keep(strlit "pl")eq_refl);exact P.
Qed.
Lemma Yb1A(level length:word 64):level<>length ->1<=w2n(length-level)%w.
Proof.
intros D;destruct(N.eq_dec(w2n(length-level)%w)0)as[Zero|Nonzero];[|lia].
assert(E:(length-level)%w=n2w 0)by(rewrite<-(n2w_w2n(length-level)%w),Zero;reflexivity).
exfalso;apply D;rewrite<-(WORD_SUB_ADD length level),E,(proj2 WORD_ADD_0);reflexivity.
Qed.
Theorem Yb1B {F} (s t:state 64 F):evaluate(Yb0w,s)=(None,t) ->Y8e s ->Y8e t.
Proof.
intros E Old;let p:=eval hnf in Yb0w in change(evaluate(p,s)=(None,t))in E.
pose proof E as Test;rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
destruct(FLOOKUP(locals s)(strlit "level"))as[[[level]| | ]|]eqn:L;try discriminate Test;destruct(FLOOKUP(locals s)(strlit "klen"))as[[[len]| | ]|]eqn:K;try discriminate Test.
pose proof(Yb11 s _ _ level len L K)as Guard;destruct(bool_decide(level=len))eqn:Eq.
- rewrite(Yrb _ _ _ _ Guard)in E;eapply Yb16;[|exact E|exact Old];reflexivity.
- rewrite(Ym2 _ _ _ _ Guard)in E;destruct(YdV _ _ _ _ _ _ E)as(idx&done0&Read&Body& ->).
apply Yb17;[reflexivity|].
eapply Yb18 in Body;[exact Body|reflexivity|reflexivity|intros;reflexivity|apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact K]|].
change(0<1<=w2n(len-level)%w);split;[reflexivity|apply Yb1A;intro Same;apply Bool.not_true_iff_false in Eq;apply Eq,bool_decide_spec;exact Same].
Qed.
End Qa6L.
Module Qpo.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qko Qdf.
Open Scope N_scope.
Import QmA Qa6C.
Local Opaque Ym9 Yb0P Yb0R Yb0S Yb0T Yi evaluate.
Import QmU.
Lemma Yb1C g a b:Yazx a ->Yazx b ->Yazx(If g a b).
Proof.
intros A B F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate.
destruct(negb _);[exact(A _ _ _ E)|exact(B _ _ _ E)].
Qed.
Fixpoint Yb1D(p:prog 64):bool:=match p with|While _ _=>true|Seq a b|If _ a b=>Yb1D a&&Yb1D b|Dec _ _ _ b|DecCall _ _ _ _ b=>Yb1D b|_=>no_continue_check p end.
Lemma Yb1E p:Yb1D p=true ->Yazx p.
Proof.
induction p;try solve[intro H;intro F;apply YEU;exact H].
- intro H;apply Yazz;exact(IHp H).
- cbn[Yb1D];intros H;apply Bool.andb_true_iff in H as[A B];exact(Yb00 _ _(IHp1 A)(IHp2 B)).
- cbn[Yb1D];intros H;apply Bool.andb_true_iff in H as[A B];exact(Yb1C _ _ _(IHp1 A)(IHp2 B)).
- intros _ F;apply QmU.Yas0.
- intro H;apply Yazy;exact(IHp H).
Qed.
End Qpo.
Module Qa6M.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA Qnz QaN QaO QaB QJ Qgt QYC QcZ QU Qnt.
Open Scope N_scope.
Import Qa6F Qa6G.
Local Opaque evaluate.
Import Qa6K.
Local Opaque evaluate.
Lemma Yb1F {F} (s t:state 64 F):Y8e s ->evaluate(Yb0k,s)=(None,t) ->inactive(strlit "go")t \/Yq8 t "level"<Yq8 s "level".
Proof.
intros P E;rewrite evaluate_eqn in E;cbn[Yb0k evaluate_body eval]in E.
destruct(FLOOKUP(locals s)(strlit "next_level"))as[v|]eqn:V;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate].
destruct P as[H|H];[left;unfold inactive,Ya in*|right;unfold Yq8,YNv,Yu0 in*;rewrite V in H];cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
Lemma Yb1G {F} (s t:state 64 F):Y8e s ->evaluate(YT2,s)=(None,t) ->inactive(strlit "go")t \/Yq8 t "level"<Yq8 s "level".
Proof.
intros P E;destruct(Yqz _ _ _ _ E)as(u&A&T).
destruct(Yqz _ _ _ _ T)as(v&B&T');destruct(Yqz _ _ _ _ T')as(z&C&End).
assert(Keep:YB0 cursor_keys s z).
{ intros k H;change(List.In k[strlit "go";strlit "level";strlit "next_level";strlit "klen"])in H.
destruct H as[<-|[<-|[<-|[<-|[]]]]];repeat match goal with|Run:evaluate(?q,?st)=(None,?u)|- FLOOKUP(locals ?u)?key=_=>rewrite(Ybf key q ltac:(reflexivity)st u None Run I)end;reflexivity. }
destruct(Yb1F z t(Yb13 _ _ Keep P)End)as[H|H];[left;exact H|right].
rewrite(remaining_frame s z "level")in H;try exact H;apply Keep;cbn;tauto.
Qed.
Definition Yb1H {F} root(start:state 64 F)p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/Yq8 t "level"<Yq8 s "level".
Lemma Yb1I {F} root(start:state 64 F)key sh e p:key<>strlit "go" ->key<>strlit "level" ->key<>strlit "klen" ->Yb1H root start p ->Yb1H root start(Dec key sh e p).
Proof.
intros G L K Body s t Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Val;[|discriminate];destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:T;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Site(dec_run key sh e p s v Val Shape))as R.
destruct(Body _ _ R T)as[H|H];[left;exact(YaEs _ _ s z G H)|right].
change(Yq8(YcU s z key)"level"<Yq8 s "level").
rewrite(remaining_frame z(YcU s z key) "level")by(apply Yb0b;assumption).
rewrite(remaining_frame s(set_var key v s) "level")in H;try exact H;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem Yb1J {F} root(start:state 64 F): (forall s t,reached root start Yq5 s ->evaluate(Yq5,s)=(None,t) ->Y8e s ->Y8e t) ->Yb1H root start Ydw.
Proof.
intro Choice;repeat(apply Yb1I;[discriminate|discriminate|discriminate|]).
intros s t Site E;destruct(Yqz _ _ _ _ E)as(u&Reset&T).
destruct(Yqz _ _ _ _ T)as(v&Select&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as R.
assert(Here:reached root start Yq5 u)by(eapply reached_child;[exact R|apply seq_left_run]).
assert(Old:inactive(strlit "go")u).
{ rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as<-|discriminate].
unfold inactive,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yb1G v t(Choice _ _ Here Select(or_introl Old))End)as[H|H];[left;exact H|right].
rewrite(remaining_frame u v "level"),(remaining_frame s u "level")in H;try exact H;match goal with|- FLOOKUP(locals ?b)?name=FLOOKUP(locals ?a)?name=>match goal with Run:evaluate(?p,a)=(None,b)|-_=>exact(Ybf name p eq_refl a b None Run I)end end.
Qed.
End Qa6M.
Module Qa6N.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA Qnz QaN QJ QU Qnt Qiz.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa6K Qmu Qbu Qap Qko.
Local Opaque evaluate.
Import Qdf Qa6M QQ QaR QmA Qa6C Qap QaA.
Lemma Yb1K {F} root(start:state 64 F)g p price(credit:state 64 F->N): (forall s,0<credit s<=Yb0N) ->Yazx p ->Yb0M root start g p(fun s t=>credit t<credit s) -> @Yb9 F YF p price ->forall s r t k,reached root start(While g p)s ->mapped s ->evaluate(While g p,s)=(r,t) ->r<>Some TimeOut ->source_work YF(While g p)s=Some k ->k<=YF(While g p)+(YF(While g p)+price)*credit s.
Proof.
intros Cap Free Drop Row s r t k Site M E NT W.
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While g p)st/\mapped st/\ ((~Yb0L g st/\ j=0) \/j=credit st)).
eapply(YnU YF g p inv price);[|exact(conj Site(conj M(or_intror eq_refl)))|exact E|exact NT|exact W].
intros st n v res u(Here&Map&Info)Guard NZ Clock Run Good.
assert(On:Yb0L g st)by(exists v;auto).
destruct Info as[(Off&_)| ->];[contradiction|].
split;[intros h H;exact(Row(dec_clock st)res u h Map Run Good H)|].
pose proof(Cap st)as Bound;destruct res as[exit|];[destruct exit|];try solve[lia|exfalso;exact(Free F _ _ Run)].
assert(Next:reached root start(While g p)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Run|auto]]).
pose proof(YI _ _ _ _ Run Map)as Mu;destruct(classical_dec(Yb0L g u))as[Active|Off].
- exists(credit u);split;[exact(Drop st u Here Map On ltac:(lia)Run Active)|exact(conj Next(conj Mu(or_intror eq_refl)))].
- exists 0;split;[lia|exact(conj Next(conj Mu(or_introl(conj Off eq_refl))))].
Qed.
Theorem Yb1L {F} root(start s:state 64 F)r t k:Yb1H root start Ydw ->reached root start(While Yev Ydw)s ->mapped s ->evaluate(While Yev Ydw,s)=(r,t) ->r<>Some TimeOut ->source_work YF(While Yev Ydw)s=Some k ->k<=4+(4+Ym9 Ydw YaDz)*(1+Yq8 s "level").
Proof.
intros Row Site M Run NT W.
unshelve refine(Yb1K root start Yev Ydw(Ym9 Ydw YaDz) (fun st=>1+Yq8 st "level")_ _ _ _ s r t k Site M Run NT W).
- intro st;pose proof(Yb12 st "level");lia.
- intros F0;apply Qko.YEU;reflexivity.
- intros st u Here Map(w&Guard&NZ)Clock Body(v&Again&On).
destruct(Row _ _(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ Guard NZ Clock))Body)as[Off|Less].
+unfold inactive,Ya in Off;cbn[Yev Yv8 eval]in Again;rewrite Off in Again;injection Again as<-;contradiction On;reflexivity.
+change(1+Yq8 u "level"<1+Yq8(dec_clock st)"level");lia.
- exact Yb0W.
Qed.
End Qa6N.
Module Qa6O.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QaB QJ QU QN.
Open Scope N_scope.
Import Ast.
Import QT Qa3D.
Import list.
Import Qa6I QaZ Qgn.
Local Opaque evaluate Yi.
Import Qa6J QaR Qbc Qa6K Qsy Qa6L.
Definition Yb1M {F} (s:state 64 F):=forall node len,Ya s(strlit "node")node ->memory s(node+n2w 40)%w=panSem.Word len ->0<w2n len.
Lemma Yb1N {F} (s:state 64 F)off v:eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some v ->exists node w,Ya s(strlit "node")node/\memory s(node+n2w off)%w=panSem.Word w/\v=ValWord w.
Proof.
intros Read;assert(N:exists node,Ya s(strlit "node")node).
{ unfold Ya;cbn[eval increment extra.OPT_MMAP]in Read;destruct(FLOOKUP(locals s)(strlit "node"))as[[[node]| | ]|]eqn:H;[exists node;reflexivity| | |];destruct(is_wf_shape(structs s)One)in Read;discriminate Read. }
destruct N as(node&N);destruct(memory s(node+n2w off)%w)as[w]eqn:W;exists node,w;split;[exact N|split;[exact W|exact(Yw2 s node off w v N W Read)]].
Qed.
Lemma Yb1O {F} (b:state 64 F)vs seg sl:Ya b(strlit "seg")seg ->Ya b(strlit "sl")sl ->extra.OPT_MMAP(eval b)Yb0s=Some vs ->exists key level len,Ya b(strlit "key")key/\Ya b(strlit "level")level/\Ya b(strlit "klen")len.
Proof.
intros S L A;cbn[Yb0s extra.OPT_MMAP eval]in A;rewrite S,L in A;unfold Ya.
destruct(FLOOKUP(locals b)(strlit "key"))as[[[key]| | ]|];destruct(FLOOKUP(locals b)(strlit "level"))as[[[level]| | ]|];try discriminate A;destruct(FLOOKUP(locals b)(strlit "klen"))as[[[len]| | ]|];try discriminate A;exists key,level,len;repeat split;reflexivity.
Qed.
Theorem Yb1P {F} (s t:state 64 F):code s=Yi ->Yb1M s ->evaluate(Yb0v,s)=(None,t) ->Y8e s ->Y8e t.
Proof.
intros Code Positive E Pending.
destruct(YdV _ _ _ _ _ _ E)as(x&u&Read&B& ->).
destruct(Yb1N s 32 x Read)as(node&seg&Node&Seg& ->).
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(YdV _ _ _ _ _ _ B)as(y&v&Read2&Call& ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Len;rewrite(Yw2 a node 40 sl y Na Len Read2)in Call.
pose proof(Positive node sl Node Len)as Pos.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
pose proof(YHV _ _ _ _ _ b v Call)as Clock.
destruct(Yhl _ _ _ _ _ _ _ Call)as(vs&pc&ls&rt&val&z&done0&Args&Look&Run&Tail& ->).
assert(S:Ya b(strlit "seg")seg)by(unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya b(strlit "sl")sl)by apply YaT.
destruct(Yb1O b vs seg sl S L Args)as(key&level&klen&K&Lv&Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")Yb0s pc ls rt)by(exists vs;auto).
destruct(Yb0t b z pc ls rt val seg sl key level klen Code S L K Lv Kl Site Run)as(w& -> &_&Bound).
set(after:=set_var(strlit "pl")(ValWord w)(set_locals(locals b)z))in*.
assert(Has:Ya after(strlit "pl")w/\ Ya after(strlit "sl")sl/\ Ya after(strlit "level")level).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as(Pl&Sl&Current).
assert(Length:Ya after(strlit "klen")klen)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kl).
apply Yb17;[reflexivity|apply Yb17;[reflexivity|apply Yb17;[reflexivity|]]].
pose proof(Yb11 after _ _ w sl Pl Sl)as Guard;destruct(bool_decide(w=sl))eqn:Eq.
- apply bool_decide_spec in Eq;subst w;rewrite(Yrb _ _ _ _ Guard)in Tail.
exact(Yb19 after done0 level klen sl Current Length Pl(conj Pos Bound)Tail).
- rewrite(Ym2 _ _ _ _ Guard)in Tail;eapply Yb16;[|exact Tail|];[reflexivity|].
apply(Yb13 s);[|exact Pending]. intros k H;change(List.In k[strlit "go";strlit "level";strlit "next_level";strlit "klen"])in H.
destruct H as[<-|[<-|[<-|[<-|[]]]]];unfold after,b,a;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa6O.
Module Qa6P.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6E QmA QaN QaO QJ Qgt Qiz QN.
Open Scope N_scope.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F.
Local Opaque evaluate Yi.
Import Qa6J QaR Qa6K Qa6L QQ Qa6N Qa6M Qa6O Qaf Qmu Qdf Qap QaA.
Section Remaining.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition Yb1Q p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->Y8e s ->Y8e t.
Lemma Yb1R p:forallb(fun k=>framed k p)cursor_keys=true ->Yb1Q p.
Proof. intros C s t _;exact(Yb16 p s t C). Qed.
Lemma Yb1S a b:Yb1Q a ->Yb1Q b ->Yb1Q(Seq a b).
Proof.
intros Left Right s t Site E Pre;destruct(Yqz _ _ _ _ E)as(u&A&B).
eapply(Right u t);[eapply reached_child;[exact Site|eapply seq_right_run;exact A]|exact B|].
eapply(Left s u);[eapply reached_child;[exact Site|constructor]|exact A|exact Pre].
Qed.
Lemma Yb1T g a b:Yb1Q a ->Yb1Q b ->Yb1Q(If g a b).
Proof.
intros Left Right s t Site E Pre;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run g a b s w G))as Child.
destruct(negb _)in*;[exact(Left s t Child E Pre)|exact(Right s t Child E Pre)].
Qed.
Lemma dec_post k sh e p:Yb0d cursor_keys k=true ->Yb1Q p ->Yb1Q(Dec k sh e p).
Proof.
intros Good Body s t Site E Pre;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Val;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Run;injection E as -> <-.
apply(Yb17 k s z Good);eapply Body;[eapply reached_child;[exact Site|apply(dec_run k sh e p s v Val Sh)]|exact Run|].
apply(Yb13 s);[exact(unshadowed cursor_keys k s s v(proj1(Bool.negb_true_iff _)Good))|exact Pre].
Qed.
Definition Yb1U:=forall s,reached root start Yb0v s ->Yb1M s.
Theorem Yb1V:code start=Yi ->Yb1U ->Yb1Q Yq5.
Proof.
intros C P;assert(X:Yb1Q Yb0v)by(intros s t Here;exact(Yb1P s t(YJ _ _ C _ _ Here)(P s Here))).
assert(Y:Yb1Q Yb0w)by(intros s t _;exact(Yb1B s t)).
apply Yb1T;[apply Yb1R;reflexivity|apply dec_post;[reflexivity|]].
apply Yb1S;[apply Yb1R;reflexivity|apply Yb1S;[apply Yb1R;reflexivity|]].
apply Yb1T;[apply Yb1R;reflexivity|apply Yb1T;assumption].
Qed.
Definition Yb1W remaining:=4+(4+Ym9 Ydw YaDz)*(1+remaining).
Theorem priced_descent s r t k:code start=Yi ->Yb1U ->reached root start(While Yev Ydw)s ->mapped s ->evaluate(While Yev Ydw,s)=(r,t) ->r<>Some TimeOut ->source_work YF(While Yev Ydw)s=Some k ->k<=Yb1W(Yq8 s "level").
Proof.
intros C P Site M E NT W;apply(Yb1L root start s r t k(Yb1J root start(Yb1V C P))Site M E NT W).
Qed.
End Remaining.
End Qa6P.
Module Qa6Q.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ.
Open Scope N_scope.
Import QmA.
Local Opaque Yi Yb0P Yb0R Yb0S Yb0T.
Lemma Yb1X:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yb1Y:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One)],(Yh guestFn__mpt_delete_node_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yb1Z:FLOOKUP Yi(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(Yh guestFn__node_rlp_fill,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yb1a:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yb1b:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
End Qa6Q.
Module Qa6R.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QmA Qiz Qa6P QJ.
Open Scope N_scope.
Definition Yb1c:=Seq(While Yev Ydw)(panLang.Return(Var Local(strlit "result"))).
Definition Yb1d k n p:=Dec(strlit k)One(Const(n2w n))p:prog 64.
Definition Yb1e:=Yb1d "result" 0(Yb1d "slot" 0(Yb1d "go" 1 Yb1c)).
Example insertion_prologue_checked:Yh guestFn__mpt_insert_node=Yb1e.
Proof. reflexivity. Qed.
Local Opaque Yb1W.
Local Transparent Yb1W.
End Qa6R.
Module Qyt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QU QJ.
Open Scope N_scope.
Import extra.
Import alist.
Import Qa6Q.
Definition Yb1f:list(exp 64):=[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")].
Local Opaque Yi Yh.
Theorem Yb1g {F} (s:state 64 F)ptr n pc ls sh:FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) ->entry_call s(strlit "_mpt_insert_node")Yb1f pc ls sh ->code s=Yi ->pc=Yh guestFn__mpt_insert_node/\ Ya(set_locals ls(dec_clock s))(strlit "klen")n/\ Ya(set_locals ls(dec_clock s))(strlit "level")(n2w 0).
Proof.
intros Pair(vs&Args&Lookup&Clock)Code.
cbn[Yb1f OPT_MMAP eval]in Args;rewrite Pair in Args.
destruct(FLOOKUP(locals s)(strlit "root")), (FLOOKUP(locals s)(strlit "vptr")), (FLOOKUP(locals s)(strlit "vlen"));try discriminate Args.
change(Some[v;ptr;ValWord n;ValWord(n2w 0);v0;v1]=Some vs)in Args.
injection Args as<-.
unfold lookup_code in Lookup.
rewrite Code,Yb1X in Lookup.
lazymatch type of Lookup with(if ?ok then _ else _)=_=>destruct ok eqn:Ok end.
2:discriminate Lookup.
injection Lookup as Pc Ls Sh.
subst pc ls sh.
split;[reflexivity|];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End Qyt.
Module QbH.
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
Import QaO.
Fixpoint mark_preserved key(p:prog 64) :bool:=match p with|Assign Local name _=>negb(bool_decide(key=name)) |Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>mark_preserved key b|Seq a b|If _ a b=>mark_preserved key a&&mark_preserved key b|Call(Some(None,None))_ _=>true|Call(Some(Some(Local,name),None))_ _=>negb(bool_decide(key=name)) |panLang.Return _|Raise _ _|panLang.Skip|Store _ _|Assign Global _ _=>true|StoreByte _ _|Store32 _ _|panLang.Continue|panLang.Break=>true|_=>false end.
Lemma Yb1h {F} key p:mark_preserved key p=true -> @Ya7T F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply Ya7U,IHp,C].
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
eapply(Ya7V key m st u);[exact(IHp C _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction].
injection E as<- <-;destruct v;[|reflexivity];cbn[mark_preserved]in C;cbn[set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[cbn[mark_preserved]in C;match type of C with context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
- destruct(eval st e)as[[[w]|xs|nm xs]|],(eval st e0);try solve[injection E as<- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as<- <-;reflexivity.
- repeat match type of E with context[match ?scrut with _=>_ end]=>destruct scrut end;injection E as<- <-;reflexivity.
- repeat match type of E with context[match ?scrut with _=>_ end]=>destruct scrut end;injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IHp1 A _ _ _ U ok).
+rewrite(IHp2 B _ _ _ E ok);exact(IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ E ok)|exact(IHp2 B _ _ _ E ok)].
- injection E as<- <-;reflexivity.
- injection E as<- <-;reflexivity.
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all:destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction];destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as<- <-;contradiction];destruct(negb _);[injection E as<- <-;contradiction|].
+destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction];injection E as<- <-.
cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[cbn[mark_preserved]in C;match type of C with context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
+injection E as<- <-;reflexivity.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as<- <-.
eapply(Ya7V key m st u);[exact(IHp C _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;contradiction];destruct(_&&_)%bool;injection E as<- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;contradiction.
Qed.
Definition erase_mark k(marks:list mlstring):=filter(fun x=>negb(bool_decide(x=k)))marks.
Definition surviving_marks p(marks:list mlstring):=filter(fun x=>mark_preserved x p)marks.
Definition Yb1i k f(args:list(exp 64))marks:=if bool_decide(f=strlit "heap_mark")then match args with[]=>k::marks|_=>erase_mark k marks end else erase_mark k marks.
Definition Yb1j f(args:list(exp 64))marks:=if bool_decide(f=strlit "heap_release")then match args with[Var Local k]=>existsb(fun x=>bool_decide(x=k))marks|_=>false end else true.
Fixpoint check_marks marks(p:prog 64):bool:=match p with|Seq a b=>check_marks marks a&&check_marks(surviving_marks a marks)b|If _ a b=>check_marks marks a&&check_marks marks b|While _ b=>check_marks(surviving_marks b marks)b|Dec k _ _ b=>check_marks(erase_mark k marks)b|DecCall k _ f args b=>Yb1j f args marks&&check_marks(Yb1i k f args marks)b|Call(Some(_,Some(_, (k,b))))f args=>Yb1j f args marks&&check_marks(erase_mark k marks)b|Call _ f args=>Yb1j f args marks|_=>true end.
Definition Yb1k(d:funname*(list(varname*shape)*(prog 64*shape))):=check_marks[] (fst(snd(snd d))).
Example all_heap_releases_checked:forallb Yb1k(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbH.
Module QmK.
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
Import QaO QbH Qd6 QG.
Section Marks.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition Yb1l c(v:panSem.v 64):=exists st key sh tail,reached root start(DecCall key sh(strlit "heap_mark") []tail)st/\ c<clock st/\ FLOOKUP(globals st)(strlit "heap_ptr")=Some v.
Lemma Yb1m c d v:d<=c ->Yb1l c v ->Yb1l d v.
Proof. intros H(st&key&sh&tail&Site&T&Ptr);exists st,key,sh,tail;repeat split;auto;lia. Qed.
Definition Yb1n names(s:state 64 F):=forall k,List.In k names ->exists v,FLOOKUP(locals s)k=Some v/\ Yb1l(clock s)v.
Lemma no_marks s:Yb1n[]s.
Proof. intros k[]. Qed.
Lemma Yb1o names(s t:state 64 F)p r:Yb1n names s ->evaluate(p,s)=(r,t) ->resumes r ->Yb1n(surviving_marks p names)t.
Proof.
intros Marks Run Ok k Inside;apply filter_In in Inside as[In Check];destruct(Marks k In)as[v[V B]].
exists v;split;[rewrite(Yb1h k p Check s t r Run Ok);exact V|].
apply(Yb1m _ _ _(evaluate_clock _ _ _ _ Run)B).
Qed.
Lemma Yb1p names k(s t:state 64 F)v:Yb1n names s ->clock t<=clock s ->Yb1n(erase_mark k names)(set_var k v(set_locals(locals s)t)).
Proof.
intros Marks C x Inside;apply filter_In in Inside as[In Dif];apply Bool.negb_true_iff in Dif.
destruct(Marks x In)as[w[W B]];exists w;split;[|exact(Yb1m _ _ _ C B)].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|N];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Dif;discriminate|exact W].
Qed.
Local Opaque Yi evaluate.
Lemma Yb1q names k sh f args q(s t:state 64 F)b ls rt v:code s=Yi ->reached root start(DecCall k sh f args q)s ->Yb1n names s ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->Yb1n(Yb1i k f args names)(set_var k v(set_locals(locals s)t)).
Proof.
intros Code Site Marks(vs&Args&L&Clock)Run.
pose proof(evaluate_clock _ _ _ _ Run)as Spent;change(clock t<=clock s-1)in Spent.
assert(Le:clock t<=clock s)by lia;unfold Yb1i.
destruct(bool_decide(f=strlit "heap_mark"))eqn:Name;[|exact(Yb1p _ _ _ _ _ Marks Le)].
apply bool_decide_spec in Name;subst f;destruct args as[|a args];[|exact(Yb1p _ _ _ _ _ Marks Le)].
change(Some[]=Some vs)in Args;injection Args as<-.
unfold lookup_code in L;rewrite Code,YOe in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
rewrite evaluate_eqn in Run;cbn[Yh guestFn_heap_mark body evaluate_body eval lookup_kvar globals set_locals dec_clock set_clock]in Run.
destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[w|]eqn:W;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as<- _|discriminate Run].
intros x In;destruct(decide(x=k))as[->|Ne].
- exists w;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
exists s,k,sh,q;split;[exact Site|split;[change(clock t<clock s);lia|exact W]].
- apply(Yb1p names k s t w Marks Le x);apply filter_In;split;[destruct In as[Eq|In];congruence||assumption|].
apply Bool.negb_true_iff;destruct(bool_decide(x=k))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity].
Qed.
End Marks.
End QmK.
Module QmV.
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
Import Qd6 QbH QmK QG.
Lemma Yb1r f ps p sh:FLOOKUP Yi f=Some(ps,(p,sh)) ->check_marks[]p=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(p,sh)) ->check_marks[]p=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_heap_releases_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque Yi evaluate.
Lemma Yb1s {F} (s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->check_marks[]b=true.
Proof.
intros C(vs&_&Look&_);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[p rt]]|]eqn:D;[|discriminate Look].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look];exact(Yb1r _ _ _ _ D).
Qed.
Lemma Yb1t p names:surviving_marks p(surviving_marks p names)=surviving_marks p names.
Proof. unfold surviving_marks;induction names as[|x xs IH];[reflexivity|];cbn;destruct(mark_preserved x p)eqn:E;cbn;rewrite ?E,IH;reflexivity. Qed.
Section Paths.
Context {F:Type} (start:state 64 F).
Variable root:prog 64.
Hypothesis root_checked:check_marks[]root=true.
Lemma Yb1u names s:Yb1n root start names s ->Yb1n root start names(dec_clock s).
Proof.
intros H k In;destruct(H k In)as[v[V Before]];exists v;split;[exact V|].
apply(Yb1m root start(clock s));[cbn[clock dec_clock set_clock];lia|exact Before].
Qed.
Theorem Yb1v(p:prog 64)s:code start=Yi ->reached root start p s ->exists names,check_marks names p=true/\Yb1n root start names s.
Proof.
intros C Site;induction Site.
- exists[];split;[exact root_checked|apply no_marks].
- destruct IHSite as(names&Syn&Marks);pose proof(YJ _ _ C _ _ Site)as Code.
destruct H;cbn[check_marks]in Syn.
+exists(erase_mark x names);split;[exact Syn|];apply(Yb1p root start names x s s val Marks(N.le_refl _)).
+exists names;apply andb_true_iff in Syn;tauto.
+exists(surviving_marks p names);apply andb_true_iff in Syn;split;[tauto|exact(Yb1o root start names s u p None Marks H I)].
+exists names;apply andb_true_iff in Syn;destruct(negb _);tauto.
+exists[];split;[exact(Yb1s s _ _ _ _ _ Code H)|apply no_marks].
+exists[];split;[exact(Yb1s s _ _ _ _ _ Code H)|apply no_marks].
+exists(surviving_marks p names);split;[exact Syn|];apply Yb1u.
intros x In;apply filter_In in In as[In _];exact(Marks x In).
+exists(surviving_marks p names);split;[cbn[check_marks];rewrite Yb1t;exact Syn|].
apply(Yb1o root start names(dec_clock s)u p r(Yb1u names s Marks)H2);destruct H3 as[->| ->];exact I.
+exists(erase_mark key names);apply andb_true_iff in Syn as[_ Syn];split;[exact Syn|].
pose proof(evaluate_clock _ _ _ _ H0)as Cl;change(clock u<=clock s-1)in Cl.
exact(Yb1p root start names key s u exn Marks ltac:(lia)).
+exists(Yb1i key f args names);apply andb_true_iff in Syn;split;[tauto|].
eapply(Yb1q root start);eassumption.
Qed.
Lemma Yb1w s args b ls sh names:Yb1j(strlit "heap_release")args names=true ->Yb1n root start names s ->QJ.entry_call s(strlit "heap_release")args b ls sh ->code s=Yi ->forall w,Ya(set_locals ls(dec_clock s))(strlit "m")w ->Yb1l root start(clock s)(ValWord w).
Proof.
intros Check Values(vs&A&Lookup&_)Code w Arg.
unfold Yb1j in Check;destruct(decide(strlit "heap_release"=strlit "heap_release"));[|contradiction].
destruct args as[|a[|aa tail]];try discriminate Check;destruct a;try discriminate Check;destruct v;try discriminate Check.
apply existsb_exists in Check as(x&In&Eq);apply bool_decide_spec in Eq;subst x.
destruct(Values _ In)as[v[V Before]];cbn[OPT_MMAP eval]in A;rewrite V in A;injection A as<-.
unfold lookup_code in Lookup;rewrite Code,YafO in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
unfold Ya in Arg;cbn[locals set_locals list.ZIP list.MAP List.map]in Arg;rewrite FLOOKUP_FUPDATE_LIST in Arg.
change(Some v=Some(ValWord w))in Arg;injection Arg as ->;exact Before.
Qed.
Theorem Yb1x kind args s b ls sh w:code start=Yi ->reached root start(Call kind(strlit "heap_release")args)s ->QJ.entry_call s(strlit "heap_release")args b ls sh ->Ya(set_locals ls(dec_clock s))(strlit "m")w ->Yb1l root start(clock s)(ValWord w).
Proof.
intros C Site Entry Arg;destruct(Yb1v _ _ C Site)as(names&Syn&Values).
refine(Yb1w s args b ls sh names _ Values Entry(YJ _ _ C _ _ Site)w Arg).
destruct kind as[[dst[[tag[key handler]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
Qed.
Theorem Yb1y k shape args q s b ls sh w:code start=Yi ->reached root start(DecCall k shape(strlit "heap_release")args q)s ->QJ.entry_call s(strlit "heap_release")args b ls sh ->Ya(set_locals ls(dec_clock s))(strlit "m")w ->Yb1l root start(clock s)(ValWord w).
Proof.
intros C Site Entry Arg;destruct(Yb1v _ _ C Site)as(names&Syn&Values).
apply andb_true_iff in Syn as[Checked _].
exact(Yb1w s args b ls sh names Checked Values Entry(YJ _ _ C _ _ Site)w Arg).
Qed.
End Paths.
End QmV.
Module Qci.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qas.
Open Scope N_scope.
Import Qd6 Qad QvB Qbw QmK QJ.
Local Opaque evaluate Yi.
Definition YgD {F} (s:state 64 F):=exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\Yuj hp.
Lemma Yb1z {F} root(start s:state 64 F)w: (forall st k sh tail,reached root start(DecCall k sh(strlit "heap_mark")[]tail)st ->clock s<clock st ->YgD st) ->Yb1l root start(clock s)(ValWord w) ->Yuj w.
Proof.
intros H(st&k&sh&tail&Visit&Earlier&Value).
destruct(H _ _ _ _ Visit Earlier)as(hp&V&Range);rewrite V in Value;injection Value as ->;exact Range.
Qed.
Definition Yb20:=map strlit["mem_init";"alloc";"heap_release"].
Lemma Yb21 {F} (s t:state 64 F)bytes value:code s=Yi ->Ya s(strlit "n")bytes ->YgD s ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return value),t) ->YgD t.
Proof.
intros C Narg(hp&H&Lo&Cap&Align)E.
destruct(YdU _ _ _ _ C Narg E)as(p&P&Room&Upper&_&_&G).
rewrite H in P;injection P as<-;specialize(Room Cap);exists(Yac hp bytes);split.
- rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Yuj;split;[lia|split;[exact Upper|apply aligned_align]].
Qed.
Lemma Yb22 {F} (s t:state 64 F)w v:Ya s(strlit "m")w ->Yuj w ->evaluate(Yh guestFn_heap_release,s)=(Some(panSem.Return v),t) ->YgD t.
Proof.
intros W B R;unfold Yh in R;cbn[guestFn_heap_release body]in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite(evaluate_eqn(Assign _ _ _))in R;cbn[evaluate_body eval lookup_kvar]in R;unfold Ya in W;rewrite W in R.
destruct(is_valid_value _ _ _ _)in R;[|discriminate R];rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R.
destruct(_<=?_)in R;[injection R as _<-|discriminate R].
exists w;split;[cbn[globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma Yb23 {F} (s t:state 64 F)f ps p rt tag v:List.In f Yb20 ->FLOOKUP Yi f=Some(ps,(p,rt)) ->code s=Yi ->YgD s ->evaluate(p,s)=(Some(Exception tag v),t) ->YgD t.
Proof.
intros In Decl C(hp&Ptr&Range)E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f Yaz8)by(cbv[Yb20 Yaz8 List.map List.In]in*;tauto).
apply forallb_forall with(x:=f)in T;[|exact Member];unfold Yaz9 in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr")in T;[|left;reflexivity].
exists hp;split;[rewrite(Yaz7 _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Local Opaque Yi evaluate.
Lemma Yb24 {F} (s t:state 64 F)f args b ls sh v:List.In f Yb20 ->lookup_code Yi f args=Some(b,(ls,sh)) ->code s=Yi ->base_addr s=n2w sourceBase ->YgD s -> (f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->Yuj w) ->evaluate(b,set_locals ls s)=(Some(panSem.Return v),t) ->YgD t.
Proof.
intros Listed Entry Code Base R Saved Run;cbn[Yb20 List.map List.In]in Listed.
destruct Listed as[<-|[<-|[<-|[]]]].
- assert(D:FLOOKUP Yi(strlit "mem_init")=Some([],(Yh guestFn_mem_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Entry;rewrite D in Entry;destruct(_&&_)%bool in Entry;[injection Entry as<- _ _|discriminate Entry].
destruct(YaBi(set_locals ls s)t v Base Run)as(hp&fp&sp& (P&_) &Lo&Hi&_&_&_&A&_).
exists hp;exact(conj P(conj Lo(conj Hi A))).
- assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ D Entry)as(n&_&NArg& ->).
exact(Yb21(set_locals ls s)t n v Code NArg R Run).
- destruct(Yd8 _ _ _ _ _ _ _ _ YafO Entry)as(m&_&M& ->).
exact(Yb22(set_locals ls s)t m v M(Saved eq_refl m M)Run).
Qed.
End Qci.
Module Qcg.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qci.
Definition Y9T {a} (r:option(result a)):=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>False|_=>True end.
Definition Yb25 {F} lower(p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->Y9T r ->lower<=clock t ->YgD s ->YgD t.
Definition Yb26 {F} lower p(s:state 64 F):=forall q u,child_run p s q u ->Yb25 lower q u.
Definition Yg2 p:=keeps_key(strlit "heap_ptr")(fun _=>true)p.
Lemma Yb27 {F} (s t:state 64 F):FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->YgD s ->YgD t.
Proof. intros E(hp&H&B);exists hp;rewrite E;auto. Qed.
Lemma Yb28 {F} kind k v(s:state 64 F):Yayy(strlit "heap_ptr")(Some(kind,k))=true ->YgD s ->YgD(set_kvar kind k v s).
Proof.
destruct kind;[exact(fun _ H=>H)|];cbn[Yayy];intro Ne;apply bool_decide_spec in Ne.
apply Yb27;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate Yi YgD.
Theorem Yb29 {F} lower kind f args(s:state 64 F):Yg2(Call kind f args)=true ->Yb26 lower(Call kind f args)s ->Yb25 lower(Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Body.
pose proof(Children _ _(called_run kind _ _ _ _ _ _ Entry)o u Body)as Child.
destruct o as[[| | | |v|tag ex|event]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
destruct kind as[[[[k key]|]h]|];try solve[injection E as<- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
apply Yb28;[unfold Yg2 in Q;change((true&& (Yayy(strlit "heap_ptr")(Some(k,key)) &&match h with Some(_,(_,b0))=>Yg2 b0|None=>true end))%bool=true)in Q;apply andb_true_iff in Q as[_ Rest];apply andb_true_iff in Rest;tauto|].
destruct k;exact(Child I Lower Range).
- destruct kind as[[dst[[label[binding handler]]|]]|];try solve[injection E as<- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool eqn:H in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in H as[T V];apply bool_decide_spec in T.
refine(Children _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V)_ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock u)in Bound;lia.
Qed.
Theorem Yb2A {F} lower key shape f args q(s:state 64 F):Yb26 lower(DecCall key shape f args q)s ->Yb25 lower(DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Body.
pose proof(Children _ _(bound_run key shape _ _ q _ _ _ _ Entry)o u Body)as Child.
destruct o as[[| | | |v|tag ex|event]|];try solve[injection E as<- <-;contradiction|injection E as<- <-;exact(Child I Lower Range)].
destruct(_&&_)%bool eqn:H;[|injection E as<- <-;contradiction].
apply andb_true_iff in H as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[res z]eqn:Tail;injection E as<- <-.
refine(Children _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T)_ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail)as Bound;change(clock z<=clock u)in Bound.
change(lower<=clock z)in Lower;lia.
Qed.
End Qcg.
Module Qtc.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcg.
Lemma Yb2B k:forallb(entry_ok k(fun _=>false))(functions guestAst)=true.
Proof. apply forallb_forall;intros item In;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma Yb2C {F} lower p(s:state 64 F):code s=Yi ->keeps_key(strlit "heap_ptr")(fun _=>false)p=true ->Yb25 lower p s.
Proof. intros C Q r t E _ _;apply Yb27;exact(Yap _ _(Yb2B _) (p,s)C Q _ _ E). Qed.
Theorem Yb2D {F} lower p(s:state 64 F):code s=Yi ->Yg2 p=true ->Yb26 lower p s ->Yb25 lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply Yb2C;[exact C|exact Q]|apply Yb29;assumption|apply Yb2A;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e)as[val|]eqn:V;[|injection E as<- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
exact(Children _ _(dec_run _ _ _ _ _ _ V Sh)_ _ B Ok Low Range).
- destruct(evaluate(p1,s))as[[x|]u]eqn:B.
+injection E as<- <-;exact(Children _ _(seq_left_run p1 p2 s)_ _ B Ok Low Range).
+refine(Children _ _(seq_right_run _ _ _ _ B)_ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _(seq_left_run p1 p2 s)_ _ B I ltac:(lia)Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G)as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;contradiction].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s))as[exit u]eqn:B;pose proof(Children _ _(while_body_run _ _ _ _ G Nz K)exit u B)as Body.
destruct exit as[[| | | |v|tag ex|event]|];try solve[injection E as<- <-;contradiction|injection E as<- <-;exact(Body I Low Range)].
all:refine(Children _ _(while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto))_ _ E Ok Low _);pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.
End Qtc.
Module QaJ.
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
Import Qd6 QbH QmK QG QmV Qci Qbz.
Lemma YBs {F} p(s:state 64 F)q u:child_run p s q u ->clock u<=clock s.
Proof.
intro Step;pose proof(YN0 _ _ _ _ Step);unfold eval_lt in*;cbn[fst snd]in*;lia.
Qed.
Lemma Yay {F} root(start:state 64 F)p s:reached root start p s ->clock s<=clock start.
Proof. intro Path;induction Path;[lia|eapply N.le_trans;[apply(YBs _ _ _ _ H)|assumption]]. Qed.
Section Induction.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition Yb2E(p:prog 64)args:=match p with|Call _ f xs|DecCall _ _ f xs _=>f=strlit "heap_release" /\xs=args|_=>False end.
Definition YVO lower:=forall p s args b ls sh w,reached root start p s ->Yb2E p args ->lower<=clock s ->QJ.entry_call s(strlit "heap_release")args b ls sh ->Ya(set_locals ls(dec_clock s))(strlit "m")w ->Yuj w.
Definition Yb2F lower:=forall k sh tail s,reached root start(DecCall k sh(strlit "heap_mark")[]tail)s ->lower<=clock s ->YgD s.
Lemma Yb2G lower:code start=Yi ->check_marks[]root=true ->Yb2F(lower+1) ->YVO lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:Yb1l root start(clock s)(ValWord w)).
{ destruct p;cbn[Yb2E]in Release;try contradiction;destruct Release as[-> ->].
- eapply Yb1x;eassumption.
- eapply Yb1y;eassumption. }
apply(Yb1z root start s w);[|exact Old];intros st k sh0 tail Site Before;eapply Capt;[exact Site|lia].
Qed.
Theorem Yb2H:code start=Yi ->check_marks[]root=true -> (forall lower,YVO lower ->Yb2F lower) ->YVO 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->YVO lower).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0)as[->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(Yay _ _ _ _ Site);lia.
- apply(Yb2G lower C Check);apply Propagate.
apply(IH(fuel-1)ltac:(lia) (lower+1));lia. }
apply(R(clock start+1)0);lia.
Qed.
End Induction.
End QaJ.
Module Qqq.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Import Parameters.
Open Scope N_scope.
Import Qci QT Qcg.
Fixpoint writer_exit_check(normal:bool) (p:prog 64):bool:=match p with|panLang.Skip|Assign _ _ _|Call(Some(None,None))_ _=>normal|panLang.Return _=>true|Seq a b=>writer_exit_check true a&&writer_exit_check normal b|Dec _ _ _ b=>writer_exit_check normal b|If _ a b=>writer_exit_check normal a&&writer_exit_check normal b|_=>false end.
Definition Yb2I {a} normal(r:option(result a)):=match r with|None=>normal=true|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Local Opaque evaluate Yi.
Lemma Yb2J {F} p:forall normal,writer_exit_check normal p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->Yb2I normal r.
Proof.
induction p;intros ok Q st t r Run;cbn[writer_exit_check]in Q;try discriminate Q;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- injection Run as<- <-;exact Q.
- destruct(eval st e)as[val|];[|injection Run as<- <-;exact I];destruct(bool_decide _);[|injection Run as<- <-;exact I].
destruct(evaluate(p,_))as[res u]eqn:B;injection Run as<- <-;exact(IHp _ Q _ _ _ B).
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];injection Run as<- <-;exact Q||exact I.
- apply andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[[x|]u]eqn:L.
+injection Run as<- <-;pose proof(IHp1 _ A _ _ _ L)as H;destruct x;exact H.
+exact(IHp2 _ B _ _ _ Run).
- apply andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection Run as<- <-;exact I].
destruct(negb _);[exact(IHp1 _ A _ _ _ Run)|exact(IHp2 _ B _ _ _ Run)].
- destruct o as[[[dest|][handler|]]|];try discriminate Q.
destruct(OPT_MMAP _ _);[|injection Run as<- <-;exact I];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection Run as<- <-;exact I].
destruct(clock st=?0);[injection Run as<- <-;exact I|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_))as[[x|]u];[destruct x|];try destruct(negb _)in Run;injection Run as<- <-;exact Q||exact I.
- destruct(eval st e);[destruct(_<=?_)|];injection Run as<- <-;exact I.
Qed.
Lemma Yb2K f ps p sh:List.In f Yb20 ->FLOOKUP Yi f=Some(ps,(p,sh)) ->writer_exit_check false p=true.
Proof.
intro Listed;cbn[Yb20 List.map List.In]in Listed;destruct Listed as[<-|[<-|[<-|[]]]].
all:lazymatch goal with|- FLOOKUP Yi ?name=_ ->_=>let b:=match name with strlit "mem_init"=>constr:(guestFn_mem_init)|strlit "alloc"=>constr:(guestFn_alloc)|_=>constr:(guestFn_heap_release)end in let D:=fresh "D" in assert(D:exists ps rt,FLOOKUP Yi name=Some(ps,(Yh b,rt)))by(eexists;exists One;vm_compute;reflexivity);destruct D as(params0&rt0&D);rewrite D;intros[= <- <- <-];reflexivity end.
Qed.
Lemma Yb2L {F} lower f args b ls sh(s:state 64 F):List.In f Yb20 ->lookup_code Yi f args=Some(b,(ls,sh)) ->code s=Yi ->base_addr s=n2w sourceBase -> (lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->Qd6.Yuj w) ->Yb25 lower b(set_locals ls s).
Proof.
intros In Lookup C Base Marks r t E Ok Low Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
pose proof(Yb2J body false(Yb2K f ps body rt In D)_ _ _ E)as Exits.
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- refine(Yb24 s t f args body ls sh v In Lookup C Base Range(Marks _)E).
pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock s)in Bound;lia.
- exact(Yb23(set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
End Qqq.
