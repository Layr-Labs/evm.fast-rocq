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
Module Qab.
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
Import QnG Qdf QU QN QBV QBw Qa1M QbM QcL QbR Qat QT QQ Qfi QmB QaE.
Open Scope N_scope.
Import asm.
Import Qa0 Qa1O QCr QcT Qsz QcS Qa0Y QbJ QaC.
Local Opaque evaluate.
Definition Yazn:exp 64:=Cmp Equal(local_arg "n") (panLang.Const(n2w 1)).
Definition Yazo:prog 64:=Assign Local(strlit "j") (local_arg "m").
Definition short_finish:prog 64:=Seq(panLang.Store(local_arg "r") (local_arg "k")) (panLang.Return(panLang.Const(n2w 0))).
Definition Yazp:prog 64:=Dec(strlit "d")One(panLang.Load One(local_arg "v"))
(Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq Yazo(Seq Ya7g short_finish))).
Definition Yazq:=match Yi guestFn_divmnu with Dec _ _ _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Definition Yazr:=Seq(If Yazn Yazp panLang.Skip)Yazq.
Example div_dispatch_shape:Yi guestFn_divmnu=Dec(strlit "i")One(panLang.Const(n2w 0)) (Dec(strlit "j")One(panLang.Const(n2w 0))Yazr).
Proof. reflexivity. Qed.
Fixpoint ends_with_return(p:prog 64) :=match p with|panLang.Return _=>true|Dec _ _ _ b|Seq _ b=>ends_with_return b|_=>false end.
Lemma Yazs {F} p:ends_with_return p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Check st fin E.
- destruct(YdV _ _ _ _ _ _ E)as(val&u&_&Body&_);exact(IHp Check _ _ Body).
- destruct(Ya3 _ _ _ _ E)as(u&_&Body);exact(IHp2 Check _ _ Body).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];discriminate.
Qed.
Import QJ.
Lemma path_mapped {F} root(s:state 64 F)p t:mapped s ->reached root s p t ->mapped t.
Proof.
intros M R;induction R;[exact M|];destruct H;try exact IHR;match goal with E:evaluate(_,?src)=(_,?dst) |- _=>exact(YQ _ src dst _ E IHR)end.
Qed.
End Qab.
Module Qa6C.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Open Scope N_scope.
Import Ast.
Import Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ Qa69 QbM.
Definition inverse_body:=Yi guestFn_fq12_inv.
Definition Yazt(post:N)(p:prog 64):option N:=match p with|While(panLang.Const _)_=>Some YazK|While _ _=>Some post|_=>None end.
Definition Yazu:=match marked_regions(Yazt 0)inverse_body with _::(p,_)::_=>p|_=>panLang.Skip end.
Abbreviation final_loop_quote:= (YmC(YaW YC6)2 Yazu).
Definition Yazv:=37876.
Abbreviation inverse_quote:= (region_quote(Yazt Yazv) (fun _ _=>None) (YaW YC6)inverse_body).
Definition Yazw:=177627395532729877925206767894319362694054.
Local Opaque Yazu YMD YazK region_quote YaW YC6 inverse_body.
End Qa6C.
Module Qa6D.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Open Scope N_scope.
Import Ast.
Import Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d.
Definition Yazx {F} (s:state 64 F)n:=exists a b qb x y tmp lead inv v,n<13/\lead<Yhs/\YaUF lead inv/\YAo a b/\YAo qb a/\YAo qb b/\
YaX6 s a b qb n lead inv/\FLOOKUP(locals s)(strlit "d0")=Some v/\YZf s a 13 v/\
Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\
w2n tmp+416<dimword 64/\w2n a+416<dimword 64/\YKA tmp a.
Definition Yazy(p:prog 64):Prop:=forall F(s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Lemma Yazz key sh f args p:Yazy p ->Yazy(DecCall key sh f args p).
Proof. intros Free F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z];[destruct r|];try discriminate E.
destruct(_&&_)%bool in E;[|discriminate E];destruct(evaluate(p,_))as[r u]eqn:Run;injection E as ->_;exact(Free _ _ _ Run).
Qed.
Lemma Yb00 key sh e p:Yazy p ->Yazy(Dec key sh e p).
Proof. intros Free F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:Run;injection E as ->_;exact(Free _ _ _ Run).
Qed.
Lemma Yb01 a b:Yazy a ->Yazy b ->Yazy(Seq a b).
Proof. intros A B F;exact(@YaPQ F a b(A F)(B F)). Qed.
Lemma Yb02:Yazy YEo.
Proof.
repeat first[apply Yazz|apply Yb00|apply Yb01|solve[intros F;apply YaIR]|solve[intros F;apply YEu;reflexivity]|solve[intros F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]|vs|nm vs]|];try discriminate E;destruct(negb _)in E;rewrite evaluate_eqn in E;discriminate E]].
Qed.
Import Qaa Qab Qa6C.
End Qa6D.
Module Qa6E.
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
Import QU Q26 Qec QT QN QaO QtT Qlb QaC Qa0 Qc5.
Open Scope N_scope.
Definition Yb03(i:nat)(p:prog 64):=List.nth i(outer_loops p) (Const(n2w 0),panLang.Skip).
Definition Ytl:=Yb03 0(Yi guestFn_sort_elems).
Definition YNQ:=Yb03 0(snd Ytl).
Definition Y1M:=Yb03 0(snd YNQ).
Definition Yb04:=Yb03 1(snd YNQ).
Definition Yb05:=Yb03 2(snd YNQ).
Definition cursor:=strlit "k".
Definition Yb06:=match snd Ytl with Dec _ _ _(Seq p _) =>p|_=>panLang.Skip end.
Definition Yb07:=Assign Local(strlit "width") (Panop Mul[loc "width";Const(n2w 2)]).
Definition Yb08:=Dec(strlit "swap")One(loc "src")
(Seq(Assign Local(strlit "src")(loc "dst"))(Seq(Assign Local(strlit "dst")(loc "swap"))Yb07)).
Lemma Yb09:snd Ytl=Dec(strlit "left")One(Const(n2w 0)) (Seq Yb06 Yb08).
Proof. reflexivity. Qed.
Lemma kept_word {F} key p(s t:state 64 F)w:QaO.framed key p=true ->evaluate(p,s)=(None,t) ->Ya s key w ->Ya t key w.
Proof. intros Safe E W;unfold Ya;rewrite(Ybi _ _ Safe _ _ _ E I);exact W. Qed.
Lemma assigned_value {F} key e(s t:state 64 F)w:eval s e=Some(ValWord w) ->evaluate(Assign Local key e,s)=(None,t) ->Ya t key w.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite W in E.
destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate].
unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
Lemma Yb0A {F} (s t:state 64 F)width:Ya s(strlit "width")width ->evaluate(snd Ytl,s)=(None,t) ->Ya t(strlit "width") (width*n2w 2)%w.
Proof.
intros W Run;rewrite Yb09 in Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&out&V&SeqRun& ->);apply YcI;[discriminate|].
destruct(Ya3 _ _ _ _ SeqRun)as(mid&Pre&Tail).
assert(Wm:Ya mid(strlit "width")width).
{ eapply kept_word;[|exact Pre|];[vm_compute;reflexivity|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W. }
destruct(YdV _ _ _ _ _ _ Tail)as(tmp&end_&Tmp&Swaps& ->);apply YcI;[discriminate|].
destruct(Ya3 _ _ _ _ Swaps)as(a&A&Next).
destruct(Ya3 _ _ _ _ Next)as(b&B&Double).
assert(Wb:Ya b(strlit "width")width).
{ eapply kept_word;[|exact B|];[reflexivity|];eapply kept_word;[|exact A|];[reflexivity|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Wm. }
eapply assigned_value;[|exact Double];cbn[loc eval extra.OPT_MMAP];rewrite Wb;reflexivity.
Qed.
Definition Yb0B key:=If(Cmp Lower(loc "n") (Var Local key))
(Assign Local key(loc "n"))panLang.Skip.
Definition Yb0C key x y tail:=Dec key One(Op Add[Var Local x;Var Local y])
(Seq(Yb0B key)tail).
Lemma Yb0D {F} key(s t:state 64 F)limit value:key<>strlit "n" ->Ya s(strlit "n")limit ->Ya s key value ->evaluate(Yb0B key,s)=(None,t) ->Ya t key(if w2n limit<? w2n value then limit else value) /\
(forall k,k<>key ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros Diff N V E;unfold Yb0B in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval loc]in E;rewrite N,V in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;destruct(w2n limit<?w2n value).
- change(evaluate(Assign Local key(loc "n"),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body loc eval]in E;rewrite N in E.
destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate].
unfold Ya;cbn[set_kvar set_var set_locals locals];split;rewrite FLOOKUP_UPDATE||idtac.
+destruct(decide(key=key));congruence.
+intros k K;rewrite FLOOKUP_UPDATE;destruct(decide(key=k));congruence.
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;auto.
Qed.
Lemma Yb0E {F} key x y body(s t:state 64 F)a b n:key<>strlit "n" ->Ya s x a ->Ya s y b ->Ya s(strlit "n")n ->evaluate(Yb0C key x y body,s)=(None,t) ->exists mid out,evaluate(body,mid)=(None,out) /\ t=YcQ s out key/\
Ya mid key(if w2n n<?w2n(a+b)%w then n else(a+b)%w) /\
(forall k,k<>key ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
Proof.
intros Diff A B N E;destruct(YdV _ _ _ _ _ _ E)as(v&z&V&SQ&End).
cbn[eval extra.OPT_MMAP]in V;rewrite A,B in V.
change(Some(ValWord(a+(b+n2w 0))%w)=Some v)in V;rewrite(proj1 WORD_ADD_0)in V;injection V as<-.
destruct(Ya3 _ _ _ _ SQ)as(mid&C&Tail).
set(entry:=set_var key(ValWord(a+b)%w)s)in*.
assert(Kept:forall k,k<>key ->FLOOKUP(locals entry)k=FLOOKUP(locals s)k)by(intros k K;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=k));congruence).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Kept by congruence;exact N).
assert(Ve:Ya entry key(a+b)%w)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(Yb0D key entry mid n _ Diff Ne Ve C)as(Vm&Rest).
exists mid,z;split;[exact Tail|split;[exact End|split;[exact Vm|intros k K;rewrite Rest,Kept by exact K;reflexivity]]].
Qed.
Definition Yb0F:=match snd YNQ with
Dec _ _ _(Seq _(Dec _ _ _(Seq _ tail)))=>tail|_=>panLang.Skip end.
Lemma Yb0G:snd YNQ=Yb0C(strlit "mid")(strlit "left")(strlit "width")
(Yb0C(strlit "right")(strlit "mid")(strlit "width")Yb0F).
Proof. reflexivity. Qed.
Definition YAg(parts:exp 64*prog 64):=While(fst parts)(snd parts).
Definition Yb0H:=Assign Local(strlit "left")(loc "right").
Lemma Yb0I {F} (s t:state 64 F)right:Ya s(strlit "right")right ->evaluate(Yb0F,s)=(None,t) ->Ya t(strlit "left")right.
Proof.
intros R Run;change Yb0F with(Dec(strlit "i")One(loc "left")
(Dec(strlit "j")One(loc "mid") (Dec(strlit "k")One(loc "left")
(Seq(YAg Y1M)(Seq(YAg Yb04)(Seq(YAg Yb05)Yb0H))))))in Run.
do 3(lazymatch type of Run with evaluate(Dec ?key _ _ _,?st)=_=>let v:=fresh "v" in let out:=fresh "out" in let V:=fresh "V" in let Next:=fresh "Next" in
destruct(YdV _ _ _ _ _ _ Run)as(v&out&V&Next& ->);apply YcI;[discriminate|];assert(Rn:Ya(set_var key v st)(strlit "right")right)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R);clear R;rename Rn into R;clear Run;rename Next into Run end).
do 3(let mid:=fresh "middle" in destruct(Ya3 _ _ _ _ Run)as(mid&Pre&Tail);assert(Rn:Ya mid(strlit "right")right)by(eapply kept_word;[|exact Pre|exact R];vm_compute;reflexivity);clear R Pre;rename Rn into R;clear Run;rename Tail into Run).
eapply assigned_value;[|exact Run];exact R.
Qed.
Definition clipped n a b:word 64:=if w2n n<?w2n(a+b)%w then n else(a+b)%w.
Lemma Yb0J {F} (s t:state 64 F)left width n:Ya s(strlit "left")left ->Ya s(strlit "width")width ->Ya s(strlit "n")n ->evaluate(snd YNQ,s)=(None,t) ->Ya t(strlit "left")(clipped n(clipped n left width)width).
Proof.
intros L W N Run;rewrite Yb0G in Run.
destruct(Yb0E(strlit "mid")_ _ _ _ _ _ _ _ ltac:(discriminate)L W N Run)as(a&b&Next& -> &Mid&Frame).
assert(Wa:Ya a(strlit "width")width)by(unfold Ya;rewrite Frame by discriminate;exact W).
assert(Na:Ya a(strlit "n")n)by(unfold Ya;rewrite Frame by discriminate;exact N).
destruct(Yb0E(strlit "right")_ _ _ _ _ _ _ _ ltac:(discriminate)Mid Wa Na Next)as(c&d&End& -> &Right&_).
apply YcI;[discriminate|];apply YcI;[discriminate|];exact(Yb0I _ _ _ Right End).
Qed.
Lemma Yb0K n a b:w2n a+w2n b<18446744073709551616 ->w2n(clipped n a b)=N.min(w2n n)(w2n a+w2n b).
Proof.
intro Fit;assert(V:w2n(a+b)%w=w2n a+w2n b)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;exact Fit).
unfold clipped;rewrite V;destruct(N.ltb_spec(w2n n)(w2n a+w2n b));rewrite ?V;lia.
Qed.
Theorem Yb0L {F} (s t:state 64 F)left width n:Ya s(strlit "left")left ->Ya s(strlit "width")width ->Ya s(strlit "n")n ->w2n left<w2n n ->0<w2n width<=4294967296 ->w2n n<=4294967296 ->evaluate(snd YNQ,s)=(None,t) ->exists next,Ya t(strlit "left")next/\
w2n next=N.min(w2n n)(w2n left+2*w2n width) /\ w2n left<w2n next.
Proof.
intros L W N Less Width Size Run;eexists;split;[exact(Yb0J _ _ _ _ _ L W N Run)|].
assert(M:w2n(clipped n left width)=N.min(w2n n)(w2n left+w2n width))by(apply Yb0K;lia).
rewrite Yb0K by lia;rewrite M;lia.
Qed.
End Qa6E.
Module QlV.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam Q1F Q67 QUR QtN Qlb Qj9 Qjb Qh1 Qd1 QbM QcB Qat QcL.
Import words.
Import Qdf QU Qa6D Qa6E QbR QQ Qa1.
Import Parameters.
Definition Yb0M {F} (g:exp 64)(s:state 64 F):=exists w,eval s g=Some(ValWord w) /\ w<>n2w 0.
Definition Yb0N {F} root(start:state 64 F)g p(next:state 64 F ->state 64 F->Prop):=forall s t,reached root start(While g p)s ->mapped s ->Yb0M g s ->clock s<>0 ->evaluate(p,dec_clock s)=(None,t) ->Yb0M g t ->next s t.
Definition Yb0O:=2^64.
Definition YML {F} (s:state 64 F)key:=YuD w2n s(strlit key).
Definition address_rank {F} key(s:state 64 F):=Yb0O-YML s key.
Definition scratch_index n:=N.min(scratchEnd-scratchStart)(n-scratchStart).
End QlV.
Module Qlf.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ QbR QcB QbM Q1F QtN Qlb Qh1 Qj9 Qjb Qd1 Qat QcL.
Open Scope N_scope.
Definition Yb0P:=List.map strlit["key_to_nibbles";"mpt_nibble_key";"mpt_fail";"scratch_mark";"scratch_release";"node_hash_cached"].
Definition Yb0Q:=fold_left YPk Yb0P Yauy.
Definition Yb0R tab extra f:=normal_quote_using(fun _ _=>Some extra) (YaW tab)(Yi f).
Import QlV Qa6E Qdf Qa6D QbR QQ Qj9.
Definition Yb0S:=4621034552769848181339238339137038637334541.
Definition Yb0T:=9242069085572688670675209568354012160327698.
Definition Yb0U:=207414727900823564752229649694701785248421386722984913.
Definition Yb0V:=List.map strlit["_mpt_delete_node";"node_rlp";"node_hash";"mpt_set";"mpt_root"].
Import QjZ QCt QbH Qx8 QnG.
Local Opaque Yh Yb0S Yb0T Yb0U.
Lemma Yb0W {F} root(start:state 64 F):YiD root start(YaW Yb0Q).
Proof.
apply(YoE YPk(fun m=>YiD root start(YaW m)) (YarT root start)).
intros f ps p sh n D Q;apply Ye1;exact(Yauz _ _ _ _ _ D Q).
Qed.
Definition Yec:=outer_step guestFn__mpt_insert_node.
Lemma Yb0X {F}:@Yci F YI Yec(Ymm Yec YaDy).
Proof. apply Yaj0;[vm_compute;reflexivity|exact(proj1(@YaE3 F))]. Qed.
Lemma Yb0Y {F}:@Yci F YI Yi8(Ymm Yi8 YaDz).
Proof. apply Yaj0;[vm_compute;reflexivity|exact(proj1(proj2(@YaE3 F)))]. Qed.
Lemma Yb0Z {F}:@Yci F YI Yp8(Ymm Yp8 YaE0).
Proof. apply Yaj0;[vm_compute;reflexivity|exact(proj1(proj2(proj2(@YaE3 F))))]. Qed.
Lemma Yb0a {F}:@Yci F YI YiB(Ymm YiB YaE1).
Proof. apply Yaj0;[vm_compute;reflexivity|exact(proj2(proj2(proj2(@YaE3 F))))]. Qed.
End Qlf.
Module QTA.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import QN QT QbU QwF Qto Qeh FrameIterationWork QbZ QaJ Qac QU QY QcY Qa5.
Open Scope N_scope.
Import extra.
Import panLang.
Import panProps.
Import QbJ QcS QZ QaG Qde QcW Qat QaE Qsk Qak Qbk Qba Qa1.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qmf Qyi QaC Qxp QfN.
Lemma Yb0b {F} (s t:state 64 F)k:code s=Yh ->evaluate(YA,s)=(None,t) ->source_work YI YA s=Some k ->FLOOKUP(locals t)(strlit "go")=FLOOKUP(locals s)(strlit "go").
Proof.
intros C E W;destruct(YSh s t E)as(b&B).
destruct(Yha _ _ _ _ C B E W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- reflexivity.
- destruct(YCf _ _ _ _ _ Handler H)as(vs&p&ls&sh&rv&fin&n&_&_&_&_& -> &_).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yb0c {F} (s t:state 64 F)key name:key<>name ->FLOOKUP(locals(YcQ s t key))name=FLOOKUP(locals t)name.
Proof.
intro D;unfold YcQ;cbn[set_locals locals];unfold res_var.
destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.
Lemma Yb0d {F} (s t:state 64 F)k:code s=Yh ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->YbP s t k \/eval t Yap=eval s Yap.
Proof.
intros C E W.
destruct(YahL _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YSx _ _ _ _ _ Body B)as(mid&j&h&Select&J&Finish&H& ->).
destruct(YahM _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- left;exists mid,fin,h;split;[exact Select|split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
- right;assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahR(Ybk(Ya0 s)pc)u n C Call N).
unfold Ybk,Ya0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last;apply YcI;[discriminate|apply YcI;[discriminate|exact D]]. }
destruct(YahQ last fin h Dl Finish H)as(-> &_).
unfold Yap;cbn[eval];rewrite Yb0c by discriminate;unfold last;rewrite !Yb0c by discriminate.
rewrite(Yb0b(Ybk(Ya0 s)pc)u n C Call N);unfold Ybk,Ya0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QTA.
Module Qa6F.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaN QaO QaC QJ QhW QTA.
Open Scope N_scope.
Definition Yb0e(keys:list mlstring)name:=negb(existsb(fun x=>bool_decide(x=name))keys).
Fixpoint check_local_post(marks:prog 64->bool)keys(p:prog 64):bool:=if marks p then true else match p with|Seq a b|If _ a b=>check_local_post marks keys a&&check_local_post marks keys b|Dec k _ _ b|DecCall k _ _ _ b=>Yb0e keys k&&check_local_post marks keys b|_=>forallb(fun k=>framed k p)keys end.
Section LocalPost.
Context {F:Type} (root:prog 64) (start:state 64 F) (keys:list mlstring)
(P:state 64 F->Prop) (keep:forall s t,YA3 keys s t->P s->P t)
(marks:prog 64->bool)
(marked:forall p s t,marks p=true->reached root start p s->evaluate(p,s)=(None,t)->P s->P t).
Lemma Yb0f k(s t:state 64 F):Yb0e keys k=true ->P t ->P(YcQ s t k).
Proof.
intros K;apply keep;intros key In;apply Yb0c;intro Eq;subst key.
unfold Yb0e in K;apply Bool.negb_true_iff in K.
assert(existsb(fun x=>bool_decide(x=k))keys=true)by(apply existsb_exists;exists k;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Local Opaque evaluate.
Theorem Yb0g p:check_local_post marks keys p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;intro C;cbn[check_local_post]in C;match type of C with context[if ?test then true else _]=>destruct test eqn:Mark end;try solve[intros;eapply marked;eassumption].
all:try solve[intros st t R E;apply keep;intros k In;apply forallb_forall with(x:=k)in C;[exact(Ybi k _ C st t None E I)|exact In]].
all:apply Bool.andb_true_iff in C as[A B];intros st t R E Old.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[v|]eqn:Val;[|discriminate].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_))as[r z]eqn:T;injection E as -> <-.
apply(Yb0f m st z A);eapply(IHp B);[eapply reached_child;[exact R|eapply dec_run;[exact Val|exact Sh]]|exact T|].
apply(keep st);[exact(unshadowed keys m st st v(proj1(Bool.negb_true_iff _)A))|exact Old].
- destruct(YpV _ _ _ _ E)as(u&L&T);eapply(IHp2 B);[eapply reached_child;[exact R|eapply seq_right_run;exact L]|exact T|].
apply(IHp1 A st u);[eapply reached_child;[exact R|constructor]|exact L|exact Old].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[w]| | ]|]eqn:Val;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R(branch_run e p1 p2 st w Val))as Here.
destruct(negb _)eqn:Which;[exact(IHp1 A st t Here E Old)|exact(IHp2 B st t Here E Old)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate];destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(pc,set_locals ls(dec_clock st)))as[[exit|]u]eqn:Call;[destruct exit|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Run;injection E as -> <-.
apply(Yb0f m st z A);eapply(IHp B);[eapply reached_child;[exact R|exact(continuation_run m s m0 l p st pc ls rt v u(ex_intro _ vs(conj Args(conj L Clock)))Call S T)]|exact Run|].
eapply(keep st);[eapply unshadowed;exact(proj1(Bool.negb_true_iff _)A)|exact Old].
Qed.
End LocalPost.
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
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Definition Yb0h(delta:exp 64):prog 64:=Seq(Assign Local(strlit "next_level")(Op Add[Var Local(strlit "level");delta]))
(Assign Local(strlit "go")(panLang.Const(n2w 1))).
Definition advance_arg(p:prog 64):option(exp 64):=match p with|Seq(Assign Local k(Op Add[Var Local l;d])) (Assign Local g(panLang.Const w))=>if bool_decide(k=strlit "next_level" /\l=strlit "level" /\g=strlit "go" /\w=n2w 1)then Some d else None|_=>None end.
Definition Yb0i {F} (s:state 64 F):=inactive(strlit "go")s \/YML s "level"<YML s "next_level".
Definition Yb0j:=map strlit["go";"level";"next_level"].
Lemma Yb0k {F} (s t:state 64 F):YA3 Yb0j s t ->Yb0i s ->Yb0i t.
Proof.
intros Keep;unfold Yb0i,inactive,YML,YuD,Ya;rewrite(Keep(strlit "go")ltac:(left;reflexivity)),(Keep(strlit "level")ltac:(right;left;reflexivity)),
(Keep(strlit "next_level")ltac:(right;right;left;reflexivity));tauto.
Qed.
Local Opaque evaluate.
Definition Yta:=match Yec with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq p _)))))=>p|_=>panLang.Skip end.
End Qa6G.
Module Qa6H.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import Qa6G Qa0 Qlb Qa1.
Local Opaque evaluate.
Definition YZF:=match Yec with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq _ p)))))=>p|_=>panLang.Skip end.
Definition Yb0l:=Assign Local(strlit "level")(Var Local(strlit "next_level")):prog 64.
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
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Definition Yb0m:=Cmp Lower(Var Local(strlit "i"))(Var Local(strlit "n")):exp 64.
Definition Yb0n:=match Yi guestFn_common_prefix_length with DecCall _ _ _ _(Dec _ _ _(Seq(While _ p)_))=>p|_=>panLang.Skip end.
Local Opaque evaluate Yh.
Lemma Yb0o {F} (s t:state 64 F)i v:Ya s(strlit "i")i ->evaluate(Yb0n,s)=(Some(panSem.Return v),t) ->v=ValWord i.
Proof.
intros I0 E;unfold Yb0n in E;cbn[Yi guestFn_common_prefix_length body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| | ]|];try discriminate;destruct(negb _).
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;rewrite I0 in E;destruct(_<=?_)in E;[injection E as ->_;reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];discriminate.
Qed.
Lemma Yb0p {F} (s t:state 64 F)n v:Ya s(strlit "n")n ->evaluate(While Yb0m Yb0n,s)=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\w2n w<w2n n.
Proof.
remember(clock s)as k eqn:K;revert s K;induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s ->N0 E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s _)as[[[w]| | ]|]eqn:G;try discriminate;destruct(bool_decide(w=n2w 0))eqn:Z;[discriminate|].
destruct(clock s=?0)eqn:K;[discriminate|apply N.eqb_neq in K].
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(lower_true _ _ _ _ G Nz)as(i&bound&I0&Upper&Less).
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord bound))in Upper;rewrite N0 in Upper;injection Upper as<-.
destruct(evaluate(Yb0n,dec_clock s))as[[exit|]u]eqn:R;[destruct exit|];try discriminate E.
all:try solve[injection E as<- _;exists i;split;[exact(Yb0o(dec_clock s)u i _ I0 R)|exact Less]].
all:pose proof(evaluate_clock _ _ _ _ R)as Clock;cbn[clock dec_clock set_clock]in Clock;apply(IH(clock u)ltac:(lia)u eq_refl);[unfold Ya;rewrite(Ybi(strlit "n")Yb0n eq_refl(dec_clock s)u _ R I);exact N0|exact E].
Qed.
Lemma Yb0q {F} (s t:state 64 F)n v:Ya s(strlit "n")n ->evaluate(Seq(While Yb0m Yb0n) (panLang.Return(Var Local(strlit "n"))),s)=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\w2n w<=w2n n.
Proof.
intros N0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Yb0m Yb0n,s))as[[r|]u]eqn:R.
- injection E as ->_;destruct(Yb0p _ _ _ _ N0 R)as(w&V&B);exists w;split;[exact V|lia].
- apply Yt3 in E;cbn[eval]in E;rewrite(Ybi(strlit "n") (While Yb0m Yb0n)eq_refl s u None R I),N0 in E.
exists n;injection E as<-;split;reflexivity.
Qed.
Lemma Yb0r:FLOOKUP Yh(strlit "min")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_min,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yb0s {F} (s t:state 64 F)al bl out:code s=Yh ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->evaluate(Yi guestFn_common_prefix_length,s)=(Some(panSem.Return out),t) ->exists w,out=ValWord w/\w2n w<=w2n al/\w2n w<=w2n bl.
Proof.
intros Code Al Bl E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&end_&Args&Look&Call&Tail&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "al");Var Local(strlit "bl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Al,Bl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Code,Yb0r in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(A:Ya en(strlit "a")al/\Ya en(strlit "b")bl)by(unfold en,Ya;split;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
change(evaluate(Yi guestFn_min,en)=(Some(panSem.Return val),z))in Call.
rewrite(YadI en al bl(proj1 A)(proj2 A))in Call;injection Call as<- _.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i&u& [= <-] &Scan&_).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in Scan end.
assert(N0:Ya entry(strlit "n")(YRA true al bl))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yb0q entry u _ _ N0 Scan)as(w&Val&B);exists w;split;[exact Val|].
unfold YRA in B;destruct(N.ltb_spec(w2n al)(w2n bl));lia.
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
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G.
Definition Yb0t:list(exp 64):=[Var Local(strlit "seg");Var Local(strlit "sl");Op Add[Var Local(strlit "key");Var Local(strlit "level")];Op Sub[Var Local(strlit "klen");Var Local(strlit "level")]].
Example prefix_decl:FLOOKUP Yh(strlit "common_prefix_length")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yi guestFn_common_prefix_length,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh evaluate.
Lemma Yb0u {F} (s u:state 64 F)pc ls rt val seg sl key level klen:code s=Yh ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")klen ->QJ.entry_call s(strlit "common_prefix_length")Yb0t pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\w2n w<=w2n sl/\w2n w<=w2n(klen-level)%w.
Proof.
intros Code Seg Sl Key Level Len(vs&Args&L&Clock)Run.
unfold Yb0t in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Sl,Key,Level,Len in Args.
change(Some[ValWord seg;ValWord sl;ValWord(key+(level+n2w 0))%w;ValWord(klen-level)%w]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in L;rewrite Code,prefix_decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
apply(Yb0s en u sl(klen-level)%w val Code);[| |exact Run].
all:unfold en,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qa6J.
Module Qa6K.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ.
Local Opaque evaluate Yh.
Definition Yb0v:=match Yta with|If _ _(Dec _ _ _(Seq _(Seq _(If _ _(If _ ext branch)))))=>(ext,branch)
|_=>(panLang.Skip,panLang.Skip)end.
Definition Yb0w:=fst Yb0v.
Definition Yb0x:=snd Yb0v.
Definition Yb0y:=match Yb0w with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(If _ p _)))=>p|_=>panLang.Skip end.
Definition Yb0z:=match Yb0x with If _ _(Dec _ _ _ p)=>p|_=>panLang.Skip end.
End Qa6K.
Module Qqo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ.
Local Opaque evaluate Yh.
Import Qa6K QaL Qjy Qa1.
Lemma Yb10 {F} p(s t:state 64 F):forallb(fun k=>framed k p)Yb0j=true ->evaluate(p,s)=(None,t) ->Yb0i s ->Yb0i t.
Proof.
intros C E;apply Yb0k;intros k H;apply forallb_forall with(x:=k)in C;[exact(Ybi k p C s t None E I)|exact H].
Qed.
Lemma Yb11 {F} k(s t:state 64 F):Yb0e Yb0j k=true ->Yb0i t ->Yb0i(YcQ s t k).
Proof.
intros Good;apply Yb0k;intros key H;apply Yb0c;intros ->.
unfold Yb0e in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))Yb0j=true)by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Lemma Yb12 {F} (s:state 64 F)a b x y:Ya s a x ->Ya s b y ->eval s(Cmp Equal(Var Local a)(Var Local b))=Some(ValWord(if bool_decide(x=y)then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma Yzj {F} (s:state 64 F)node off w val:Ya s(strlit "node")node ->memory s(node+n2w off)%w=panSem.Word w ->eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some val ->val=ValWord w.
Proof.
intros Node M E;cbn[eval]in E;rewrite(Ybe _ _ _ _ Node)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _);[rewrite M in E;now injection E|discriminate].
Qed.
Lemma YIk {F} k sh fn args p(s t:state 64 F):evaluate(DecCall k sh fn args p,s)=(None,t) ->clock s<>0.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
intros Z;rewrite Z in E;discriminate.
Qed.
End Qqo.
Module Qa6L.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import Qa6G Qa6H Qqo.
Local Opaque evaluate.
Definition Yqu {F} (s:state 64 F)cursor:=let length:=n2w(YML s "klen"):word 64 in
YuD(fun w=>w2n(length-w)%w)s(strlit cursor).
Definition Y56 {F} (s:state 64 F):=inactive(strlit "go")s \/Yqu s "next_level"<Yqu s "level".
Definition cursor_keys:=map strlit["go";"level";"next_level";"klen"].
Lemma remaining_frame {F} (s t:state 64 F)key:FLOOKUP(locals t)(strlit "klen")=FLOOKUP(locals s)(strlit "klen") ->FLOOKUP(locals t)(strlit key)=FLOOKUP(locals s)(strlit key) ->Yqu t key=Yqu s key.
Proof. intros L K;unfold Yqu,YML,YuD;now rewrite L,K. Qed.
Lemma Yb13 {F} (s:state 64 F)key:Yqu s key<Yb0O.
Proof. unfold Yqu,YuD;destruct(FLOOKUP(locals s)(strlit key))as[[[w]| | ]|];try reflexivity;exact(w2n_lt(_:word 64)). Qed.
Lemma Yb14 {F} (s t:state 64 F):YA3 cursor_keys s t ->Y56 s ->Y56 t.
Proof.
intros Keep[Off|Less];[left;unfold inactive,Ya in*;rewrite Keep;[exact Off|cbn;tauto]|right].
rewrite(remaining_frame s t "next_level"),(remaining_frame s t "level");try exact Less;apply Keep;cbn;tauto.
Qed.
Lemma Yb15(length level step:word 64):0<w2n step<=w2n(length-level)%w ->w2n(length-(level+step))%w<w2n(length-level)%w.
Proof. intros(Pos&Bound);rewrite WORD_SUB_PLUS,word_sub_w2n by(rewrite WORD_LS;exact Bound);lia. Qed.
Lemma Yb16 {F} d(s t:state 64 F)level length step:Ya s(strlit "level")level ->Ya s(strlit "klen")length ->eval s d=Some(ValWord step) ->0<w2n step<=w2n(length-level)%w ->evaluate(Yb0h d,s)=(None,t) ->Y56 t.
Proof.
intros L K D B E;destruct(YpV _ _ _ _ E)as(u&A&Tail).
assert(V:eval s(Op Add[Var Local(strlit "level");d])=Some(ValWord(level+step)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite L,D;change(Some(ValWord(level+(step+n2w 0))%w)=Some(ValWord(level+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite V in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate].
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;destruct(is_valid_value _ _ _ _)in Tail;[injection Tail as<-|discriminate].
right;unfold Yqu,YML,YuD;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,K;change(w2n(n2w(w2n length)-(level+step))%w<w2n(n2w(w2n length)-level)%w);rewrite n2w_w2n;apply Yb15;exact B.
Qed.
End Qa6L.
Module Qa6M.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ.
Local Opaque evaluate Yh.
Import Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo.
Lemma Yb17 {F} p(s t:state 64 F):forallb(fun k=>framed k p)cursor_keys=true ->evaluate(p,s)=(None,t) ->Y56 s ->Y56 t.
Proof.
intros C E;apply Yb14;intros k H;apply forallb_forall with(x:=k)in C;[exact(Ybi k p C s t None E I)|exact H].
Qed.
Lemma Yb18 {F} k(s t:state 64 F):Yb0e cursor_keys k=true ->Y56 t ->Y56(YcQ s t k).
Proof.
intros Good;apply Yb14;intros key H;apply Yb0c;intros ->.
unfold Yb0e in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))cursor_keys=true)by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Lemma Yb19 {F} a b c d(s t:state 64 F)level length step:framed(strlit "level")(Seq a(Seq b c))=true ->framed(strlit "klen")(Seq a(Seq b c))=true ->
(forall u:state 64 F,(forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->eval u d=Some(ValWord step)) ->Ya s(strlit "level")level ->Ya s(strlit "klen")length ->0<w2n step<=w2n(length-level)%w ->evaluate(Seq a(Seq b(Seq c(Yb0h d))),s)=(None,t) ->Y56 t.
Proof.
intros Fr Fk Delta Lv Kl B E;destruct(YpV _ _ _ _ E)as(u&A&T).
destruct(YpV _ _ _ _ T)as(v&B1&Rest);destruct(YpV _ _ _ _ Rest)as(z&C&Run).
assert(Keep:forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k H;cbn[framed]in H;apply Bool.andb_true_iff in H as[Fa H];apply Bool.andb_true_iff in H as[Fb Fc].
rewrite(Ybi k c Fc v z None C I),(Ybi k b Fb u v None B1 I);exact(Ybi k a Fa s u None A I). }
apply(Yb16 d z t level length step);[unfold Ya;rewrite(Keep _ Fr);exact Lv|unfold Ya;rewrite(Keep _ Fk);exact Kl|exact(Delta z Keep)|exact B|exact Run].
Qed.
Lemma Yb1A {F} (s t:state 64 F)level length step:Ya s(strlit "level")level ->Ya s(strlit "klen")length ->Ya s(strlit "pl")step ->0<w2n step<=w2n(length-level)%w ->evaluate(Yb0y,s)=(None,t) ->Y56 t.
Proof.
intros L K P B E;eapply Yb19 in E;[exact E|reflexivity|reflexivity| |exact L|exact K|exact B].
intros u Keep;cbn[eval];rewrite(Keep(strlit "pl")eq_refl);exact P.
Qed.
Lemma Yb1B(level length:word 64):level<>length ->1<=w2n(length-level)%w.
Proof.
intros D;destruct(N.eq_dec(w2n(length-level)%w)0)as[Zero|Nonzero];[|lia].
assert(E:(length-level)%w=n2w 0)by(rewrite<-(n2w_w2n(length-level)%w),Zero;reflexivity).
exfalso;apply D;rewrite<-(WORD_SUB_ADD length level),E,(proj2 WORD_ADD_0);reflexivity.
Qed.
Theorem Yb1C {F} (s t:state 64 F):evaluate(Yb0x,s)=(None,t) ->Y56 s ->Y56 t.
Proof.
intros E Old;let p:=eval hnf in Yb0x in change(evaluate(p,s)=(None,t))in E.
pose proof E as Test;rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
destruct(FLOOKUP(locals s)(strlit "level"))as[[[level]| | ]|]eqn:L;try discriminate Test;destruct(FLOOKUP(locals s)(strlit "klen"))as[[[len]| | ]|]eqn:K;try discriminate Test.
pose proof(Yb12 s _ _ level len L K)as Guard;destruct(bool_decide(level=len))eqn:Eq.
- rewrite(Yr8 _ _ _ _ Guard)in E;eapply Yb17;[|exact E|exact Old];reflexivity.
- rewrite(YnW _ _ _ _ Guard)in E;destruct(YdV _ _ _ _ _ _ E)as(idx&done0&Read&Body& ->).
apply Yb18;[reflexivity|].
eapply Yb19 in Body;[exact Body|reflexivity|reflexivity|intros;reflexivity|apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact K]|].
change(0<1<=w2n(len-level)%w);split;[reflexivity|apply Yb1B;intro Same;apply Bool.not_true_iff_false in Eq;apply Eq,bool_decide_spec;exact Same].
Qed.
End Qa6M.
Module QnI.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ QbR QcB QbM Q1F QtN Qlb Qh1 Qj9 Qjb Qd1 Qat QcL.
Open Scope N_scope.
Import Qlf QlV Qa6D QnG Qdf QQ.
Local Opaque Ymm Yb0Q Yb0S Yb0T Yb0U Yh evaluate.
Import QtT QhW.
Lemma Yb1D g a b:Yazy a ->Yazy b ->Yazy(If g a b).
Proof.
intros A B F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate.
destruct(negb _);[exact(A _ _ _ E)|exact(B _ _ _ E)].
Qed.
Fixpoint Yb1E(p:prog 64):bool:=match p with|While _ _=>true|Seq a b|If _ a b=>Yb1E a&&Yb1E b|Dec _ _ _ b|DecCall _ _ _ _ b=>Yb1E b|_=>no_continue_check p end.
Lemma Yb1F p:Yb1E p=true ->Yazy p.
Proof.
induction p;try solve[intro H;intro F;apply YEu;exact H].
- intro H;apply Yb00;exact(IHp H).
- cbn[Yb1E];intros H;apply Bool.andb_true_iff in H as[A B];exact(Yb01 _ _(IHp1 A)(IHp2 B)).
- cbn[Yb1E];intros H;apply Bool.andb_true_iff in H as[A B];exact(Yb1D _ _ _(IHp1 A)(IHp2 B)).
- intros _ F;apply QtT.Yarw.
- intro H;apply Yazz;exact(IHp H).
Qed.
End QnI.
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
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import Qa6G Qa6H Qqo.
Local Opaque evaluate.
Import Qa6L QnI Qlb QbR Qat Qjb.
Local Opaque evaluate.
Lemma Yb1G {F} (s t:state 64 F):Y56 s ->evaluate(Yb0l,s)=(None,t) ->inactive(strlit "go")t \/Yqu t "level"<Yqu s "level".
Proof.
intros P E;rewrite evaluate_eqn in E;cbn[Yb0l evaluate_body eval]in E.
destruct(FLOOKUP(locals s)(strlit "next_level"))as[v|]eqn:V;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate].
destruct P as[H|H];[left;unfold inactive,Ya in*|right;unfold Yqu,YML,YuD in*;rewrite V in H];cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
Lemma Yb1H {F} (s t:state 64 F):Y56 s ->evaluate(YZF,s)=(None,t) ->inactive(strlit "go")t \/Yqu t "level"<Yqu s "level".
Proof.
intros P E;destruct(YpV _ _ _ _ E)as(u&A&T).
destruct(YpV _ _ _ _ T)as(v&B&T');destruct(YpV _ _ _ _ T')as(z&C&End).
assert(Keep:YA3 cursor_keys s z).
{ intros k H;change(List.In k[strlit "go";strlit "level";strlit "next_level";strlit "klen"])in H.
destruct H as[<-|[<-|[<-|[<-|[]]]]];repeat match goal with|Run:evaluate(?q,?st)=(None,?u)|- FLOOKUP(locals ?u)?key=_=>rewrite(Ybi key q ltac:(reflexivity)st u None Run I)end;reflexivity. }
destruct(Yb1G z t(Yb14 _ _ Keep P)End)as[H|H];[left;exact H|right].
rewrite(remaining_frame s z "level")in H;try exact H;apply Keep;cbn;tauto.
Qed.
Definition Yb1I {F} root(start:state 64 F)p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/Yqu t "level"<Yqu s "level".
Lemma Yb1J {F} root(start:state 64 F)key sh e p:key<>strlit "go" ->key<>strlit "level" ->key<>strlit "klen" ->Yb1I root start p ->Yb1I root start(Dec key sh e p).
Proof.
intros G L K Body s t Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Val;[|discriminate];destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:T;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Site(dec_run key sh e p s v Val Shape))as R.
destruct(Body _ _ R T)as[H|H];[left;exact(YaEr _ _ s z G H)|right].
change(Yqu(YcQ s z key)"level"<Yqu s "level").
rewrite(remaining_frame z(YcQ s z key) "level")by(apply Yb0c;assumption).
rewrite(remaining_frame s(set_var key v s) "level")in H;try exact H;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem Yb1K {F} root(start:state 64 F):
(forall s t,reached root start Yta s ->evaluate(Yta,s)=(None,t) ->Y56 s ->Y56 t) ->Yb1I root start Yec.
Proof.
intro Choice;repeat(apply Yb1J;[discriminate|discriminate|discriminate|]).
intros s t Site E;destruct(YpV _ _ _ _ E)as(u&Reset&T).
destruct(YpV _ _ _ _ T)as(v&Select&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as R.
assert(Here:reached root start Yta u)by(eapply reached_child;[exact R|apply seq_left_run]).
assert(Old:inactive(strlit "go")u).
{ rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as<-|discriminate].
unfold inactive,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yb1H v t(Choice _ _ Here Select(or_introl Old))End)as[H|H];[left;exact H|right].
rewrite(remaining_frame u v "level"),(remaining_frame s u "level")in H;try exact H;match goal with|- FLOOKUP(locals ?b)?name=FLOOKUP(locals ?a)?name=>match goal with Run:evaluate(?p,a)=(None,b)|-_=>exact(Ybi name p eq_refl a b None Run I)end end.
Qed.
End Qa6N.
Module Qa6O.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import Qa6G Qa6H Qqo.
Local Opaque evaluate.
Import Qa6L QnI Qlb QbR Qat Qjb.
Local Opaque evaluate.
Import Qd1 Qa6N QnG QQ Qa1 Qlf Qa6D QbM Qat QaE.
Lemma Yb1L {F} root(start:state 64 F)g p price(credit:state 64 F->N):
(forall s,0<credit s<=Yb0O) ->Yazy p ->Yb0N root start g p(fun s t=>credit t<credit s) ->
@Yci F YI p price ->forall s r t k,reached root start(While g p)s ->mapped s ->evaluate(While g p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While g p)s=Some k ->k<=YI(While g p)+(YI(While g p)+price)*credit s.
Proof.
intros Cap Free Drop Row s r t k Site M E NT W.
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While g p)st/\mapped st/\
((~Yb0M g st/\ j=0) \/j=credit st)).
eapply(Ynt YI g p inv price);[|exact(conj Site(conj M(or_intror eq_refl)))|exact E|exact NT|exact W].
intros st n v res u(Here&Map&Info)Guard NZ Clock Run Good.
assert(On:Yb0M g st)by(exists v;auto).
destruct Info as[(Off&_)| ->];[contradiction|].
split;[intros h H;exact(Row(dec_clock st)res u h Map Run Good H)|].
pose proof(Cap st)as Bound;destruct res as[exit|];[destruct exit|];try solve[lia|exfalso;exact(Free F _ _ Run)].
assert(Next:reached root start(While g p)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Run|auto]]).
pose proof(YQ _ _ _ _ Run Map)as Mu;destruct(classical_dec(Yb0M g u))as[Active|Off].
- exists(credit u);split;[exact(Drop st u Here Map On ltac:(lia)Run Active)|exact(conj Next(conj Mu(or_intror eq_refl)))].
- exists 0;split;[lia|exact(conj Next(conj Mu(or_introl(conj Off eq_refl))))].
Qed.
Theorem Yb1M {F} root(start s:state 64 F)r t k:Yb1I root start Yec ->reached root start(While Ye3 Yec)s ->mapped s ->evaluate(While Ye3 Yec,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While Ye3 Yec)s=Some k ->k<=4+(4+Ymm Yec YaDy)*(1+Yqu s "level").
Proof.
intros Row Site M Run NT W.
unshelve refine(Yb1L root start Ye3 Yec(Ymm Yec YaDy)
(fun st=>1+Yqu st "level")_ _ _ _ s r t k Site M Run NT W).
- intro st;pose proof(Yb13 st "level");lia.
- intros F0;apply Qjb.YEu;reflexivity.
- intros st u Here Map(w&Guard&NZ)Clock Body(v&Again&On).
destruct(Row _ _(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ Guard NZ Clock))Body)as[Off|Less].
+unfold inactive,Ya in Off;cbn[Ye3 Yyf eval]in Again;rewrite Off in Again;injection Again as<-;contradiction On;reflexivity.
+change(1+Yqu u "level"<1+Yqu(dec_clock st)"level");lia.
- exact Yb0X.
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
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ.
Local Opaque evaluate Yh.
Import Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M.
Definition Yb1N {F} (s:state 64 F):=forall node len,Ya s(strlit "node")node ->memory s(node+n2w 40)%w=panSem.Word len ->0<w2n len.
Lemma Yb1O {F} (s:state 64 F)off v:eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some v ->exists node w,Ya s(strlit "node")node/\memory s(node+n2w off)%w=panSem.Word w/\v=ValWord w.
Proof.
intros Read;assert(N:exists node,Ya s(strlit "node")node).
{ unfold Ya;cbn[eval increment extra.OPT_MMAP]in Read;destruct(FLOOKUP(locals s)(strlit "node"))as[[[node]| | ]|]eqn:H;[exists node;reflexivity| | |];destruct(is_wf_shape(structs s)One)in Read;discriminate Read. }
destruct N as(node&N);destruct(memory s(node+n2w off)%w)as[w]eqn:W;exists node,w;split;[exact N|split;[exact W|exact(Yzj s node off w v N W Read)]].
Qed.
Lemma Yb1P {F} (b:state 64 F)vs seg sl:Ya b(strlit "seg")seg ->Ya b(strlit "sl")sl ->extra.OPT_MMAP(eval b)Yb0t=Some vs ->exists key level len,Ya b(strlit "key")key/\Ya b(strlit "level")level/\Ya b(strlit "klen")len.
Proof.
intros S L A;cbn[Yb0t extra.OPT_MMAP eval]in A;rewrite S,L in A;unfold Ya.
destruct(FLOOKUP(locals b)(strlit "key"))as[[[key]| | ]|];destruct(FLOOKUP(locals b)(strlit "level"))as[[[level]| | ]|];try discriminate A;destruct(FLOOKUP(locals b)(strlit "klen"))as[[[len]| | ]|];try discriminate A;exists key,level,len;repeat split;reflexivity.
Qed.
Theorem Yb1Q {F} (s t:state 64 F):code s=Yh ->Yb1N s ->evaluate(Yb0w,s)=(None,t) ->Y56 s ->Y56 t.
Proof.
intros Code Positive E Pending.
destruct(YdV _ _ _ _ _ _ E)as(x&u&Read&B& ->).
destruct(Yb1O s 32 x Read)as(node&seg&Node&Seg& ->).
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(YdV _ _ _ _ _ _ B)as(y&v&Read2&Call& ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Len;rewrite(Yzj a node 40 sl y Na Len Read2)in Call.
pose proof(Positive node sl Node Len)as Pos.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
pose proof(YIk _ _ _ _ _ b v Call)as Clock.
destruct(Yhf _ _ _ _ _ _ _ Call)as(vs&pc&ls&rt&val&z&done0&Args&Look&Run&Tail& ->).
assert(S:Ya b(strlit "seg")seg)by(unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya b(strlit "sl")sl)by apply YaS.
destruct(Yb1P b vs seg sl S L Args)as(key&level&klen&K&Lv&Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")Yb0t pc ls rt)by(exists vs;auto).
destruct(Yb0u b z pc ls rt val seg sl key level klen Code S L K Lv Kl Site Run)as(w& -> &_&Bound).
set(after:=set_var(strlit "pl")(ValWord w)(set_locals(locals b)z))in*.
assert(Has:Ya after(strlit "pl")w/\ Ya after(strlit "sl")sl/\ Ya after(strlit "level")level).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as(Pl&Sl&Current).
assert(Length:Ya after(strlit "klen")klen)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kl).
apply Yb18;[reflexivity|apply Yb18;[reflexivity|apply Yb18;[reflexivity|]]].
pose proof(Yb12 after _ _ w sl Pl Sl)as Guard;destruct(bool_decide(w=sl))eqn:Eq.
- apply bool_decide_spec in Eq;subst w;rewrite(Yr8 _ _ _ _ Guard)in Tail.
exact(Yb1A after done0 level klen sl Current Length Pl(conj Pos Bound)Tail).
- rewrite(YnW _ _ _ _ Guard)in Tail;eapply Yb17;[|exact Tail|];[reflexivity|].
apply(Yb14 s);[|exact Pending]. intros k H;change(List.In k[strlit "go";strlit "level";strlit "next_level";strlit "klen"])in H.
destruct H as[<-|[<-|[<-|[<-|[]]]]];unfold after,b,a;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa6P.
Module Qa6Q.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ.
Local Opaque evaluate Yh.
Import Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M QQ Qa6O Qa6N Qa6P Qaf Qlb Qd1 Qat QaE.
Section Remaining.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition Yb1R p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->Y56 s ->Y56 t.
Lemma Yb1S p:forallb(fun k=>framed k p)cursor_keys=true ->Yb1R p.
Proof. intros C s t _;exact(Yb17 p s t C). Qed.
Lemma Yb1T a b:Yb1R a ->Yb1R b ->Yb1R(Seq a b).
Proof.
intros Left Right s t Site E Pre;destruct(YpV _ _ _ _ E)as(u&A&B).
eapply(Right u t);[eapply reached_child;[exact Site|eapply seq_right_run;exact A]|exact B|].
eapply(Left s u);[eapply reached_child;[exact Site|constructor]|exact A|exact Pre].
Qed.
Lemma Yb1U g a b:Yb1R a ->Yb1R b ->Yb1R(If g a b).
Proof.
intros Left Right s t Site E Pre;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run g a b s w G))as Child.
destruct(negb _)in*;[exact(Left s t Child E Pre)|exact(Right s t Child E Pre)].
Qed.
Lemma dec_post k sh e p:Yb0e cursor_keys k=true ->Yb1R p ->Yb1R(Dec k sh e p).
Proof.
intros Good Body s t Site E Pre;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Val;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Run;injection E as -> <-.
apply(Yb18 k s z Good);eapply Body;[eapply reached_child;[exact Site|apply(dec_run k sh e p s v Val Sh)]|exact Run|].
apply(Yb14 s);[exact(unshadowed cursor_keys k s s v(proj1(Bool.negb_true_iff _)Good))|exact Pre].
Qed.
Definition Yb1V:=forall s,reached root start Yb0w s ->Yb1N s.
Theorem Yb1W:code start=Yh ->Yb1V ->Yb1R Yta.
Proof.
intros C P;assert(X:Yb1R Yb0w)by(intros s t Here;exact(Yb1Q s t(YP _ _ C _ _ Here)(P s Here))).
assert(Y:Yb1R Yb0x)by(intros s t _;exact(Yb1C s t)).
apply Yb1U;[apply Yb1S;reflexivity|apply dec_post;[reflexivity|]].
apply Yb1T;[apply Yb1S;reflexivity|apply Yb1T;[apply Yb1S;reflexivity|]].
apply Yb1U;[apply Yb1S;reflexivity|apply Yb1U;assumption].
Qed.
Definition Yb1X remaining:=4+(4+Ymm Yec YaDy)*(1+remaining).
Theorem priced_descent s r t k:code start=Yh ->Yb1V ->reached root start(While Ye3 Yec)s ->mapped s ->evaluate(While Ye3 Yec,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While Ye3 Yec)s=Some k ->k<=Yb1X(Yqu s "level").
Proof.
intros C P Site M E NT W;apply(Yb1M root start s r t k(Yb1K root start(Yb1W C P))Site M E NT W).
Qed.
End Remaining.
End Qa6Q.
Module Qa6R.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ QbR QcB QbM Q1F QtN Qlb Qh1 Qj9 Qjb Qd1 Qat QcL.
Open Scope N_scope.
Import Qlf QlV Qa6D QnG Qdf QQ QnI Qx8 QbH QtN QjZ.
Local Opaque Yh Yb0Q Yb0S Yb0T Yb0U.
Lemma Yb1Y:FLOOKUP Yh(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn__mpt_insert_node,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yb1Z:FLOOKUP Yh(strlit "_mpt_delete_node_body")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One)],(Yi guestFn__mpt_delete_node_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yb1a:FLOOKUP Yh(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(Yi guestFn__node_rlp_fill,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yb1b:FLOOKUP Yh(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn_mpt_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yb1c:FLOOKUP Yh(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yi guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
End Qa6R.
Module Qa6S.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat.
Open Scope N_scope.
Definition Yb1d:=Seq(While Ye3 Yec)(panLang.Return(Var Local(strlit "result"))).
Definition Yb1e k n p:=Dec(strlit k)One(Const(n2w n))p:prog 64.
Definition Yb1f:=Yb1e "result" 0(Yb1e "slot" 0(Yb1e "go" 1 Yb1d)).
Example insertion_prologue_checked:Yi guestFn__mpt_insert_node=Yb1f.
Proof. reflexivity. Qed.
Local Opaque Yb1X.
Local Transparent Yb1X.
End Qa6S.
Module Qvt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat.
Open Scope N_scope.
Import extra.
Import alist.
Import Qa6R Qa6S QaC.
Definition Yb1g:list(exp 64):=[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")].
Local Opaque Yh Yi.
Theorem Yb1h {F} (s:state 64 F)ptr n pc ls sh:FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) ->entry_call s(strlit "_mpt_insert_node")Yb1g pc ls sh ->code s=Yh ->pc=Yi guestFn__mpt_insert_node/\
Ya(set_locals ls(dec_clock s))(strlit "klen")n/\
Ya(set_locals ls(dec_clock s))(strlit "level")(n2w 0).
Proof.
intros Pair(vs&Args&Lookup&Clock)Code.
cbn[Yb1g OPT_MMAP eval]in Args;rewrite Pair in Args.
destruct(FLOOKUP(locals s)(strlit "root")), (FLOOKUP(locals s)(strlit "vptr")), (FLOOKUP(locals s)(strlit "vlen"));try discriminate Args.
change(Some[v;ptr;ValWord n;ValWord(n2w 0);v0;v1]=Some vs)in Args.
injection Args as<-.
unfold lookup_code in Lookup.
rewrite Code,Yb1Y in Lookup.
lazymatch type of Lookup with(if ?ok then _ else _)=_=>destruct ok eqn:Ok end.
2:discriminate Lookup.
injection Lookup as Pc Ls Sh.
subst pc ls sh.
split;[reflexivity|];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End Qvt.
Module QbL.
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
Import Qvt QaO.
Fixpoint mark_preserved key(p:prog 64) :bool:=match p with|Assign Local name _=>negb(bool_decide(key=name))
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>mark_preserved key b|Seq a b|If _ a b=>mark_preserved key a&&mark_preserved key b|Call(Some(None,None))_ _=>true|Call(Some(Some(Local,name),None))_ _=>negb(bool_decide(key=name))
|panLang.Return _|Raise _ _|panLang.Skip|Store _ _|Assign Global _ _=>true|StoreByte _ _|Store32 _ _|panLang.Continue|panLang.Break=>true|_=>false end.
Lemma Yb1i {F} key p:mark_preserved key p=true -> @Ya7P F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply Ya7Q,IHp,C].
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
eapply(Ya7R key m st u);[exact(IHp C _ _ _ B ok)|].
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
eapply(Ya7R key m st u);[exact(IHp C _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;contradiction];destruct(_&&_)%bool;injection E as<- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;contradiction.
Qed.
Definition erase_mark k(marks:list mlstring):=filter(fun x=>negb(bool_decide(x=k)))marks.
Definition surviving_marks p(marks:list mlstring):=filter(fun x=>mark_preserved x p)marks.
Definition Yb1j k f(args:list(exp 64))marks:=if bool_decide(f=strlit "heap_mark")then match args with[]=>k::marks|_=>erase_mark k marks end else erase_mark k marks.
Definition Yb1k f(args:list(exp 64))marks:=if bool_decide(f=strlit "heap_release")then
match args with[Var Local k]=>existsb(fun x=>bool_decide(x=k))marks|_=>false end else true.
Fixpoint YjY marks(p:prog 64):bool:=match p with|Seq a b=>YjY marks a&&YjY(surviving_marks a marks)b|If _ a b=>YjY marks a&&YjY marks b|While _ b=>YjY(surviving_marks b marks)b|Dec k _ _ b=>YjY(erase_mark k marks)b|DecCall k _ f args b=>Yb1k f args marks&&YjY(Yb1j k f args marks)b|Call(Some(_,Some(_, (k,b))))f args=>Yb1k f args marks&&YjY(erase_mark k marks)b|Call _ f args=>Yb1k f args marks|_=>true end.
Definition Yb1l(d:funname*(list(varname*shape)*(prog 64*shape))):=YjY[] (fst(snd(snd d))).
Example all_heap_releases_checked:forallb Yb1l(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbL.
Module Qld.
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
Import Qvt QaO QbL QdA QG.
Section Marks.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition Yb1m c(v:panSem.v 64):=exists st key sh tail,reached root start(DecCall key sh(strlit "heap_mark") []tail)st/\
c<clock st/\ FLOOKUP(globals st)(strlit "heap_ptr")=Some v.
Lemma Yb1n c d v:d<=c ->Yb1m c v ->Yb1m d v.
Proof. intros H(st&key&sh&tail&Site&T&Ptr);exists st,key,sh,tail;repeat split;auto;lia. Qed.
Definition Yb1o names(s:state 64 F):=forall k,List.In k names ->exists v,FLOOKUP(locals s)k=Some v/\ Yb1m(clock s)v.
Lemma no_marks s:Yb1o[]s.
Proof. intros k[]. Qed.
Lemma Yb1p names(s t:state 64 F)p r:Yb1o names s ->evaluate(p,s)=(r,t) ->resumes r ->Yb1o(surviving_marks p names)t.
Proof.
intros Marks Run Ok k Inside;apply filter_In in Inside as[In Check];destruct(Marks k In)as[v[V B]].
exists v;split;[rewrite(Yb1i k p Check s t r Run Ok);exact V|].
apply(Yb1n _ _ _(evaluate_clock _ _ _ _ Run)B).
Qed.
Lemma Yb1q names k(s t:state 64 F)v:Yb1o names s ->clock t<=clock s ->Yb1o(erase_mark k names)(set_var k v(set_locals(locals s)t)).
Proof.
intros Marks C x Inside;apply filter_In in Inside as[In Dif];apply Bool.negb_true_iff in Dif.
destruct(Marks x In)as[w[W B]];exists w;split;[|exact(Yb1n _ _ _ C B)].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|N];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Dif;discriminate|exact W].
Qed.
Local Opaque Yh evaluate.
Lemma Yb1r names k sh f args q(s t:state 64 F)b ls rt v:code s=Yh ->reached root start(DecCall k sh f args q)s ->Yb1o names s ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->Yb1o(Yb1j k f args names)(set_var k v(set_locals(locals s)t)).
Proof.
intros Code Site Marks(vs&Args&L&Clock)Run.
pose proof(evaluate_clock _ _ _ _ Run)as Spent;change(clock t<=clock s-1)in Spent.
assert(Le:clock t<=clock s)by lia;unfold Yb1j.
destruct(bool_decide(f=strlit "heap_mark"))eqn:Name;[|exact(Yb1q _ _ _ _ _ Marks Le)].
apply bool_decide_spec in Name;subst f;destruct args as[|a args];[|exact(Yb1q _ _ _ _ _ Marks Le)].
change(Some[]=Some vs)in Args;injection Args as<-.
unfold lookup_code in L;rewrite Code,YOL in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
rewrite evaluate_eqn in Run;cbn[Yi guestFn_heap_mark body evaluate_body eval lookup_kvar globals set_locals dec_clock set_clock]in Run.
destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[w|]eqn:W;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as<- _|discriminate Run].
intros x In;destruct(decide(x=k))as[->|Ne].
- exists w;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
exists s,k,sh,q;split;[exact Site|split;[change(clock t<clock s);lia|exact W]].
- apply(Yb1q names k s t w Marks Le x);apply filter_In;split;[destruct In as[Eq|In];congruence||assumption|].
apply Bool.negb_true_iff;destruct(bool_decide(x=k))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity].
Qed.
End Marks.
End Qld.
Module Qll.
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
Import Qvt QaO QdA QbL Qld QG.
Lemma Yb1s f ps p sh:FLOOKUP Yh f=Some(ps,(p,sh)) ->YjY[]p=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(p,sh)) ->YjY[]p=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_heap_releases_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque Yh evaluate.
Lemma Yb1t {F} (s:state 64 F)f args b ls sh:code s=Yh ->QJ.entry_call s f args b ls sh ->YjY[]b=true.
Proof.
intros C(vs&_&Look&_);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yh f)as[[ps[p rt]]|]eqn:D;[|discriminate Look].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look];exact(Yb1s _ _ _ _ D).
Qed.
Lemma Yb1u p names:surviving_marks p(surviving_marks p names)=surviving_marks p names.
Proof. unfold surviving_marks;induction names as[|x xs IH];[reflexivity|];cbn;destruct(mark_preserved x p)eqn:E;cbn;rewrite ?E,IH;reflexivity. Qed.
Section Paths.
Context {F:Type} (start:state 64 F).
Variable root:prog 64.
Hypothesis root_checked:YjY[]root=true.
Lemma Yb1v names s:Yb1o root start names s ->Yb1o root start names(dec_clock s).
Proof.
intros H k In;destruct(H k In)as[v[V Before]];exists v;split;[exact V|].
apply(Yb1n root start(clock s));[cbn[clock dec_clock set_clock];lia|exact Before].
Qed.
Theorem Yb1w(p:prog 64)s:code start=Yh ->reached root start p s ->exists names,YjY names p=true/\Yb1o root start names s.
Proof.
intros C Site;induction Site.
- exists[];split;[exact root_checked|apply no_marks].
- destruct IHSite as(names&Syn&Marks);pose proof(YP _ _ C _ _ Site)as Code.
destruct H;cbn[YjY]in Syn.
+exists(erase_mark x names);split;[exact Syn|];apply(Yb1q root start names x s s val Marks(N.le_refl _)).
+exists names;apply andb_true_iff in Syn;tauto.
+exists(surviving_marks p names);apply andb_true_iff in Syn;split;[tauto|exact(Yb1p root start names s u p None Marks H I)].
+exists names;apply andb_true_iff in Syn;destruct(negb _);tauto.
+exists[];split;[exact(Yb1t s _ _ _ _ _ Code H)|apply no_marks].
+exists[];split;[exact(Yb1t s _ _ _ _ _ Code H)|apply no_marks].
+exists(surviving_marks p names);split;[exact Syn|];apply Yb1v.
intros x In;apply filter_In in In as[In _];exact(Marks x In).
+exists(surviving_marks p names);split;[cbn[YjY];rewrite Yb1u;exact Syn|].
apply(Yb1p root start names(dec_clock s)u p r(Yb1v names s Marks)H2);destruct H3 as[->| ->];exact I.
+exists(erase_mark key names);apply andb_true_iff in Syn as[_ Syn];split;[exact Syn|].
pose proof(evaluate_clock _ _ _ _ H0)as Cl;change(clock u<=clock s-1)in Cl.
exact(Yb1q root start names key s u exn Marks ltac:(lia)).
+exists(Yb1j key f args names);apply andb_true_iff in Syn;split;[tauto|].
eapply(Yb1r root start);eassumption.
Qed.
Lemma Yb1x s args b ls sh names:Yb1k(strlit "heap_release")args names=true ->Yb1o root start names s ->QJ.entry_call s(strlit "heap_release")args b ls sh ->code s=Yh ->forall w,Ya(set_locals ls(dec_clock s))(strlit "m")w ->Yb1m root start(clock s)(ValWord w).
Proof.
intros Check Values(vs&A&Lookup&_)Code w Arg.
unfold Yb1k in Check;destruct(decide(strlit "heap_release"=strlit "heap_release"));[|contradiction].
destruct args as[|a[|aa tail]];try discriminate Check;destruct a;try discriminate Check;destruct v;try discriminate Check.
apply existsb_exists in Check as(x&In&Eq);apply bool_decide_spec in Eq;subst x.
destruct(Values _ In)as[v[V Before]];cbn[OPT_MMAP eval]in A;rewrite V in A;injection A as<-.
unfold lookup_code in Lookup;rewrite Code,YafJ in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
unfold Ya in Arg;cbn[locals set_locals list.ZIP list.MAP List.map]in Arg;rewrite FLOOKUP_FUPDATE_LIST in Arg.
change(Some v=Some(ValWord w))in Arg;injection Arg as ->;exact Before.
Qed.
Theorem Yb1y kind args s b ls sh w:code start=Yh ->reached root start(Call kind(strlit "heap_release")args)s ->QJ.entry_call s(strlit "heap_release")args b ls sh ->Ya(set_locals ls(dec_clock s))(strlit "m")w ->Yb1m root start(clock s)(ValWord w).
Proof.
intros C Site Entry Arg;destruct(Yb1w _ _ C Site)as(names&Syn&Values).
refine(Yb1x s args b ls sh names _ Values Entry(YP _ _ C _ _ Site)w Arg).
destruct kind as[[dst[[tag[key handler]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
Qed.
Theorem Yb1z k shape args q s b ls sh w:code start=Yh ->reached root start(DecCall k shape(strlit "heap_release")args q)s ->QJ.entry_call s(strlit "heap_release")args b ls sh ->Ya(set_locals ls(dec_clock s))(strlit "m")w ->Yb1m root start(clock s)(ValWord w).
Proof.
intros C Site Entry Arg;destruct(Yb1w _ _ C Site)as(names&Syn&Values).
apply andb_true_iff in Syn as[Checked _].
exact(Yb1x s args b ls sh names Checked Values Entry(YP _ _ C _ _ Site)w Arg).
Qed.
End Paths.
End Qll.
Module Qcs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qau.
Open Scope N_scope.
Import QdA Qad Qss QbI Qll Qld QbL QJ.
Local Opaque evaluate Yh.
Definition Ygg {F} (s:state 64 F):=exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\YtC hp.
Lemma Yb20 {F} root(start s:state 64 F)w:
(forall st k sh tail,reached root start(DecCall k sh(strlit "heap_mark")[]tail)st ->clock s<clock st ->Ygg st) ->Yb1m root start(clock s)(ValWord w) ->YtC w.
Proof.
intros H(st&k&sh&tail&Visit&Earlier&Value).
destruct(H _ _ _ _ Visit Earlier)as(hp&V&Range);rewrite V in Value;injection Value as ->;exact Range.
Qed.
Definition Yb21:=map strlit["mem_init";"alloc";"heap_release"].
Lemma Yb22 {F} (s t:state 64 F)bytes value:code s=Yh ->Ya s(strlit "n")bytes ->Ygg s ->evaluate(Yi guestFn_alloc,s)=(Some(panSem.Return value),t) ->Ygg t.
Proof.
intros C Narg(hp&H&Lo&Cap&Align)E.
destruct(YdU _ _ _ _ C Narg E)as(p&P&Room&Upper&_&_&G).
rewrite H in P;injection P as<-;specialize(Room Cap);exists(Yab hp bytes);split.
- rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold YtC;split;[lia|split;[exact Upper|apply aligned_align]].
Qed.
Lemma Yb23 {F} (s t:state 64 F)w v:Ya s(strlit "m")w ->YtC w ->evaluate(Yi guestFn_heap_release,s)=(Some(panSem.Return v),t) ->Ygg t.
Proof.
intros W B R;unfold Yi in R;cbn[guestFn_heap_release body]in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite(evaluate_eqn(Assign _ _ _))in R;cbn[evaluate_body eval lookup_kvar]in R;unfold Ya in W;rewrite W in R.
destruct(is_valid_value _ _ _ _)in R;[|discriminate R];rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R.
destruct(_<=?_)in R;[injection R as _<-|discriminate R].
exists w;split;[cbn[globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma Yb24 {F} (s t:state 64 F)f ps p rt tag v:List.In f Yb21 ->FLOOKUP Yh f=Some(ps,(p,rt)) ->code s=Yh ->Ygg s ->evaluate(p,s)=(Some(Exception tag v),t) ->Ygg t.
Proof.
intros In Decl C(hp&Ptr&Range)E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f Yaz9)by(cbv[Yb21 Yaz9 List.map List.In]in*;tauto).
apply forallb_forall with(x:=f)in T;[|exact Member];unfold YazA in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr")in T;[|left;reflexivity].
exists hp;split;[rewrite(Yaz8 _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Local Opaque Yh evaluate.
Lemma Yb25 {F} (s t:state 64 F)f args b ls sh v:List.In f Yb21 ->lookup_code Yh f args=Some(b,(ls,sh)) ->code s=Yh ->base_addr s=n2w sourceBase ->Ygg s ->
(f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->YtC w) ->evaluate(b,set_locals ls s)=(Some(panSem.Return v),t) ->Ygg t.
Proof.
intros Listed Entry Code Base R Saved Run;cbn[Yb21 List.map List.In]in Listed.
destruct Listed as[<-|[<-|[<-|[]]]].
- assert(D:FLOOKUP Yh(strlit "mem_init")=Some([],(Yi guestFn_mem_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Entry;rewrite D in Entry;destruct(_&&_)%bool in Entry;[injection Entry as<- _ _|discriminate Entry].
destruct(YaBh(set_locals ls s)t v Base Run)as(hp&fp&sp& (P&_) &Lo&Hi&_&_&_&A&_).
exists hp;exact(conj P(conj Lo(conj Hi A))).
- assert(D:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ D Entry)as(n&_&NArg& ->).
exact(Yb22(set_locals ls s)t n v Code NArg R Run).
- destruct(Yd2 _ _ _ _ _ _ _ _ YafJ Entry)as(m&_&M& ->).
exact(Yb23(set_locals ls s)t m v M(Saved eq_refl m M)Run).
Qed.
End Qcs.
Module Qco.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Definition Y7z {a} (r:option(result a)):=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>False|_=>True end.
Definition Yb26 {F} lower(p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->Y7z r ->lower<=clock t ->Ygg s ->Ygg t.
Definition Yb27 {F} lower p(s:state 64 F):=forall q u,child_run p s q u ->Yb26 lower q u.
Definition Yhm p:=keeps_key(strlit "heap_ptr")(fun _=>true)p.
Lemma Yb28 {F} (s t:state 64 F):FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->Ygg s ->Ygg t.
Proof. intros E(hp&H&B);exists hp;rewrite E;auto. Qed.
Lemma Yb29 {F} kind k v(s:state 64 F):Yayz(strlit "heap_ptr")(Some(kind,k))=true ->Ygg s ->Ygg(set_kvar kind k v s).
Proof.
destruct kind;[exact(fun _ H=>H)|];cbn[Yayz];intro Ne;apply bool_decide_spec in Ne.
apply Yb28;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate Yh Ygg.
Theorem Yb2A {F} lower kind f args(s:state 64 F):Yhm(Call kind f args)=true ->Yb27 lower(Call kind f args)s ->Yb26 lower(Call kind f args)s.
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
apply Yb29;[unfold Yhm in Q;change((true&& (Yayz(strlit "heap_ptr")(Some(k,key)) &&match h with Some(_,(_,b0))=>Yhm b0|None=>true end))%bool=true)in Q;apply andb_true_iff in Q as[_ Rest];apply andb_true_iff in Rest;tauto|].
destruct k;exact(Child I Lower Range).
- destruct kind as[[dst[[label[binding handler]]|]]|];try solve[injection E as<- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool eqn:H in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in H as[T V];apply bool_decide_spec in T.
refine(Children _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V)_ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock u)in Bound;lia.
Qed.
Theorem Yb2B {F} lower key shape f args q(s:state 64 F):Yb27 lower(DecCall key shape f args q)s ->Yb26 lower(DecCall key shape f args q)s.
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
End Qco.
Module Qqp.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs Qco.
Lemma Yb2C k:forallb(entry_ok k(fun _=>false))(functions guestAst)=true.
Proof. apply forallb_forall;intros item In;reflexivity. Qed.
Local Opaque Yh evaluate.
Lemma Yb2D {F} lower p(s:state 64 F):code s=Yh ->keeps_key(strlit "heap_ptr")(fun _=>false)p=true ->Yb26 lower p s.
Proof. intros C Q r t E _ _;apply Yb28;exact(Yar _ _(Yb2C _) (p,s)C Q _ _ E). Qed.
Theorem Yb2E {F} lower p(s:state 64 F):code s=Yh ->Yhm p=true ->Yb27 lower p s ->Yb26 lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply Yb2D;[exact C|exact Q]|apply Yb2A;assumption|apply Yb2B;exact Children].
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
End Qqp.
Module QaM.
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
Import Qvt QaO QdA QbL Qld QG Qll Qcs Qbt.
Lemma YAr {F} p(s:state 64 F)q u:child_run p s q u ->clock u<=clock s.
Proof.
intro Step;pose proof(YMs _ _ _ _ Step);unfold eval_lt in*;cbn[fst snd]in*;lia.
Qed.
Lemma YaE {F} root(start:state 64 F)p s:reached root start p s ->clock s<=clock start.
Proof. intro Path;induction Path;[lia|eapply N.le_trans;[apply(YAr _ _ _ _ H)|assumption]]. Qed.
Section Induction.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition Yb2F(p:prog 64)args:=match p with|Call _ f xs|DecCall _ _ f xs _=>f=strlit "heap_release" /\xs=args|_=>False end.
Definition YUe lower:=forall p s args b ls sh w,reached root start p s ->Yb2F p args ->lower<=clock s ->QJ.entry_call s(strlit "heap_release")args b ls sh ->Ya(set_locals ls(dec_clock s))(strlit "m")w ->YtC w.
Definition Yb2G lower:=forall k sh tail s,reached root start(DecCall k sh(strlit "heap_mark")[]tail)s ->lower<=clock s ->Ygg s.
Lemma Yb2H lower:code start=Yh ->YjY[]root=true ->Yb2G(lower+1) ->YUe lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:Yb1m root start(clock s)(ValWord w)).
{ destruct p;cbn[Yb2F]in Release;try contradiction;destruct Release as[-> ->].
- eapply Yb1y;eassumption.
- eapply Yb1z;eassumption. }
apply(Yb20 root start s w);[|exact Old];intros st k sh0 tail Site Before;eapply Capt;[exact Site|lia].
Qed.
Theorem Yb2I:code start=Yh ->YjY[]root=true ->
(forall lower,YUe lower ->Yb2G lower) ->YUe 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->YUe lower).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0)as[->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(YaE _ _ _ _ Site);lia.
- apply(Yb2H lower C Check);apply Propagate.
apply(IH(fuel-1)ltac:(lia) (lower+1));lia. }
apply(R(clock start+1)0);lia.
Qed.
End Induction.
End QaM.
Module Qow.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Import Parameters.
Open Scope N_scope.
Import Qag Qcs QT Qco QbI Qss.
Fixpoint writer_exit_check(normal:bool) (p:prog 64):bool:=match p with|panLang.Skip|Assign _ _ _|Call(Some(None,None))_ _=>normal|panLang.Return _=>true|Seq a b=>writer_exit_check true a&&writer_exit_check normal b|Dec _ _ _ b=>writer_exit_check normal b|If _ a b=>writer_exit_check normal a&&writer_exit_check normal b|_=>false end.
Definition Yb2J {a} normal(r:option(result a)):=match r with|None=>normal=true|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Local Opaque evaluate Yh.
Lemma Yb2K {F} p:forall normal,writer_exit_check normal p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->Yb2J normal r.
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
Lemma Yb2L f ps p sh:List.In f Yb21 ->FLOOKUP Yh f=Some(ps,(p,sh)) ->writer_exit_check false p=true.
Proof.
intro Listed;cbn[Yb21 List.map List.In]in Listed;destruct Listed as[<-|[<-|[<-|[]]]].
all:lazymatch goal with|- FLOOKUP Yh ?name=_ ->_=>let b:=match name with strlit "mem_init"=>constr:(guestFn_mem_init)|strlit "alloc"=>constr:(guestFn_alloc)|_=>constr:(guestFn_heap_release)end in
let D:=fresh "D" in assert(D:exists ps rt,FLOOKUP Yh name=Some(ps,(Yi b,rt)))by(eexists;exists One;vm_compute;reflexivity);destruct D as(params0&rt0&D);rewrite D;intros[= <- <- <-];reflexivity end.
Qed.
Lemma Yb2M {F} lower f args b ls sh(s:state 64 F):List.In f Yb21 ->lookup_code Yh f args=Some(b,(ls,sh)) ->code s=Yh ->base_addr s=n2w sourceBase ->
(lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->QdA.YtC w) ->Yb26 lower b(set_locals ls s).
Proof.
intros In Lookup C Base Marks r t E Ok Low Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP Yh f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
pose proof(Yb2K body false(Yb2L f ps body rt In D)_ _ _ E)as Exits.
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- refine(Yb25 s t f args body ls sh v In Lookup C Base Range(Marks _)E).
pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock s)in Bound;lia.
- exact(Yb24(set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
End Qow.
