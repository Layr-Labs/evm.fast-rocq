From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0002 ProofBatch0004 ProofBatch0001.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib Require List.
From Galette.HOL.src.list.src.list Require extra.
Module Q6K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0 QaL QaG Qjy Qa0x QbJ Qa5.
Import asm.
Import lemmas.
Local Opaque Yh evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qad Qa0w Qa10.
Definition YaFw:= [(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)].
Lemma YaFx:FLOOKUP Yh(strlit "node_new_ext")=Some(YaFw,(Yi guestFn_node_new_ext,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YaFy {F} (args:list(panSem.v 64))pc ls rt(s t:state 64 F)hp fp sp v:lookup_code Yh(strlit "node_new_ext")args=Some(pc,(ls,rt)) ->code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->Y1s s t hp 56 v.
Proof.
intros L C Ptr Ord E;unfold lookup_code in L;rewrite YaFx in L.
destruct(_&&_)%bool eqn:B;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
unfold YaFw in R.
inversion R as[|? a ? tail A R1];subst;clear R.
inversion R1 as[|? b ? rest B R2];subst;clear R1.
inversion R2 as[|? c ? last D R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct a as[a| | ],b as[b| | ],c as[c| | ];try discriminate A;try discriminate B;try discriminate D.
eapply YaAQ in E;[exact E|exact C|exact(proj1 Ptr)|exact(proj1(proj2 Ord))|].
intros key K;cbn[List.map List.In]in K;destruct K as[<-|[<-|[<-|[]]]];cbn[set_locals locals YaFw];repeat rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.
Lemma YaFz {F} (s t:state 64 F)hp fp sp size v:YaK s hp fp sp ->Ybz hp fp sp ->Y1s s t hp size v ->YaK t(Yab hp(n2w size))fp sp/\ Ybz(Yab hp(n2w size))fp sp.
Proof.
intros(_&Fp&Sp) (L&H&FpL&Order&Cap&Ah&Af&As0) (_&Room&Ceiling&G&_).
split.
- unfold YaK;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
- change(w2n Yz)with scratchStart in Ceiling.
unfold Ybz;repeat split;try assumption;try lia;apply aligned_align.
Qed.
Definition YaG0:=match YaFq with Dec _ _ _(Seq _(If _ p _))=>p|_=>panLang.Skip end.
Theorem YaG1 {F} (s t:state 64 F)hp fp sp root hi fs free:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->Ya s Ygn(n2w 0) ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(ExtensionFrame::fs) ->evaluate(YaG0,s)=(None,t) ->exists prev,Ya t YbL prev/\ Ya t(strlit "result")hp/\ Ya t Ygn(n2w 0) /\
YaK t(Yab hp(n2w 56))fp sp/\ Ybz(Yab hp(n2w 56))fp sp/\
w2n hp+56<=w2n(Yab hp(n2w 56)) /\ witness_chain(memory t) (w2n sp)hi prev fs/\
Yoj free fs 0<Yoj free(ExtensionFrame::fs)0.
Proof.
intros M Ptr O Top Mode Cap Chain E.
destruct(Ya3 _ _ _ _ E)as(u&Guard&Rest).
pose proof(YMP _ _ s u(proj1 M)Guard)as ->.
destruct(YdV _ _ _ _ _ _ Rest)as(ck&z&Read&B& ->).
set(start:=set_var(strlit "ck")ck s)in B.
destruct(Ya3 _ _ _ _ B)as(v&Guard2&Build).
pose proof(YMP _ _ start v(proj1 M)Guard2)as ->.
destruct(Yhf _ _ _ _ _ _ _ Build)as(args&pc&ls&rt&value&alloc&y&A&L&Run&Tail& ->).
assert(C:code start=Yh)by exact(proj1 M);change(lookup_code(code start) (strlit "node_new_ext")args=Some(pc,(ls,rt)))in L;rewrite C in L.
pose proof(YaFy _ _ _ _(dec_clock start)alloc hp fp sp value L C Ptr O Run)as Fresh.
destruct(YaFz _ _ _ _ _ _ _ Ptr O Fresh)as(NewPtr&NewOrder).
assert(Floor:w2n Yz<=w2n sp).
{ change(w2n Yz)with scratchStart;destruct O as(_&_&low&ok&_);lia. }
pose proof(YaAR(dec_clock start)alloc hp 56 value(w2n sp)hi root _ Fresh Floor Cap Chain)as Live.
destruct Fresh as(-> &Room&Ceiling&Globals&Outside).
set(entry:=set_var(strlit "ex") (ValWord hp) (set_locals(locals start)alloc))in Tail.
assert(Ready:Ya entry(strlit "ex")hp/\ Ya entry YbL root/\ Ya entry Ygn(n2w 0)).
{ unfold Ya,entry,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Ready as(Ex&T&Md).
change(evaluate(YaFI(strlit "ex"),entry)=(None,y))in Tail.
destruct(YaFK(strlit "ex")entry y root hp(w2n sp)hi ExtensionFrame fs free
ltac:(discriminate)Ex T Md ltac:(clear -Room Ceiling Floor;lia)Cap Live Tail)as(prev&EndT&Res&EndM&G&Ch&Rank).
exists prev;assert(PtrY:YaK y(Yab hp(n2w 56))fp sp)by(unfold YaK;rewrite G;exact NewPtr).
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact EndT]]|].
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Res]]|].
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact EndM]]|].
split;[exact PtrY|split;[exact NewOrder|split;[exact Room|split;assumption]]].
Qed.
Lemma YaG2 {F} (s t:state 64 F)root p q:Ya s YbL root ->memory s(root+n2w 8)%w=Word(n2w 1) ->evaluate(If(Cmp Equal(panLang.Load One(increment YbL(n2w 8))) (panLang.Const(n2w 1)))p q,s)=(None,t) ->evaluate(p,s)=(None,t).
Proof.
intros Top Kind E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
rewrite(Ybe s _ _(n2w 8)Top)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _);[rewrite Kind in E;exact E|discriminate E].
Qed.
Theorem YaG3 {F} (s t:state 64 F)hp fp sp hi root rv fs free:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->Ya s(strlit "result")rv ->Ya s Ygn(n2w 0) ->w2n rv+32<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(ExtensionFrame::fs) ->evaluate(snd YkK,s)=(None,t) ->exists prev,Ya t YbL prev/\ Ya t(strlit "result")hp/\ Ya t Ygn(n2w 0) /\
YaK t(Yab hp(n2w 56))fp sp/\ Ybz(Yab hp(n2w 56))fp sp/\
w2n hp+56<=w2n(Yab hp(n2w 56)) /\ witness_chain(memory t) (w2n sp)hi prev fs/\
Yoj free fs 0<Yoj free(ExtensionFrame::fs)0.
Proof.
intros M Ptr O Top R Md Safe Cap Chain E.
rewrite(YaFs s root Md Top(proj1 Chain))in E.
destruct(YdV _ _ _ _ _ _ E)as(hash&u&Read&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya3 _ _ _ _ Body)as(z&Update&Dispatch).
assert(Local:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaFt start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G&L&Above).
assert(Copy:forall i,i<88 ->memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_&Low&High&_);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" ->Ya s key w ->Ya z key w)by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbL root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact(proj1(proj2(proj2(proj2 Chain)))). }
pose proof(YaG2 z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(ExtensionFrame::fs)).
{ apply(YIu _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaK z hp fp sp)by(unfold YaK;rewrite G;exact Ptr).
destruct(YaG1 z u hp fp sp root hi fs free(YQ _ _ _ _ Update M)Pz O Tz(Words Ygn(n2w 0)ltac:(discriminate)Md)Cap Cz Run)as(prev&T&Res&Mode&P&Ord&Room&C&Rank).
exists prev;split;[apply YcI;[discriminate|exact T]|].
split;[apply YcI;[discriminate|exact Res]|].
split;[apply YcI;[discriminate|exact Mode]|].
split;[exact P|split;[exact Ord|split;[exact Room|split;assumption]]].
Qed.
End Q6K.
Module Qpc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0x Qa0y Qad Q6K.
Definition YaG4 dst f args:=Call(Some(Some(Local,dst),Some(strlit "RlpErr",(strlit "e",Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 3)]))))f args:prog 64.
Lemma Y5W {F} (s t:state 64 F)args r:code s=Yh ->evaluate(Call(Some(None,None)) (strlit "mpt_fail")args,s)=(r,t) ->normal_or_return r ->False.
Proof.
intros C E Good;destruct(YbE _ _ _ _ _ E Good)as(vs&pc&ls&rt&v&z&_&L&Run&_).
unfold lookup_code in L;rewrite C,mpt_fail_lookup in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
eapply Ya7v;exact Run.
Qed.
Lemma YaG5 {F} dst f args tail(s t:state 64 F)out:code s=Yh ->evaluate(Seq(YaG4 dst f args)tail,s)=(Some(panSem.Return out),t) ->exists vs pc ls rt v z,extra.OPT_MMAP(eval s)args=Some vs/\
lookup_code Yh f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
unfold YaG4 in E;rewrite(evaluate_eqn(Call _ _ _))in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
rewrite C in E;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate E.
- destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E].
match type of E with context[evaluate(Call _ _ _,?entry)]=>set(handler:=entry)in*end.
destruct(evaluate(Call _ _ _,handler))as[[r|]u]eqn:H;[injection E as -> ->|].
all:exfalso;exact(Y5W handler _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)H I).
Qed.
Fixpoint ends_path(p:prog 64) :=match p with|panLang.Return _|Raise _ _=>true|Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>ends_path q|If _ p q=>ends_path p&&ends_path q|_=>false end.
Lemma Y7l {F} p:ends_path p=true ->forall(s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;intros Good st t E;try discriminate Good.
- destruct(YdV _ _ _ _ _ _ E)as(? & ? &_&B&_);eapply IHp;eassumption.
- destruct(Qa0.Ya3 _ _ _ _ E)as(? &_&B);eapply IHp2;eassumption.
- apply Bool.andb_true_iff in Good as[L R];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[eapply IHp1|eapply IHp2];eassumption.
- destruct(Yhf _ _ _ _ _ _ _ E)as(? & ? & ? & ? & ? & ? & ? &_&_&_&B&_);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval st e);try discriminate E;destruct(_&&_)%bool;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);try discriminate E;destruct(_<=?_);discriminate E.
Qed.
Lemma Y38 {F} g p q(s t:state 64 F)out:ends_path p=true ->evaluate(Seq(If g p panLang.Skip)q,s)=(Some(panSem.Return out),t) ->evaluate(p,s)=(Some(panSem.Return out),t) \/evaluate(q,s)=(Some(panSem.Return out),t).
Proof.
intros End E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(p,s))as[[r|]u]eqn:P;[injection E as -> ->;left;reflexivity|exfalso;exact(Y7l p End s u P)].
Qed.
Lemma after_mpt_guard {F} g args tail(s t:state 64 F)out:code s=Yh ->evaluate(Seq(If g(Call(Some(None,None)) (strlit "mpt_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return out),t) ->evaluate(tail,s)=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;exact E].
destruct(evaluate(Call _ _ _,s))as[[r|]u]eqn:H;[injection E as -> ->|];exfalso;exact(Y5W s _ _ _ C H I).
Qed.
End Qpc.
Module Qa11.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0x Qa0y Qad Q6K Qpc.
Import Parameters.
Lemma Y6n {F} a b c d(s t:state 64 F)value:evaluate(panLang.Return(panLang.RStruct[a;b;c;d]),s)=(Some(panSem.Return value),t) ->exists w x y z,eval s a=Some w/\ eval s b=Some x/\ eval s c=Some y/\ eval s d=Some z/\
value=panSem.RStruct[w;x;y;z] /\ t=empty_locals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP];destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate.
cbn[option.OPTION_BIND];destruct(_<=?_);[intros[= <- <-];eauto 12|discriminate].
Qed.
Lemma YaG6 {F} hash pc ls rt(s t:state 64 F)hp fp sp v:lookup_code Yh(strlit "node_new_hashed") [ValWord hash]=Some(pc,(ls,rt)) ->code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->Y1s s t hp 32 v.
Proof.
assert(D:FLOOKUP Yh(strlit "node_new_hashed")=Some([(strlit "hash",One)],(Yi guestFn_node_new_hashed,One)))by(vm_compute;reflexivity).
intros L C Ptr O E. unfold lookup_code in L. rewrite D in L. destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
eapply YaAO in E;[exact E|exact C|exact(proj1 Ptr)|exact(proj1(proj2 O))|].
intros key[<-|[]];cbn[set_locals locals];eexists;reflexivity.
Qed.
Definition YaG7(v:panSem.v 64) (hp:word 64) :=
(exists ptr,v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] /\ w2n ptr+32<=w2n hp) \/
(exists data size(hash:word 64),v=panSem.RStruct[ValWord(n2w 1);data;size;ValWord hash]).
Definition YaG8 {F} (s t:state 64 F) (hp fp sp:word 64)v:=exists hp',w2n hp<=w2n hp' /\ Ybz hp' fp sp/\ YaK t hp' fp sp/\
Yu9 s t(w2n sp) /\ YaG7 v hp'.
Theorem YaG9 {F} (s t:state 64 F)hp fp sp out:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(Yi guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->YaG8 s t hp fp sp out.
Proof.
intros M Ptr O E;unfold Yi in E;cbn[guestFn__resolve_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it&u&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err&y&_&B& ->).
match type of B with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(YaG5 _ _ _ _ start y out(proj1 M)B)as(args&pc&ls&rt&v&z&_&L&Run&Rest).
set(input:=set_locals ls(dec_clock start))in*.
assert(Pre:framed s input hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof(YXY _ _ _ _ L s input z hp fp sp v Pre Run)as Post.
destruct(YaFd _ _ _ _ input z v L(proj1 M)Run)as(tag&hash&len&total& ->).
match type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in*end.
assert(It:FLOOKUP(locals parsed) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total]))by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply Y38 in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(Y6n _ _ _ _ _ _ _ Inline)as(w&x&sz&h& [= <-] &_&_& [= <-] & -> & ->).
destruct Post as(_&_&P&_&High);exists hp;split;[lia|split;[exact O|split;[exact P|split;[exact High|right;eauto 6]]]]. }
apply Y38 in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(Y6n _ _ _ _ _ _ _ Empty)as(w&x&sz&h& [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
destruct Post as(_&_&P&_&High);exists hp;split;[lia|split;[exact O|split;[exact P|split;[exact High|left;exists(n2w 0);split;[reflexivity|]]]]].
change(32<=w2n hp);destruct O as[Low _];change(2701131776<=w2n hp)in Low;lia. }
assert(C:code parsed=Yh)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed y out C Lookup)as DB.
destruct(Ybb _ _ _ _ _ _ _ _ DB)as(vs&b&locals0&sh&val0&looked&a&_&DBL&DBR&Cont& ->).
rewrite C in DBL;pose proof(YaFk _ _ _ _ DBL s(set_locals locals0(dec_clock parsed))looked hp fp sp val0 Post DBR)as PostDB.
match type of Cont with evaluate(_,?st)=_=>set(found:=st)in*end.
assert(IF:FLOOKUP(locals found) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply Y38 in Cont;[|reflexivity];destruct Cont as[Miss|Hit].
2:{ destruct(Y6n _ _ _ _ _ _ _ Hit)as(w&x&sz&h& [= <-] &_&_&H& -> & ->).
cbn[eval]in H;rewrite IF in H;injection H as<-.
destruct PostDB as(_&_&P&_&High);exists hp;split;[lia|split;[exact O|split;[exact P|split;[exact High|right;eauto 6]]]]. }
destruct(Ybb _ _ _ _ _ _ _ _ Miss)as(argsH&pcH&lsH&rtH&node&alloc&final&Hargs&LH&Alloc&Ret& ->).
cbn[extra.OPT_MMAP eval]in Hargs;rewrite IF in Hargs;injection Hargs as<-.
destruct PostDB as(Map&_&P&_&High).
assert(Code:code found=Yh)by exact(proj1 Map);rewrite Code in LH.
pose proof(YaG6 hash pcH lsH rtH(dec_clock found)alloc hp fp sp node LH Code P O Alloc)as Fresh.
destruct(YaFz _ _ _ _ _ _ _ P O Fresh)as[NewP NewO].
destruct Fresh as(-> &Room&Limit&_&Outside).
destruct(Y6n _ _ _ _ _ _ _ Ret)as(w&x&sz&h& [= <-] &X& [= <-] & [= <-] & -> & ->).
cbn[eval set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;injection X as<-.
exists(Yab hp(n2w 32));split;[clear -Room;lia|split;[exact NewO|split;[exact NewP|split]]].
- intros addr Above;change(memory alloc addr=memory s addr);rewrite Outside.
+exact(High addr Above).
+right;destruct O as(_&_&Low&Order&_);change(w2n Yz)with scratchStart in Limit;clear -Room Limit Above Low Order;lia.
- left;exists hp;auto.
Qed.
End Qa11.
Module Qy2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0x Qa0y Qad Q6K Q4d QwB QfN Qpc Qa11 QaO QeY Qa0 Qg5.
Import asm.
Import lemmas.
Import QRN QdP Qdf Qa0W Qh0 Qfi.
Import SourceSemantics.
Definition YaGA:=match Yi guestFn_key_to_nibbles with Dec _ _ _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition YaGB:=While(chunk_guard(strlit "i") (strlit "n")4 true)YaGA.
Fixpoint byte_assign_block(p:prog 64) :=match p with Dec _ _ _ q=>byte_assign_block q|Seq a b=>byte_assign_block a&&byte_assign_block b|StoreByte _ _|Assign Local _ _=>true|_=>false end.
Lemma Y01 {F} p:byte_assign_block p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBb r.
Proof.
induction p;intros Good st u r E;try discriminate Good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try(injection E as<- <-;exact I).
destruct(evaluate(p,_))as[o t]eqn:P;injection E as<- <-;exact(IHp Good _ _ _ P).
- destruct v;[|discriminate Good];destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];injection E as<- <-;exact I.
- destruct(eval st e)as[[[w]| | ]|],(eval st e0)as[[[v]| | ]|];try(injection E as<- <-;exact I).
destruct(mem_store_byte _ _ _ _ _);injection E as<- <-;exact I.
- destruct(evaluate(p1,st))as[[z|]t]eqn:L;apply Bool.andb_true_iff in Good as[A B].
+injection E as<- <-;exact(IHp1 A _ _ _ L).
+exact(IHp2 B _ _ _ E).
Qed.
Lemma YaGC {F} (s t:state 64 F)i n:Ya s(strlit "i")i ->Ya s(strlit "n")n ->evaluate(YaGB,s)=(None,t) ->w2n n<w2n i+4*(clock s-clock t)+4.
Proof.
remember(clock s)as fuel;revert s i Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->I N E;unfold YaGB in E;rewrite evaluate_eqn in E;cbn[evaluate_body chunk_guard eval]in E.
rewrite N,(Ybe s _ i(n2w 4)I)in E;cbn[ValWord word_cmp]in E.
change(word_hs n(i+n2w 4)%w)with(negb(word_lo n(i+n2w 4)%w))in E;rewrite word_lo_w2n in E.
assert(Bound:w2n(i+n2w 4)%w<=w2n i+4).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 4:word 64))with 4;apply N.Div0.mod_le. }
destruct(N.ltb_spec(w2n n) (w2n(i+n2w 4)%w))as[Stop|Go].
- injection E as<-;lia.
- destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaGA,dec_clock s))as[[z|]u]eqn:B.
{ pose proof(Y01 YaGA eq_refl _ _ _ B)as K;destruct z;contradiction||discriminate E. }
pose proof(YhO(strlit "i")YaGA 4 eq_refl(dec_clock s)i I)as Inc;rewrite B in Inc.
pose proof(YhO(strlit "n")YaGA 0 eq_refl(dec_clock s)n N)as Keep;rewrite B,(proj1 WORD_ADD_0)in Keep.
pose proof(evaluate_clock _ _ _ _ B)as T;cbn[clock dec_clock set_clock]in T.
specialize(IH(clock u)ltac:(lia)u _ eq_refl Inc Keep E).
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
Lemma YaGD {F} g p(s t:state 64 F)value:byte_assign_block p=true ->evaluate(While g p,s)<>(Some(panSem.Return value),t).
Proof.
intro Shape;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
- destruct r;try discriminate E;pose proof(Y01 p Shape _ _ _ B);contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as K;cbn[clock dec_clock set_clock]in K;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma YaGE {F} : @YsY F YaGB(Yjt 4).
Proof.
change(Yjt 4)with((1+0)*Yjt(4*1)).
apply(Ya9h _ _(strlit "key") (strlit "i")1 4 true 0);try reflexivity;try solve[split;reflexivity||discriminate].
intros st r t M E _;pose proof(Qgu.YD9 YaGA 0 eq_refl st)as B;rewrite E in B;exact B.
Qed.
Theorem YaGF {F} (s t:state 64 F)n value:mapped s ->Ya s(strlit "n")n ->evaluate(Yi guestFn_key_to_nibbles,s)=(Some(panSem.Return value),t) ->w2n n<4*Yjt 4+4.
Proof.
intros M N E;destruct(returned_decl _ _ _ _ _ _ _ E)as(i&done0& [= <-] &B&_).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in B.
destruct(Ydv _ _ _ _ _(fun s0 t0 v=>YaGD _ YaGA s0 t0 v eq_refl)B)as(u&Loop&_).
pose proof(YaGE entry None u M Loop ltac:(discriminate))as Price.
assert(I:Ya entry(strlit "i") (n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N':Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(YaGC entry u(n2w 0)n I N' Loop)as Work;change(w2n(n2w 0:word 64))with 0 in Work;lia.
Qed.
Lemma YaGG {F} key n dst pc ls sh(s t:state 64 F)v:mapped s ->lookup_code Yh(strlit "key_to_nibbles") [key;ValWord n;dst]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->w2n n<4*Yjt 4+4.
Proof.
assert(D:FLOOKUP Yh(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
intros M L E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
eapply YaGF;[| |exact E];[exact M|].
unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "key",key) |+ (strlit "n",ValWord n) |+ (strlit "out",dst)) (strlit "n")=Some(ValWord n));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Corollary YaGH {F} key(n:word 64)dst pc ls sh(s t:state 64 F)v:mapped s ->lookup_code Yh(strlit "key_to_nibbles") [key;ValWord(n-n2w 1)%w;dst]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->0<w2n n/\ 2*w2n n+8<dimword 64/\ w2n(n2w 2*n)%w=2*w2n n.
Proof.
intros M L E;pose proof(YaGG _ _ _ _ _ _ s t v M L E)as K.
change(4*Yjt 4+4)with 31104957936 in K.
destruct(N.eq_dec(w2n n)0)as[Z|NZ].
- assert(n=n2w 0)by(apply word_eq_w2n;exact Z);subst n;vm_compute in K;discriminate.
- rewrite word_sub_w2n in K by(apply WORD_LS;change(1<=w2n n);lia).
change(w2n(n2w 1:word 64))with 1 in K;change(dimword 64)with 18446744073709551616.
split;[lia|split;[lia|unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 2:word 64))with 2;apply N.mod_small;change(2*w2n n<18446744073709551616);lia]].
Qed.
End Qy2.
Module Qbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0x Qa0y Qad Q6K Q4d QwB QfN Qpc Qa11 QaO QeY Qa0 Qg5.
Import asm.
Import lemmas.
Import QRN QdP Qdf Qa0W Qh0 Qfi.
Import SourceSemantics.
Import alignment.
Import Qy2 QbJ.
Definition YdH {F} (s t:state 64 F) (start len:N) :=forall a,w2n a+8<=start \/start+len<=w2n a ->memory t a=memory s a.
Lemma YEV {F} dst src(s t:state 64 F)addr start len:eval s dst=Some(ValWord addr) ->start<=w2n addr<start+len ->evaluate(StoreByte dst src,s)=(None,t) ->locals t=locals s/\ globals t=globals s/\ YdH s t start len.
Proof.
intros A In E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E.
destruct(eval s src)as[[[w]| | ]|];try discriminate E.
cbn[ValWord]in E;unfold mem_store_byte in E;destruct(memory s(byte_align addr));destruct(classical_dec _);[injection E as<-|discriminate E].
split;[reflexivity|split;[reflexivity|]];intros a Range;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|];[subst a|reflexivity];unfold byte_align in Range;rewrite w2n_align in Range.
change(w2n addr/8*8+8<=start \/start+len<=w2n addr/8*8)in Range;lia.
Qed.
Definition scaled_index:exp 64:=Panop Mul[panLang.Const(n2w 2);Var Local(strlit "i")].
Definition YaGI(offset:N) :exp 64:=Op Add([Var Local(strlit "out");scaled_index] ++if offset=?0 then[]else[panLang.Const(n2w offset)]).
Lemma YaGJ {F} (s:state 64 F)dst x offset:Ya s(strlit "out")dst ->Ya s(strlit "i") (n2w x) ->eval s(YaGI offset)=Some(ValWord(dst+n2w(2*x+offset))%w).
Proof.
intros D X;unfold YaGI;destruct(N.eqb_spec offset 0)as[->|NZ];cbn[scaled_index eval extra.OPT_MMAP app];rewrite D,X.
- change(Some(ValWord(dst+(n2w 2*n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(2*x+0))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w,N.add_0_r;reflexivity.
- change(Some(ValWord(dst+(n2w 2*n2w x+(n2w offset+n2w 0)))%w)=Some(ValWord(dst+n2w(2*x+offset))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Inductive nibble_chunk(d:N) :prog 64 ->Prop:=
|nibble_increment:nibble_chunk d(Assign Local(strlit "i") (increment(strlit "i") (n2w d)))
|nibble_decl key sh e p:key<>strlit "out" ->key<>strlit "i" ->nibble_chunk d p ->nibble_chunk d(Dec key sh e p)
|nibble_byte k e p:k<2*d ->nibble_chunk d p ->nibble_chunk d(Seq(StoreByte(YaGI k)e)p).
Definition YaGK:=match Yi guestFn_key_to_nibbles with Dec _ _ _(Seq _(Seq(While _ p)_))=>p|_=>panLang.Skip end.
Ltac nibble_shape:=first[apply nibble_increment|apply nibble_decl;[discriminate|discriminate|nibble_shape]
|lazymatch goal with|- nibble_chunk _(Seq(StoreByte(Op _[_;_;panLang.Const(n2w ?k)])_)_)=>apply(nibble_byte _ k);[lia|nibble_shape]
| |- nibble_chunk _(Seq(StoreByte(Op _[_;_])_)_)=>apply(nibble_byte _ 0);[lia|nibble_shape]end].
Lemma YaGL:nibble_chunk 4 YaGA/\ nibble_chunk 1 YaGK.
Proof. split;cbv[YaGA YaGK Yi guestFn_key_to_nibbles body];nibble_shape. Qed.
Lemma YaGM {F} d p:nibble_chunk d p ->forall(s t:state 64 F)dst x size,Ya s(strlit "out")dst ->Ya s(strlit "i") (n2w x) ->x+d<=size ->w2n dst+2*size<=dimword 64 ->evaluate(p,s)=(None,t) ->globals t=globals s/\ YdH s t(w2n dst) (2*size).
Proof.
induction 1;intros s t dst x size D X Fit Cap E.
- destruct(YcY _ _ _ _ E)as(? &_& ->);split;[reflexivity|intros a Range;reflexivity].
- destruct(YdV _ _ _ _ _ _ E)as(v&z&_&B& ->).
apply(IHnibble_chunk(set_var key v s)z dst x size);[| |exact Fit|exact Cap|exact B];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(Ya3 _ _ _ _ E)as(u&W&Tail).
pose proof(YaGJ s dst x k D X)as A.
assert(Bound:w2n dst<=w2n(dst+n2w(2*x+k))%w<w2n dst+2*size)by(rewrite Yq by lia;lia).
destruct(YEV _ _ s u _ _ _ A Bound W)as(Loc&G&Outside).
assert(Du:Ya u(strlit "out")dst)by(unfold Ya;rewrite Loc;exact D).
assert(Xu:Ya u(strlit "i") (n2w x))by(unfold Ya;rewrite Loc;exact X).
destruct(IHnibble_chunk _ _ _ _ _ Du Xu Fit Cap Tail)as(Gt&Ot).
split;[congruence|intros a R;rewrite Ot,Outside by exact R;reflexivity].
Qed.
Lemma YaGN {F} full d p size dst:nibble_chunk d p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->0<d -> (full=false ->d=1) ->size+d<dimword 64 ->w2n dst+2*size<=dimword 64 ->forall x(s t:state 64 F),x<=size ->cursor s(strlit "i") (strlit "n")x size ->Ya s(strlit "out")dst ->evaluate(While(chunk_guard(strlit "i") (strlit "n")d full)p,s)=(None,t) ->exists y,y<=size/\ cursor t(strlit "i") (strlit "n")y size/\ Ya t(strlit "out")dst/\
globals t=globals s/\ YdH s t(w2n dst) (2*size).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember(size-x)as rem;revert x Heqrem.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x ->s t Bound Cur D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YY9 _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done].
2:{ injection E as<-;exists x;split;[exact Bound|split;[exact Cur|split;[exact D|split;[reflexivity|intros a R;reflexivity]]]]. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(Y01 p Ordinary _ _ _ B);destruct r;contradiction||discriminate E. }
destruct Cur as[I Narg];destruct(YaGM d p Shape(dec_clock s)u dst x size D I Go Cap B)as(G&Mem).
pose proof(YhO _ _ _ Step(dec_clock s)_ I)as I';rewrite B,word_add_n2w in I'.
pose proof(YhO _ _ _ Out(dec_clock s)_ D)as D';rewrite B,(proj1 WORD_ADD_0)in D'.
pose proof(YhO _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B,(proj1 WORD_ADD_0)in N'.
destruct(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u t Go(conj I' N')D' E)as(y&End&C&Dt&Gt&Mt).
exists y;split;[exact End|split;[exact C|split;[exact Dt|split;[exact(eq_trans Gt G)|]]]].
intros a H;rewrite Mt by exact H;exact(Mem a H).
Qed.
Theorem YaGO {F} (s t:state 64 F)dst n v:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=dimword 64 ->evaluate(Yi guestFn_key_to_nibbles,s)=(Some(panSem.Return v),t) ->globals t=globals s/\ YdH s t(w2n dst) (2*w2n n).
Proof.
intros D Narg Fits Cap E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&final& [= <-] &Run& ->).
set(start:=set_var(strlit "i") (ValWord(n2w 0))s)in Run.
destruct(Ydv _ _ _ _ _(fun a b w=>YaGD _ YaGA a b w eq_refl)Run)as(u&Wide&Tail).
destruct(Ydv _ _ _ _ _(fun a b w=>YaGD _ YaGK a b w eq_refl)Tail)as(z&Narrow&Ret).
assert(DS:Ya start(strlit "out")dst)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor start(strlit "i") (strlit "n")0(w2n n))by(unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct(YaGN true 4 YaGA(w2n n)dst(proj1 YaGL)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits Cap 0 start u ltac:(lia)Cur DS Wide)as(x&Small&C&Du&G&M).
destruct(YaGN false 1 YaGK(w2n n)dst(proj2 YaGL)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(auto)ltac:(lia)Cap x u z Small C Du Narrow)as(_&_&_&_&G' &M').
pose proof(Ypj _ _ _ Ret)as ->.
split;[exact(eq_trans G' G)|intros a A;change(memory z a=memory s a);rewrite M' by exact A;exact(M a A)].
Qed.
End Qbb.
Module Qgy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0x Qa0y Qad Q6K Q4d QwB QfN Qpc Qa11 QaO QeY Qa0 Qg5.
Import asm.
Import lemmas.
Lemma Yxh {F} (s:state 64 F)op args value:eval s(Op op args)=Some value ->exists w,value=ValWord w.
Proof.
cbn[eval];destruct(extra.OPT_MMAP _ _);[destruct(list.EVERY _ _)|];try discriminate.
destruct(wordLang.word_op _ _);[intros[= <-];eauto|discriminate].
Qed.
Lemma YaGP {F} (args:list(panSem.v 64))pc ls rt(s t:state 64 F)v:lookup_code Yh(strlit "rlp_item_total_unchecked")args=Some(pc,(ls,rt)) ->evaluate(pc,s)=(Some(panSem.Return v),t) ->exists w,v=ValWord w.
Proof.
intros L E;unfold lookup_code in L;rewrite YaAh in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
assert(Done:checks s(Yi guestFn_rlp_item_total_unchecked) (fun _=>False) (fun val=>exists w,val=ValWord w)).
{ unfold Yi;cbn[guestFn_rlp_item_total_unchecked body].
Ltac scalar_path:=cbv beta;lazymatch goal with| |- checks _(Dec _ _ _ _)_ _=>apply Ya83;intros ? ?;scalar_path| |- checks _(DecCall _ _ _ _ _)_ _=>apply Ya84;intros ? ? ?;scalar_path| |- checks _(Seq _ _)_ _=>apply Ya7y;scalar_path| |- checks _(If _ _ _)_ _=>apply Ya7z;[intros ? ? ?|intro];scalar_path| |- checks _ panLang.Skip _ _=>apply Ya80;scalar_path| |- checks _(panLang.Return _)_ _=>apply Ya82;intros val V;first[eapply Yxh;exact V|injection V as<-;eauto]end.
scalar_path. }
exact(Done _ _ E).
Qed.
Lemma YaGQ {F} (s t:state 64 F)arr i:code s=Yh ->Ya s(strlit "arr")arr ->Ya s(strlit "i")i ->evaluate(YaAg,s)=(None,t) ->globals t=globals s/\ Ya t(strlit "i") (i+n2w 1)%w/\
forall a,a<>Yng arr i ->a<>(Yng arr i+n2w 8)%w ->memory t a=memory s a.
Proof.
intros C Arr Id E;destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&Look&Run&Write& ->).
change(extra.OPT_MMAP(eval s) [Op Add[Var Local(strlit "p");Var Local(strlit "off")]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Op Add[Var Local(strlit "p");Var Local(strlit "off")]))as[addr|]eqn:Sum;[|discriminate Args].
destruct(YA8 _ _ _ _ Sum)as(p&off&P&O&_).
rewrite C in Look;set(entry:=set_locals ls(dec_clock s))in Run.
pose proof(YaAi _ _ _ _ Look entry z _ C Run)as MG.
destruct(YaGP _ _ _ _ entry z val Look Run)as[len ->].
set(dest:=set_var(strlit "total") (ValWord len) (set_locals(locals s)z))in*.
assert(Local:forall k w,k<>strlit "total" ->Ya s k w ->Ya dest k w).
{ unfold dest,Ya;cbn[set_var set_locals locals];intros;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Len:Ya dest(strlit "total")len)by(unfold dest,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaAe dest u arr i p off len(Local(strlit "arr")arr ltac:(discriminate)Arr)
(Local(strlit "i")i ltac:(discriminate)Id) (Local(strlit "p")p ltac:(discriminate)P)
(Local(strlit "off")off ltac:(discriminate)O)Len Write)as(_&_&Idx&G&Outside).
unfold Yy in MG;injection MG as Mem Glob.
split;[exact(eq_trans G Glob)|split;[apply YcI;[discriminate|exact Idx]|]].
intros a D1 D2;change(memory u a=memory s a);rewrite(Outside _ D1 D2);change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Theorem YaGR {F} (s t:state 64 F)arr count idx:code s=Yh ->Ya s(strlit "arr")arr ->Ya s(strlit "count") (n2w count) ->Ya s(strlit "i") (n2w idx) ->idx<=count ->count<dimword 64 ->w2n arr+count*16<=dimword 64 ->evaluate(YaBd,s)=(None,t) ->globals t=globals s/\
forall a,Yxi arr(count*16)a ->memory t a=memory s a.
Proof.
remember(count-idx)as fuel eqn:F0;revert s idx F0.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s idx ->C Arr Count I Less Bnd Cap E;unfold YaBd in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Count,I in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in E by lia.
destruct(N.ltb_spec idx count)as[More|Done].
2:{ injection E as<-;split;[reflexivity|intros;reflexivity]. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaAg,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YaBc YaAg eq_refl _ _ _ Step)as Ord.
destruct r;try contradiction;discriminate E. }
destruct(YaGQ(dec_clock s)u arr(n2w idx)C Arr I Step)as(G&Next&Outside).
rewrite word_add_n2w in Next.
assert(Stable:forall k,framed k YaAg=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k Ok;exact(Ybi k _ Ok _ _ _ Step Logic.I)).
assert(Arr':Ya u(strlit "arr")arr)by(unfold Ya;rewrite Stable by reflexivity;exact Arr).
assert(Count':Ya u(strlit "count") (n2w count))by(unfold Ya;rewrite Stable by reflexivity;exact Count).
destruct(IH(count-(idx+1))ltac:(lia)u(idx+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Arr' Count' Next ltac:(lia)Bnd Cap E)as(Gt&Final).
split;[exact(eq_trans Gt G)|intros a Bounds;rewrite Final by exact Bounds;apply Outside].
- intro Eq;subst a;unfold Yxi in Bounds;rewrite(proj1(YzD arr idx 8))in Bounds.
assert(A:w2n(arr+n2w(idx*16))%w=w2n arr+idx*16)by(apply QZ.Yq;lia).
rewrite A in Bounds;lia.
- intro Eq;subst a;unfold Yxi in Bounds;rewrite(proj2(YzD arr idx 8))in Bounds.
assert(A:w2n(arr+n2w(idx*16+8))%w=w2n arr+(idx*16+8))by(apply QZ.Yq;lia).
rewrite A in Bounds;lia.
Qed.
End Qgy.
Module Qhi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0x Qa0y Qad Q6K Q4d QwB QfN Qpc Qa11 QaO QeY Qa0 Qg5.
Import asm.
Import lemmas.
Import Qgy Qad Q6K.
Import Parameters.
Lemma YzZ {F} size pc ls rt(s t:state 64 F)hp fp sp val:code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->lookup_code Yh(strlit "alloc") [ValWord size]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) ->val=ValWord hp/\ w2n hp+w2n size<=w2n(Yab hp size) /\
YaK t(Yab hp size)fp sp/\ Ybz(Yab hp size)fp sp/\ memory t=memory s.
Proof.
intros C P O L E;unfold lookup_code in L;rewrite Yew in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YdU _ _ size _)in E;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord size)) (strlit "n")=Some(ValWord size));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as(base&At&Room&Lim& -> &Mem&G).
change(FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base))in At;rewrite(proj1 P)in At;injection At as<-.
specialize(Room(proj1(proj2 O))).
assert(Fresh:Y1s s t hp(w2n size) (ValWord hp)).
{ unfold Y1s;rewrite n2w_w2n;repeat first[reflexivity|assumption|split];intros;rewrite Mem;reflexivity. }
destruct(YaFz s t hp fp sp(w2n size)_ P O Fresh)as[Pt Ot];rewrite n2w_w2n in Pt,Ot;auto 7.
Qed.
Definition YaGS {F} (s t:state 64 F)hp fp sp count:=let limit:=Yab hp(n2w(count*16))in
w2n hp+count*16<=w2n limit/\ YaK t limit fp sp/\ Ybz limit fp sp/\
YPh s t(w2n hp) /\ Yu9 s t(w2n sp).
Theorem YaGT {F} (s t:state 64 F)hp fp sp out:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(Yi guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->exists count,out=panSem.RStruct[ValWord hp;ValWord count] /\
(w2n count*16<dimword 64 ->YaGS s t hp fp sp(w2n count)).
Proof.
intros M Ptr O E;destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Endian&_).
unfold Yi in E;cbn[guestFn_rlp_list_to_slices body]in E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&counted&u&Arg&L&Run&Allocate& ->).
rewrite(proj1 M)in L;set(input:=set_locals ls(dec_clock s))in Run.
assert(Pre:QrU.framed s input hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
destruct(YaFD _ _ _ _ L s input counted hp fp sp val Pre Run)as(Map&_&P&Below&High).
set(start:=set_var(strlit "count")val(set_locals(locals s)counted))in Allocate.
destruct(Ybb _ _ _ _ _ _ _ _ Allocate)as(vs&b&l&sh&arr&allocated&y&Size&Lookup&Build&Init& ->).
cbn[extra.OPT_MMAP eval start set_var set_locals locals]in Size;rewrite FLOOKUP_UPDATE in Size.
destruct val as[[count] | | ];try discriminate Size.
change(Some[ValWord(count*n2w 16)%w]=Some vs)in Size;injection Size as<-.
assert(C:code start=Yh)by exact(proj1 Map);rewrite C in Lookup.
destruct(YzZ _ _ _ _(dec_clock start)allocated hp fp sp arr C P O Lookup Build)as(-> &Room&Ptr' &Ord&Mem).
set(array:=set_var(strlit "arr") (ValWord hp) (set_locals(locals start)allocated))in Init.
destruct(returned_decl _ _ _ _ _ _ _ Init)as(i&z& [= <-] &Init2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init2)as(off&v& [= <-] &Finish& ->).
match type of Finish with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq YaBd(panLang.Return(panLang.RStruct[Var Local(strlit "arr");Var Local(strlit "count")])),entry)=(Some(panSem.Return out),v))in Finish.
destruct(Ydv _ _ _ _ _(YaCo _ YaAg eq_refl)Finish)as(done0&Loop&Ret).
assert(Id:Ya entry(strlit "i") (n2w 0) /\ Ya entry(strlit "arr")hp/\ Ya entry(strlit "count")count).
{ unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Id as(I&A&N).
assert(A':Ya done0(strlit "arr")hp)by(unfold Ya;rewrite(Ybi(strlit "arr")YaBd eq_refl _ _ _ Loop Logic.I);exact A).
assert(N':Ya done0(strlit "count")count)by(unfold Ya;rewrite(Ybi(strlit "count")YaBd eq_refl _ _ _ Loop Logic.I);exact N).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval extra.OPT_MMAP]in Ret;rewrite A',N' in Ret;cbn[option.OPTION_BIND]in Ret.
destruct(_<=?_);[injection Ret as<- <-|discriminate Ret].
exists count;split;[reflexivity|intros Fits].
replace(count*n2w 16)%w with(n2w(w2n count*16):word 64)in*by(rewrite<-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
assert(Count:Ya entry(strlit "count") (n2w(w2n count)))by(rewrite n2w_w2n;exact N).
assert(Ce:code entry=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Build)C).
destruct(YaGR entry done0 hp(w2n count)0 Ce A Count I ltac:(lia) (w2n_lt count)ltac:(pose proof(w2n_lt(Yab hp(n2w(w2n count*16))));clear -Room H;lia)Loop)as(G&Other).
split;[exact Room|split;[change(YaK done0(Yab hp(n2w(w2n count*16)))fp sp);unfold YaK;rewrite G;exact Ptr'|split;[exact Ord|split]]].
- split;[exact Dom|split;[exact Endian|]];intros addr Low;change(memory done0 addr=memory s addr);rewrite Other by(left;exact Low).
change(memory allocated addr=memory s addr);rewrite Mem;apply(proj2(proj2 Below));destruct O as(_&H&Fp&_);lia.
- intros addr Above;change(memory done0 addr=memory s addr);rewrite Other;[change(memory allocated addr=memory s addr);rewrite Mem;exact(High addr Above)|].
right;destruct Ord as(_&Limit&Fp&Le&_);clear -Room Limit Fp Le Above;lia.
Qed.
End Qhi.
Module Qa12.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Qad Qaw QaG QaL.
Definition YHs {F} p(s:state 64 F) (P:state 64 F->Prop) :=let '(r,t):=evaluate(p,s)in match r with None=>P t|Some Error|Some TimeOut=>True|_=>False end.
Lemma YaGU {F} p q(s:state 64 F)P:YHs p s(fun u=>YHs q u P) ->YHs(Seq p q)s P.
Proof.
unfold YHs;rewrite(evaluate_eqn(Seq p q));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s))as[[r|]u];[destruct r|];auto.
Qed.
Lemma YaGV {F} i n d body size(P:state 64 F->Prop)
(stable:forall s,P s ->P(dec_clock s)) (positive:0<d) (small:size+d<dimword 64)
(step:forall x s,x+d<=size ->cursor s i n x size ->P s ->YHs body s(fun u=>cursor u i n(x+d)size/\ P u)):forall x s,x<=size ->cursor s i n x size ->P s ->YHs(chunk i n d body)s(fun u=>cursor u i n(YAO x size d)size/\ P u).
Proof.
intros x;remember(size-x)as rem eqn:measure;revert x measure;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x ->s le cur pre;unfold YHs at 1;unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(YY9 _ _ _ _ true _ _ cur le small ltac:(discriminate)).
destruct(N.leb_spec(x+d)size)as[more|done].
- change(bool_decide((n2w 1:word 64)=n2w 0))with false;cbn[negb].
destruct(clock s=?0);[exact Logic.I|].
pose proof(step x(dec_clock s)more cur(stable _ pre))as B;unfold YHs in B.
destruct(evaluate(body,dec_clock s))as[[res|]u];[destruct res;exact Logic.I||contradiction|].
destruct B as[C T];pose proof(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u more C T)as next.
assert(same:YAO(x+d)size d=YAO x size d).
{ unfold YAO,chunk_count;replace(size-x)with((size-(x+d))+1*d)by lia;rewrite N.div_add by lia;nia. }
unfold YHs,chunk in next;rewrite same in next;exact next.
- change(bool_decide((n2w 0:word 64)=n2w 0))with true;cbn[negb];unfold YAO,chunk_count;rewrite N.div_small by lia;rewrite N.mul_0_r,N.add_0_r;exact(conj cur pre).
Qed.
Definition YaGW {F} (origin:state 64 F)base size(u:state 64 F) :=Ya u(strlit "dst")base/\ globals u=globals origin/\
forall a,Yxi base size a ->memory u a=memory origin a.
Lemma YaGX {F} e(s:state 64 F)P addr:eval s e=Some(ValWord addr) ->
(forall(u:state 64 F),locals u=locals s ->globals u=globals s ->
(forall a,a<>addr ->memory u a=memory s a) ->P u) ->YHs(Store e(Const(n2w 0)))s P.
Proof.
intros A finish;unfold YHs;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite A.
cbn[ValWord flatten mem_stores];unfold mem_store;destruct(classical_dec(pred_set.IN addr(memaddrs s)));[|exact Logic.I].
apply finish;try reflexivity;intros a diff;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma region_store {F} (origin s:state 64 F)base size x addr e:cursor s(strlit "i") (strlit "n")x size ->YaGW origin base size s ->eval s e=Some(ValWord addr) ->w2n base<=w2n addr<w2n base+size ->YHs(Store e(Const(n2w 0)))s(fun u=>cursor u(strlit "i") (strlit "n")x size/\ YaGW origin base size u).
Proof.
intros C[D[G mem]]A valid;apply(YaGX _ _ _ _ A);intros u L glob keep.
split;[unfold cursor,Ya;rewrite L;exact C|split;[unfold Ya;rewrite L;exact D|split;[congruence|]]].
intros a O;rewrite keep;[exact(mem _ O)|intros ->;unfold Yxi in O;lia].
Qed.
Definition YaGY {F} (s:state 64 F) (base:word 64) (x size:N) (e:exp 64) :=exists addr,eval s e=Some(ValWord addr) /\ w2n base<=w2n addr<w2n base+size.
Lemma YaGZ {F} (s:state 64 F)base x size:Ya s(strlit "dst")base ->Ya s(strlit "i") (n2w x) ->x<size ->w2n base+size<=dimword 64 ->YaGY s base x size(Op Add[Var Local(strlit "dst");Var Local(strlit "i")]).
Proof.
intros D I X R;exists(base+n2w x)%w;split.
- cbn[eval extra.OPT_MMAP];rewrite D,I;change(Some(ValWord(base+(n2w x+n2w 0))%w)=Some(ValWord(base+n2w x)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small x)by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma YaGa {F} (s:state 64 F)base x off size:Ya s(strlit "dst")base ->Ya s(strlit "i") (n2w x) ->x+off<size ->w2n base+size<=dimword 64 ->YaGY s base x size(Op Add[Var Local(strlit "dst");Var Local(strlit "i");Const(n2w off)]).
Proof.
intros D I X R;exists(base+n2w(x+off))%w;split.
- cbn[eval extra.OPT_MMAP];rewrite D,I;change(Some(ValWord(base+(n2w x+(n2w off+n2w 0)))%w)=Some(ValWord(base+n2w(x+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
- unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(x+off))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma YaGb {F} p(s:state 64 F) (P Q:state 64 F->Prop) :YHs p s P -> (forall u,P u ->Q u) ->YHs p s Q.
Proof. unfold YHs;destruct(evaluate(p,s))as[[r|]u];[destruct r|];auto. Qed.
Lemma YaGc {F} (s origin:state 64 F)base size x e p(P:state 64 F->Prop) :cursor s(strlit "i") (strlit "n")x size ->YaGW origin base size s ->YaGY s base x size e ->
(forall u,cursor u(strlit "i") (strlit "n")x size ->YaGW origin base size u ->YHs p u P) ->YHs(Seq(Store e(Const(n2w 0)))p)s P.
Proof.
intros cur region(addr&A&B)tail;apply YaGU;eapply YaGb;
[exact(region_store origin s base size x addr e cur region A B)|intros u[C R];apply tail;assumption].
Qed.
Lemma YaGd {F} origin base size x d(s:state 64 F) :cursor s(strlit "i") (strlit "n")x size ->YaGW origin base size s ->YHs(Assign Local(strlit "i") (increment(strlit "i") (n2w d)))s(fun u=>cursor u(strlit "i") (strlit "n") (x+d)size/\ YaGW origin base size u).
Proof.
intros[I Len] [Dst[G Mem]];unfold YHs;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybe _ _ _ _ I),word_add_n2w.
destruct(is_valid_value _ _ _ _);[|exact Logic.I].
unfold cursor,YaGW,Ya;cbn[set_kvar set_var set_locals locals globals memory];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
Qed.
Definition zero_parts:=match Y3Z guestFn_memzero with Some p=>p|None=>Build_scan_parts(Const(n2w 0))panLang.Skip panLang.Skip panLang.Skip panLang.Skip(Const(n2w 0))end.
Ltac zero_stores size base d cur reg more room:=lazymatch goal with| |- YHs(Seq(Store _ _)_)_ _=>eapply YaGc;[exact cur|exact reg|first[eapply YaGa|eapply YaGZ];[exact(proj1 reg)|exact(proj1 cur)|lia|exact room]
|let st:=fresh "st" in let C:=fresh "C" in let R:=fresh "R" in intros st C R;zero_stores size base d C R more room]
|_=>apply YaGd;assumption
end.
Lemma YaGe {F} origin base size(s:state 64 F)x:cursor s(strlit "i") (strlit "n")x size ->YaGW origin base size s ->x+32<=size ->w2n base+size<=dimword 64 ->YHs(wide_block zero_parts)s(fun u=>cursor u(strlit "i") (strlit "n") (x+32)size/\ YaGW origin base size u).
Proof. intros C R more room;cbv[wide_block zero_parts Y3Z guestFn_memzero body];zero_stores size base 32 C R more room. Qed.
Lemma YaGf {F} origin base size(s:state 64 F)x:cursor s(strlit "i") (strlit "n")x size ->YaGW origin base size s ->x+8<=size ->w2n base+size<=dimword 64 ->YHs(word_block zero_parts)s(fun u=>cursor u(strlit "i") (strlit "n") (x+8)size/\ YaGW origin base size u).
Proof. intros C R more room;cbv[word_block zero_parts Y3Z guestFn_memzero body];zero_stores size base 8 C R more room. Qed.
End Qa12.
Module Qdr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Qad Qaw Qa12 QaY QfT.
Lemma YaGg {F} p tail(s t:state 64 F)value P:YHs p s P ->evaluate(Seq p tail,s)=(Some(panSem.Return value),t) ->exists u,P u/\ evaluate(tail,u)=(Some(panSem.Return value),t).
Proof.
unfold YHs;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s))as[[res|]u];[destruct res|];intuition discriminate||eauto.
Qed.
Lemma YaGh {F} g p(s:state 64 F) :eval s g=Some(ValWord(n2w 0)) ->evaluate(While g p,s)=(None,s).
Proof. intros G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity. Qed.
Definition YaGi {F} origin base size x(s:state 64 F) :=cursor s(strlit "i") (strlit "n")x size/\ YaGW origin base size s.
Lemma YaGj {F} origin base(s:state 64 F) :YaGi origin base 176 0 s ->w2n base+176<=dimword 64 ->YHs(Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts))
(chunk(strlit "i") (strlit "n")8(word_block zero_parts)))s(YaGi origin base 176 176).
Proof.
intros[C R]room;apply YaGU;eapply YaGb.
- exact(YaGV _ _ 32(wide_block zero_parts)176(YaGW origin base 176) (fun st H=>H)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(fun x st more cur region=>YaGe origin base 176 st x cur region more room)0 s ltac:(lia)C R).
- intros u[Cur Region];change(cursor u(strlit "i") (strlit "n")160 176)in Cur.
change(YHs(chunk(strlit "i") (strlit "n")8(word_block zero_parts))u(fun t=>cursor t(strlit "i") (strlit "n") (YAO 160 176 8)176/\ YaGW origin base 176 t)).
exact(YaGV _ _ 8(word_block zero_parts)176(YaGW origin base 176) (fun st H=>H)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(fun x st more cur region=>YaGf origin base 176 st x cur region more room)160 u ltac:(lia)Cur Region).
Qed.
Lemma YaGk {F} (s:state 64 F)base:Ya s(strlit "dst")base ->aligned 3 base ->eval s(alignment_test zero_parts)=Some(ValWord(n2w 1)).
Proof.
intros D A;apply aligned_bitwise_and in A;change(base&&n2w 7)%w with(base&&n2w 7)%w in A.
cbn[zero_parts alignment_test Y3Z guestFn_memzero body eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(if bool_decide((base&&n2w 7)%w=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 1))).
rewrite(proj2(bool_decide_spec _)A);reflexivity.
Qed.
Lemma YaGl {F} (s t:state 64 F)base value:Ya s(strlit "dst")base ->Ya s(strlit "n") (n2w 176) ->aligned 3 base ->w2n base+176<=dimword 64 ->evaluate(Yi guestFn_memzero,s)=(Some(panSem.Return value),t) ->value=ValWord(n2w 0) /\ globals t=globals s/\ forall a,Yxi base 176 a ->memory t a=memory s a.
Proof.
intros D N A room E;change(Yi guestFn_memzero)with(Y4j(strlit "i") (strlit "n")zero_parts)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u& [= <-] &B& ->).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in B.
assert(start:YaGi s base 176 0 entry)by(unfold YaGi,cursor,YaGW,entry,Ya;cbn[set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
pose proof(YaGj s base entry start room)as passes.
destruct(YaGg(If(alignment_test zero_parts) (Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts)) (chunk(strlit "i") (strlit "n")8(word_block zero_parts)))panLang.Skip)_ entry _ _(YaGi s base 176 176)ltac:(unfold YHs;rewrite Yr8;[exact passes|apply YaGk with(base:=base);[exact(proj1(proj2 start))|exact A]])B)as(mid& [cur[dst[glob same]]] &tail).
unfold scan_suffix in tail;do 2(rewrite(evaluate_eqn(Seq _ _))in tail;cbn[evaluate_body]in tail;rewrite fix_clock_evaluate in tail;match type of tail with context[evaluate(?lp,mid)] =>let skip:=fresh in assert(skip:evaluate(lp,mid)=(None,mid))by(apply YaGh;first[exact(YY9 mid _ _ 8 true 176 176 cur ltac:(lia)ltac:(vm_compute;reflexivity)ltac:(discriminate))
|exact(YY9 mid _ _ 1 false 176 176 cur ltac:(lia)ltac:(vm_compute;reflexivity)ltac:(reflexivity))]);rewrite skip in tail end).
rewrite evaluate_eqn in tail;cbn[result_expr zero_parts Y3Z guestFn_memzero body evaluate_body eval]in tail;destruct(_<=?_)in tail;[injection tail as<- <-;repeat split;assumption|discriminate].
Qed.
Lemma Yqx {F} fn args p(s t:state 64 F)out:evaluate(Seq(Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->exists vs pc ls sh value u,extra.OPT_MMAP(eval s)args=Some vs/\
lookup_code(code s)fn vs=Some(pc,(ls,sh)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),u) /\
evaluate(p,set_locals(locals s)u)=(Some(panSem.Return out),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;rewrite(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate;destruct(evaluate(pc,_))as[[r|]u]eqn:U;[destruct r|];try discriminate.
destruct(negb _);[discriminate|];intro T;exists vs,pc,ls,sh,v,u;repeat split;assumption||reflexivity.
Qed.
Lemma YWO:FLOOKUP Yh(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yi guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh.
Lemma YaGm {F} (s z:state 64 F)base pc ls sh value:code s=Yh ->lookup_code(code s) (strlit "memzero") [ValWord base;ValWord(n2w 176)]=Some(pc,(ls,sh)) ->aligned 3 base ->w2n base+176<=dimword 64 ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->globals z=globals s/\ forall a,Yxi base 176 a ->memory z a=memory s a.
Proof.
intros C L A room E;unfold lookup_code in L;rewrite C,YWO in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
apply(YaGl _ _ base _)in E;[exact(proj2 E)| | |exact A|exact room].
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 176)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YaGn {F} (s t:state 64 F)base value:code s=Yh ->FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yz ->aligned 3 base ->evaluate(Yi guestFn_node_new_branch,s)=(Some(panSem.Return value),t) ->Y1s s t base 176 value.
Proof.
intros C H safe aligned_base E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ptr&u&v&args&L&init&fields& ->).
cbn[extra.OPT_MMAP eval]in args;injection args as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ init)as Cu.
apply(YdU _ _(n2w 176)_)in init;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 176:word 64))) (strlit "n")=Some(ValWord(n2w 176)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct init as(p&start&reserve&ceiling& -> &mem&glob);change(FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord p))in start;rewrite H in start;injection start as<-.
pose proof(reserve safe)as size_bound;change(w2n(n2w 176:word 64))with 176 in size_bound.
assert(room:w2n base+176<=dimword 64)by(pose proof(w2n_lt Yz);lia).
set(nd:=set_var _ _ _)in fields;destruct(Yqx _ _ _ _ _ _ fields)as(vs&pc&ls&sh&ret&z&args&L&clear&tail).
cbn[extra.OPT_MMAP eval]in args;unfold nd in args;cbn[set_var set_locals locals]in args;rewrite FLOOKUP_UPDATE in args;injection args as<-.
assert(Cn:code nd=Yh)by(unfold nd;cbn[set_var set_locals code];rewrite Cu;exact C).
destruct(YaGm nd z base pc ls sh ret Cn L aligned_base room clear)as(unchanged&clean).
set(after:=set_locals(locals nd)z)in tail.
set(last:=match YaAN guestFn_node_new_branch with Seq _ p=>p|_=>panLang.Skip end).
change(evaluate(last,after)=(Some(panSem.Return value),v))in tail.
assert(W:Ya after(strlit "nd")base)by(unfold Ya,after,nd;cbn[set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaAL(strlit "nd") []176 last eq_refl after v base value W ltac:(intros k[])room tail)as(-> &G&region).
unfold Y1s;repeat split;try assumption.
- change(globals v=globals s|+ (strlit "heap_ptr",ValWord(Yab base(n2w 176))));rewrite G;change(globals z=globals s|+ (strlit "heap_ptr",ValWord(Yab base(n2w 176))));rewrite unchanged;exact glob.
- intros a O;change(memory v a=memory s a);rewrite(region _ O);change(memory z a=memory s a);rewrite(clean _ O);change(memory u a=memory s a);rewrite mem;reflexivity.
Qed.
End Qdr.
Module Qa13.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0x Qa0y Qad Q6K Q4d QwB QfN Qpc Qa11 QaO QeY Qa0 Qg5.
Import asm.
Import lemmas.
Import QRN QdP Qdf Qa0W Qh0 Qfi.
Import SourceSemantics.
Import alignment.
Import Qy2 QbJ Qbb Qhi Qdr Qgy.
Import Parameters.
Definition YaGo g src:=If g(Seq(StoreByte(Var Local(strlit "out"))src)
(Assign Local(strlit "k") (panLang.Const(n2w 1))))panLang.Skip:prog 64.
Lemma compact_first_byte {F} g src(s t:state 64 F)dst:Ya s(strlit "out")dst ->Ya s(strlit "k") (n2w 0) ->evaluate(YaGo g src,s)=(None,t) ->exists k:N,k<=1/\ Ya t(strlit "k") (n2w k) /\
(forall name,name<>strlit "k" ->FLOOKUP(locals t)name=FLOOKUP(locals s)name) /\
globals t=globals s/\ YdH s t(w2n dst)1.
Proof.
intros D K E;unfold YaGo in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _).
- destruct(Ya3 _ _ _ _ E)as(u&W&SetK).
destruct(YEV(Var Local(strlit "out"))src s u dst(w2n dst)1 D ltac:(lia)W)as(L&G&Mem).
destruct(YcY _ _ _ _ SetK)as(one& [= <-] & ->).
exists 1;split;[lia|split;[unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|split]].
+intros key Ne;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _);congruence.
+split;assumption.
- rewrite evaluate_eqn in E;injection E as<-;exists 0;split;[lia|split;[exact K|split;[auto|split;[reflexivity|intros a H;reflexivity]]]].
Qed.
Lemma YaGp {F} g src(s t:state 64 F)w:evaluate(YaGo g src,s)<>(Some(panSem.Return w),t).
Proof.
intro H;unfold YaGo in H;rewrite evaluate_eqn in H;cbn[evaluate_body]in H.
destruct(eval s g)as[[[v]| | ]|];try discriminate H;destruct(negb _).
- exact(Y01(Seq(StoreByte(Var Local(strlit "out"))src)
(Assign Local(strlit "k") (panLang.Const(n2w 1))))eq_refl s t _ H).
- rewrite evaluate_eqn in H;discriminate H.
Qed.
Lemma YaGq {F} key n dst pc ls rt(s t:state 64 F)v:lookup_code Yh(strlit "key_to_nibbles") [ValWord key;ValWord n;ValWord dst]=Some(pc,(ls,rt)) ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=dimword 64 ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->globals t=globals s/\ YdH s t(w2n dst) (2*w2n n).
Proof.
assert(D:FLOOKUP Yh(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
intros L Fit Cap E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
eapply YaGO in E;[exact E| | |exact Fit|exact Cap];unfold Ya;cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YaGr {F} (s t:state 64 F)hp fp sp(n:word 64)v:=let hp':=Yab hp(n2w 2*n)%w in
exists(len leaf:word 64),v=panSem.RStruct[ValWord hp;ValWord len;ValWord leaf] /\
w2n len<=2*w2n n/\ w2n hp+2*w2n n<=w2n hp' /\
YaK t hp' fp sp/\ Ybz hp' fp sp/\ Yu9 s t(w2n sp).
Theorem YaGs {F} (s t:state 64 F)hp fp sp p n val:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(Yi guestFn_compact_to_nibbles,s)=(Some(panSem.Return val),t) ->YaGr s t hp fp sp n val.
Proof.
intros M Ptr O P Narg E;unfold Yi in E;cbn[guestFn_compact_to_nibbles body]in E.
apply after_mpt_guard in E;[|exact(proj1 M)].
Ltac decl E name V:=let u:=fresh "decl_state" in let B:=fresh "B" in
destruct(returned_decl _ _ _ _ _ _ _ E)as(name&u&V&B& ->);clear E;rename B into E.
decl E byte0 Byte;decl E first_nibble First;decl E leaf Leaf.
destruct(Yxh _ _ _ _ Leaf)as(flag& ->).
decl E odd Odd;match type of E with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Words:Ya start(strlit "p")p/\ Ya start(strlit "n")n/\ Ya start(strlit "is_leaf")flag).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Words as(Ps&Ns&Fl).
destruct(Ybb _ _ _ _ _ _ _ _ E)as(args&b&ls&rt&base&allocated&z&Size&L&Run&Init& ->).
cbn[extra.OPT_MMAP eval]in Size;rewrite Ns in Size;injection Size as<-.
assert(C:code start=Yh)by exact(proj1 M);rewrite C in L.
destruct(YzZ(n2w 2*n)%w b ls rt(dec_clock start)allocated hp fp sp base C Ptr O L Run)as(-> &Room&Pt&Ot&Mem).
decl Init k0 K0;injection K0 as<-.
match type of Init with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "out")hp/\ Ya entry(strlit "k") (n2w 0) /\
Ya entry(strlit "p")p/\ Ya entry(strlit "n")n/\ Ya entry(strlit "is_leaf")flag).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Keys as(D&K&Pe&Ne&Fe).
destruct(Ydv _ _ _ _ _(YaGp _ _)Init)as(u&Write&Tail).
destruct(compact_first_byte _ _ entry u hp D K Write)as(k&Max&Ku&Loc&G&High).
assert(Kept:forall key w,key<>strlit "k" ->Ya entry key w ->Ya u key w)by(intros key w Dif V;unfold Ya;rewrite Loc by exact Dif;exact V).
pose proof(Kept(strlit "p")p ltac:(discriminate)Pe)as Pu.
pose proof(Kept(strlit "n")n ltac:(discriminate)Ne)as Nu.
pose proof(Kept(strlit "out")hp ltac:(discriminate)D)as Du.
pose proof(Kept(strlit "is_leaf")flag ltac:(discriminate)Fe)as Fu.
destruct(Yqx _ _ _ u _ _ Tail)as(vs&pc&ls2&sh&result0&done0&Args&Look&Convert&Ret).
cbn[extra.OPT_MMAP eval]in Args;rewrite Pu,Nu,Du,Ku in Args;injection Args as<-.
repeat rewrite(proj1 WORD_ADD_0)in Look.
assert(Mu:mapped u)by(eapply YQ;[exact Write|exact(YQ _ _ _ _ Run M)]).
rewrite(proj1 Mu)in Look.
pose proof(YaGH(ValWord(p+n2w 1)%w)n(ValWord(hp+n2w k)%w)pc ls2 sh(dec_clock u)done0 result0 Mu Look Convert)as(NZ&Fits&Width).
rewrite Width in Room.
assert(Sub:w2n(n-n2w 1)%w=w2n n-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);reflexivity).
assert(Plus:w2n(hp+n2w k)%w=w2n hp+k)by(apply Yq;pose proof(w2n_lt(Yab hp(n2w 2*n)%w));clear -NZ Room H Max;lia).
destruct(YaGq _ _ _ _ _ _(dec_clock u)done0 result0 Look ltac:(rewrite Sub;lia)ltac:(rewrite Plus,Sub;pose proof(w2n_lt(Yab hp(n2w 2*n)%w));clear -NZ Room H Max;lia)Convert)as(Gt&Mt).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval extra.OPT_MMAP set_locals locals]in Ret;rewrite Du,Ku,Nu,Fu in Ret.
cbn[option.OPTION_BIND]in Ret;repeat rewrite(proj1 WORD_ADD_0)in Ret.
match type of Ret with context[if ?cond then _ else _]=>destruct cond end;[injection Ret as<- <-|discriminate].
unfold YaGr;exists(n2w k+n2w 2*(n-n2w 1))%w,flag;split;[rewrite(proj1 WORD_ADD_0);reflexivity|split].
- unfold word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616 in*.
change(2 mod 18446744073709551616)with 2;rewrite Sub,!N.mod_small by lia;lia.
- split;[exact Room|split;[|split;[exact Ot|]]].
+change(YaK done0(Yab hp(n2w 2*n)%w)fp sp);unfold YaK;rewrite Gt;change(YaK u(Yab hp(n2w 2*n)%w)fp sp);unfold YaK;rewrite G;exact Pt.
+intros a Above;change(memory done0 a=memory s a).
assert(Ceil:w2n(Yab hp(n2w 2*n)%w)<=w2n sp)by(destruct Ot as(_&A&B&Lw&_);lia).
rewrite Mt by(right;rewrite Plus,Sub;clear -Room NZ Max Above Ceil;lia).
change(memory u a=memory s a);rewrite High by(right;clear -Room NZ Above Ceil;lia).
change(memory allocated a=memory s a);rewrite Mem;reflexivity.
Qed.
Corollary compact_call_range {F} p n pc ls sh(s t:state 64 F)hp fp sp val:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->lookup_code Yh(strlit "compact_to_nibbles") [ValWord p;ValWord n]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) ->YaGr s t hp fp sp n val.
Proof.
assert(D:FLOOKUP Yh(strlit "compact_to_nibbles")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_compact_to_nibbles,Comb[One;One;One])))by(vm_compute;reflexivity).
intros M P O L E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
eapply YaGs in E;[exact E|exact M|exact P|exact O| |];match goal with|- Ya _ ?key ?word=>change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord word))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa13.
Module Qa14.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0x Qa0y Qad Q6K Q4d QwB QfN Qpc Qa11 QaO QeY Qa0 Qg5.
Import asm.
Import lemmas.
Import Qgy Qad Q6K.
Import Parameters.
Import Qhi Qpc.
Definition list_site:=match Yi guestFn__decode_step with|Dec _ _ _(Dec _ _ _(Seq _(Seq _ p)))=>p|_=>panLang.Skip end.
Definition alternatives:=match list_site with|DecCall _ _ _ _(Dec _ _ _(Seq(If _ small _) (Seq _ large)))=>(small,large)
|_=>(panLang.Skip,panLang.Skip)end.
Definition YaGt key n:exp 64:=Cmp key(RField 1(Var Local(strlit "sl"))) (panLang.Const(n2w n)).
Lemma YaGu {F} (s t:state 64 F)arr count out:code s=Yh ->FLOOKUP(locals s) (strlit "sl")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->evaluate(Seq(If(YaGt Equal 2) (fst alternatives)panLang.Skip)
(Seq(If(YaGt NotEqual 17) (panLang.Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)])panLang.Skip) (snd alternatives)),s)=(Some(panSem.Return out),t) ->
(count=n2w 2/\ evaluate(fst alternatives,s)=(Some(panSem.Return out),t)) \/
(count=n2w 17/\ evaluate(snd alternatives,s)=(Some(panSem.Return out),t)).
Proof.
intros C Sl E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E.
assert(G:eval s(YaGt Equal 2)=Some(ValWord(if bool_decide(count=n2w 2)then n2w 1 else n2w 0)))by(cbn[YaGt eval];rewrite Sl;reflexivity).
rewrite G in E.
destruct(bool_decide(count=n2w 2))eqn:T.
- apply bool_decide_spec in T;left;split;[exact T|].
destruct(evaluate(fst alternatives,s))as[[r|]u]eqn:B;[injection E as -> ->;reflexivity|exfalso;exact(Y7l(fst alternatives)eq_refl _ _ B)].
- rewrite(evaluate_eqn panLang.Skip)in E;change(evaluate(Seq(If(YaGt NotEqual 17) (panLang.Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)])panLang.Skip) (snd alternatives),s)=(Some(panSem.Return out),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E.
assert(G2:eval s(YaGt NotEqual 17)=Some(ValWord(if negb(bool_decide(count=n2w 17))then n2w 1 else n2w 0)))by(cbn[YaGt eval];rewrite Sl;reflexivity).
rewrite G2 in E.
destruct(bool_decide(count=n2w 17))eqn:V.
+apply bool_decide_spec in V;rewrite(evaluate_eqn panLang.Skip)in E;right;auto.
+destruct(evaluate(panLang.Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)],s))as[[r|]u]eqn:B;[injection E as -> ->|];exfalso;exact(Y5W s _ _ _ C B I).
Qed.
Theorem YaGv {F} (s t:state 64 F)hp fp sp out:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(list_site,s)=(Some(panSem.Return out),t) ->exists(count:word 64) (entry final:state 64 F),YaGS s entry hp fp sp(w2n count) /\ mapped entry/\
Ya entry(strlit "arr")hp/\
(forall k,k<>strlit "sl" ->k<>strlit "arr" ->FLOOKUP(locals entry)k=FLOOKUP(locals s)k) /\
globals t=globals final/\ memory t=memory final/\
((count=n2w 2/\ evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17/\ evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros M Ptr O E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(args&b&ls&rt&sl&z&u&_&L&Call&Body& ->).
assert(D:FLOOKUP Yh(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Call with evaluate(_,?st)=_=>set(input:=st)in*end.
destruct(YaGT input z hp fp sp sl M Ptr O Call)as(count& -> &Frame).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(array&final&Read&Dispatch& ->).
cbn[eval set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;injection Read as<-.
match type of Dispatch with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sl:FLOOKUP(locals entry) (strlit "sl")=Some(panSem.RStruct[ValWord hp;ValWord count])).
{ unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Me:mapped entry)by exact(YQ _ _ _ _ Call M).
pose proof(YaGu entry final hp count out(proj1 Me)Sl Dispatch)as Choice.
assert(Small:w2n count*16<dimword 64)by(destruct Choice as[[->_]|[->_]];vm_compute;reflexivity).
exists count,entry,final;split;[exact(Frame Small)|split;[exact Me|split]].
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[|split;[reflexivity|split;[reflexivity|exact Choice]]].
intros key D1 D2;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qa14.
Module Qa15.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Definition YaGw:=match fst alternatives with|DecCall _ _ _ _(Seq _(DecCall _ _ _ _ cont)) =>cont|_=>panLang.Skip end.
Theorem YaGx {F} (s t:state 64 F)hp fp sp arr p n out:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->exists entry final hp' path len flag,mapped entry/\ YaK entry hp' fp sp/\ Ybz hp' fp sp/\ w2n hp<=w2n hp' /\
Yu9 s entry(w2n sp) /\ Ya entry(strlit "arr")arr/\
Ya entry(strlit "p")p/\ Ya entry(strlit "n")n/\
FLOOKUP(locals entry) (strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord len;ValWord flag]) /\
globals t=globals final/\ memory t=memory final/\ evaluate(YaGw,entry)=(Some(panSem.Return out),final).
Proof.
intros M Ptr O A P Narg E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&pi0&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
pose proof(YaFd _ _ _ _(set_locals ls(dec_clock s))_ _ L(proj1 M)Run)as(tag&key&size&total& ->).
assert(Fr:framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YXY _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
apply after_mpt_guard in Tail;[|exact(proj1 Mz)].
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(args&block&ls2&rt2&cn0&done0&final&Values&Look&Call&Finish& ->).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values;rewrite FLOOKUP_UPDATE in Values;injection Values as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1 Mz)in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>destruct(compact_call_range _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call)as(len&flag& -> &Fit&Room&Pt&Ot&High2)end.
match type of Finish with evaluate(_,?st)=_=>exists st end.
exists final,(Yab hp(n2w 2*size)%w),hp,len,flag.
split;[exact(YQ _ _ _ _ Call Mz)|split;[exact Pt|split;[exact Ot|split;[clear -Room;lia|split]]]].
- intros a Bound;change(memory done0 a=memory s a);rewrite High2 by exact Bound;apply High,Bound.
- repeat split;try reflexivity;try exact Finish;unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;assumption||reflexivity.
Qed.
End Qa15.
Module Qa16.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Qau Qiy Q78 Qa0Z Qa5 Qaw.
Definition YaGy {F} (t:state 64 F)value(hp fp sp:word 64)fs top f:=exists q,value=Ywa q/\ q<>n2w 0/\ w2n fp<=w2n q/\ w2n q+88<=w2n sp/\
YaK t hp fp q/\ Ybz hp fp q/\ YME(memory t)q f/\
witness_chain(memory t) (w2n sp)scratchEnd top fs.
Definition scratch_site key:=DecCall key One(strlit "scratch_alloc") [Const(n2w 88)] (Y5y key).
Lemma YaGz {F} key f(s t:state 64 F)value hp fp sp top fs:code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->
(forall(z u:state 64 F)q v,let entry:=set_var key(ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 ->evaluate(Y5y key,entry)=(Some(panSem.Return v),u) ->YaAZ entry u q v f) ->evaluate(scratch_site key,s)=(Some(panSem.Return value),t) ->YaGy t value hp fp sp fs top f.
Proof.
intros C[Hp[Fp Sp]] (low&cap&floor&order&upper&Ah&Af&As0)chain ready E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(args&pc&ls&sh&ptr&z&u&Args&L&call&body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite C in L.
unfold lookup_code in L;rewrite YzS in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
apply(YyZ(n2w 88)_ _ _)in call;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 88:word 64))) (strlit "n")=Some(ValWord(n2w 88)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct call as(p&l&S&Fp' &above&room& -> &mem&glob).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in S;change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord l))in Fp';rewrite Sp in S;rewrite Fp in Fp';injection S as<-;injection Fp' as<-.
set(q:=Yqi(n2w 88)sp)in*.
specialize(room order);change(w2n(n2w 88:word 64))with 88 in room;pose proof(w2n_lt sp)as bounded.
destruct(ready z u q value ltac:(lia)body)as(-> &Gu&FF&outside).
exists q;split;[reflexivity|split;[intros eq;rewrite eq in above;change(w2n fp<=0)in above;unfold scratchStart in floor;lia|]].
split;[exact above|split;[exact room|split]].
- unfold YaK;cbn[YcQ set_locals globals];rewrite Gu;cbn[set_var set_locals globals];rewrite glob;cbn[set_locals dec_clock set_clock globals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
- split;[|split;[exact FF|]].
+unfold Ybz;repeat split;try assumption;try lia;unfold q,Yqi;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align.
+apply(YIu fs(memory s) (memory u) (w2n sp));[lia|vm_compute;discriminate| |exact chain].
intros a range;rewrite outside by(right;lia);change(memory z a=memory s a);rewrite mem;reflexivity.
Qed.
Theorem YaH0 {F} (s t:state 64 F)hp fp sp top fs br arr p n value:code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return value),t) ->YaGy t value hp fp sp fs top(BranchFrame 0).
Proof.
intros C P O chain B A source len;apply(YaGz _ _ _ _ _ _ _ _ _ _ C P O chain).
intros z u q v entry;apply(YaAb entry u q br arr p n v);unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity.
Qed.
Theorem YaH1 {F} (s t:state 64 F)hp fp sp top fs arr p n np nl flag value:code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->evaluate(scratch_site(strlit "rec"),s)=(Some(panSem.Return value),t) ->YaGy t value hp fp sp fs top ExtensionFrame.
Proof.
intros C P O chain A source len CN;apply(YaGz _ _ _ _ _ _ _ _ _ _ C P O chain).
intros z u q v entry;apply(YaAc entry u q arr p n np nl flag v);unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity.
Qed.
End Qa16.
Module Qa17.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Definition YaH2:=match YaGw with Seq(If _ leaf _)_=>leaf|_=>panLang.Skip end.
Definition YaH3:=match YaGw with Seq _ ext=>ext|_=>panLang.Skip end.
Lemma YaH4 {F} (s t:state 64 F)out:evaluate(YaGw,s)=(Some(panSem.Return out),t) ->evaluate(YaH2,s)=(Some(panSem.Return out),t) \/evaluate(YaH3,s)=(Some(panSem.Return out),t).
Proof.
intro E;change(evaluate(Seq(If(Cmp NotEqual(RField 2(Var Local(strlit "cn"))) (panLang.Const(n2w 0)))YaH2 panLang.Skip)YaH3,s)=(Some(panSem.Return out),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| | ]|];try discriminate E;destruct(negb _).
- destruct(evaluate(YaH2,s))as[[r|]u]eqn:L;[injection E as -> ->;left;reflexivity|exfalso;exact(Y7l YaH2 eq_refl _ _ L)].
- rewrite(evaluate_eqn panLang.Skip)in E;right;exact E.
Qed.
Lemma YaH5 {F} a b c d pc ls sh(s t:state 64 F)hp fp sp out:lookup_code Yh(strlit "node_new_leaf") [ValWord a;ValWord b;ValWord c;ValWord d]=Some(pc,(ls,sh)) ->mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->Y1s s t hp 64 out.
Proof.
assert(D:FLOOKUP Yh(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
intros L M Ptr O E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
eapply YaAP in E;[exact E|exact(proj1 M)|exact(proj1 Ptr)|exact(proj1(proj2 O))|].
intros key K;cbn[List.map List.In]in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.
Theorem YaH6 {F} (s t:state 64 F)hp fp sp path len flag p n out:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord len;ValWord flag]) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(YaH2,s)=(Some(panSem.Return out),t) ->out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\ w2n hp+64<=w2n(Yab hp(n2w 64)) /\
YaK t(Yab hp(n2w 64))fp sp/\ Ybz(Yab hp(n2w 64))fp sp/\
Yu9 s t(w2n sp).
Proof.
intros M Ptr O Cn P Narg E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&vi0&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaFd _ _ _ _(set_locals ls(dec_clock s))_ _ L(proj1 M)Run)as(tag&vp&vn&total& ->).
assert(Fr:framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YXY _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
apply after_mpt_guard in Tail;[|exact(proj1 Mz)].
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(args&block&ls2&rt2&val&allocated&final&Values&Look&Call&Finish& ->).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values;repeat rewrite FLOOKUP_UPDATE in Values;rewrite Cn in Values;injection Values as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1 Mz)in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(YaH5 _ _ _ _ _ _ _ st allocated hp fp sp _ Look Mz Pz Oz Call)as Fresh end.
destruct(YaFz _ _ _ _ _ _ _ Pz Oz Fresh)as(Pt&Ot).
destruct Fresh as(-> &Room&Ceil&G&Other).
match type of Finish with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "lf")hp/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Lf&Pe&Ne).
destruct(YcO _ _ _ _ _ _ Finish)as(a&W1&Next).
destruct(YcO _ _ _ _ _ _ Next)as(b&W2&Ret).
destruct(Ybl _ _ _ _ W1)as(L1&G1).
destruct(Ybl _ _ _ _ W2)as(L2&G2).
assert(La:Ya a(strlit "lf")hp)by(unfold Ya;rewrite L1;exact Lf).
assert(Na:Ya a(strlit "n")n)by(unfold Ya;rewrite L1;exact Ne).
destruct(YbK _ _ _(Var Local(strlit "p"))_ _(Ybe entry _ _(n2w 8)Lf)Pe W1)as(_&_&First).
destruct(YbK _ _ _(Var Local(strlit "n"))_ _(Ybe a _ _(n2w 16)La)Na W2)as(_&_&Second).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval extra.OPT_MMAP]in Ret;rewrite L2,L1,Lf in Ret.
cbn[option.OPTION_BIND]in Ret;match type of Ret with context[if ?cond then _ else _] =>destruct cond end;[injection Ret as<- <-|discriminate Ret].
split;[reflexivity|split;[exact Room|split;[|split;[exact Ot|]]]].
- change(YaK b(Yab hp(n2w 64))fp sp);unfold YaK;rewrite G2,G1;exact Pt.
- intros addr Bound;change(memory b addr=memory s addr).
assert(Floor:w2n Yz<=w2n sp)by(change(w2n Yz)with scratchStart;destruct O as(_&_&FpL&Order&_);lia).
rewrite Second,First;try(intro Eq;subst addr;rewrite Yq in Bound by(pose proof(w2n_lt(Yab hp(n2w 64)));clear -Room H;lia);clear -Floor Room Ceil Bound;lia).
change(memory allocated addr=memory s addr);rewrite Other by(right;clear -Floor Room Ceil Bound;lia);exact(High addr Bound).
Qed.
End Qa17.
Module Qa18.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0x Qa0y Qad Q6K Qa11 Qa0n Qpc QaL QaG Qa0 QbJ.
Import lemmas.
Definition YaH7:=match snd YkK with If _ _(If _ p _)=>p|_=>panLang.Skip end.
Lemma YaH8 {F} (s:state 64 F) :Ya s Ygn(n2w 2) ->evaluate(snd YkK,s)=evaluate(YaH7,s).
Proof.
intro M;cbv[YaH7 YkK snd Yi guestFn__decode_witness_node_body body].
etransitivity;[apply YnW;rewrite(branch_guard _ _ _ _ M);reflexivity|].
apply Yr8;rewrite(branch_guard _ _ _ _ M);reflexivity.
Qed.
Lemma YaH9 {F} (s t:state 64 F)root data size hash lo hi f fs:Ya s YbL root ->FLOOKUP(locals s) (strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);data;size;ValWord hash]) ->hi<=dimword 64 ->witness_chain(memory s)lo hi root(f::fs) ->evaluate(YaCc,s)=(None,t) ->Ya t YbL root/\ Ya t Ygn(n2w 1) /\ globals t=globals s/\
witness_chain(memory t)lo hi root(f::fs) /\
FLOOKUP(locals t) (strlit "cur_p")=Some data/\ FLOOKUP(locals t) (strlit "cur_n")=Some size.
Proof.
intros Top R Cap Chain E;unfold YaCc in E;cbv[YkK snd Yi guestFn__decode_witness_node_body body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite R in E.
destruct(Ya3 _ _ _ _ E)as(u&Save&Assigns).
pose proof(Ybe s YbL root(n2w 80)Top)as Addr;unfold increment,YbL in Addr.
assert(V:eval s(RField 3(Var Local(strlit "r")))=Some(ValWord hash))by(cbn[eval];rewrite R;reflexivity).
destruct(YbK _ _ _ _ _ _ Addr V Save)as(_&_&Same).
destruct(Ybl _ _ _ _ Save)as[L G].
destruct(Ya3 _ _ _ _ Assigns)as(v&SetP&Rest).
destruct(Ya3 _ _ _ _ Rest)as(z&SetN&SetMode).
destruct(YcY _ _ _ _ SetP)as(p&P& ->).
cbn[eval]in P;rewrite L,R in P;injection P as<-.
destruct(YcY _ _ _ _ SetN)as(n&Narg& ->).
cbn[eval set_var set_locals locals]in Narg;rewrite FLOOKUP_UPDATE,L,R in Narg;injection Narg as<-.
destruct(YcY _ _ _ _ SetMode)as(m& [= <-] & ->).
unfold Ya,YbL,Ygn in*;cbn[set_var set_locals locals globals memory];rewrite !FLOOKUP_UPDATE,L.
repeat first[assumption|reflexivity|match goal with|- _/\ _=>split end].
eapply YaCb;[| | |exact Cap|exact Chain|exact Same];lia.
Qed.
Lemma YaHA {F} p(s t:state 64 F) :
(fix local_assignments(p:prog 64) :=match p with Assign Local _ _=>true|Seq a b=>local_assignments a&&local_assignments b|_=>false end)p=true ->evaluate(p,s)=(None,t) ->memory t=memory s.
Proof.
revert s t;induction p;intros a b Good E;try discriminate Good.
- destruct v;[|discriminate Good];destruct(YcY _ _ _ _ E)as(? &_& ->);reflexivity.
- apply Bool.andb_true_iff in Good as[L R];destruct(Ya3 _ _ _ _ E)as(z&A&B).
rewrite(IHp2 _ _ R B);exact(IHp1 _ _ L A).
Qed.
Lemma YaHB {F} (s t:state 64 F)root v hp:Ya s YbL root ->FLOOKUP(locals s) (strlit "r")=Some v ->YaG7 v hp ->evaluate(YaCc,s)=(None,t) ->forall a,a<>(root+n2w 80)%w ->memory t a=memory s a.
Proof.
intros Top R Output E;unfold YaCc in E;cbv[YkK snd Yi guestFn__decode_witness_node_body body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite R in E.
destruct Output as[(child& -> &_)|(data&size&hash& ->)].
all:destruct(Ya3 _ _ _ _ E)as(u&Save&Assigns);apply YaHA in Assigns;[rewrite Assigns|reflexivity].
- exact(proj2(proj2(YbK s u(increment YbL(n2w 80)) (panLang.Const(n2w 0))_ _(Ybe _ _ _ _ Top)eq_refl Save))).
- assert(Val:eval s(RField 3(Var Local(strlit "r")))=Some(ValWord hash))by(cbn[eval];rewrite R;reflexivity).
exact(proj2(proj2(YbK _ _ _ _ _ _(Ybe _ _ _ _ Top)Val Save))).
Qed.
Definition YaHC {F} (s:state 64 F) (mode:N) (hp:word 64) :=
(mode=0/\ exists child,Ya s(strlit "result")child/\ w2n child+32<=w2n hp) \/mode=1.
Theorem YaHD {F} (s t:state 64 F)hp fp sp hi root f fs free:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->Ya s Ygn(n2w 2) ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(f::fs) ->evaluate(snd YkK,s)=(None,t) ->exists hp' mode,w2n hp<=w2n hp' /\ YaK t hp' fp sp/\ Ybz hp' fp sp/\
Ya t YbL root/\ Ya t Ygn(n2w mode) /\ witness_chain(memory t) (w2n sp)hi root(f::fs) /\
(forall a,w2n sp<=w2n a ->a<>(root+n2w 80)%w ->memory t a=memory s a) /\
YaHC t mode hp' /\ Yoj free(f::fs)mode<Yoj free(f::fs)2.
Proof.
intros M Ptr O T Mode Cap Chain E;rewrite(YaH8 s Mode)in E.
destruct(YdV _ _ _ _ _ _ E)as(arr&u&Read&Body& ->).
set(start:=set_var(strlit "arr")arr s)in Body.
destruct(Yhf _ _ _ _ _ _ _ Body)as(args&pc&ls&rt&v&done0&z&_&L&Run&Tail& ->).
assert(D:FLOOKUP Yh(strlit "_resolve_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yi guestFn__resolve_step,Comb[One;One;One;One])))by(vm_compute;reflexivity).
assert(C:code start=Yh)by exact(proj1 M);change(lookup_code(code start) (strlit "_resolve_step")args=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>set(input:=entry)in*end.
destruct(YaG9 input done0 hp fp sp v M Ptr O Run)as(hp' &Mono&O' &P&High&Output).
set(after:=set_var(strlit "r")v(set_locals(locals start)done0))in Tail.
change(evaluate(YaCc,after)=(None,z))in Tail.
assert(Top:Ya after YbL root).
{ unfold after,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T. }
assert(Saved:FLOOKUP(locals after) (strlit "r")=Some v).
{ unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Live:witness_chain(memory after) (w2n sp)hi root(f::fs)).
{ apply(YIu _(memory s)_(w2n sp));try assumption;try lia.
intros a[Above _];exact(High a Above). }
assert(Outside:forall a,w2n sp<=w2n a ->a<>(root+n2w 80)%w ->memory z a=memory s a).
{ intros a Above Other;rewrite(YaHB after z root v hp' Top Saved Output Tail a Other);exact(High a Above). }
assert(End:forall mode,Ya z YbL root ->Ya z Ygn(n2w mode) ->globals z=globals after ->witness_chain(memory z) (w2n sp)hi root(f::fs) ->YaHC z mode hp' ->Yoj free(f::fs)mode<Yoj free(f::fs)2 ->exists hp2 m,w2n hp<=w2n hp2/\ YaK(YcQ s(YcQ start z(strlit "r")) (strlit "arr"))hp2 fp sp/\ Ybz hp2 fp sp/\
Ya(YcQ s(YcQ start z(strlit "r")) (strlit "arr"))YbL root/\
Ya(YcQ s(YcQ start z(strlit "r")) (strlit "arr"))Ygn(n2w m) /\
witness_chain(memory z) (w2n sp)hi root(f::fs) /\ (forall a,w2n sp<=w2n a ->a<>(root+n2w 80)%w ->memory z a=memory s a) /\ YaHC(YcQ s(YcQ start z(strlit "r")) (strlit "arr"))m hp2/\ Yoj free(f::fs)m<Yoj free(f::fs)2).
{ intros mode A B G Ch Next Rank;exists hp',mode;split;[exact Mono|split].
- change(YaK z hp' fp sp);unfold YaK;rewrite G;exact P.
- split;[exact O'|split;[apply YcI;[discriminate|apply YcI;[discriminate|exact A]]|]].
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact B]]|split;[exact Ch|split;[exact Outside|split;[|exact Rank]]]].
destruct Next as[[Eq[child[Result Bound]]]|Eq];subst mode;[left;split;[reflexivity|exists child;split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Result]]|exact Bound]]|right;reflexivity]. }
destruct Output as[(child&V&Room)|(data&size&hash&V)];rewrite V in Saved.
- destruct(YaCe false after z root child(n2w 0) (n2w 0) (w2n sp)hi f fs free Top Saved Cap Live Tail)as(A&B&Res&G&Ch&Rank).
apply(End 0 A B G Ch);[left;split;[reflexivity|exists child;auto]|exact Rank].
- destruct(YaH9 after z root data size hash(w2n sp)hi f fs Top Saved Cap Live Tail)as(A&B&G&Ch&_).
apply(End 1 A B G Ch);[right;reflexivity|unfold Yoj;lia].
Qed.
End Qa18.
Module Qa19.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0x Qa0y Qad Q6K Qa11 Qa0n Qpc QaL QaG Qa0 QbJ.
Import lemmas.
Import Qa18 Qa0Z Qjy.
Import words.
Open Scope N_scope.
 
Definition YaHE(mem:word 64->word_lab 64)top limit f:=match f with ExtensionFrame=>True|BranchFrame _=>exists br,mem(top+n2w 16)%w=Word br/\ w2n br+176<=limit end.
Fixpoint branch_owners(mem:word 64->word_lab 64) (top:word 64)fs limit:=match fs with[]=>True|f::tail=>YaHE mem top limit f/\
exists prev,mem top=Word prev/\ branch_owners mem prev tail limit end.
Lemma YaHF mem mem' lo hi top fs limit limit' :witness_chain mem lo hi top fs ->branch_owners mem top fs limit ->hi<=dimword 64 ->limit<=limit' ->
(forall a,lo<=w2n a<hi ->mem' a=mem a) ->branch_owners mem' top fs limit'.
Proof.
revert top lo;induction fs as[|f fs IH];intros top lo Ch Owners Cap Le Same;[exact I|].
destruct Ch as(_&Low&High&_&prev&Link&Tail).
destruct Owners as(Node&other&Ptr&T);rewrite Link in Ptr;injection Ptr as<-.
split.
- destruct f;[exact I|];destruct Node as(br&Br&Room);exists br;split;[|lia].
rewrite Same;[exact Br|rewrite Yq by lia;lia].
- exists prev;split;[rewrite Same by lia;exact Link|].
apply(IH prev(w2n top+88)Tail T Cap Le);intros a[A B];apply Same;lia.
Qed.
Lemma YaHG mem mem' lo hi top f fs limit limit' off:off<88 ->off<>0 ->off<>16 ->witness_chain mem lo hi top(f::fs) ->branch_owners mem top(f::fs)limit ->hi<=dimword 64 ->limit<=limit' ->
(forall a,lo<=w2n a ->a<>(top+n2w off)%w ->mem' a=mem a) ->branch_owners mem' top(f::fs)limit'.
Proof.
intros Small NZ Diff(_&Low&High&_&prev&Link&Chain) (Node&other&Ptr&Rest)Cap Le Same.
rewrite Link in Ptr;injection Ptr as<-.
assert(At:forall i,i<88 ->w2n(top+n2w i)%w=w2n top+i)by(intros i I;rewrite Yq by lia;reflexivity).
split.
- destruct f;[exact I|];destruct Node as(br&Br&Room);exists br;split;[|lia];rewrite Same;[exact Br|rewrite At by lia;lia|].
intro H;apply(f_equal w2n)in H;rewrite !At in H by lia;lia.
- exists prev;split.
+rewrite Same;[exact Link|lia|intro H;apply(f_equal w2n)in H;rewrite At in H by lia;lia].
+apply(YaHF mem mem' (w2n top+88)hi prev fs limit limit' Chain Rest Cap Le).
intros a A;apply Same;[lia|intros ->;rewrite At in A by lia;lia].
Qed.
Theorem YaHH {F} (s t:state 64 F)hp fp sp hi root f fs free:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->Ya s Ygn(n2w 2) ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(f::fs) ->branch_owners(memory s)root(f::fs) (w2n hp) ->evaluate(snd YkK,s)=(None,t) ->exists hp' mode,w2n hp<=w2n hp' /\ YaK t hp' fp sp/\ Ybz hp' fp sp/\
Ya t YbL root/\ Ya t Ygn(n2w mode) /\ witness_chain(memory t) (w2n sp)hi root(f::fs) /\
branch_owners(memory t)root(f::fs) (w2n hp') /\ YaHC t mode hp' /\
Yoj free(f::fs)mode<Yoj free(f::fs)2.
Proof.
intros M P O Top Mode Cap Chain Owners E.
destruct(YaHD s t hp fp sp hi root f fs free M P O Top Mode Cap Chain E)as(hp' &mode&Le&P' &O' &T&M' &Ch&Foot&Child&Rank).
exists hp',mode;split;[exact Le|split;[exact P'|split;[exact O'|split;[exact T|split;[exact M'|split;[exact Ch|split]]]]]].
- apply(YaHG _ _ _ _ _ _ _(w2n hp)_ 80 ltac:(lia)ltac:(lia)ltac:(lia)Chain Owners Cap Le Foot).
- auto.
Qed.
Lemma YaHI {F} (s t:state 64 F)addr rhs q top lo hi fs f limit:eval s addr=Some(ValWord q) ->eval s rhs=Some(ValWord top) ->w2n q+88<=lo ->lo<=hi ->hi<=dimword 64 ->YaHE(memory s)q limit f ->witness_chain(memory s)lo hi top fs ->branch_owners(memory s)top fs limit ->evaluate(Store addr rhs,s)=(None,t) ->branch_owners(memory t)q(f::fs)limit.
Proof.
intros A B Room Lo Cap Node Chain Owners E.
destruct(YbK s t addr rhs q top A B E)as(_&Link&Other).
split.
- destruct f;[exact I|destruct Node as(br&N&Fits);exists br;split;[|exact Fits]].
rewrite Other;[exact N|intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia].
- exists top;split;[exact Link|];apply(YaHF _ _ lo hi top fs limit limit Chain Owners Cap(N.le_refl _)).
intros a Bounds;apply Other;intros ->;lia.
Qed.
Theorem YaHJ {F} (s t:state 64 F)tag q top lo hi fs f limit:FLOOKUP(locals s) (strlit "d")=Some(panSem.RStruct[tag;ValWord q]) ->Ya s YbL top ->q<>n2w 0 ->w2n q+88<=lo ->lo<=hi ->hi<=dimword 64 ->YME(memory s)q f ->YaHE(memory s)q limit f ->witness_chain(memory s)lo hi top fs ->branch_owners(memory s)top fs limit ->evaluate(YaAC,s)=(None,t) ->branch_owners(memory t)q(f::fs)limit.
Proof.
intros D T nz Room Lo Cap Fields Owner Chain Owners E.
destruct(Ya3 _ _ _ _ E)as(u&Link&U);destruct(Ya3 _ _ _ _ U)as(v&SetT&V);destruct(Ya3 _ _ _ _ V)as(z&Choose&SetM).
assert(A:eval s(Op asm.Add[YaAB;panLang.Const(n2w 0)])=Some(ValWord q)).
{ cbn[YaAB eval extra.OPT_MMAP];rewrite D;change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(YaHI s u _(Var Local YbL)q top lo hi fs f limit A T Room Lo Cap Owner Chain Owners Link)as New.
pose proof(YaAD s u _(Var Local YbL)q top lo hi fs f A T nz Room Lo Cap Fields Chain Link)as Linked.
destruct(Ybl _ _ _ _ Link)as[L G].
destruct(YcY _ _ _ _ SetT)as(p&P& ->);cbn[eval]in P;rewrite L,D in P;injection P as<-.
set(entry:=set_var _ _ u)in Choose.
assert(Top:Ya entry YbL q)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YaAF entry z q f Top(proj1(proj2(proj2(proj2 Linked))))Choose)as ->.
destruct(YcY _ _ _ _ SetM)as(mode&_& ->);exact New.
Qed.
End Qa19.
Module Qa1A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0x Qa0y Qad Q6K Q4d QwB QfN Qpc Qa11 QaO QeY Qa0 Qg5.
Import asm.
Import lemmas.
Import Qgy Qad Q6K.
Import Parameters.
Import Qhi Qpc Qa14 Qdr Qa16 Qiy Qa5 Qa19 Qjy.
Lemma YaHK {F} key(s t:state 64 F)hp fp sp out(property:state 64 F->word 64->Prop) :code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->
(forall(z u:state 64 F)q,let entry:=set_var key(ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 ->evaluate(Y5y key,entry)=(Some(panSem.Return out),u) ->out=Ywa q/\ property u q/\ (forall a,Yxi q 88 a ->memory u a=memory entry a)) ->evaluate(scratch_site key,s)=(Some(panSem.Return out),t) ->exists q u,out=Ywa q/\ memory t=memory u/\ property u q/\ Yu9 s t(w2n sp).
Proof.
intros C Ptr Ord Ready E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(args&b&ls&rt&v&z&u& [= <-] &L&Run&Tail& ->).
rewrite C in L;destruct(Ya9v _ _ _(dec_clock s)z v C L Run)as(sp0&fp0&q&S&Fp&_&Room& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp0))in S;rewrite(proj2(proj2 Ptr))in S;injection S as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0))in Fp;rewrite(proj1(proj2 Ptr))in Fp;injection Fp as<-.
destruct Ord as(_&_&_&Order&_);specialize(Room Order).
destruct(Ready z u q ltac:(pose proof(w2n_lt sp);lia)Tail)as(Val&Field&Other).
exists q,u;split;[exact Val|split;[reflexivity|split;[exact Field|]]].
intros a Above;change(memory u a=memory s a);rewrite Other by(right;lia);change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma YaHL {F} (s t:state 64 F)hp fp sp top fs br arr p n out:code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->w2n br+176<=w2n hp ->Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->YaGy t out hp fp sp fs top(BranchFrame 0) /\
exists q,out=Ywa q/\ YaHE(memory t)q(w2n hp) (BranchFrame 0) /\ branch_owners(memory t)top fs(w2n hp).
Proof.
intros C Ptr O Chain Owners Room B A P Narg E;split.
- exact(YaH0 s t hp fp sp top fs br arr p n out C Ptr O Chain B A P Narg E).
- assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec2") (ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 ->evaluate(Y5y(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->out=Ywa q/\ memory u(q+n2w 16)%w=Word br/\ (forall a,Yxi q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Args:Ya entry(strlit "rec2")q/\ Ya entry(strlit "br")br/\ Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Args as(Q&Br&Arr&Src&Len).
destruct(YaAb entry u q br arr p n out Q Br Arr Src Len Fit Run)as(Val&_&_&High).
split;[exact Val|split;[exact(YaFP entry u q br arr p n out Q Br Arr Src Len Run)|exact High]]. }
destruct(YaHK(strlit "rec2")s t hp fp sp out(fun u q=>memory u(q+n2w 16)%w=Word br)C Ptr O Ready E)as(q&u&Val&Mem&Node&High).
exists q;split;[exact Val|split;[exists br;rewrite Mem;auto|]].
apply(YaHF _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|lia|intros a[L _];exact(High a L)].
Qed.
Definition YaHM {F} (t:state 64 F)out hp fp sp fs top f:=YaGy t out hp fp sp fs top f/\
exists q,out=Ywa q/\ YaHE(memory t)q(w2n hp)f/\ branch_owners(memory t)top fs(w2n hp).
Theorem YaHN {F} (s t:state 64 F)hp fp sp top fs arr p n out:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->YaHM t out(Yab hp(n2w 176))fp sp fs top(BranchFrame 0).
Proof.
intros M Ptr O Chain Owners A P Narg E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&br&z&u& [= <-] &L&Run&Frame& ->).
assert(D:FLOOKUP Yh(strlit "node_new_branch")=Some([],(Yi guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set(input:=st)in*end.
assert(Al:alignment.aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(YaGn input z hp _(proj1 M) (proj1 Ptr) (proj1(proj2 O))Al Run)as Fresh.
destruct(YaFz input z hp fp sp 176 _ Ptr O Fresh)as(Pt&Ot).
assert(Floor:w2n Yz<=w2n sp)by(change(w2n Yz)with scratchStart;destruct O as(_&_&Low&Order&_);lia).
pose proof(YaAR input z hp 176 _(w2n sp)scratchEnd top fs Fresh Floor ltac:(vm_compute;discriminate)Chain)as Live.
destruct Fresh as(-> &Room&Limit&_&Other).
match type of Frame with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Owners':branch_owners(memory entry)top fs(w2n(Yab hp(n2w 176)))).
{ eapply(YaHF(memory s) (memory entry) (w2n sp)scratchEnd top fs(w2n hp));[exact Chain|exact Owners|vm_compute;discriminate|clear -Room;lia|].
intros addr Range;apply Other;right;clear -Room Limit Floor Range;lia. }
assert(Fields:Ya entry(strlit "br")hp/\ Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Fields as(B&Arr&Src&Len).
assert(C:code entry=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
exact(YaHL entry u _ fp sp top fs hp arr p n out C Pt Ot Live Owners' Room B Arr Src Len Frame).
Qed.
Lemma YaHO {F} (s t:state 64 F)out hp fp sp fs top f:globals t=globals s ->memory t=memory s ->YaHM s out hp fp sp fs top f ->YaHM t out hp fp sp fs top f.
Proof. unfold YaHM,YaGy,YaK;intros G M;rewrite G,M;auto. Qed.
Theorem YaHP {F} (s t:state 64 F)hp fp sp top fs p n out:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(list_site,s)=(Some(panSem.Return out),t) ->YaHM t out(Yab(Yab hp(n2w 272)) (n2w 176))fp sp fs top(BranchFrame 0) \/exists entry final,YaGS s entry hp fp sp 2/\ mapped entry/\
Ya entry(strlit "arr")hp/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n/\
globals t=globals final/\ memory t=memory final/\ evaluate(fst alternatives,entry)=(Some(panSem.Return out),final).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct(YaGv s t hp fp sp out M Ptr O E)as(count&entry&final&Frame&Me&Arr&Local&G&Mem&Paths).
assert(Pe:Ya entry(strlit "p")p)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Local by discriminate;exact Narg).
destruct Paths as[(-> &Pair)|(-> &Branch)].
- right;exists entry,final;split;[exact Frame|];auto 8.
- left;destruct Frame as(Size&Alloc&Ord&_&High).
change(w2n hp+272<=w2n(Yab hp(n2w 272)))in Size.
assert(Live:witness_chain(memory entry) (w2n sp)scratchEnd top fs).
{ eapply(YIu _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[Bound _];exact(High a Bound)|exact Chain]. }
assert(Keep:branch_owners(memory entry)top fs(w2n(Yab hp(n2w 272)))).
{ apply(YaHF _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|clear -Size;lia|intros a[Bound _];exact(High a Bound)]. }
eapply(YaHO final t);[exact G|exact Mem|].
exact(YaHN entry final(Yab hp(n2w 272))fp sp top fs hp p n out Me Alloc Ord Live Keep Arr Pe Ne Branch).
Qed.
End Qa1A.
Module Qa1B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import Qa17 Qa1A Qa19 Qa5.
Lemma YaHQ {F} (s t:state 64 F)hp fp sp top fs arr p n np nl flag out:code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->evaluate(YaH3,s)=(Some(panSem.Return out),t) ->YaHM t out hp fp sp fs top ExtensionFrame.
Proof.
intros C Ptr O Chain Owners A P Narg Cn E;apply after_mpt_guard in E;[|exact C];split.
- exact(YaH1 s t hp fp sp top fs arr p n np nl flag out C Ptr O Chain A P Narg Cn E).
- assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec") (ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 ->evaluate(Y5y(strlit "rec"),entry)=(Some(panSem.Return out),u) ->out=Ywa q/\ True/\ (forall a,Yxi q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(R:YaAZ entry u q out ExtensionFrame).
{ apply(YaAc entry u q arr p n np nl flag out);try assumption;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity. }
destruct R as(Val&_&_&High);auto. }
destruct(YaHK _ s t hp fp sp out(fun _ _=>True)C Ptr O Ready E)as(q&u&Val&Mem&_&High).
exists q;split;[exact Val|split;[exact I|]].
apply(YaHF _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|lia|intros a[Low _];apply High,Low].
Qed.
Definition YaHR {F} (t:state 64 F)out hp fp sp top fs:=exists node:word 64,out=panSem.RStruct[ValWord(n2w 0);ValWord node] /\ w2n node+64<=w2n hp/\
YaK t hp fp sp/\ Ybz hp fp sp/\
witness_chain(memory t) (w2n sp)scratchEnd top fs/\ branch_owners(memory t)top fs(w2n hp).
Theorem YaHS {F} (s t:state 64 F)hp fp sp top fs arr p n out:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\
(YaHR t out next fp sp top fs \/YaHM t out next fp sp fs top ExtensionFrame).
Proof.
intros M Ptr O Chain Owners A P Narg E.
destruct(YaGx s t hp fp sp arr p n out M Ptr O A P Narg E)as(u&final&next&path&len&flag&Mu&Pu&Ou&Rise&High&Au&Src&Size&Cn&G&Mem&Finish).
assert(Ch:witness_chain(memory u) (w2n sp)scratchEnd top fs).
{ eapply(YIu _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[Low _];apply High,Low|exact Chain]. }
assert(Own:branch_owners(memory u)top fs(w2n next)).
{ apply(YaHF _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|exact Rise|intros a[Low _];apply High,Low]. }
destruct(YaH4 u final out Finish)as[Leaf|Ext].
- destruct(YaH6 u final next fp sp path len flag p n out Mu Pu Ou Cn Src Size Leaf)as(Val&Room&Pt&Ot&Kept).
exists(Yab next(n2w 64));split;[clear -Rise Room;lia|left;exists next].
split;[exact Val|split;[exact Room|split;[unfold YaK;rewrite G;exact Pt|split;[exact Ot|]]]].
rewrite Mem;split.
+eapply(YIu _(memory u)_(w2n sp));[lia|vm_compute;discriminate|intros a[Low _];apply Kept,Low|exact Ch].
+apply(YaHF _ _(w2n sp)scratchEnd top fs(w2n next)_ Ch Own);[vm_compute;discriminate|clear -Room;lia|intros a[Low _];apply Kept,Low].
- exists next;split;[exact Rise|right];eapply(YaHO final t);[exact G|exact Mem|].
exact(YaHQ u final next fp sp top fs arr p n path len(ValWord flag)out(proj1 Mu)Pu Ou Ch Own Au Src Size Cn Ext).
Qed.
Import alignment.
Import lemmas.
Lemma YaHT hp(k:N) :w2n hp+k+7<dimword 64 ->w2n hp+k<=w2n(Yab hp(n2w k))<=w2n hp+k+7.
Proof.
intro Fit;unfold Yab;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w.
change(w2n(n2w 7:word 64))with 7;rewrite(N.mod_small k(dimword 64))by lia;change(7 mod dimword 64)with 7;rewrite(N.mod_small(k+7) (dimword 64))by lia;rewrite N.mod_small by lia;change(2^3)with 8.
pose proof(N.div_mod(w2n hp+(k+7))8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n hp+(k+7))8 ltac:(discriminate));lia.
Qed.
Corollary YaHU {F} (s t:state 64 F)hp fp sp top fs p n out:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(list_site,s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\
(YaHR t out next fp sp top fs \/exists f,YaHM t out next fp sp fs top f).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct(YaHP s t hp fp sp top fs p n out M Ptr O Chain Owners P Narg E)as[Br|(u&final&Frame&Mu&A&Src&Size&G&Mem&Pair)].
- exists(Yab(Yab hp(n2w 272)) (n2w 176));split;[|right;exists(BranchFrame 0);exact Br].
destruct O as(_&Heap&_);change(w2n hp<=2952790016)in Heap.
pose proof(YaHT hp 272 ltac:(change(w2n hp+272+7<18446744073709551616);lia))as H1.
pose proof(YaHT(Yab hp(n2w 272))176 ltac:(change(w2n(Yab hp(n2w 272))+176+7<18446744073709551616);lia))as H2;lia.
- destruct Frame as(Room&Pu&Ou&_&High).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
assert(Ch:witness_chain(memory u) (w2n sp)scratchEnd top fs).
{ eapply(YIu _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[Low _];apply High,Low|exact Chain]. }
assert(Own:branch_owners(memory u)top fs(w2n(Yab hp(n2w 32)))).
{ apply(YaHF _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|clear -Room;lia|intros a[Low _];apply High,Low]. }
destruct(YaHS u final(Yab hp(n2w 32))fp sp top fs hp p n out Mu Pu Ou Ch Own A Src Size Pair)as(next&Rise& [Leaf|Ext]).
+exists next;split;[clear -Rise Room;lia|left];unfold YaHR,YaK in*;rewrite G,Mem;exact Leaf.
+exists next;split;[clear -Rise Room;lia|right;exists ExtensionFrame];exact(YaHO final t out _ fp sp fs top ExtensionFrame G Mem Ext).
Qed.
End Qa1B.
Module Qa1C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import QaY Qa1B Qa1A Qa0b Qa19.
Lemma YaHV {F} : @frame_call F(strlit "rlp_decode_fully").
Proof. eapply YaFB;[apply full_lookup|];unfold Yi;cbn[guestFn_rlp_decode_fully body];rlp_frame_effect(@YXY F). Qed.
Definition YaHW(g test:exp 64) :=Seq(If g(Seq(If test(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)
(panLang.Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)]))panLang.Skip)list_site.
Definition YaHX:panSem.v 64:=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Lemma YaHY {F} g test(s t:state 64 F)out:code s=Yh ->evaluate(YaHW g test,s)=(Some(panSem.Return out),t) ->
(out=YaHX/\ t=empty_locals s) \/evaluate(list_site,s)=(Some(panSem.Return out),t).
Proof.
intros C E;unfold YaHW in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _).
- rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s test)as[[[w2]| | ]|];try discriminate E;destruct(negb _).
+rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in E.
match type of E with context[if ?cond then _ else _]=>destruct cond end;[injection E as<- <-;left;split;reflexivity|discriminate E].
+rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
destruct(evaluate(panLang.Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)],s))as[[r|]u]eqn:Bad;[injection E as -> ->|];exfalso;exact(Y5W _ _ _ _ C Bad I).
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;right;exact E.
Qed.
Definition YaHZ {F} (t:state 64 F)out hp fp sp top fs:=
(out=YaHX/\ YaK t hp fp sp/\ Ybz hp fp sp/\
witness_chain(memory t) (w2n sp)scratchEnd top fs/\ branch_owners(memory t)top fs(w2n hp)) \/YaHR t out hp fp sp top fs \/exists f,YaHM t out hp fp sp fs top f.
Theorem YaHa {F} (s t:state 64 F)hp fp sp top fs p n out:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(Yi guestFn__decode_step,s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ YaHZ t out next fp sp top fs.
Proof.
intros M Ptr O Chain Owners P Narg E;unfold Yi in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0&u&It&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0&v&Ev&R2& ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaG5 _ _ _ _ entry v _(proj1 M)R2)as(args&block&ls&rt&val&z&Args&L&Run&Tail).
assert(Fr:framed s(set_locals ls(dec_clock entry))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaHV _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in*end.
assert(Ch:witness_chain(memory body_entry) (w2n sp)scratchEnd top fs).
{ eapply(YIu _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[B _];apply High,B|exact Chain]. }
assert(Own:branch_owners(memory body_entry)top fs(w2n hp)).
{ apply(YaHF _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|lia|intros a[B _];apply High,B]. }
destruct(YaHY _ _ body_entry v out(proj1 Mz)Tail)as[(Val& ->)|List].
- exists hp;split;[lia|left;auto 8].
- assert(Src:Ya body_entry(strlit "p")p/\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YaHU body_entry v hp fp sp top fs p n out Mz Pz Oz Ch Own(proj1 Src) (proj2 Src)List)as(next&Rise&Result).
exists next;split;[exact Rise|right];exact Result.
Qed.
Corollary YaHb {F} args pc ls rt(s t:state 64 F)hp fp sp top fs out:lookup_code Yh(strlit "_decode_step")args=Some(pc,(ls,rt)) ->mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ YaHZ t out next fp sp top fs.
Proof.
assert(D:FLOOKUP Yh(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yi guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O Ch Own E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(YaHa _ _ hp fp sp top fs p n out)in E;[exact E|exact M|exact P|exact O|exact Ch|exact Own| |].
all:match goal with|- Ya _ ?key ?w=>change(FLOOKUP(FEMPTY|+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa1C.
Module Qa1D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import QaY Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfT Qa0X QaC Qa0 QbJ Qa18 Qa0n QaO Qa5.
Definition YaHc:=match snd YkK with If _ p _=>p|_=>panLang.Skip end.
Definition decode_tail:=match YaHc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YaHd {F} (s:state 64 F) :Ya s Ygn(n2w 1) ->evaluate(snd YkK,s)=evaluate(YaHc,s).
Proof. intro M;apply Yr8;rewrite(branch_guard _ _ _ _ M);reflexivity. Qed.
Lemma YaHe {F} (s t:state 64 F)child:FLOOKUP(locals s) (strlit "d")=Some(panSem.RStruct[ValWord(n2w 0);ValWord child]) ->evaluate(decode_tail,s)=(None,t) ->t=set_var Ygn(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)s).
Proof.
intros D E;unfold decode_tail,YaHc in E.
match type of E with evaluate(?p,s)=_=>change p with(If(Cmp Equal(RField 0(Var Local(strlit "d"))) (panLang.Const(n2w 0)))
(Seq(Assign Local(strlit "result") (RField 1(Var Local(strlit "d")))) (Assign Local Ygn(panLang.Const(n2w 0))))YaAC)in E end.
rewrite Yr8 in E by(cbn[eval];rewrite D;reflexivity).
destruct(Ya3 _ _ _ _ E)as(u&First&Second).
destruct(YcY _ _ _ _ First)as(v&Read& ->);cbn[eval]in Read;rewrite D in Read;injection Read as<-.
destruct(YcY _ _ _ _ Second)as(v& [= <-] & ->);reflexivity.
Qed.
Lemma YaHf {F} (s t:state 64 F)q:FLOOKUP(locals s) (strlit "d")=Some(Ywa q) ->evaluate(decode_tail,s)=(None,t) ->evaluate(YaAC,s)=(None,t).
Proof.
intros D E;unfold decode_tail,YaHc in E.
match type of E with evaluate(?p,s)=_=>change p with(If(Cmp Equal(RField 0(Var Local(strlit "d"))) (panLang.Const(n2w 0)))
(Seq(Assign Local(strlit "result") (RField 1(Var Local(strlit "d")))) (Assign Local Ygn(panLang.Const(n2w 0))))YaAC)in E end.
rewrite YnW in E by(cbn[eval];rewrite D;reflexivity);exact E.
Qed.
Theorem YaHg {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->Ya s Ygn(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd YkK,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\
YaK t hp' fp sp' /\ Ybz hp' fp sp' /\ Ya t YbL root' /\
Ya t Ygn(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\
branch_owners(memory t)root' fs' (w2n hp') /\
((mode=2/\ fs'<>[]) \/YaHC t mode hp') /\
Yoj(w2n sp'-w2n fp)fs' mode<Yoj(w2n sp-w2n fp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHd s Mode)in E.
destruct(Yhf _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHb _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbL root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaK z next fp sp ->Ybz next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHe entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var Ygn(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcQ s(set_var Ygn(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply YcI;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold Yoj;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHf entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAG entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHJ entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaK u next fp q);unfold YaK;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcI;[discriminate|exact Top']|split;[apply YcI;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact Rank]]]]].
Qed.
End Qa1D.
Module Qa1E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0 QaL QaG Qjy Qa0x QbJ Qa5.
Import asm.
Import lemmas.
Local Opaque Yh evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qad Qa0w Qa10 Qa19 Q6K Qa0v.
Lemma YaHh {F} key(s t:state 64 F)root node prev lo:Ya s key node ->Ya s YbL root ->memory s root=Word prev ->w2n node+24<=lo ->lo<=w2n root ->evaluate(YaFI key,s)=(None,t) ->Ya t YbL prev/\ Yu9 s t lo.
Proof.
intros N T Link Room Low E;destruct(Ya3 _ _ _ _ E)as(u&First&Tail).
destruct(Ya3 _ _ _ _ Tail)as(v&Second&Pop).
destruct(YaFJ key 8 48 s u node root N T First)as(L1&_&_&O1).
assert(U:forall k w,Ya s k w ->Ya u k w)by(intros k w H;unfold Ya;rewrite L1;exact H).
destruct(YaFJ key 16 56 u v node root(U _ _ N) (U _ _ T)Second)as(L2&_&_&O2).
assert(High:Yu9 s v lo).
{ intros a Bound;rewrite O2,O1;try reflexivity;intro Eq;subst a;rewrite Yq in Bound by(pose proof(w2n_lt root);lia);lia. }
destruct(Ya3 _ _ _ _ Pop)as(z&Read&Write).
assert(Tv:Ya v YbL root)by(unfold Ya;rewrite L2,L1;exact T).
assert(Saved:memory v(root+n2w 0)%w=Word prev)by(rewrite(proj1 WORD_ADD_0),High by exact Low;exact Link).
pose proof(Ya75 v z YbL 0 root prev Tv Saved Read)as ->.
destruct(YcY _ _ _ _ Write)as(value&_& ->).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact High].
Qed.
Lemma YaHi {F} (s t:state 64 F)hp fp sp root prev:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->memory s root=Word prev ->w2n sp<=w2n root ->evaluate(YaG0,s)=(None,t) ->Ya t YbL prev/\ Yu9 s t(w2n sp).
Proof.
intros M Ptr O Top Link Low E.
destruct(Ya3 _ _ _ _ E)as(u&Guard&Rest).
pose proof(YMP _ _ s u(proj1 M)Guard)as ->.
destruct(YdV _ _ _ _ _ _ Rest)as(ck&z&Read&B& ->).
set(start:=set_var(strlit "ck")ck s)in B.
destruct(Ya3 _ _ _ _ B)as(v&Guard2&Build).
pose proof(YMP _ _ start v(proj1 M)Guard2)as ->.
destruct(Yhf _ _ _ _ _ _ _ Build)as(args&pc&ls&rt&value&alloc&y&A&L&Run&Tail& ->).
assert(C:code start=Yh)by exact(proj1 M);change(lookup_code(code start) (strlit "node_new_ext")args=Some(pc,(ls,rt)))in L;rewrite C in L.
pose proof(YaFy _ _ _ _(dec_clock start)alloc hp fp sp value L C Ptr O Run)as Fresh.
destruct(YaFz _ _ _ _ _ _ _ Ptr O Fresh)as(NewPtr&NewOrder).
assert(Floor:w2n Yz<=w2n sp).
{ change(w2n Yz)with scratchStart;destruct O as(_&_&low&ok&_);lia. }
destruct Fresh as(-> &Room&Ceiling&_&Outside).
set(entry:=set_var(strlit "ex") (ValWord hp) (set_locals(locals start)alloc))in Tail.
assert(Keys:Ya entry(strlit "ex")hp/\ Ya entry YbL root).
{ unfold Ya,entry,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(High:Yu9 s entry(w2n sp)).
{ intros a Bound;change(memory alloc a=memory s a);rewrite Outside by(right;clear -Room Ceiling Floor Bound;lia);reflexivity. }
destruct(YaHh(strlit "ex")entry y root hp prev(w2n sp) (proj1 Keys) (proj2 Keys)ltac:(rewrite High by exact Low;exact Link)ltac:(clear -Room Ceiling Floor;lia)Low Tail)as(Ty&Above).
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Ty]]|].
intros a Bound;change(memory y a=memory s a);rewrite Above,High by exact Bound;reflexivity.
Qed.
Theorem YaHj {F} (s t:state 64 F)hp fp sp hi root rv fs:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->Ya s(strlit "result")rv ->Ya s Ygn(n2w 0) ->w2n rv+32<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(ExtensionFrame::fs) ->branch_owners(memory s)root(ExtensionFrame::fs) (w2n hp) ->evaluate(snd YkK,s)=(None,t) ->forall prev,Ya t YbL prev ->branch_owners(memory t)prev fs(w2n(Yab hp(n2w 56))).
Proof.
intros M Ptr O Top R Md Safe Cap Chain Owners E prev End.
pose proof(YaG3 s t hp fp sp hi root rv fs 0 M Ptr O Top R Md Safe Cap Chain E)as(result&_&_&_&_&_&Room&_).
rewrite(YaFs s root Md Top(proj1 Chain))in E.
destruct(YdV _ _ _ _ _ _ E)as(hash&u&Read&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya3 _ _ _ _ Body)as(z&Update&Dispatch).
assert(Local:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaFt start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G&L&Above).
assert(Copy:forall i,i<88 ->memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_&Low&High&_);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" ->Ya s key w ->Ya z key w)by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbL root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact(proj1(proj2(proj2(proj2 Chain)))). }
pose proof(YaG2 z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(ExtensionFrame::fs)).
{ apply(YIu _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaK z hp fp sp)by(unfold YaK;rewrite G;exact Ptr).
destruct Chain as(_&Low&Hi&_&old&Link&Ch).
destruct Owners as(_&other&Other&Own);rewrite Link in Other;injection Other as<-.
assert(Saved:memory z root=Word old)by(rewrite Above by exact Low;exact Link).
destruct(YaHi z u hp fp sp root old(YQ _ _ _ _ Update M)Pz O Tz Saved Low Run)as(Tu&H).
assert(Prev:Ya(YcQ s u(strlit "hash"))YbL old)by(apply YcI;[discriminate|exact Tu]).
unfold Ya in Prev,End;rewrite Prev in End;injection End as<-.
apply(YaHF(memory s) (memory u) (w2n root+88)hi old fs(w2n hp)_ Ch Own Cap);[clear -Room;lia|].
intros a[Lw Up];rewrite H,Above by lia;reflexivity.
Qed.
End Qa1E.
Module Qa1F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0 QaL QaG Qjy Qa0x QbJ Qa5.
Import asm.
Import lemmas.
Local Opaque Yh evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qad Qa0w Qa10 Qa19 Q6K Qa0v.
Import Qa1E.
Lemma YaHk {F} (s t:state 64 F)br root prev lo ptr len tag total:code s=Yh ->Ya s YbL root ->memory s root=Word prev ->lo<=w2n root ->YaFX s br ptr len tag total ->w2n br+176<=lo ->evaluate(YaFb,s)=(None,t) ->Ya t YbL prev/\ Yu9 s t lo.
Proof.
intros Code Top Link Low Bind Room E.
destruct(QaC.YdV _ _ _ _ _ _ E)as(occ&z&Read&Body& ->).
set(start:=set_var YaFT occ s)in*.
destruct(Ya3 _ _ _ _ Body)as(u&Update&Rest).
destruct(Ya3 _ _ _ _ Rest)as(v&Guard&Save).
assert(Tmp:branch_value_effect s start br).
{ constructor;try reflexivity;intros k Ne;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(B':YaFX start br ptr len tag total)by(apply(YaFY s start);assumption).
pose proof(value_prefix_sound YaFZ YaFa start u br ptr len tag total ltac:(pose proof(w2n_lt root);lia)B' Update)as Effect.
pose proof(YaFW s start u br Tmp Effect)as[L G Other].
assert(CodeU:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Update);exact Code).
pose proof(YMP _ _ u v CodeU Guard)as ->.
assert(T:Ya u YbL root)by(unfold Ya;rewrite L by discriminate;exact Top).
assert(Br:Ya u YxG br)by(unfold Ya;rewrite L by discriminate;exact(proj1 Bind)).
assert(LinkU:memory u root=Word prev)by(rewrite Other by lia;exact Link).
destruct(YaHh YxG u z root br prev lo Br T LinkU ltac:(lia)Low Save)as(Tz&High).
split;[apply YcI;[discriminate|exact Tz]|intros a Bound;change(memory z a=memory s a);rewrite High,Other by lia;reflexivity].
Qed.
Lemma YaHl {F} (s t:state 64 F)hp fp sp hi br root prev fs:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YxG br ->Ya s YbL root ->memory s root=Word prev ->w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->evaluate(YaFe,s)=(None,t) ->Ya t YbL prev/\ Yu9 s t(w2n sp).
Proof.
intros M P O Br T Link Room Bound Chain E.
destruct(YdV _ _ _ _ _ _ E)as(arr&u&Read&B& ->).
set(start:=set_var(strlit "arr2")arr s)in*.
destruct(Yhf _ _ _ _ _ _ _ B)as(args&pc&ls&rt&value&z&y&A&L&Run&Rest& ->).
assert(C:code start=Yh)by exact(proj1 M);change(lookup_code(code start) (strlit "rlp_item")args=Some(pc,(ls,rt)))in L;rewrite C in L.
set(entry:=set_locals ls(dec_clock start))in*.
destruct(YaFd _ _ _ _ entry z _ L C Run)as(tag&ptr&len&total& ->).
destruct(YaFE _ _ _ _ entry z hp fp sp hi root _ _ L M P O Bound Chain Run)as((Ptrs&_&High) &Frames).
set(after:=set_var YaFS(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals(locals start)z))in*.
assert(Local:forall key w,key<>YaFS ->key<>strlit "arr2" ->Ya s key w ->Ya after key w).
{ intros key w D D' H;unfold after,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Bind:YaFX after br ptr len(ValWord tag) (ValWord total)).
{ split;[exact(Local YxG br ltac:(discriminate)ltac:(discriminate)Br)|unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
assert(Cz:code after=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)).
change(evaluate(YaFb,after)=(None,y))in Rest.
assert(Low:w2n sp<=w2n root)by exact(proj1(proj2 Chain)).
assert(LinkZ:memory after root=Word prev)by(change(memory z root=Word prev);rewrite High by exact Low;exact Link).
destruct(YaHk after y br root prev(w2n sp)ptr len _ _ Cz(Local YbL root ltac:(discriminate)ltac:(discriminate)T)LinkZ Low Bind Room Rest)as(Ty&Kept).
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Ty]]|].
intros a A0;change(memory y a=memory s a);rewrite Kept by exact A0;apply High,A0.
Qed.
End Qa1F.
Module Qa1G.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Qa0X Q78 Qa0Z QZ QaG QaL QfT QbJ.
Fixpoint slot_advance_site(p:prog 64) :option(prog 64) :=match p with|If(Cmp Less(Var Local name) (Const limit))yes no=>if bool_decide(name=strlit "i" /\ limit=n2w 16)then Some yes else
match slot_advance_site yes with Some r=>Some r|None=>slot_advance_site no end|Seq l r|If _ l r=>match slot_advance_site l with Some q=>Some q|None=>slot_advance_site r end|Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>slot_advance_site q|_=>None end.
End Qa1G.
Module Qa1H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0 QaL QaG Qjy Qa0x QbJ Qa5.
Import asm.
Import lemmas.
Local Opaque Yh evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qad Qa0w Qa10 Qa19 Q6K Qa0v.
Import Qa1E Qak QeY Qa1F Qa0o Qa0z Qa1G.
Lemma YaHm {F} (s t:state 64 F)root lo hi f fs limit guard:Ya s YbL root ->hi<=dimword 64 ->witness_chain(memory s)lo hi root(f::fs) ->branch_owners(memory s)root(f::fs)limit ->evaluate(If guard(panLang.Store(increment YbL(n2w 40))
(Op Add[panLang.Load One(increment YbL(n2w 40));panLang.Const(n2w 1)]))panLang.Skip,s)=(None,t) ->branch_owners(memory t)root(f::fs)limit.
Proof.
intros Top Bound Chain Owners Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[b]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(YtR _ _ _ _ Run)as(v&Val).
destruct(YA8 _ _ _ _ Val)as(x&y&_&_& ->).
destruct(YbK _ _ _ _ _ _(Ybe _ _ _ _ Top)Val Run)as(_&_&Other).
apply(YaHG(memory s) (memory t)lo hi root f fs limit limit 40);try assumption;try lia;auto.
- rewrite evaluate_eqn in Run;injection Run as<-;exact Owners.
Qed.
Lemma YaHn {F} (s t:state 64 F)root lo hi slot fs limit:slot<15 ->Ya s YbL root ->Ya s(strlit "i") (n2w slot) ->hi<=dimword 64 ->witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->branch_owners(memory s)root(BranchFrame slot::fs)limit ->evaluate(YaCf,s)=(None,t) ->branch_owners(memory t)root(BranchFrame(slot+1)::fs)limit.
Proof.
intros Small Top Index Cap Chain Owners Run.
destruct(Ya3 _ _ _ _ Run)as(u&Inc&Test).
destruct(YcY _ _ _ _ Inc)as(i&I& ->).
pose proof(Ybe s _ _(n2w 1)Index)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as<-.
set(u:=set_var(strlit "i") (ValWord(n2w(slot+1)))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya u(strlit "i") (n2w(slot+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn[ValWord word_cmp]in Test.
assert(Cmp:word_lt(n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false/\
(slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct(Ya3 _ _ _ _ Test)as(v&Store&Assigns).
assert(TU:Ya u YbL root).
{ unfold u,Ya,YbL;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof(Ybe u _ _(n2w 32)TU)as Addr;unfold increment,YbL in Addr.
destruct(YbK u v _(Var Local(strlit "i"))_ _ Addr IU Store)as(_&W&Other).
pose proof(YaCg(memory u) (memory v)root lo hi slot fs Cap Small Chain W Other)as New.
destruct(Ybl _ _ _ _ Store)as(L&G).
destruct(Ya3 _ _ _ _ Assigns)as(z&S&M).
assert(IV:Ya v(strlit "i") (n2w(slot+1)))by(unfold Ya;rewrite L;exact IU).
pose proof(YOq _ _ _ _ _ IV S)as ->.
destruct(YcY _ _ _ _ M)as(m& [= <-] & ->).
change(branch_owners(memory v)root(BranchFrame slot::fs)limit).
apply(YaHG(memory u) (memory v)lo hi root(BranchFrame slot)fs limit limit 32);try assumption;try lia;auto.
Qed.
Lemma YaHo {F} (s t:state 64 F)hp fp sp hi br root fs limit:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->Ya s(strlit "i") (n2w 15) ->Ya s YxG br ->Ya s Ygn(n2w 0) ->w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->branch_owners(memory s)root(BranchFrame 15::fs)limit ->evaluate(YaCf,s)=(None,t) ->exists prev,Ya t YbL prev/\ branch_owners(memory t)prev fs limit.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain Owners E.
destruct(Ya3 _ _ _ _ E)as(u&Inc&Test).
destruct(YcY _ _ _ _ Inc)as(i&I& ->).
pose proof(Ybe s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as<-.
set(start:=set_var(strlit "i") (ValWord(n2w 16))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya start(strlit "i") (n2w 16))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(15+1)with 16 in Test;fold start in Test;rewrite IU in Test.
change(evaluate(YaFe,start)=(None,t))in Test.
assert(Words:Ya start YbL root/\ Ya start YxG br/\ Ya start Ygn(n2w 0)).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as[T[B Md]].
destruct Owners as(_&prev&Link&Own).
destruct(YaHl start t hp fp sp hi br root prev fs M P O B T Link Room Cap Chain Test)as(Prev&High).
exists prev;split;[exact Prev|].
destruct Chain as(_&Low&Hi&_&other&Saved&Ch);rewrite Link in Saved;injection Saved as<-.
apply(YaHF(memory s) (memory t) (w2n root+88)hi prev fs limit limit Ch Own Cap);[lia|].
intros a[L U];apply High;lia.
Qed.
End Qa1H.
Module Qa1I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qau Qdd QVZ Qik QJO QaY Qaw QU.
Open Scope N_scope.
Import Qay Qah QcD Q78.
Local Opaque Yh evaluate.
Import QrU Qa0a Qa0L Q5q Qa0o Qa0X QfT QZ Qa0G QaC Qa0M.
Import Qa0 QaL QaG Qjy Qa0x QbJ Qa5.
Import asm.
Import lemmas.
Local Opaque Yh evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qad Qa0w Qa10 Qa19 Q6K Qa0v.
Import Qa1E Qak QeY Qa1F Qa0o Qa0z Qa1G Qa1H.
Definition YaHp slot fs:=if slot<? 15 then BranchFrame(slot+1)::fs else fs.
Definition YaHq {F} (s:state 64 F)slot fs limit:=exists top,Ya s YbL top/\ branch_owners(memory s)top(YaHp slot fs)limit.
Lemma YaHr {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->Ya s(strlit "i") (n2w slot) ->Ya s YxG br ->Ya s(strlit "result")rv ->Ya s Ygn(n2w 0) ->w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->branch_owners(memory s)root(BranchFrame slot::fs) (w2n hp) ->evaluate(YaFL,s)=(None,t) ->YaHq t slot fs(w2n hp).
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain Owners E.
assert(Valid:slot<16)by exact(proj1(proj1(proj2(proj2(proj2 Chain))))).
destruct(Ya3 _ _ _ _ E)as(u&Child&Tail);destruct(Ya3 _ _ _ _ Tail)as(v&Occ&Cursor).
destruct(YbK s u child_address(Var Local(strlit "result"))_ _(YaFM s br slot Br Idx)Rv Child)as(_&_&Other).
destruct(Ybl _ _ _ _ Child)as(L&G).
assert(High:Yu9 s u(w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite Yq in Bound by(pose proof(w2n_lt sp);lia);lia. }
assert(Cu:witness_chain(memory u) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YIu _(memory s)_(w2n sp));try assumption;try lia;intros a[B _];apply High,B. }
assert(Ou:branch_owners(memory u)root(BranchFrame slot::fs) (w2n hp)).
{ apply(YaHF _ _(w2n sp)hi root _ _ _ Chain Owners Cap);[lia|intros a[B _];apply High,B]. }
assert(Tu:Ya u YbL root)by(unfold Ya;rewrite L;exact Top).
pose proof(YaHm u v root(w2n sp)hi _ fs(w2n hp)_ Tu Cap Cu Ou Occ)as Ov.
destruct(YaFN u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as(Lv&Gv&Cv).
assert(Keep:forall key w,Ya s key w ->Ya v key w)by(intros key w V;unfold Ya;rewrite Lv,L;exact V).
unfold YaHq,YaHp;destruct(N.ltb_spec slot 15)as[Small|Last].
- exists root;split.
+exact(proj1(YaCh v t root(w2n sp)hi slot fs 0 Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Cursor)).
+exact(YaHn v t root(w2n sp)hi slot fs _ Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Ov Cursor).
- assert(slot=15)by lia;subst slot.
apply(YaHo v t hp fp sp hi br root fs);try assumption;try(apply Keep;assumption).
+eapply YQ;[exact Occ|eapply YQ;[exact Child|exact M]].
+unfold YaK;rewrite Gv,G;exact P.
Qed.
Lemma YaHs {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->Ya s(strlit "result")rv ->Ya s Ygn(n2w 0) ->memory s(root+n2w 16)%w=Word br ->w2n br+176<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->branch_owners(memory s)root(BranchFrame slot::fs) (w2n hp) ->evaluate(YaFQ,s)=(None,t) ->YaHq t slot fs(w2n hp).
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain Owners E.
destruct(YdV _ _ _ _ _ _ E)as(b&u&Loaded&B& ->).
rewrite(YQN _ _ _ _ _ Top Payload Loaded)in B.
set(start:=set_var(strlit "br") (ValWord br)s)in B.
destruct(YdV _ _ _ _ _ _ B)as(i&v&Read&Updates& ->).
assert(T:Ya start YbL root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof(proj2(proj2(proj1(proj2(proj2(proj2 Chain))))))as Cursor.
rewrite(YQN start root 32 _ _ T Cursor Read)in Updates.
set(entry:=set_var(strlit "i") (ValWord(n2w slot))start)in Updates.
assert(Words:Ya entry YbL root/\ Ya entry(strlit "i") (n2w slot) /\
Ya entry YxG br/\ Ya entry(strlit "result")rv/\ Ya entry Ygn(n2w 0)).
{ unfold entry,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Words as(T' &I&Br&R&Md).
destruct(YaHr entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Owners Updates)as(endtop&End&Own).
exists endtop;split;[apply YcI;[discriminate|apply YcI;[discriminate|exact End]]|exact Own].
Qed.
Theorem YaHt {F} (s t:state 64 F)hp fp sp hi br root rv slot fs:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->Ya s(strlit "result")rv ->Ya s Ygn(n2w 0) ->memory s(root+n2w 16)%w=Word br ->w2n br+176<=w2n sp ->w2n rv+32<=w2n sp ->hi<=dimword 64 ->witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->branch_owners(memory s)root(BranchFrame slot::fs) (w2n hp) ->evaluate(snd YkK,s)=(None,t) ->YaHq t slot fs(w2n hp).
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain Owners E.
rewrite(YaFs s root Md Top(proj1 Chain))in E.
destruct(YdV _ _ _ _ _ _ E)as(hash&u&Read&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya3 _ _ _ _ Body)as(z&Update&Dispatch).
assert(Local:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaFt start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G&L&Above).
assert(Copy:forall i,i<88 ->memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_&Low&High&_);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" ->Ya s key w ->Ya z key w)by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbL root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact(proj1(proj2(proj1(proj2(proj2(proj2 Chain)))))). }
pose proof(YaFu z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YIu _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaK z hp fp sp)by(unfold YaK;rewrite G;exact Ptr).
assert(Oz:branch_owners(memory z)root(BranchFrame slot::fs) (w2n hp)).
{ apply(YaHF _ _(w2n sp)hi root _ _ _ Chain Owners Cap);[lia|intros a[B _];apply Above,B]. }
destruct(YaHs z u hp fp sp hi br root rv slot fs(YQ _ _ _ _ Update M)Pz O Tz(Words(strlit "result")rv ltac:(discriminate)R) (Words Ygn(n2w 0)ltac:(discriminate)Md)ltac:(rewrite Copy by lia;exact Br)Room Cap Cz Oz Run)as(endtop&End&Own).
exists endtop;split;[apply YcI;[discriminate|exact End]|exact Own].
Qed.
End Qa1I.
Module Qa1J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import QaY Qa1B Qa1A Qa0b Qa10 QbJ Qa1D Qa1I Qa1E Qa18 QfT Qa0Z Qa0X Qa19 QnG Qa0Y Qa0 QfN.
Fixpoint body_without_continue(p:prog 64) :=match p with|Seq a b|If _ a b=>body_without_continue a&&body_without_continue b|Dec _ _ _ b|DecCall _ _ _ _ b=>body_without_continue b|_=>no_loop_control p||ordinary_code p end.
Lemma YaHu {F} p:body_without_continue p=true ->forall(s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;cbn[body_without_continue];intros Good st t E;try solve[apply Bool.orb_true_iff in Good as[A|A];[exact(Ya3x _ A _ _ E)|exact(YaBc _ A _ _ _ E)]].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[o u]eqn:L;injection E as ->_;exact(IHp Good _ _ L).
- apply Bool.andb_true_iff in Good as[A B];destruct(evaluate(p1,st))as[[r|]u]eqn:L;[injection E as -> ->;exact(IHp1 A _ _ L)|exact(IHp2 B _ _ E)].
- apply Bool.andb_true_iff in Good as[A B];destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]u];[destruct r|];try discriminate E;destruct(_&&_)%bool;[|discriminate E].
destruct(evaluate(p,_))as[o z]eqn:B;injection E as ->_;exact(IHp Good _ _ B).
Qed.
Lemma YaHv {F} (s t:state 64 F) :evaluate(snd YkK,s)<>(Some panSem.Continue,t).
Proof. apply YaHu;vm_compute;reflexivity. Qed.
Definition YaHw {F} (s:state 64 F)hp fs mode:=
((mode=2/\ fs<>@nil witness_frame) \/YaHC s mode hp).
Definition Yw8 {F} (s:state 64 F)hp fp sp root fs mode:=mapped s/\ YaK s hp fp sp/\ Ybz hp fp sp/\
Ya s YbL root/\ Ya s Ygn(n2w mode) /\
witness_chain(memory s) (w2n sp)scratchEnd root fs/\ branch_owners(memory s)root fs(w2n hp) /\
YaHw s hp fs mode.
Definition Y4I {F} (s:state 64 F)rank:=
(rank=0/\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Yw8 s hp fp sp root fs mode/\
rank=Yoj(w2n sp-w2n fp)fs mode.
Lemma YaHx {F} (s t:state 64 F)hp fp sp root rv slot fs:Yw8 s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd YkK,s)=(None,t) ->exists rank,rank<Yoj(w2n sp-w2n fp) (BranchFrame slot::fs)0/\ Y4I t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFv s t hp fp sp scratchEnd br root rv slot fs(w2n sp-w2n fp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHt s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(Yoj(w2n sp-w2n fp)frames mode);split;[exact Rank|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
split;[exact(YQ _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHp in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma YaHy {F} (s t:state 64 F)hp fp sp root fs mode:Yw8 s hp fp sp root fs mode ->evaluate(snd YkK,s)=(None,t) ->exists rank,rank<Yoj(w2n sp-w2n fp)fs mode/\ Y4I t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YQ _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHH s t hp fp sp scratchEnd root f fs(w2n sp-w2n fp)M P O Top Md Cap Ch Own Run)as(next&mode&_&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Yw8;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaA9 s Md Top)in Run.
destruct(YcY _ _ _ _ Run)as(w& [= <-] & ->).
exists 0;split;[unfold Yoj;lia|left;split;[reflexivity|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(YaHx s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG3 s t hp fp sp scratchEnd root child fs(w2n sp-w2n fp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHj s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
eexists;split;[exact Rank|right;exists(Yab hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Yw8;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(YaHg s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Yw8;repeat first[assumption|split].
Qed.
Theorem YaHz {F} (s:state 64 F)rank:Y4I s rank ->Ya9q s witness_scan((1+Ya9n)*rank).
Proof.
intros Start r t Run Good;refine(Ya5U _ _ Y4I(1+Ya9n)_ rank s r t Start Run Good).
intros z n v res u I Guard NZ Clock Body Nt.
destruct I as[(-> &Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Ya9p(dec_clock z)res u(proj1 Config)Body Nt)as Charge.
cbn[dec_clock set_clock clock]in Charge;split;[lia|].
destruct res as[exit|].
+destruct exit;try(unfold Yoj;lia);exfalso;exact(YaHv _ _ Body).
+exact(YaHy(dec_clock z)u hp fp sp root frames mode Config Body).
Qed.
Definition YaI0:= (1+Ya9n)*(scratchEnd-scratchStart+2).
Theorem YaI1 {F} (s:state 64 F)hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->after_declarations s(Yi guestFn__decode_witness_node_body) (fun u=>Ya9q u witness_scan YaI0).
Proof.
intros M P O;cbn[Yi guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- Ya9q ?st _ _=>set(entry:=st)end.
assert(Rank:Y4I entry(Yoj(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yw8;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbL(n2w 0) /\ Ya entry Ygn(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t E Nt;pose proof(YaHz entry _ Rank _ _ E Nt)as Price.
assert(Bound:Yoj(w2n sp-w2n fp) []1<=scratchEnd-scratchStart+2).
{ unfold Yoj;cbn[chain_work];destruct O as(_&_&Low&Ord&High&_);lia. }
eapply N.le_trans;[exact Price|];apply N.add_le_mono_r,N.mul_le_mono_l,Bound.
Qed.
End Qa1J.
Module Qjb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU Qiy.
Open Scope N_scope.
Import Qah QcD QT.
Import Ast.
Import Qi6 QnP QaC QaO Qa0 QT QlR Qql Qh1 Qlb Qa1J.
Import asm.
Import panLang.
Definition Yi8:=outer_step guestFn__mpt_delete_node_body.
Definition YaI2:=match Yi8 with Seq _ p=>p|_=>panLang.Skip end.
Example erase_reset_site:Yi8=Seq(Assign Local(strlit "go") (Const(n2w 0)))YaI2.
Proof. reflexivity. Qed.
Example erase_tail_progress:progress_after_reset YaEy(strlit "go")YaI2=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YaI3 {F} (s t:state 64 F) :code s=Yh ->evaluate(Yi8,s)=(None,t) ->YaEm(strlit "go")s t.
Proof.
intros C E;rewrite erase_reset_site in E;destruct(Ya3 _ _ _ _ E)as(u&Reset&Tail).
rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as<-|discriminate Reset].
match type of Tail with evaluate(_,?st)=_=>refine(YaEu _ _(@YaF0 F)YaI2 erase_tail_progress st t C _ Tail)end.
unfold inactive,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YaI4 {F} (s:state 64 F) :=if classical_dec(inactive(strlit "go")s)then 0 else YaEj(globals s).
Lemma YaI5 {F} dst f args(s t:state 64 F) :evaluate(panLang.Call(Some(dst,None))f args,s)<>(Some panSem.Continue,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(pc,_))as[[exit|]u];[destruct exit|];try discriminate E;destruct(negb _);[discriminate E|];destruct dst as[[k name]|];[destruct(is_valid_value _ _ _ _)|];discriminate E.
Qed.
Fixpoint no_continue_check(p:prog 64) :=match p with|Seq a b|If _ a b=>no_continue_check a&&no_continue_check b|Dec _ _ _ b|DecCall _ _ _ _ b=>no_continue_check b|panLang.Call(Some(_,None))_ _=>true|_=>body_without_continue p end.
Lemma YEu {F} p:no_continue_check p=true ->forall(s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;cbn[no_continue_check];try apply YaHu.
all:intros C st t E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[|discriminate];destruct(bool_decide _);[|discriminate];destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(IHp C _ _ B).
- apply Bool.andb_true_iff in C as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,st))as[[r|]u]eqn:L;[injection E as ->_;exact(IHp1 A _ _ L)|exact(IHp2 B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct o as[[dst[h|]]|];try exact(YaHu _ C _ _ E);exact(YaI5 _ _ _ _ _ E).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate].
destruct(clock st=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u];[destruct exit|];try discriminate E.
destruct(_&&_)%bool;[|discriminate];destruct(evaluate(p,_))as[o z]eqn:B;injection E as ->_;exact(IHp C _ _ B).
Qed.
Import QQ.
Lemma YaI6 {F} (s:state 64 F)v r t:mapped s ->eval s Ye3=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(Yi8,dec_clock s)=(r,t) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>YaI4 t<YaI4 s|_=>0<YaI4 s end.
Proof.
intros M G NZ Pos Run Good.
assert(Active:~inactive(strlit "go")s).
{ intro Z;unfold inactive,Ya in Z;cbn[Ye3 Yyf eval]in G;rewrite Z in G;injection G as<-;apply NZ;reflexivity. }
assert(Credit:YaI4 s=YaEj(globals s))by(unfold YaI4;destruct(classical_dec _);[contradiction|reflexivity]).
pose proof(YaEk(globals s))as Bound.
destruct r as[exit|];[destruct exit|];rewrite Credit;try lia.
+exfalso;exact(YEu Yi8 eq_refl _ _ Run).
+destruct(YaI3(dec_clock s)t(proj1 M)Run)as[Stop|Spent];unfold YaI4;destruct(classical_dec _);try contradiction;cbn[dec_clock set_clock globals]in Spent||idtac;lia.
Qed.
End Qjb.
Module Qa1K.
Import Base.
Import panLang.
Import panSem.
Import Qa07 Qfi QaE.
Import List.
Import ListNotations.
Open Scope N_scope.
 
Section Walk.
Context {F:Type} (charge:prog 64->N) (p:prog 64) (frame:N->state 64 F)
(size terminal edge:N).
Local Definition at_index i fuel:=set_clock fuel(frame i).
Variable advance:forall i fuel r t k,i<size ->evaluate(p,at_index i fuel)=(r,t) ->r<>Some TimeOut ->source_work charge p(at_index i fuel)=Some k ->k<=terminal \/exists j fuel' h,j<size/\ fuel'<fuel/\
evaluate(p,at_index j fuel')=(r,t) /\ source_work charge p(at_index j fuel')=Some h/\ k<=edge+h.
Theorem YaI7 fuel i r t k:i<size ->evaluate(p,at_index i fuel)=(r,t) ->r<>Some TimeOut ->source_work charge p(at_index i fuel)=Some k ->k<=terminal+edge*size.
Proof.
intros small run good work.
assert(trace:forall f x h,x<size ->evaluate(p,at_index x f)=(r,t) ->source_work charge p(at_index x f)=Some h ->exists path:list N,List.NoDup path/\
(forall y,List.In y path ->y<size/\ exists n,n<=f/\ evaluate(p,at_index y n)=(r,t)) /\
h<=terminal+edge*N.of_nat(List.length path)).
{ induction f as[f IH]using(well_founded_induction N.lt_wf_0).
intros x h fits E W. destruct(advance x f r t h fits E good W)as[stop|(y&f' &j&ys&lt&next&grade&spent)].
- exists[];split;[constructor|split;[intros a bad;inversion bad|cbn;lia]].
- destruct(IH f' lt y j ys next grade)as(path&unique&seen&cost).
exists(x::path);split.
+constructor;[|exact unique]. intro twice. destruct(seen x twice)as[_(n&nf&again)].
apply good. eapply(Ya4Q p(at_index x f)n r t);[cbn;lia|exact E|exact again].
+split.
*intros a[<-|prev];[split;[exact fits|exists f;split;[lia|exact E]]|].
destruct(seen a prev)as[asize(n&nf&visit)];split;[exact asize|exists n;split;[lia|exact visit]].
*cbn[List.length];rewrite Nat2N.inj_succ;nia. }
destruct(trace fuel i k small run work)as(path&unique&seen&cost).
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
Import Qa1 QbR QQ QcS.
Theorem YaI8 {F} charge g b(frame:N->state 64 F)size price:
@Yci F charge b price ->
(forall i,i<size ->mapped(frame i)) ->
(forall i f r u,i<size ->0<f ->evaluate(b,dec_clock(set_clock f(frame i)))=(r,u) ->Yk8 r=true ->
(exists j,j<size/\ u=set_clock(clock u) (frame j)) \/Yam g u=false) ->forall i f r t k,i<size ->evaluate(While g b,set_clock f(frame i))=(r,t) ->r<>Some TimeOut ->source_work charge(While g b) (set_clock f(frame i))=Some k ->k<=charge(While g b)+(charge(While g b)+price)*(size+1).
Proof.
intros cost mapped_frame edge i f r t k fit run ok work.
set(guard:=charge(While g b)).
assert(bound:k<=guard+(guard+price)+(guard+price)*size).
{ eapply(YaI7 charge(While g b)frame size(guard+(guard+price)) (guard+price));
[|exact fit|exact run|exact ok|exact work].
intros x fuel out st h small E good W;unfold at_index in*.
set(s:=set_clock fuel(frame x))in*.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[left;injection W as<-;unfold guard;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,E;[left;injection W as<-;unfold guard;lia|].
destruct(clock s=?0)eqn:Z;[left;injection W as<-;unfold guard;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W. destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL charge b(dec_clock s))as[j J].
pose proof(cost(dec_clock s)_ _ _(mapped_frame x small)B nt J)as cap.
rewrite<-Ya7,J in W.
destruct(Yk8 res)eqn:R.
2:{ left;injection W as<-;unfold guard;lia. }
assert(tail:evaluate(While g b,u)=(out,st))by(destruct res as[res|];[destruct res|];try discriminate R;exact E).
destruct(YaL charge(While g b)u)as[a A];rewrite A in W;injection W as<-.
destruct(edge x fuel res u small ltac:(change(clock s<>0)in Z;change(0<clock s);lia)B R)as[(y&ys&U)|stop].
- right;exists y,(clock u),a;pose proof(evaluate_clock _ _ _ _ B)as less.
cbn[clock dec_clock set_clock]in less;change(clock s)with fuel in less,Z.
split;[exact ys|split;[lia|split;[rewrite<-U;exact tail|split;[rewrite<-U;exact A|unfold guard;lia]]]].
- rewrite Ya7 in A;cbn[work_layer]in A;rewrite stop in A;injection A as<-;left;unfold guard;lia. }
unfold guard in*;nia.
Qed.
End Qa1K.
Module QoP.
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
Import QlJ QZ QU Qpb QT QN.
Open Scope N_scope.
Import Qa0H QaL QaY QaC QxA QQ Qa0O Qa0N Qwx Qa0P Qa0F QcD Qah Qa0Q QnG Qa0R Qfi QyX Qa0U.
Import QbR Qat QaE QcS QbM QcL Qa0K Qa0J.
Definition count_extra callee(_:exp 64) (_:prog 64) :=option_map(fun price=>(YI(While count_guard count_body)+price)*dimword 64)
(YdL callee count_body).
Lemma YaI9 {F} price: @Yci F YI count_body price ->let p:=While count_guard count_body in
@Yci F YI p(YI p+(YI p+price)*dimword 64).
Proof.
intros paid p s r t k M E ok W.
eapply N.le_trans with(m:=YI p+(YI p+price)*(dimword 64-Ya7k s));[|nia].
eapply(Ynt YI _ _(fun st j=>mapped st/\ j=dimword 64-Ya7k st)price);
[|exact(conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u[S ->]G nz clk run good;split.
- intros h H;exact(paid(dec_clock st)res u h S run good H).
- pose proof(Ya7m st). destruct res as[res|];[destruct res|];try lia.
all:pose proof(Ya8R st u v _ S G nz run ltac:(auto));exists(dimword 64-Ya7k u);pose proof(Ya7m u);split;[lia|split;[exact(YQ _ _ _ _ run S)|reflexivity]].
Qed.
Lemma YaIA {F} callee: @Ydt F callee ->
@loop_obligations(count_extra callee)F(Yi guestFn_rlp_list_count).
Proof.
intros env;cbn[Yi guestFn_rlp_list_count body loop_obligations];repeat split.
intros extra P;unfold count_extra in P;destruct(YdL callee count_body)as[price|]eqn:Q in P;[|discriminate].
injection P as<-;exact(YaI9 price(Ye8 _ env _ _ Q)).
Qed.
Import QeY.
Lemma YaIB {F} price base limit n(s t:state 64 F)r k:
@Yci F YI(snd Yut)price ->mapped s ->Ya79 base limit s n ->evaluate(While(fst Yut) (snd Yut),s)=(r,t) ->r<>Some TimeOut ->source_work YI(While(fst Yut) (snd Yut))s=Some k ->let g:=YI(While(fst Yut) (snd Yut))in k<=g+(g+price)*n.
Proof.
intros paid M inv run good W;cbv zeta.
eapply(Ynt YI _ _(fun st j=>mapped st/\ Ya79 base limit st j)price);
[|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok;split.
- intros h H;exact(paid(dec_clock st)res u h Map B ok H).
- destruct I as[[Go _]|(pos&finish&top&floor&ends&R& ->)].
+rewrite Ya8z in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as<-;contradiction.
+destruct res as[res|];[destruct res|];try solve[unfold Ya78,Ya5Y;lia].
*exfalso;exact(Ya8v(snd Yut)eq_refl _ _ B).
*destruct(Ya8x(dec_clock st)u base limit pos finish top floor ends Map R B)as(m&lt&post).
exists m;split;[exact lt|split;[exact(YQ _ _ _ _ B Map)|exact post]].
Qed.
Lemma Yq4 {F} key sh e p(s t:state 64 F)r k n:
(forall v,eval s e=Some v ->forall u o h,evaluate(p,set_var key v s)=(o,u) ->o<>Some TimeOut ->source_work YI p(set_var key v s)=Some h ->h<=n) ->evaluate(Dec key sh e p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(Dec key sh e p)s=Some k ->k<=(1+operand_steps e)+n.
Proof.
intros step E ok W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[destruct(bool_decide _)|];try solve[injection W as<-;cbn[YI];lia].
destruct(YaL YI p(set_var key v s))as[h H].
rewrite<-Ya7 in W;change(Yji(YI(Dec key sh e p)) (source_work YI p(set_var key v s))=Some k)in W;rewrite H in W;destruct(evaluate(p,set_locals(locals s|+ (key,v))s))as[res u]eqn:B.
injection E as<- _;pose proof(step v eq_refl _ _ _ B ok H);injection W as<-;apply N.add_le_mono_l;assumption.
all:injection W as<-;change((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.
Definition YaIC price:=17+(4+price)*(1+2*Ya9N).
Lemma YaID {F} price: @Yci F YI(snd Yut)price ->
@Yci F YI(Yi guestFn__rlp_validate_items_body) (YaIC price).
Proof.
intros paid s r t k M E nt W;rewrite Ya9Q in E,W.
unfold YaIC.
replace(17+(4+price)*(1+2*Ya9N))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+
((1+operand_steps(Op Add[local_word "p";local_word "len"]))+
((1+operand_steps(Const(n2w 1):exp 64))+(7+(4+price)*(1+2*Ya9N))))))by(change(2+(2+(4+(2+(7+(4+price)*(1+2*Ya9N)))))=17+(4+price)*(1+2*Ya9N));lia).
eapply Yq4;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as<-.
refine(Yq4 _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(Yq4 _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YA8 _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
refine(Yq4 _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as<-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=YrJ base(base+len)%w).
assert(off:YrJ base base=0)by(unfold YrJ;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:Ya79 base limit entry(Ya78 base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold YBv,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite Ya7 in Work;cbn[work_layer]in Work.
set(loop:=While(fst Yut) (snd Yut))in*.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaL YI loop entry)as[q Q].
pose proof(YaIB price base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+(4+price)*Ya78 base limit base[])in bound.
assert(upper:Ya78 base limit base[]<=1+2*Ya9N).
{ unfold Ya78,Ya5Y;rewrite off;unfold limit,YrJ,Ya9N.
pose proof(w2n_lt((base+len)-base)%w)as lt;change(w2n((base+len)-base)%w<18446744073709551616)in lt;cbn[List.length];lia. }
rewrite Ya7 in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as<-;change(1+q<=7+(4+price)*(1+2*Ya9N)) ||change(1+(q+2)<=7+(4+price)*(1+2*Ya9N));nia.
Qed.
End QoP.
Module QPk.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qbk QyL QCW Qat QaE QcL QN QQ QU.
Open Scope N_scope.
Import QT QbM QmB Q4I Qfi QbR Qa0u.
Import Qac QaO QaC QeY Q26 Qa0 QYL QAQ Qjb Qec Qa1K.
Import asm.
Import panProps.
Definition YaIE:=match Yi guestFn_trie_walk with|Dec _ _ _(Seq(While g b)_) =>(g,b)|_=>(panLang.Const(n2w 0),panLang.Skip)end.
Definition YB5:=snd YaIE.
Definition Y2x:=fst YaIE.
Definition YV1:=strlit "node".
Definition YRI:=strlit "pos".
Definition YaIF f:=bool_decide(f=strlit "memeq") ||bool_decide(f=strlit "mpt_fail").
Local Opaque Yh.
Lemma YaIG {F} f args body ret:FLOOKUP Yh f=Some(args,(body,ret)) ->
@Qac.Ya8d F _(fun x=>x)body ->
@Qac.Ya8e F _(fun x=>x)f.
Proof.
intros D H vs p ls sh L. unfold lookup_code in L. rewrite D in L.
destruct(_&&_)%bool;[|discriminate L]. injection L as<- _ _. exact H.
Qed.
Lemma YaIH {F} : @Qac.Ya8f F _(fun x=>x) (fun _=>false).
Proof. intros name bad;discriminate bad. Qed.
Lemma YaII {F} : @Qac.Ya8f F _(fun s=>s)YaIF.
Proof.
intros f allow;unfold YaIF in allow;apply Bool.orb_true_iff in allow.
destruct allow as[M|M];apply bool_decide_spec in M;subst f.
- eapply YaIG;[exact Ya58|]. exact(@Qac.YCt F _(fun x=>x) (fun _=>false)YaIH memeq eq_refl).
- assert(D:FLOOKUP Yh(strlit "mpt_fail")=Some([(strlit "code",One)],(Yi guestFn_mpt_fail,One)))by(vm_compute;reflexivity).
eapply YaIG;[exact D|]. exact(@Qac.YCt F _(fun x=>x) (fun _=>false)YaIH(Yi guestFn_mpt_fail)eq_refl).
Qed.
Lemma walk_frame {F} (s t:state 64 F)r:code s=Yh ->evaluate(YB5,s)=(r,t) ->Yl t=Yl s.
Proof. exact(Qac.YCt(fun x=>x)YaIF YaII YB5 eq_refl s t r). Qed.
Lemma YaIJ {F} name(s t:state 64 F) :name<>YV1 ->name<>YRI ->evaluate(YB5,s)=(None,t) ->FLOOKUP(locals t)name=FLOOKUP(locals s)name.
Proof.
intros N P E. assert(checked:framed name YB5=true).
{ cbn[YB5 snd YaIE Yi guestFn_trie_walk body framed].
unfold YV1 in N;unfold YRI in P.
destruct(bool_decide(name=strlit "node"))eqn:A;[apply bool_decide_spec in A;contradiction|].
destruct(bool_decide(name=strlit "pos"))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]. }
exact(Ybi _ _ checked s t None E Logic.I).
Qed.
Definition word_local {F} key(st:state 64 F) :=exists w,Ya st key w.
Fixpoint keeps_word key(p:prog 64) :bool:=if framed key p then true else
match p with|Assign Local dst(Op Add[_;_])=>bool_decide(dst=key)
|Dec dst _ _ b|DecCall dst _ _ _ b=>if bool_decide(dst=key)then true else keeps_word key b|Seq a b|If _ a b=>keeps_word key a&&keeps_word key b|_=>false end.
Lemma YaIK {F} key dst(s u:state 64 F) :word_local key s ->
(key<>dst ->word_local key u) ->word_local key(YcQ s u dst).
Proof.
intros[w W]U;destruct(decide(key=dst))as[->|D].
- exists w;unfold Ya,YcQ;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
- destruct(U D)as[v V];exists v;unfold Ya,YcQ;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
Qed.
Lemma YaIL {F} key dst v(s:state 64 F) :key<>dst ->word_local key s ->word_local key(set_var dst v s).
Proof. intros D[w W];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YaIM {F} key:forall p,keeps_word key p=true ->forall(s t:state 64 F),word_local key s ->evaluate(p,s)=(None,t) ->word_local key t.
Proof.
induction p;intros C st u V E;cbn -[framed]in C;match type of C with context[if framed key ?p then _ else _]=>destruct(framed key p)eqn:Fm in C end;try solve[destruct V as[w W];exists w;unfold Ya;rewrite(Ybi _ _ Fm st u None E Logic.I);exact W|discriminate C].
- destruct(YdV _ _ _ _ _ _ E)as(v&mid&val&run& ->).
apply YaIK;[exact V|];intro D;destruct(bool_decide _)eqn:A in C;[apply bool_decide_spec in A;congruence|].
exact(IHp C _ _(YaIL _ _ _ _ D V)run).
- destruct v;[|discriminate C];destruct e;try discriminate C;match goal with op:asm.binop|- _=>destruct op end;try discriminate C.
destruct l as[|a[|b[|c tl]]];try discriminate C.
apply bool_decide_spec in C;subst. destruct(Ya3q _ _ _ _ E)as(value&A&U).
destruct(YA8 _ _ _ _ A)as(x&y&_&_& ->).
exists(x+y)%w;unfold Ya;rewrite U,FLOOKUP_UPDATE;destruct(decide _);congruence.
- apply Bool.andb_true_iff in C as[A B];destruct(Ya3 _ _ _ _ E)as(mid&left&right).
exact(IHp2 B _ _(IHp1 A _ _ V left)right).
- apply Bool.andb_true_iff in C as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ V E)|exact(IHp2 B _ _ V E)].
- destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&mid&args&L&call&run& ->).
apply YaIK;[exact V|];intro D;destruct(bool_decide _)eqn:A in C;[apply bool_decide_spec in A;congruence|].
exact(IHp C _ _(YaIL _ _ _(set_locals(locals st)z)D V)run).
Qed.
Import Qa1 QcS.
Definition YaIN {F} (s:state 64 F)i:=YOr YV1 YRI(ValWord(n2w(i/dimword 64))) (ValWord(n2w(i mod dimword 64)))s.
Lemma YaIO {F} (s:state 64 F)pos node:YaIN s(word_pair pos node)=YOr YV1 YRI(ValWord pos) (ValWord node)s.
Proof. unfold YaIN;rewrite pair_high,pair_low;reflexivity. Qed.
Lemma YaIP {F} (s u:state 64 F)pos node:Yl u=Yl s ->
(forall x,x<>YV1 ->x<>YRI ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) ->Ya u YRI pos ->Ya u YV1 node ->u=set_clock(clock u) (YaIN s(word_pair pos node)).
Proof.
intros frame other P N;rewrite YaIO.
assert(loc:locals u=locals(YOr YV1 YRI(ValWord pos) (ValWord node)s)).
{ apply fmap_eq_flookup;intro x;cbn[YOr set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[eq|D];[subst x;exact N|]. destruct(decide _)as[eq|D'];[subst x;exact P|apply other;congruence]. }
destruct s,u;cbn[Yl set_clock set_locals]in frame;injection frame;intros;subst;cbn[panSem.locals YOr set_var set_locals]in loc;subst;reflexivity.
Qed.
Lemma lookup_pos {F} (s:state 64 F)i:Ya(YaIN s i)YRI(n2w(i/dimword 64)).
Proof. unfold Ya,YaIN,YOr;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. Qed.
Lemma YaIQ {F} (s:state 64 F) :
(forall w,~Ya s YV1 w) ->Yam Y2x s=false.
Proof.
intro bad;unfold Yam;change Y2x with(Cmp NotEqual(Var Local YV1) (panLang.Const(n2w 0)):exp 64).
cbn[eval];destruct(FLOOKUP(locals s)YV1)as[[[w]|fs|nm fs]|]eqn:L;try reflexivity.
exfalso;exact(bad w L).
Qed.
Lemma YaIR {F} g b(s t:state 64 F) :evaluate(While g b,s)<>(Some panSem.Continue,t).
Proof.
remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s C E;subst n;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
all:pose proof(evaluate_clock _ _ _ _ B)as less;cbn[clock dec_clock set_clock]in less;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma YaIS {F} allow p:Qac.YlJ allow p=true ->forall(s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;cbn[Qac.YlJ];intros C st u E;try discriminate C;try solve[exact(YEu _ eq_refl st u E)].
all:pose proof E as orig;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[r t]eqn:B;injection E as ->_;exact(IHp C _ _ B).
- destruct v;[|discriminate C];destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];discriminate E.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IHp1 A _ _ R)|exact(IHp2 B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- exact(YaIR _ _ _ _ orig).
- destruct o as[[[dst|] [h|]]|];try discriminate C;exact(YaI5 _ _ _ _ _ orig).
- destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E;destruct(andb _ _)in E;[|discriminate E];destruct(evaluate(p,_))as[r t']eqn:R;injection E as ->_;apply Bool.andb_true_iff in C as[_ C];exact(IHp C _ _ R).
- destruct(FLOOKUP _ _),(eval st e);try discriminate E;destruct(andb _ _);discriminate E.
- destruct(eval st e);[destruct(_<=?_)|];discriminate E.
Qed.
Lemma YaIT {F} price: @Yci F YI YB5 price ->forall(s t:state 64 F)r k,mapped s ->word_local YRI s ->evaluate(While Y2x YB5,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While Y2x YB5)s=Some k ->k<=4+(4+price)*(Ya6J+1).
Proof.
intros paid s t r k M[pos P]E ok W.
destruct(FLOOKUP(locals s)YV1)as[[[node]|fs|nm fs]|]eqn:N.
2-4:assert(off:Yam Y2x s=false)by(apply YaIQ;unfold Ya;intros w H;rewrite N in H;discriminate H);rewrite Ya7 in W;cbn[work_layer]in W;rewrite off in W;injection W as<-;change(4+0<=4+(4+price)*(Ya6J+1));nia.
assert(init:s=set_clock(clock s) (YaIN s(word_pair pos node)))by(apply YaIP;[reflexivity|intros;reflexivity|exact P|exact N]).
change 4 with(YI(While Y2x YB5)).
eapply(YaI8 YI Y2x YB5(YaIN s)Ya6J price paid).
- intros;exact M.
- intros i fuel res u small positive run repeats.
set(st:=dec_clock(set_clock fuel(YaIN s i)))in*.
destruct res as[res|];[destruct res|];try discriminate repeats.
{ exfalso;exact(YaIS YaIF YB5 eq_refl st u run). }
destruct(YaIM YRI YB5 eq_refl st u(ex_intro _ _(lookup_pos s i))run)as[nextpos NP].
destruct(FLOOKUP(locals u)YV1)as[[[nextnode]|fs|nm fs]|]eqn:NN.
2-4:right;apply YaIQ;unfold Ya;intros w H;rewrite NN in H;discriminate H.
left;exists(word_pair nextpos nextnode);split;[apply Ya6K|].
apply YaIP;[exact(walk_frame st u None(proj1 M)run)| |exact NP|exact NN].
intros x n p;rewrite(YaIJ x st u n p run).
unfold st,YaIN,YOr;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- exact(Ya6K pos node).
- rewrite<-init;exact E.
- exact ok.
- rewrite<-init;exact W.
Qed.
Import QoP.
Definition YaIU price:=12+(4+price)*(Ya6J+1).
Definition YaIV:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Lemma YaIW {F} p e(s t:state 64 F)r k n:
(forall o u h,evaluate(p,s)=(o,u) ->o<>Some TimeOut ->source_work YI p s=Some h ->h<=n) ->evaluate(Seq p(panLang.Return e),s)=(r,t) ->r<>Some TimeOut ->source_work YI(Seq p(panLang.Return e))s=Some k ->k<=1+n+(1+operand_steps e).
Proof.
intros bound E ok W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ya7 in W;cbn[work_layer]in W.
destruct(YaL YI p s)as[h H];rewrite<-Ya7,H in W.
destruct(evaluate(p,s))as[[res|]u]eqn:B.
- injection E as<- _;pose proof(bound _ _ h eq_refl ok H);injection W as<-;change(1+h<=1+n+(1+operand_steps e));lia.
- pose proof(bound _ _ h eq_refl ltac:(discriminate)H);injection W as<-.
change(1+(h+(1+operand_steps e+0))<=1+n+(1+operand_steps e));lia.
Qed.
Theorem YaIX {F} price: @Yci F YI YB5 price ->
@Yci F YI(Yi guestFn_trie_walk) (YaIU price).
Proof.
intros paid s r t k M E good W.
change(Yi guestFn_trie_walk)with(Dec YRI One(panLang.Const(n2w 0))
(Seq(While Y2x YB5) (panLang.Return YaIV)))in E,W.
unfold YaIU;replace(12+(4+price)*(Ya6J+1))with((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(4+(4+price)*(Ya6J+1))+(1+operand_steps YaIV)))by(change(2+(1+(4+(4+price)*(Ya6J+1))+5)=12+(4+price)*(Ya6J+1));lia).
eapply Yq4;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as<-.
eapply YaIW;[|exact B|exact ok|exact H].
intros res mid j run nt J;eapply(YaIT price paid(set_var YRI(ValWord(n2w 0))s)mid res j);[exact M| |exact run|exact nt|exact J].
exists(n2w 0);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QPk.
Module QjZ.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QcL QU Qdf QdP Qsw Qa0I Qa0t QbR QQ QbM QaE Qat QmB.
Open Scope N_scope.
Lemma YaIY {F} project key guard body limit price(next:forall w:word 64,project w<limit ->project(w+n2w 1)%w=project w+1)
(taken:forall(s:state 64 F)v,eval s guard=Some(ValWord v) ->v<>n2w 0 ->exists w,Ya s key w/\ project w<limit)
(stride:nested_stride key body=Some 1)
(cost:@Yci F YI body price) :let p:=While guard body in @Yci F YI p(YI p+(YI p+price)*limit).
Proof.
intros p s r t k M E good W.
set(rank:=fun st:state 64 F=>limit-YuD project st key).
eapply N.le_trans with(m:=YI p+(YI p+price)*rank s);[|unfold rank;nia].
eapply(Ynt YI guard body(fun st j=>mapped st/\ j=rank st)price);
[|exact(conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u[Map ->]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h Map run ok H).
- destruct(taken _ _ G nz)as(w&word&lt).
pose proof(YhO _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(Ywj _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[exact(YQ _ _ _ _ run Map)|rewrite(Ywj _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma YaIZ {F} g body b extra:YaE7 YI g body b=Some extra -> @Yci F YI body b ->
@Yci F YI(While g body) (YI(While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[YaE7]in Q;match type of Q with context[?l<? ?u]=>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];destruct(nested_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as<-.
- eapply(YaIY w2n);[| |exact S|exact B].
+intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+intros st v G nz;destruct(lower_true _ _ _ _ G nz)as(w&upper&word&U&L).
exists w;split;[exact word|pose proof(Ya1q _ _ _ U);lia].
- eapply(YaIY Yfa);[| |exact S|exact B].
+intros;apply(YRD _ 1(Y6u g2));lia.
+intros;eapply Ya0S;eassumption.
Qed.
Fixpoint counted_loop_extra callee depth(g:exp 64) (b:prog 64) :option N:=match depth with O=>YaEC YI g b|S d=>match normal_quote_using(counted_loop_extra callee d)callee b with|Some price=>YaE7 YI g b price|None=>None end end.
Definition YmC callee depth:=normal_quote_using(counted_loop_extra callee depth)callee.
Lemma YaIa {F} callee d: @Ydt F callee ->forall p n,YmC callee d p=Some n -> @Yci F YI p n.
Proof.
intros env;induction d as[|d IH].
- exact(Ye8 _ env).
- intros p n;apply YBq;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn[loop_obligations];try exact Logic.I;try solve[split;apply rec|apply rec].
+intros extra E;cbn[counted_loop_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
exact(YaIZ _ _ _ _ E(IH p price P)).
+destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End QjZ.
Module Qa1L.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qa1 QbM Qfi.
Definition YaIb:=normal_quote_using(fun _ _=>Some 0).
Definition YaIc {F} rate p base:=forall(s:state 64 F)r t k,mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k<=base+rate*(clock s-clock t).
 
Lemma YaId {F} rate g body base:
@YaIc F rate body base ->YI(While g body)+base<=rate ->
@YaIc F rate(While g body) (YI(While g body)).
Proof.
intros body_bound fits s. remember(clock s)as fuel eqn:C;revert s C.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s C r t k M E good W;subst fuel. rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;nia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in E,W;[injection W as<-;nia|].
destruct(clock s=?0)eqn:Z;[injection W as<-;nia|apply N.eqb_neq in Z].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(dec_clock s))as[j J].
pose proof(body_bound(dec_clock s)res u j M B nt J)as bound.
pose proof(evaluate_clock _ _ _ _ B)as dec;cbn[clock set_clock dec_clock]in bound,dec.
rewrite<-Ya7,J in W.
destruct res as[res|];[destruct res|];cbn[Yk8]in W;try solve[injection E as _<-;injection W as<-;nia].
all:destruct(YaL YI(While g body)u)as[h H];pose proof(IH(clock u)ltac:(lia)u eq_refl _ _ h(YQ _ _ _ _ B M)E good H);pose proof(evaluate_clock _ _ _ _ E);rewrite H in W;injection W as<-;nia.
Qed.
Fixpoint rate_checks(rate:N) (callee:mlstring->option N) (p:prog 64) :bool:=match p with|Seq a b|If _ a b=>rate_checks rate callee a&&rate_checks rate callee b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>rate_checks rate callee b|While _ b=>match YaIb callee b with Some n=>(YI p+n<=?rate) &&rate_checks rate callee b|None=>false end|_=>true end.
Local Opaque Yh evaluate source_work.
Lemma YaIe {F} rate callee: @Ydt F callee ->forall p n,rate_checks rate callee p=true ->YaIb callee p=Some n -> @YaIc F rate p n.
Proof.
intros prices;fix IH 1;intros p n checked Q s r t k M E good W.
pose proof W as full. rewrite Ya7 in W. destruct p;cbn[YaIb normal_quote_using]in Q;cbn[rate_checks]in checked;cbn[work_layer]in W;try solve[rewrite Q in W;injection W as<-;nia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(YaIb callee p)as[a|]eqn:A;[|discriminate Q]. injection Q as<-.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try solve[injection W as<-;nia].
rewrite<-Ya7 in W. match type of W with context[source_work _ _ ?entry] =>destruct(YaL YI p entry)as[j J];rewrite J in W;destruct(evaluate(p,entry))as[z u]eqn:B;injection E as<- <-;pose proof(IH _ _ checked A entry _ _ j M B good J)end. injection W as<-;cbn[clock set_var set_locals upd_locals]in*;lia.
- apply Bool.andb_true_iff in checked as[left right]. destruct(YaIb callee p1)as[a|]eqn:A,(YaIb callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-. destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p1 s)as[j J];rewrite J in W.
+injection E as<- <-;pose proof(IH _ _ left A s _ _ _ M L good J);injection W as<-;change(1+j<=1+(a+b)+rate*(clock s-clock u));lia.
+destruct(YaL YI p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ left A s _ _ _ M L ltac:(discriminate)J).
pose proof(IH _ _ right B u _ _ _(YQ _ _ _ _ L M)E good H).
injection W as<-;change(1+(j+h)<=1+(a+b)+rate*(clock s-clock t));pose proof(evaluate_clock _ _ _ _ L);pose proof(evaluate_clock _ _ _ _ E);nia.
- apply Bool.andb_true_iff in checked as[left right]. destruct(YaIb callee p1)as[a|]eqn:A,(YaIb callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-. destruct(eval s e)as[[[v]|fs|nm fs]|];try solve[injection W as<-;nia].
destruct(negb _);rewrite<-Ya7 in W;match type of E with evaluate(?q,_)=_=>destruct(YaL YI q s)as[j J];rewrite J in W;first[pose proof(IH _ _ left A s _ _ _ M E good J)|pose proof(IH _ _ right B s _ _ _ M E good J)]end;injection W as<-;nia.
- injection Q as<-. destruct(YaIb callee p)as[b|]eqn:P in checked;[|discriminate].
apply Bool.andb_true_iff in checked as[fits nested];apply N.leb_le in fits.
rewrite N.add_0_r;exact(YaId rate e p b(IH _ _ nested P)fits s r t k M original good full).
- unfold YhX in W. destruct(callee m)as[a|]eqn:A;destruct o as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(YaIb callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as<-.
all:destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;nia];unfold lookup_code in W,E;rewrite(proj1 M)in W,E;destruct(FLOOKUP Yh m)as[[ps[body ret]]|]eqn:L;[|injection W as<-;nia];destruct(andb _ _);[|injection W as<-;nia];destruct(clock s=?0);[injection W as<-;nia|];rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaL YI callee_body entry)as[j J];rewrite J in W;pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;pose proof(YQ _ _ _ _ R(M:mapped entry))as mid;pose proof(evaluate_clock _ _ _ _ R)as spent;cbn[clock set_locals set_clock dec_clock]in spent end.
all:destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;nia].
destruct(bool_decide(m0=tag));[destruct(FLOOKUP(eshapes s)m0)as[sh|];[destruct(bool_decide(shape_of v=sh) &&is_valid_value s Local var v)|]|];try solve[injection W as<-;nia].
match type of W with context[source_work _ h ?entry] =>destruct(YaL YI h entry)as[z H];rewrite H in W;pose proof(IH _ _ checked B entry _ _ _ mid E good H)end. injection W as<-;cbn[clock set_locals set_var]in*;nia.
- destruct(callee m0)as[a|]eqn:A,(YaIb callee p)as[b|]eqn:B;try discriminate Q.
injection Q as<-. unfold YhX in W.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;nia];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yh m0)as[[ps[body ret]]|]eqn:L;[|injection W as<-;nia].
destruct(andb _ _);[|injection W as<-;nia];destruct(clock s=?0);[injection W as<-;nia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaL YI callee_body entry)as[j J];rewrite J in W;pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;pose proof(YQ _ _ _ _ R(M:mapped entry))as mid;pose proof(evaluate_clock _ _ _ _ R)as spent;cbn[clock set_locals set_clock dec_clock]in spent end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;nia].
destruct(andb _ _);[|injection W as<-;nia].
match type of W with context[source_work _ p ?entry] =>destruct(YaL YI p entry)as[z H];rewrite H in W;destruct(evaluate(p,entry))as[end_r end_s]eqn:T;injection E as<- <-;pose proof(IH _ _ checked B entry _ _ _ mid T good H)end. injection W as<-;cbn[clock set_locals set_var upd_locals]in*;nia.
Qed.
Fixpoint YaIf(callee:mlstring->option N) (p:prog 64) :N:=match p with|Seq a b|If _ a b=>N.max(YaIf callee a) (YaIf callee b)
|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>YaIf callee b|While _ b=>match YaIb callee b with Some n=>N.max(YI p+n) (YaIf callee b)|None=>0 end|_=>0 end.
Definition YaIg callee p ticks:=let rate:=YaIf callee p in
if rate_checks rate callee p then option_map(fun base=>base+rate*ticks) (YaIb callee p)else None.
Theorem YaIh {F} callee p ticks n:
@Ydt F callee -> @YsY F p ticks ->YaIg callee p ticks=Some n ->
@Yci F YI p n.
Proof.
intros env budget;unfold YaIg;set(rate:=YaIf callee p).
destruct(rate_checks rate callee p)eqn:C;[|discriminate].
destruct(YaIb callee p)as[base|]eqn:B;[|discriminate].
intros[= <-]s r t k M E ok W.
pose proof(YaIe rate callee env p base C B s r t k M E ok W).
pose proof(budget s r t M E ok);nia.
Qed.
End Qa1L.
