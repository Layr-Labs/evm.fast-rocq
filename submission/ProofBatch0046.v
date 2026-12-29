From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0011 ProofBatch0008 ProofBatch0010 ProofBatch0006 ProofBatch0002 ProofBatch0001 ProofBatch0007 ProofBatch0005 ProofBatch0012 ProofBatch0037 ProofBatch0038 ProofBatch0045 ProofBatch0040 ProofBatch0039 ProofBatch0028 ProofBatch0014 ProofBatch0025 ProofBatch0024 ProofBatch0023 ProofBatch0022 ProofBatch0032 ProofBatch0013 ProofBatch0009 ProofBatch0018 ProofBatch0021 ProofBatch0036 ProofBatch0019 ProofBatch0035 ProofBatch0034 ProofBatch0026 ProofBatch0020 ProofBatch0043 ProofBatch0041 ProofBatch0044 ProofBatch0030 ProofBatch0029 ProofBatch0031 ProofBatch0033 ProofBatch0042 ProofBatch0017 ProofBatch0027.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src Require option.

Module QaMY.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaBQ QaMW QaMX QaC3 Qa0.
Lemma YcMe {F}(s t:state 64 F)ret:evaluate(YPT,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Put&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
exact(proj2(Ybj _ _ _ _ Put)).
Qed.
Import QrM QaC2.
Theorem YcMf {F}(s t:state 64 F)tab key value ret accept:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->eval s(Var Local(strlit "value"))=Some(Val value) ->
YcMa s tab key accept ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\exists nodes leaf,accept nodes leaf/\memory t(YbO nodes leaf(n2w 8))=value/\forall a,a<>YbO nodes leaf(n2w 8) ->memory t a=memory s a.
Proof.
intros M T K V(keys&stride&nodes&root&live&tag&Len&Str&Ks&Ns&Root&Tree&Top&Member)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w 20))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w 20))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w 20)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Member leaf Valid Path)as(NZ&Same&Protected).
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(YcMZ keys stride leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(K0:Ya st0(strlit "key")key)by(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
assert(Len0:Ya st0(strlit "klen")(n2w 20))by(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YcMd st0 last(YcMZ keys stride leaf)key 20 ret(YQ _ entry _ _ Call M)K0 Adr Len0(or_introl eq_refl)
ltac:(intro Diff;apply Same;exact(YbYt s st0 _ _ _ F0 Diff))End)as(fuel&w&fin&Update&Fr).
lazymatch type of Update with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,st0,lookup_end,before,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Np:Yan pre tab 40 nodes)by(change(Yan(Yl st0)tab 40 nodes);rewrite F0;exact Ns).
assert(Lp:Ya pre(strlit "leaf")leaf)by(change(Ya(set_var(strlit "eq")(ValWord w)st0)(strlit "leaf")leaf);apply Yat;[discriminate|exact L]).
assert(Vp:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre,st0,lookup_end,before;cbn[eval set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct(YcO _ _ _ _ _ _ Update)as(written&Put&Exit).
assert(Addr:eval pre Ybao=Some(ValWord(YbO nodes leaf(n2w 8)))).
{ unfold Ybao;cbn[eval extra.OPT_MMAP];rewrite(Ydg _ _ _ _ Tp(proj1 Np)(proj2 Np)),Lp;reflexivity. }
destruct(Yblo _ _ _ _ _ _ Addr Vp Put)as(_&Lane&Unchanged).
pose proof(YcMe pre fin ret Update)as GG.
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;destruct(_<=?_)in Exit;[injection Exit as _<-|discriminate Exit].
split;[change(globals(Yl last)=globals(Yl s));rewrite Fr;exact(eq_trans GG(f_equal(@globals 64 F)F0))|].
exists nodes,leaf;split;[exact Protected|split;[change(memory(Yl last)(YbO nodes leaf(n2w 8))=value);rewrite Fr;exact Lane|intros x Sep]];change(memory(Yl last)x=memory(Yl s)x);rewrite Fr.
exact(eq_trans(Unchanged x Sep)(f_equal(fun st=>memory st x)F0)).
Qed.

Theorem YcMg {F}(s t:state 64 F)tab key value ret:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
eval s(Var Local(strlit "value"))=Some(Val value) ->
YcMa s tab key(fun nodes leaf=>memory s(YbO nodes leaf(n2w 8))=value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\ forall a,memory t a=memory s a.
Proof.
intros M T K V Index Run.
destruct(YcMf s t tab key value ret _ M T K V Index Run)
as(G&nodes&leaf&Old&New&Other).
split;[exact G|intro a;destruct(classical_dec(a=YbO nodes leaf(n2w 8)))as[->|Apart];[exact(eq_trans New(eq_sym Old))|exact(Other a Apart)]].
Qed.
End QaMY.

Module QaMZ.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaBQ QaMW QaMX QaC3 Qa0 QaMY.


Theorem YcMh {F}(s t:state 64 F)tab key value ret accept:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->eval s(Var Local(strlit "value"))=Some(Val value) ->
YcMa s tab key accept ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\exists nodes leaf,accept nodes leaf/\forall a,a<>YbO nodes leaf(n2w 8) ->memory t a=memory s a.
Proof.
intros M T K V Index Run.
destruct(YcMf s t tab key value ret accept M T K V Index Run)
as(G&nodes&leaf&Member&_&Keep).
split;[exact G|exists nodes,leaf;exact(conj Member Keep)].
Qed.
End QaMZ.

Module QaMa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU Qac QQ Qku QOI QaO Q2P QaMW QaMZ Qej Qbi Qaw Qao.
Open Scope N_scope.
Local Abbreviation union:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Definition YcMi {F}(s:state 64 F)dst(P:footprint):=forall u key val,
reached union s setter u ->Ya u(strlit "t")dst ->Ya u(strlit "key")key ->Ya u(strlit "value")val ->
YcMa u dst key(fun nodes leaf=>forall a,P a ->a<>YbO nodes leaf(n2w 8)) \/
forall z rv,evaluate(setter,u)=(Some(panSem.Return rv),z) ->
exists W,Yij P W/\YvJ W(memory u)(memory z).

Theorem YcMj {F}(s t:state 64 F)dst rv(P:footprint):
mapped s ->Ya s(strlit "dst")dst ->YcMi s dst P ->
evaluate(union,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M D Setters Run a A.
set(J:=fun st:state 64 F=>holds(YiB a(memory s a))(memory st)).
refine(YbkN s J(proj1 M)_ t rv Run eq_refl).
intros u z value Hit Body Before.
destruct(YbkT s u dst(proj1 M)D Hit)as(caller&key&val&_&T&K&V&_).
assert(Mu:mapped u)by(split;[exact(YP _ _(proj1 M)_ _ Hit)|rewrite(YbD _ _ _ _ Hit);exact(proj2 M)]).
destruct(Setters u key val Hit T K V)as[Resident|Other].
- destruct(YcMh u z dst key(panSem.Word val)value _ Mu T K V Resident Body)as(_&nodes&leaf&Sep&Frame).
change(memory z a=memory s a);rewrite Frame by exact(Sep a A);exact Before.
- destruct(Other z value Body)as(W&Sep&Write).
apply(Y2Y(YiB a(memory s a))W(memory u)(memory z)Write);[|exact Before].
intros x Eq;change(x=a)in Eq;subst;apply Sep,A.
Qed.
End QaMa.

Module Qsx.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YcMk {F}(s t:state 64 F)l data n cap esz rv:
Ya s(strlit "l")l ->Ya s(strlit "esz")esz ->
Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word n ->Yj s l 16=panSem.Word cap ->
w2n n<w2n cap ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(data+n*esz)%w/\Yj t l 8=panSem.Word(n+n2w 1)%w/\
forall a,a<>(l+n2w 8)%w ->memory t a=memory s a.
Proof.
intros List Size Data N Cap Room Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YsZ s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YsZ one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")cap/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body eval]in SeqRun;rewrite Ne,Ce in SeqRun;cbn[ValWord word_cmp]in SeqRun;rewrite Low in SeqRun;cbn iota in SeqRun.
rewrite(evaluate_eqn panLang.Skip)in SeqRun;cbn[evaluate_body]in SeqRun.
destruct(YcO _ _ _ _ _ _ SeqRun)as(u&Put&End).
destruct(YbH _ _ _ _ _ _(Ybd entry _ l(n2w 8)Le) (Ybd entry _ n(n2w 1)Ne)Put)as(_&New&Other).
pose proof(proj1(Ybj _ _ _ _ Put))as Loc.
assert(Lu:Ya u(strlit "l")l/\Ya u(strlit "n")n/\Ya u(strlit "esz")esz)by(unfold Ya;rewrite Loc;auto).
destruct Lu as(Lu&Nu&Su).
assert(Du:Yj u l 0=panSem.Word data).
{ unfold Yj;rewrite Other;[exact Data|intro Eq;apply Ydn in Eq;try reflexivity;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u(Op Add[?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn[eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn[eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(YsZ u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as<- <-;repeat split;assumption.
Qed.
Import Qaw QaD Qay.
Theorem YcMl {F}(s t:state 64 F)ev log l data n cap rv:
code s=Yi ->Ya s(strlit "e")ev ->Ya s(strlit "log")log ->
Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->
Yj s l 8=panSem.Word n ->Yj s l 16=panSem.Word cap ->w2n n<w2n cap ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
forall a,a<>(l+n2w 8)%w ->a<>(data+n*n2w 8)%w ->memory t a=memory s a.
Proof.
intros C E Lg List Data Count Capacity Space Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&slot&z&last&Args&Look&Call&Body& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YsZ s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YcMk en z l data n cap(n2w 8)slot eq_refl eq_refl Data Count Capacity Space Call)as(-> &New&Keep)end.
destruct(YcO _ _ _ _ _ _ Body)as(u&Put&End);apply Ypb in End;subst last.
lazymatch type of Put with evaluate(_,?entry)=_=>assert(S:Ya entry(strlit "slot")(data+n*n2w 8)%w)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(L:Ya entry(strlit "log")log)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg)end.
destruct(YbH _ u(Var Local(strlit "slot")) (Var Local(strlit "log"))_ _ S L Put)as(_&_&Frame).
intros a H J;change(memory u a=memory s a);rewrite Frame by exact J;exact(Keep a H).
Qed.
Definition YLy {F}(s:state 64 F)(l:word 64):=
set_locals((FEMPTY|+ (strlit "l",ValWord l)) |+ (strlit "esz",ValWord(n2w 8)))(dec_clock s).
Definition YcMm {F}(s:state 64 F)l(P:word 64->Prop):=forall z rv,
evaluate(Yh guestFn_lst_push,YLy s l)=(Some(panSem.Return rv),z) ->
exists ptr,rv=ValWord ptr/\forall a,P a ->a<>ptr/\memory z a=memory s a.
Lemma YcMn {F}(s t:state 64 F)ev log l rv P:
code s=Yi ->Ya s(strlit "e")ev ->Ya s(strlit "log")log ->
Yj s ev 88=panSem.Word l ->YcMm s l P ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
forall a,P a ->memory t a=memory s a.
Proof.
intros C E Lg List Push Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&slot&z&last&Args&Look&Call&Body& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YsZ s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Push z slot Call)as(ptr& -> &Keep)end.
destruct(YcO _ _ _ _ _ _ Body)as(u&Put&End);apply Ypb in End;subst last.
lazymatch type of Put with evaluate(_,?entry)=_=>assert(S:Ya entry(strlit "slot")ptr)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(L:Ya entry(strlit "log")log)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg)end.
destruct(YbH _ u(Var Local(strlit "slot")) (Var Local(strlit "log"))_ _ S L Put)as(_&_&Frame).
intros a A;destruct(Keep a A)as(J&H);change(memory u a=memory s a);rewrite Frame by exact J;exact H.
Qed.
End Qsx.

Module QaMb.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qao QbD QQ Qab QU QY QaMa Q2P Qsx QaMU QhR.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union:=(Yh guestFn_htab_union_into).
Local Abbreviation append_log:=(Yh guestFn_log_append).




Lemma two_word_entry {F}(s:state 64 F)f x y body args b ls rt:x<>y ->
FLOOKUP Yi f=Some([(x,One);(y,One)],(body,One)) ->code s=Yi ->
QJ.entry_call s f args b ls rt ->b=body/\exists a v,
Ya(set_locals ls(dec_clock s))x a/\Ya(set_locals ls(dec_clock s))y v.
Proof.
intros Diff Fn C(vs&_&Look&_);unfold lookup_code in Look;rewrite C,Fn in Look.
destruct(_&&_)%bool eqn:Good;[|discriminate Look];injection Look as<- <- <-.
apply andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
repeat match goal with H:snd(_,One)=shape_of ?v|- _=>destruct(Ye9 v(eq_sym H))as(? & ->);clear H end.
split;[reflexivity|exists x1,x0];unfold Ya;cbn[locals set_locals];change(FLOOKUP((FEMPTY|+ (x,ValWord x1)) |+ (y,ValWord x0))x=Some(ValWord x1) /\ FLOOKUP((FEMPTY|+ (x,ValWord x1)) |+ (y,ValWord x0))y=Some(ValWord x0)).
rewrite !FLOOKUP_UPDATE;split;repeat destruct(decide _);congruence.
Qed.
End QaMb.

Module Qog.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import Qag QU QQ QY QhR Qc0 Qbn Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP.
Definition YcMo:prog 64:=match Yh guestFn_set_retdata with
|Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition clear_cell i(e:exp 64):=panLang.Store(Yfn(strlit "ev")i)e.
Example clear_return_shape:YcMo=
Seq(clear_cell 144(Var Global(strlit "evm_empty")))
(Seq(clear_cell 152(panLang.Const(n2w 0)))
(Seq(clear_cell 216(panLang.Const(n2w 0))) (panLang.Return(panLang.Const(n2w 0))))).
Proof. reflexivity. Qed.
Theorem Y6L {F}(s t:state 64 F)ev empty ret:
Ya s(strlit "n")(n2w 0) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros N Ev Empty Run.
lazymatch type of Run with evaluate(?prog,s)=_=>let code:=eval cbn[Yh guestFn_set_retdata body]in prog in change(evaluate(code,s)=(Some(panSem.Return ret),t))in Run end.
destruct(Y5f s t _ YcMo _ ret eq_refl Run)as(w&Test&Path).
rewrite(YbIP _ _ _ _ N Test)in Path.
change(evaluate(YcMo,s)=(Some(panSem.Return ret),t))in Path.
rewrite clear_return_shape in Path;unfold clear_cell in Path.
destruct(YcO _ _ _ _ _ _ Path)as(u&U&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(v&V&Last).
destruct(YcO _ _ _ _ _ _ Last)as(z&Z&End).
assert(T:t=empty_locals z)by(rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-;reflexivity).
subst t.
destruct(Ybj _ _ _ _ U)as(_&Gu).
destruct(Ybj _ _ _ _ V)as(_&Gv).
destruct(Ybj _ _ _ _ Z)as(_&Gz).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
assert(Ev':FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
destruct(YbH s u _(Var Global(strlit "evm_empty"))_ empty(Ydx _ _ _ 144 Ev)Empty U)as(_&_&A).
destruct(YbH u v _(panLang.Const(n2w 0))_(n2w 0) (Ydx _ _ _ 152 Eu)eq_refl V)as(_&_&B).
destruct(YbH v z _(panLang.Const(n2w 0))_(n2w 0) (Ydx _ _ _ 216 Ev')eq_refl Z)as(_&_&C).
split;[change(globals z=globals s);congruence|intros a Outside;change(memory z a=memory s a);rewrite C,B,A by(apply Outside;cbn;auto);reflexivity].
Qed.
Import extra.
Import alist.
Import QmG Qam.
Definition YEG:=discard "set_retdata"[Var Local(strlit "empty");panLang.Const(n2w 0)].
Theorem YcMp {F}(s t:state 64 F)ev empty:
code s=Yi ->Ya s(strlit "empty")empty ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(YEG,s)=(None,t) ->
globals t=globals s/\forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros Code Local Ev Empty E.
destruct(YaN YI YEG s)as(k&W).
destruct(YCu s t _ _ k E W)as(vs&p&ls&sh&rv&z&j&Args&L&Body&_& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Local in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L.
destruct(_&&_)%bool eqn:Valid in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(Y6L entry z ev empty rv)end;try assumption.
unfold Ya;cbn[set_locals locals];vm_compute;reflexivity.
Qed.
End Qog.

Module QTp.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu QI8 QpO QvX QyU Qog Qa0.
Lemma YcMq {F}(s t:state 64 F)ev empty:
code s=Yi ->eval s(YkV 128)=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(YoF,s)=(None,t) ->
globals t=globals s/\forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros C Len Ev Empty Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&out&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YkV 120;YkV 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Len in Args;destruct(eval s(YkV 120))as[ptr|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(Y6L entry z ev empty out)end;try assumption.
unfold Ya;cbn[set_locals locals];vm_compute;reflexivity.
Qed.
End QTp.

Module QaMc.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE Qwe Qkw QvX Qm0 Qpt Qrj QY QyU QUw.
Import asm.
Import Qxx Qy8 QU QaP QjK QCI.
Lemma YcMr {F} p q(s t:state 64 F)exn:
code s=Yi ->@YDu F q ->evaluate(Seq p q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")exn),t).
Proof.
intros C Safe E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:B;[exact E|exfalso;exact(Safe _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E)].
Qed.
End QaMc.

Module QaMd.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qce QCI QjB Qpe Qph Qbu QbX Qrg QJ Qay Qcx Qm0.
Lemma YcMs {F} root(start s t:state 64 F)key sh e q exn:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists val last,eval s e=Some val/\reached root start q(set_var key val s) /\
evaluate(q,set_var key val s)=(Some(Exception(strlit "EvmErr")exn),last).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:R;injection E as ->_;exists v,u;split;[reflexivity|split;[eapply reached_child;[exact At|apply dec_run;assumption]|exact R]].
Qed.
Lemma YcMt {F} vk k e q(s t:state 64 F)exn:
evaluate(Seq(Assign vk k e)q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists u,evaluate(Assign vk k e,s)=(None,u) /\evaluate(q,u)=(Some(Exception(strlit "EvmErr")exn),t) /\
(vk=Global ->locals u=locals s).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Assign vk k e,s))as[[r|]u]eqn:R.
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate R;congruence.
- exists u;split;[reflexivity|split;[exact E|intro G;subst vk]].
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate R;injection R as<-;reflexivity.
Qed.
Theorem YcMu {F}(s t:state 64 F)rec kind exn:
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yj s rec 16=panSem.Word kind ->kind<>n2w 2 ->
evaluate(finish_body,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists d z,reached finish_body s Yd4 d/\Ya d(strlit "kind")kind/\evaluate(Yd4,d)=(Some(Exception(strlit "EvmErr")exn),z).
Proof.
intros Cur Kind NC E;pose proof(reached_root finish_body s)as At.
Ltac open_field At E value read:=
let z:=fresh "last" in let Site:=fresh "site" in let T:=fresh "tail" in
destruct(YcMs _ _ _ _ _ _ _ _ _ At E)as(value&z&read&Site&T);clear E At;rename T into E;rename Site into At.
open_field At E r R;change(FLOOKUP(globals s)(strlit "cur_cont")=Some r)in R;rewrite Cur in R;injection R as<-.
open_field At E child C;open_field At E parent P;open_field At E k K.
lazymatch type of K with eval ?st _=Some _=>assert(Re:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YEn st rec 16 kind k Re Kind K)as ->end.
do 7(let x:=fresh "field" in let B:=fresh "read" in open_field At E x B).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
assert(Ke:Ya entry(strlit "kind")kind)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Skip:evaluate(Ycr,entry)=(None,entry)).
{ assert(G:eval entry(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ke;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
rewrite evaluate_eqn;cbn[evaluate_body Ycr drop_declarations Yh guestFn_finish_child body];rewrite G;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of E with evaluate(Seq ?first ?q,entry)=_=>change first with Ycr in E;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run Ycr q _ _ Skip))as A1 end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E.
destruct(YcMt _ _ _ _ _ _ _ E)as(u&Ev&Tail&Lu).
pose proof(reached_child _ _ _ _ _ _ A1(seq_right_run _ _ _ _ Ev))as A2.
destruct(YcMt _ _ _ _ _ _ _ Tail)as(d&Prev&Dispatch&Ld).
lazymatch type of Dispatch with evaluate(_,d)=(_,?z)=>exists d,z end;split;[exact(reached_child _ _ _ _ _ _ A2(seq_right_run _ _ _ _ Prev))|split;[unfold Ya;rewrite(Ld eq_refl),(Lu eq_refl);exact Ke|exact Dispatch]].
Qed.
End QaMd.

Module QWN.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QbY.
Import lemmas.
Import QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj Qgl Qa1 Qxx Qa7 Qbi QwW QaMc QaMd.
Definition YXD n:exp 64:=panLang.RStruct[panLang.Const(n2w n);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
End QWN.

Module QX3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qap QaP Qda Qa5v Q0P QTe QQ QbK Qdo Qaw QaD QY QN Qbx.
Open Scope N_scope.
Fixpoint pointer_suffix n(p:prog 64):prog 64:=match n with O=>p|S k=>match p with
|Seq _ b|DecCall _ _ _ _ b=>pointer_suffix k b|_=>Skip end end.
Fixpoint pointer_bindings n(p:prog 64):bool:=match n with O=>true|S k=>match p with
|Seq a b=>YaMb a&&framed(strlit "e")a&&framed(strlit "msg")a&&pointer_bindings k b
|DecCall name _ _ _ b=>negb(bool_decide(strlit "e"=name)) &&negb(bool_decide(strlit "msg"=name)) &&pointer_bindings k b
|_=>false end end.
Definition YcMv {F} p:=forall(s t:state 64 F)child msg ret,mapped s ->
Yd7(w2n child)(globals s) ->Ya s(strlit "e")child ->Ya s(strlit "msg")msg ->
w2n child+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Yj t child 112=panSem.Word msg.
Local Opaque evaluate Yi YbPb.
Lemma YcMw {F} n p:pointer_bindings n p=true ->arena_check YbPb p=true ->
@YcMv F(pointer_suffix n p) ->@YcMv F p.
Proof.
revert p;induction n as[|n IH];intros p B A Tail;[exact Tail|];destruct p;try discriminate B.
- cbn[pointer_bindings]in B;repeat rewrite andb_true_iff in B;destruct B as(((Exit&E) &Msg) &Next).
cbn[arena_check]in A;apply andb_true_iff in A as(L&R).
intros st t child m ret M Ord Base Arg Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]u]eqn:First;[injection Run as -> ->;exfalso;exact(Ymh p1 Exit _ _ _ First)|].
apply(IH p2 Next R Tail u t child m ret(YQ _ _ _ _ First M));try assumption.
+exact(YpB _(YbPY _)_(YbPc _)_ L _ _ _ M Ord First Logic.I).
+unfold Ya;rewrite(Ybk _ _ E _ _ _ First Logic.I);exact Base.
+unfold Ya;rewrite(Ybk _ _ Msg _ _ _ First Logic.I);exact Arg.
- cbn[pointer_bindings]in B;repeat rewrite andb_true_iff in B;destruct B as((E&Msg) &Next).
cbn[arena_check]in A;apply andb_true_iff in A as(L&R).
intros st t child mval ret M Ord Base Arg Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&_&Look&Call&Rest& ->).
rewrite(proj1 M)in Look.
lazymatch type of Rest with evaluate(_,?en)=_=>apply(IH p Next R Tail en last child mval ret(YQ _ _ _ _ Call M));try assumption end.
+exact(YbPc _ _ L _ _ _ _ Look(dec_clock st)z val M Ord Call).
+unfold Ya;cbn[set_var set_locals locals];rewrite(Y1X _ _ _ _ E);exact Base.
+unfold Ya;cbn[set_var set_locals locals];rewrite(Y1X _ _ _ _ Msg);exact Arg.
Qed.
Theorem YcMx {F}:@YcMv F YaMc.
Proof.
apply(YcMw 15 YaMc eq_refl constructor_order_checked).
change(@YcMv F after_bitmap);intros s t child msg ret M(fp&sp&Fp&Sp&Ord)E Msg Room Run.
exact(YawQ s t fp child msg ret M(ex_intro _ sp(conj Fp(conj Sp Ord)))E Msg Room Run).
Qed.
End QX3.

Module QQk.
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
Import QN QT QU QOF Qnu Qa6 QaK QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcMy:=match Yavx with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YcMz {F}(s:state 64 F)l data cap:
Ya s(strlit "l")l ->Ya s(strlit "p")data ->Ya s(strlit "cap")cap ->
store_trace s l(ValWord l) [(0,data);(8,n2w 0);(16,cap)]YcMy.
Proof.
unfold Ya;intros Hl Hp Hcap;cbv[YcMy Yavx Yh guestFn_lst_new_scratch body store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.
Theorem YcN0 {F}(s t:state 64 F)fp sp rv:
code s=Yi ->Ya s(strlit "esz")(n2w 8) ->Ya s(strlit "cap")(n2w 4) ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->evaluate(Yh guestFn_lst_new_scratch,s)=(Some(panSem.Return rv),t) ->
exists l data,rv=ValWord l/\w2n fp<=w2n data/\w2n data+32<=w2n l/\w2n l+24<=w2n sp/\
FLOOKUP(globals t)YAf=Some(ValWord fp) /\FLOOKUP(globals t)scratch_key=Some(ValWord data) /\
Yj t l 0=panSem.Word data/\Yj t l 8=panSem.Word(n2w 0) /\Yj t l 16=panSem.Word(n2w 4).
Proof.
intros Code Size Cap Fp Sp Ord Run.
destruct(Yav6(strlit "l")(Const(n2w 24))Yavx s t fp sp rv Code Fp Sp Ord eq_refl Run)
as(u&fin&l&bytes& [= <-] &L&M&Cu&Gu&Low&End&Mt&Gt&Tail).
assert(Fu:FLOOKUP(globals u)YAf=Some(ValWord fp))by(rewrite Gu,FLOOKUP_UPDATE;exact Fp).
assert(Su:FLOOKUP(globals u)scratch_key=Some(ValWord l))by(rewrite Gu,FLOOKUP_UPDATE;reflexivity).
set(mul:=Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")]:exp 64).
destruct(Yav6(strlit "p")mul YcMy u fin fp l rv Cu Fu Su Low eq_refl Tail)
as(v&z&data&sz&S&Lv&Mv&Cv&Gv&Floor&Fit&Mz&Gfin&Stores).
assert(Bytes:eval u mul=Some(ValWord(n2w 32))).
{ unfold mul;cbn[eval extra.OPT_MMAP];rewrite L,!FLOOKUP_UPDATE,Size,Cap;reflexivity. }
rewrite Bytes in S;injection S as<-.
assert(B:Ya v(strlit "l")l/\Ya v(strlit "p")data/\Ya v(strlit "cap")(n2w 4)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,L,!FLOOKUP_UPDATE;auto. }
destruct B as(Vl&Vd&Vc).
destruct(YaAU v v z _ _ _ _ rv eq_refl(YcMz v l data _ Vl Vd Vc)Stores)as(-> &Gz&Mem).
exists l,data;split;[reflexivity|split;[exact Floor|split;[exact Fit|split;[exact End|]]]].
rewrite Gt,Gfin,Gz,Gv,!FLOOKUP_UPDATE;split;[exact Fu|split;[reflexivity|]].
unfold Yj;rewrite Mt,Mz;repeat split; (rewrite Mem,YTz;[reflexivity|vm_compute;reflexivity|repeat constructor]).
Qed.
End QQk.

Module Q2W.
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
Import QT QN QU Qaw QaZ Qnu Q0P QOF QQ Qdd Qag QcD QdY Qqg Qak Qap QaK QiS QFo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QTe.
Definition YcN1 {F} (limit:N) (p:prog 64):=forall(s t:state 64 F)fp floor e a ret,
mapped s ->scratch_below s fp floor ->Ya s(strlit "e")e ->w2n e+280<=dimword 64 ->
w2n floor<=w2n a<w2n e+limit ->evaluate(p,s)=(Some(panSem.Return ret),t) ->scratch_below t fp floor/\ memory t a=memory s a.
Lemma YcN2 {F limit} off rhs p:limit<=w2n off<280 -> @YcN1 F limit p ->
@YcN1 F limit(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Safe s t fp floor e a ret M A E Room Band Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Tail).
destruct(Ybj _ _ _ _ Put)as(L&G).
assert(Au:scratch_below u fp floor)by(unfold scratch_below;rewrite G;exact A).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite L;exact E).
destruct(Safe u t fp floor e a ret(YQ _ _ _ _ Put M)Au Eu Room Band Tail)as(At&Eq).
split;[exact At|rewrite Eq].
apply(YrW s u(QU.increment(strlit "e")off)rhs(e+off)%w(w2n e+limit)M(Ybd _ _ _ _ E));[unfold word_add;rewrite w2n_n2w,N.mod_small;lia|exact Put|lia].
Qed.
Lemma YcN3 {F limit} : @YcN1 F limit(panLang.Return(Var Local(strlit "e"))).
Proof. intros s t fp floor e a ret M A E Room Band Run;apply YK1 in Run;subst t;split;[exact A|reflexivity]. Qed.
Lemma YcN4 {F limit} k f args tail:k<>strlit "e" -> @Yaw6 F f args -> @YcN1 F limit tail ->
@YcN1 F limit(DecCall k One f args tail).
Proof.
intros Diff Call Safe s t fp floor e a ret M A E Room Band Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Tail& ->).
destruct(Call s u vs pc ls sh fp floor a v M A(proj1 Band)V L B)as(Au&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
assert(Eu:Ya entry(strlit "e")e)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact E).
destruct(Safe entry last fp floor e a ret(YQ _ _ _ _ B M)Au Eu Room Band Tail)as(At&Eq).
split;[exact At|exact(eq_trans Eq Mem)].
Qed.
Lemma YcN5 {F limit} k args tail:k<>strlit "e" -> @YcN1 F limit tail ->
@YcN1 F limit(Seq(Call(Some(Some(Local,k),None)) (strlit "htab_count")args)tail).
Proof.
intros Diff Safe s t fp floor e a ret M A E Room Band Run.
set(p:=Call(Some(Some(Local,k),None)) (strlit "htab_count")args:prog 64)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[ex|]u]eqn:Call.
{ injection Run as -> ->;exfalso;exact(Ymh p eq_refl _ _ _ Call). }
assert(Eq:Yy u=Yy s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
destruct(extra.OPT_MMAP _ _)as[vs|]in Call;try discriminate Call;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L in Call;try discriminate Call.
destruct(clock s=?0)in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct(evaluate(b,_))as[[res|]z]eqn:Body in Call;[destruct res|];try discriminate Call.
destruct(negb _)in Call;try discriminate Call;destruct(is_valid_value _ _ _ _)in Call;try discriminate Call;injection Call as<-.
rewrite(proj1 M)in L;exact(YaEx _ _(@Yg5 F)_ YawA _ _ _ _ L _ _ _(proj1 M:code(set_locals ls(dec_clock s))=Yi)Body). }
pose proof(f_equal snd Eq)as G;change(globals u=globals s)in G.
assert(Au:scratch_below u fp floor)by(unfold scratch_below;rewrite G;exact A).
pose proof(Ya5S(strlit "e")k(strlit "htab_count")args ltac:(congruence)s e E)as Keep;unfold Q2U.acts in Keep;fold p in Keep;rewrite Call in Keep.
destruct(Safe u t fp floor e a ret(YQ _ _ _ _ Call M)Au Keep Room Band Run)as(At&Last).
split;[exact At|exact(eq_trans Last(f_equal(fun d=>fst d a)Eq))].
Qed.

Definition YcN6:=match after_bitmap with DecCall _ _ _ _(Seq _ p)=>p|_=>panLang.Skip end.
Theorem YcN7 {F}:@YcN1 F 96 YcN6.
Proof.
do 2(apply YcN2;[split;vm_compute;congruence|]).
apply(YcN4(strlit "del")_ _ _ ltac:(discriminate) (@Yaw9 F)).
do 3(apply YcN2;[split;vm_compute;congruence|]).
apply(YcN4(strlit "acc_n")_ _ _ ltac:(discriminate) (@YawB F _)).
apply YcN2;[split;vm_compute;congruence|].
apply YcN5;[discriminate|].
do 4(apply YcN2;[split;vm_compute;congruence|]).
apply YcN3.
Qed.
End Q2W.

Module QTJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0P Qaw QTe QQk Q2W QaG QaK Qnu Qak QQ Qa6 Qap QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcN8 {F}(s:state 64 F)(e:word 64):=exists l data,
(exists fp,scratch_below s fp data) /\w2n data+32<=w2n l/\w2n l+24<=w2n e/\Yj s e 88=panSem.Word l/\Yj s l 0=panSem.Word data/\
Yj s l 8=panSem.Word(n2w 0) /\Yj s l 16=panSem.Word(n2w 4).
Theorem YcN9 {F}(s t:state 64 F)fp e rv:
mapped s ->scratch_below s fp e ->Ya s(strlit "e")e ->w2n e+280<=dimword 64 ->
evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->YcN8 t e.
Proof.
intros M(sp&Fp&Sp&Ord&Ceiling)Ev Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&ret&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YcN0 en z fp sp ret(proj1 M)eq_refl eq_refl Fp Sp Ord Call)
as(l&data& -> &Floor&Buf&Header&Fz&Sz&D&N&Cap)end.
destruct(YcO _ _ _ _ _ _ Body)as(u&Store&Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:Ya entry(strlit "e")e/\Ya entry(strlit "logs")l)by
(unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base&Logs).
destruct(YbH entry u _(Var Local(strlit "logs"))_ _(Ybd entry _ e(n2w 88)Base)Logs Store)as(_&Pub&Other).
destruct(Ybj _ _ _ _ Store)as(Loc&Gl).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor(N.le_refl _))))).
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Store(YQ _ _ _ _ Call M))).
assert(Fr:forall a,w2n data<=w2n a<w2n e+96 ->memory last a=memory u a).
{ intros a Range;exact(proj2(YcN7 u last fp data e a rv Mu Au Eu Room Range Tail)). }
assert(Fields:forall i,i<=16 ->Yj last l i=Yj z l i).
{ intros i I;unfold Yj;rewrite Fr.
- apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- rewrite Yq by lia;lia. }
exists l,data;split.
- exists fp;exact(proj1(YcN7 u last fp data e(e+n2w 88)%w rv Mu Au Eu Room ltac:(rewrite Yq by lia;lia)Tail)).
- split;[exact Buf|split;[lia|]].
change(Yj last e 88=panSem.Word l/\Yj last l 0=panSem.Word data/\
Yj last l 8=panSem.Word(n2w 0) /\Yj last l 16=panSem.Word(n2w 4)).
split;[unfold Yj;rewrite Fr;[exact Pub|rewrite Yq by lia;lia]|].
rewrite !Fields by lia;auto.
Qed.
End QTJ.

Module QYn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qap QaP Qda Qa5v Q0P QTe QQ QbK Qdo Qaw QaD QY QN Qbx.
Open Scope N_scope.
Import QX3 Qac QTJ.
Section ConstructorPost.
Context {F:Type} (observe:state 64 F->word 64->Prop).
Definition YcNA p:=forall(s t:state 64 F)child msg ret,mapped s ->
Yd7(w2n child)(globals s) ->Ya s(strlit "e")child ->Ya s(strlit "msg")msg ->
w2n child+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->observe(Yl t)child.
Local Opaque evaluate Yi YbPb.
Lemma YcNB n p:pointer_bindings n p=true ->arena_check YbPb p=true ->
YcNA(pointer_suffix n p) ->YcNA p.
Proof.
revert p;induction n as[|n IH];intros p B A Tail;[exact Tail|];destruct p;try discriminate B.
- cbn[pointer_bindings]in B;repeat rewrite andb_true_iff in B;destruct B as(((Exit&E) &Msg) &Next).
cbn[arena_check]in A;apply andb_true_iff in A as(L&R).
intros st t child m ret M Ord Base Arg Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]u]eqn:First;[injection Run as -> ->;exfalso;exact(Ymh p1 Exit _ _ _ First)|].
apply(IH p2 Next R Tail u t child m ret(YQ _ _ _ _ First M));try assumption.
+exact(YpB _(YbPY _)_(YbPc _)_ L _ _ _ M Ord First Logic.I).
+unfold Ya;rewrite(Ybk _ _ E _ _ _ First Logic.I);exact Base.
+unfold Ya;rewrite(Ybk _ _ Msg _ _ _ First Logic.I);exact Arg.
- cbn[pointer_bindings]in B;repeat rewrite andb_true_iff in B;destruct B as((E&Msg) &Next).
cbn[arena_check]in A;apply andb_true_iff in A as(L&R).
intros st t child mval ret M Ord Base Arg Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&_&Look&Call&Rest& ->).
rewrite(proj1 M)in Look.
lazymatch type of Rest with evaluate(_,?en)=_=>apply(IH p Next R Tail en last child mval ret(YQ _ _ _ _ Call M));try assumption end.
+exact(YbPc _ _ L _ _ _ _ Look(dec_clock st)z val M Ord Call).
+unfold Ya;cbn[set_var set_locals locals];rewrite(Y1X _ _ _ _ E);exact Base.
+unfold Ya;cbn[set_var set_locals locals];rewrite(Y1X _ _ _ _ Msg);exact Arg.
Qed.
End ConstructorPost.
Import QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ QX0 Qk4 QQ Qnu QQt QFo QbZ Qgp Qda QbF QX3 QbK Qaw QaD.
Theorem YcNC {F} (observe:state 64 F->word 64->Prop) (s t:state 64 F)msg ret:YcNA observe after_bitmap ->mapped s ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\Yd7(w2n child) (globals t) /\ YdS child/\observe(Yl t)child.
Proof.
intros Post Map Msg Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&m&u&last&_&_&Mark&Next& ->).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Mark Map).
destruct(Ya8 _ _ _ _ _ _ _ _ Next)as(vs' &pc' &ls' &rt' &m' &v&last' &_&_&Mark' &Next' & ->).
assert(Mv:mapped v)by exact(YQ _ _ _ _ Mark' Mu).
destruct(Ya8 _ _ _ _ _ _ _ _ Next')as(args&b&locals' &sh&child&z&last'' &Args&Look&Alloc&Rest& ->).
injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code v)in Look;rewrite(proj1 Mv),YzF in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(YQ _ _ _ _ Alloc Mv)as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a)in Alloc end.
destruct(YyT(n2w 280)alloc_entry _ _(proj1 Mv)eq_refl Alloc)as(p&low&_&Fl&Above&_& -> &_&G).
set(child:=Yp4(n2w 280)p)in*.
assert(Order:Yd7(w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a)in Rest end.
assert(Base:Ya en(strlit "e")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg. }
assert(Cells:YdS child).
{ apply YkJ.
+exact(YbPX _ _ _(proj1 constructor_required_stores)en last'' child ret Mz Base Rest).
+exact(YbPX _ _ _(proj2 constructor_required_stores)en last'' child ret Mz Base Rest). }
exists child;split.
- eapply(YYc _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(YbPd(w2n child)en last'' _ Mz Order Rest Logic.I)|split;[exact Cells|]].
exact(YcNB observe 15 YaMc eq_refl constructor_order_checked Post en last'' child msg ret Mz Order Base K(proj1 Cells)Rest).
Qed.
Theorem YcND {F}(s t:state 64 F)msg ret:
mapped s ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\Yd7(w2n child)(globals t) /\YdS child/\YcN8 t child.
Proof.
apply(YcNC YcN8).
intros en z child m rv M(fp&sp&Fp&Sp&Ord)Base _ Room Run.
exact(YcN9 en z fp child rv M(ex_intro _ sp(conj Fp(conj Sp Ord)))Base Room Run).
Qed.
End QYn.

Module Q1G.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ QX0 Qk4 QQ Qnu QQt QFo Qgp Qdt.
Theorem YcNE {F} (s t:state 64 F)floor child parent kind msg ret:
code s=Yi ->child_arena s floor ->Yqb s ->
Ya s(strlit "parent")parent ->Ya s(strlit "child")child ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(YaMh,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n floor) /\
(forall a,w2n floor<=w2n a ->memory t a=memory s a).
Proof.
intros C(fp&sp&Fp&Sp&Order&Below)Prev P Ch K M E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rec&u&z&Args&L&Alloc&Tail& ->).
injection Args as<-.
unfold lookup_code in L;rewrite C,YzF in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YyT(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&lo&Hi&Low&_&Room& -> &Mem&Gl).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in Hi;rewrite Sp in Hi;injection Hi as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord lo))in Low;rewrite Fp in Low;injection Low as<-.
specialize(Room Order);set(rec:=Yp4(n2w 104)sp)in*.
change(w2n rec+104<=w2n sp)in Room.
assert(Al:aligned 3 rec=true)by(unfold rec,Yp4;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(R:Ya v(strlit "rec")rec)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&rv&w&Args&L&Zero&Finish).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
destruct(Y4L v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl(eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Zero)as(Gw&Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set(entry:=st)in Finish end.
destruct Prev as(prev&Prev).
assert(Now:FLOOKUP(globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change(FLOOKUP(globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct(Yawh entry z rec parent prev child kind msg ret)as(_&_&Cur&_&Other);try exact Now;try exact Finish;
try solve[unfold entry,v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity].
split;[exists rec;split;[exact Cur|lia]|intros a Above].
change(memory z a=memory s a);rewrite Other.
- change(memory w a=memory s a);rewrite Clean by(right;lia);exact(f_equal(fun m=>m a)Mem).
- intros off Off Eq;subst a;assert(off<=40)by(cbn in Off;intuition lia).
rewrite Yq in Above by(pose proof(w2n_lt sp);lia);lia.
Qed.
End Q1G.

Module QLE.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ QX0 Qk4 QQ Qnu QQt QFo QbZ Qgp Qda QbF QX3 QbK Qaw QaD QYn Q1G Qnc QTJ QTe.
Theorem YcNF {F} (s t:state 64 F)parent kind msg ret:
mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ YdS child/\
YcN8 t child/\
(forall header buffer,Yj t child 88=panSem.Word header ->Yj t header 0=panSem.Word buffer ->
w2n rec+104<=w2n buffer).
Proof.
intros Map Ev Cont K Msg E.
destruct(Ybpd s t ret(proj1 Map)E)as(_&saved&CurSaved&EndOrder).
destruct(YaXd s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YcND entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&l&data& (fp&sp&Fp&Sp&Ord) &Buf&Head&Pub&D&N&Cap).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYc _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n data) /\ (forall a,w2n data<=w2n a ->memory z a=memory u a)).
{ apply(YcNE v z data child parent kind msg ret Cv(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Ord)))) (YaXb _ _ _ _(Cont:Yqb entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as((ptr&Cur&Gap) &Keep).
change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord saved))in CurSaved.
rewrite Cur in CurSaved;injection CurSaved as<-.
exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|split;[lia|split;[exact Cells|]]]]].
assert(Fields:Yj z child 88=panSem.Word l/\ Yj z l 0=panSem.Word data/\
Yj z l 8=panSem.Word(n2w 0) /\ Yj z l 16=panSem.Word(n2w 4)).
{ pose proof(proj1 Cells)as Room;unfold Yj in*.
rewrite !Keep by(rewrite Yq by lia;lia);auto. }
split.
- exists l,data;split.
+destruct EndOrder as(lo&cursor&L&S&O).
exists lo,cursor;split;[exact L|split;[exact S|lia]].
+exact(conj Buf(conj Head Fields)).
- change(forall header buffer,Yj z child 88=panSem.Word header ->
Yj z header 0=panSem.Word buffer ->w2n ptr+104<=w2n buffer).
destruct Fields as(H&B&_);intros header buffer PubHeader PubBuffer.
rewrite H in PubHeader;injection PubHeader as<-.
rewrite B in PubBuffer;injection PubBuffer as<-;exact Gap.
Qed.

Theorem YcNG {F} (s t:state 64 F)parent kind msg ret:
mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\
YdS child/\YcN8 t child.
Proof.
intros M Parent Cont Kind Msg Run.
destruct(YcNF s t parent kind msg ret M Parent Cont Kind Msg Run)
as(child&rec&Value&Active&Current&Gap&Cells&Logs&_).
exists child,rec;exact(conj Value(conj Active(conj Current(conj Gap(conj Cells Logs))))).
Qed.
End QLE.

Module QaMe.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QcP QDY QnV QjH Q0s QMH QaG QcZ QhR QbZ QLE QaO QTJ QbF QbI Q2P.
Definition YcNH(child:word 64)(field:N)(handle:word 64)(count:N):heap_assertion:=
YbBn(YiB(child+n2w field)%w(panSem.Word handle))
(YiB(handle+n2w count)%w(panSem.Word(n2w 0))).
End QaMe.

Module QaMf.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY.

Import Qc0 Qba Qgn QaG Qa9Z Qa9b QJ Qaa Qap QZ Qdt QaO QaMe QLD.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->YAM parent a.
Proof. intros P Low i[<-|[<-|[<-|[<-|[]]]]]Eq;subst a;rewrite Yq in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->
w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->
Yij(cells(YcNH child field handle count))(fun a=>~YAM parent a).
Proof.
intros Fd H Kid P a[A|A]Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite Yq by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite Yq by lia;lia.
Qed.
End QaMf.

Module Qy3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QQ Qab QaMT Qcx QBk Qbn Qjv Qd9 Qap QhR QY QU Q2P QaMU QaMb.
Open Scope N_scope.
Import QvX QdL QpO QTp QWN QwW Qba Qa0 QyU Qaw Qaa Qa1 QaMf Qm0 QaMe QaO QLD Qc0 QbZ Qak QU QaP Qce Qah QbI QbF.
Definition YcNI {F}(s:state 64 F)parent prev tail:=
exists base sp cap,Yj s parent 8=panSem.Word base/\Yj s parent 16=panSem.Word sp/\
Yj s parent 232=panSem.Word cap/\YbTz parent prev tail base(w2n cap) /\
w2n base+32*w2n cap<=w2n parent/\(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base).



Definition Yiq {F}(s:state 64 F)parent:=
Ybi s parent 16<Ybi s parent 232/\Ybi s parent 232<=1024.
End Qy3.

Module QuA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QQ Qab QaMT Qcx QBk Qbn Qjv Qd9 Qap QhR QY QU Q2P QaMU QaMb.
Open Scope N_scope.
Import QvX QdL QpO QTp QWN QwW Qba Qa0 QyU Qaw Qaa Qa1 QaMf Qm0 QaMe QaO QLD Qc0 QbZ Qak QU QaP Qce Qah QbI QbF Qy3 Qbz QaJs.
Definition YcNJ(m:QMS.YDc)parent prev tail:=
let base:=Yaa m parent 8 in let height:=w2n(Yaa m parent 16)in
let cap:=w2n(Yaa m parent 232)in let stop:=w2n base+32*cap in
YcBf parent prev tail base cap&&(height<?cap)&&(cap<=?1024)&&(stop<=?w2n parent) &&
((stop<=?w2n prev)||(w2n prev+104<=?w2n base)).
Lemma YcNK {F}(s:state 64 F)parent prev tail:
YcNJ(memory s)parent prev tail=true<->YcNI s parent prev tail/\Yiq s parent.
Proof.
unfold YcNJ;rewrite !Bool.andb_true_iff,Bool.orb_true_iff,!N.leb_le,N.ltb_lt,YcBg.
set(m:=memory s);set(base:=Yaa m parent 8);set(sp:=Yaa m parent 16);set(cap:=Yaa m parent 232).
assert(B:Yj s parent 8=panSem.Word base)by apply loaded_word.
assert(H:Yj s parent 16=panSem.Word sp)by apply loaded_word.
assert(C:Yj s parent 232=panSem.Word cap)by apply loaded_word.
unfold Yiq,Ybi;rewrite H,C;cbn.
split.
- intros((((Bank&Room) &Limit) &Below) &Side);split;[exists base,sp,cap;auto 8|auto].
- intros((ptr&h&c&Ptr&Height&Capacity&Bank&Below&Side) &Room&Limit).
rewrite B in Ptr;injection Ptr as<-;rewrite H in Height;injection Height as<-;rewrite C in Capacity;injection Capacity as<-;auto 8.
Qed.
End QuA.

Module Qkl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import Qag QU QQ QY QhR Qc0 Qbn Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7.
Definition Ybn:=Yh guestFn_generic_call.
Example begin_generic_shape:Ybn=
Dec(strlit "empty")One(Var Global(strlit "evm_empty"))
(Seq YEG(Dec(strlit "msg")One(Yba(strlit "ev")112)YaoX)).
Proof. reflexivity. Qed.
End Qkl.

Module Q4T.
Import Base Classical.
Import words.
Import panSem.
Import QY.
Open Scope N_scope.
Definition YcNL(m:word 64 ->word_lab 64)(p:word 64)i:=theWord(m(p+n2w i)%w).
Lemma YcNM {F}(s:state 64 F)p i:Yj s p i=panSem.Word(YcNL(memory s)p i).
Proof. unfold Yj,YcNL;destruct(memory s(p+n2w i)%w);reflexivity. Qed.
End Q4T.

Module QaMg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQZ QQH Qqn QT QN QQ Qap QY QwW QeV QaMS Qf5 QhP Qbc QaG QaZ Qak Qaw QeJ QhR Qba Q4T Qam Qbn Qd9 Qc0 QhY Qa6 QU QJ Qbz Qy3 QuA.
Open Scope N_scope.
Lemma YcNN {F}(s t:state 64 F)key f args ev cost:
YrE f=Some cost ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YxA s t key f args ->forall off,off=8 \/off=232 ->Yj t ev off=Yj s ev off.
Proof.
intros Check M Fm Ev(vs&b&ls&sh&rv&z&Args&Look&Run& ->)off Field.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fm as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold YrE in Check;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*;destruct(Yj en ev 16)as[sp]eqn:S.
assert(R:eval en(Ygk 16)=Some(ValWord sp))by(apply(YeI en ev 16 sp Ev);[apply(Ycf en ev 16 M Fm);lia|exact S]).
destruct(YEq en z ev sp rv Ev R Run)as(_&_&Other).
change(memory z(ev+n2w off)%w=memory en(ev+n2w off)%w).
apply(Other(ev+n2w off)%w);intro Eq;apply(f_equal w2n)in Eq;rewrite !QZ.Yq in Eq by lia;lia.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YwW(set_locals ls(dec_clock s))z ev rv(proj1 M)Ev ltac:(lia)Run)as(_&Mem).
change(memory z(ev+n2w off)%w=memory s(ev+n2w off)%w).
apply(Mem(ev+n2w off)%w);left;destruct Field as[->| ->];rewrite YvQ by lia;lia.
Qed.
Theorem YcNO {F} fuel p root(start s t:state 64 F)ev prev older ret tail n:
scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YcMF s ev ->YcNI s ev prev older ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
memory t=memory last/\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\YcMF u ev/\YcNI u ev prev older/\Ybi u ev 16+n=Ybi s ev 16/\Ybi u ev 232=Ybi s ev 232.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Stack Bank Site E.
Ltac unchanged_bank_scan S st last:=injection S as<- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[assumption|split;lia]]]]]].
- unchanged_bank_scan Scan s t.
- destruct p;try solve[unchanged_bank_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scan_message_operands]in Scan;destruct(YrE f)as[cost|]eqn:Price;[|unchanged_bank_scan Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:YxA s mid key f es)by(exists vs,b,ls,rt,val,z;auto)end.
destruct(YcMJ s mid _ f _ ev cost Price M Fm Ev Stack Bind)as(Em&Valid&H&Cap).
assert(Mid:mapped mid)by exact(YQ _ _ _ _ Call M).
assert(Bm:YcNI mid ev prev older).
{ destruct Bank as(base&sp&cap&B&_&C&Geo).
exists base,(YcNL(memory mid)ev 16),cap;split;[|split;[apply YcNM|split;[|exact Geo]]].
all:rewrite(YcNN s mid _ f _ ev cost Price M Fm Ev Bind)by auto;assumption. }
destruct(IH rest mid last q consumed Next Mid Fm Em Valid Bm At Body)as(u&finish&Path&R&Mem&Eu&Vu&Bu&Count&Same).
exists u,finish;split;[exact Path|split;[exact R|split;[rewrite End;exact Mem|split;[exact Eu|split;[exact Vu|split;[exact Bu|split;lia]]]]]].
Qed.
End QaMg.

Module QaMh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQH Qk5 Qaf QaN Qbr QbU Qah Qce QfI Qag QN QT QJ Qf5 Qbu Qgs QZ Qap QaZ QY QuA Qbz.
Open Scope N_scope.
Import Qam QC2 Qat QaE QU Qkl QaMg QwW Qy3 Qba QjD QeJ Q0D QAN Qax Qbl Qao QbX Qa0 ProtectedGlobal Qa3 Qbu Qnu QkY Qii Qaw Qch.
Import asm.
Import panLang.
Import QUx Qao Qak Q0D.
Definition Y65:=Yh guestFn_extend_memory_cost2.
Definition YcNP:=Eval vm_compute in grow_preparation 12[strlit "extend_memory_cost1"].
Definition YcNQ:=Ydr YcNP.
Definition YcNR(a e:exp 64):=match a with Op Add[Var Global k;Const w]=>bool_decide(k=strlit "ev")&&bool_decide(w=n2w 32)|_=>false end.
Lemma YcNS a e:YcNR a e=true ->a=Yfn(strlit "ev")32.
Proof. intro Q;unfold YcNR in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K&W);apply bool_decide_spec in K,W;subst;reflexivity. Qed.
Example cost_readers_closed:forallb(YaG Y0x YcNQ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_cost_shape:
YbRE YcNR(fun _ _=>false)YcNQ Y65=true/\
scalar_store_scope Y0x YcNQ FEMPTY Y65=true/\
keeps_key(strlit "ev")YmA Y65=true.
Proof. vm_compute;auto. Qed.
End QaMh.

Module QjE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQH Qk5 Qaf QaN Qbr QbU Qah Qce QfI Qag QN QT QJ Qf5 Qbu Qgs QZ Qap QaZ QY QuA Qbz.
Open Scope N_scope.
Definition Yot op:=fst(YcML op).
Definition Yob op:=YdK(Yot op).
Import QaMh Qaa Qa7 Qbi QQ Qam QC2 Qat QaE QU Qkl QaMg QwW Qy3 Qba QjD QeJ Q0D QAN Qax Qbl Qao QbX Qa0 ProtectedGlobal Qa3 Qbu Qnu QkY Qii Qaw Qch.
Definition YhW:=List.map strlit["warm_address";"calculate_delegation_cost";"ext_code_of";"extend_memory"].
Definition YcNT:=Eval vm_compute in grow_preparation 12(List.map strlit["is_warm_address";"add_sat";"sat_word";"calculate_message_call_gas"]).
Definition YHp:=Ydr YcNT.
Definition YcNU f:=YHp f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2")||Ydr YhW f.
Definition YcNV op:=
YbRE(Yvn[72;184])(fun _ _=>false)YcNU(Yob op) &&
keeps_key(strlit "ev")YmA(Yob op) &&Ypk(Yob op).


Example setup_reads_only:forallb(YaG Y0x YHp)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QjE.

Module Qgj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qax QjD Qf8 QjE QN QT QJ QbX Qaf Qak QU QgN Qao.
Open Scope N_scope.

Inductive account_table_field:=block_reads|Ysi|transaction_code|warm_addresses.
Definition YTW field:=match field with
|block_reads=>(strlit "bs",72,strlit "addr")
|Ysi=>(strlit "ts",8,strlit "addr")
|transaction_code=>(strlit "ts",40,strlit "k")
|warm_addresses=>(strlit "ev",168,strlit "addr")end.
Definition Ym2 field:list(exp 64):=let '(owner,offset,key):=YTW field in
[Yba owner offset;Var Local key;Const(n2w 1)].
Definition Y9P field(args:list(exp 64)):=let '(owner,offset,key):=YTW field in
match args with
|[panLang.Load One(Op Add[Var Global g;Const i]);Var Local k;Const v] =>
bool_decide(g=owner)&&bool_decide(i=n2w offset)&&bool_decide(k=key)&&bool_decide(v=n2w 1)
|_=>false end.
Definition YcNW args:=existsb(fun f=>Y9P f args)[block_reads;Ysi;transaction_code;warm_addresses].
Lemma YcNX field args:Y9P field args=true ->args=Ym2 field.
Proof.
unfold Y9P,Ym2;destruct(YTW field)as[[owner off]key].
intro Good;solve_mark_match Good;rewrite !Bool.andb_true_iff in Good;destruct Good as(((A&B) &C) &D);
apply bool_decide_spec in A,B,C,D;subst;reflexivity.
Qed.
Definition YcNY(p:prog 64):=match p with
|Call _ f args|DecCall _ _ f args _=>bool_decide(f=strlit "htab_set") &&negb(YcNW args)
|_=>false end.






Example prepare_table_syntax:
forallb(YaG YcNY Yn3)(functions guestAst)=true/\
excludes_site YcNY Yn3 YaI=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcNZ p args:YcNY p=false ->YN p(strlit "htab_set")args ->
exists field,args=Ym2 field.
Proof.
intros Check Here;destruct p;cbn[YN]in Here;try contradiction;
destruct Here as[-> ->];change(negb(YcNW args)=false)in Check;
apply Bool.negb_false_iff in Check;unfold YcNW in Check;
apply existsb_exists in Check as(field&_&Same);exists field;exact(YcNX _ _ Same).
Qed.


Theorem YcNa {F}(s u:state 64 F)p args:
code s=Yi ->reached YaI s p u ->
YN p(strlit "htab_set")args ->exists field,args=Ym2 field.
Proof.
intros Code At Call;apply(YcNZ p args);[|exact Call].
exact(YaT _ _(proj1 prepare_table_syntax)_ _ _ _ Code(proj2 prepare_table_syntax)At).
Qed.
End Qgj.

Module Qc6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgj Qak Qdh QdG QY QN QU QJ QT Q4T QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition YDA {F}(en:state 64 F)field holder tab key:=
let '(global,offset,_) :=YTW field in
FLOOKUP(globals en)global=Some(ValWord holder) /\
memaddrs en(holder+n2w offset)%w/\Yj en holder offset=panSem.Word tab/\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")(n2w 1).

Lemma YcNb {F}(s:state 64 F)global off v:
eval s(Yba global off)=Some v ->
exists h tab,FLOOKUP(globals s)global=Some(ValWord h) /\memaddrs s(h+n2w off)%w/\Yj s h off=panSem.Word tab/\v=ValWord tab.
Proof.
intro Read.
assert(H:exists h,FLOOKUP(globals s)global=Some(ValWord h)).
{ unfold Yba,Yfn in Read;cbn[eval extra.OPT_MMAP]in Read;
destruct(FLOOKUP(globals s)global)as[[[h]| | ]|]eqn:G;try discriminate Read;eexists;reflexivity. }
destruct H as(h&G);pose proof(Ydx s global h off G)as Addr.
destruct(classical_dec(memaddrs s(h+n2w off)%w))as[Accessible|Out].
2:{ unfold Yba in Read;rewrite(Yayr s _ _ Addr Out)in Read;discriminate. }
destruct(memory s(h+n2w off)%w)as[tab]eqn:T.
pose proof(YKW s _ _ _ Addr Accessible T)as V.
change(eval s(Yba global off)=Some(ValWord tab))in V;rewrite Read in V;injection V as ->.
exists h,tab;auto 8.
Qed.

Theorem Yz6 {F}(s:state 64 F)field b ls rt:
code s=Yi ->QJ.entry_call s(strlit "htab_set")(Ym2 field)b ls rt ->
b=Yh guestFn_htab_set/\exists holder tab key,YDA(set_locals ls(dec_clock s))field holder tab key/\
let '(_,_,name):=YTW field in Ya s name key.
Proof.
intros Code(vs&Args&Look&_).
unfold Ym2 in Args;unfold YDA;destruct(YTW field)as[[g off]name].
change(extra.OPT_MMAP(eval s)[Yba g off;Var Local name;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Yba g off))as[v|]eqn:V;[|discriminate Args].
destruct(YcNb s g off v V)as(h&tab&G&Dom&Cell& ->).
change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args.
destruct(FLOOKUP(locals s)name)as[key|]eqn:K;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite Code,Fn in Look.
destruct(_&&_)%bool eqn:Check in Look;[|discriminate Look].
injection Look as<- <- <-.
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? ? ? ? T More];subst;inversion More as[|? ? ? ? KeyType Tail];subst.
destruct key as[[key]| |];try discriminate KeyType.
split;[reflexivity|exists h,tab,key;repeat split;assumption||reflexivity].
Qed.
End Qc6.

Module Qve.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD.

Import QO0 QKT Quy QdI QcN Qoe Qac Qsp Qxy QaCj Qc6 Qgj QpF QfK Qdz QfB Qlt Qad Qdj Qqr QXv QBa Qax QZz QjD QJ Qdh Qag QbX QaU Qbu Qaa.
Import Parameters.
Definition YcNc(p:prog 64):=match p with panLang.Raise tag _=>bool_decide(tag=strlit "EvmErr")|_=>false end.
Definition YcNd:=Eval vm_compute in grow_preparation 12[strlit "htab_set"].
Definition setter_member f:=existsb(fun g=>bool_decide(f=g))YcNd.
Example setter_exception_check:forallb(YaG YcNc setter_member)(functions guestAst)=true/\
excludes_site YcNc setter_member(Yh guestFn_htab_set)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcNe {F}(s t:state 64 F)r:code s=Yi ->
evaluate(Yh guestFn_htab_set,s)=(r,t) ->Yaf r ->exists v,r=Some(panSem.Return v).
Proof.
intros C Run Fin;destruct r as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Fin;subst tag.
destruct(YcCr(strlit "EvmErr")err _ _ Run)as(label&e&u&At& -> &_).
pose proof(YaT _ _(proj1 setter_exception_check)_ _ _ _ C(proj2 setter_exception_check)At)as Bad;discriminate Bad.
Qed.
End Qve.

Module QxK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Definition decode_args:list(exp 64):=[RField 1(Var Local(strlit "leaf"));RField 2(Var Local(strlit "leaf"));Var Local(strlit "a")].
Definition YvO:=Call(Some(None,None))(strlit "decode_account_from_leaf")decode_args.
Definition YG5(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "decode_account_from_leaf")|_=>false end.
Definition decode_tail:prog 64:=panLang.Return(Var Local(strlit "a")).
Definition YcNf:=Seq YvO decode_tail.
Definition YcNg:=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]YcNf.
Definition YcNh(p:prog 64):=match p with Seq a _=>YG5 a|_=>false end.
Definition YcNi(p:prog 64):=match p with DecCall _ _ _ _ b=>YcNh b|_=>false end.
Example decode_sources:YpH YG5 YcNf/\YpH YcNh YcNg.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example decode_alloc_sources:forallb(YaG YcNi writer_family)(functions guestAst)=true/\
forallb(YaG YcNi Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque decode_tail.
Lemma YcNj {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YvO s ->exists dst,Ya s(strlit "a")dst/\w2n dst+56<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(Yki _ _ _ _ _(proj1 decode_sources)C At eq_refl)as(mid&Visit&Edge).
change(child_run(Seq YvO decode_tail)mid YvO s)in Edge;inversion Edge;subst.
destruct(Yki _ _ _ _ _(proj2 decode_sources)C Visit eq_refl)as(en&Alloc&Step).
pose proof(YBN YcNi(proj1 decode_alloc_sources) (proj2 decode_alloc_sources)
eq_refl eq_refl eq_refl start en YcNg M Base eq_refl Alloc)as(hp&Pointer&Lo&Hi&Align).
unfold YcNg in Step;inversion Step;subst;
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite(YP _ _ C _ _ Alloc),Yew in L;destruct(_&&_)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YdT st z(n2w 56)v(YP _ _ C _ _ Alloc)eq_refl H)as(dst&Old&Space&End& -> &_)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 56:word 64))with 56 in Space;change(w2n Yz)with scratchStart in End;lia.
Qed.

Theorem YcNk {F}(start s:state 64 F)p args b ls rt:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YN p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst/\ w2n dst+56<=scratchStart.
Proof.
intros M Base At Here Enter.
assert(Mark:YG5 p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7D _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)At Mark)as ->.
destruct(YcNj start s M Base At)as(dst&A&End).
cbn[YN]in Here;destruct Here as[_<-].
destruct Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(YP _ _(proj1 M)_ _ At),Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a")))with(FLOOKUP(locals s)(strlit "a"))in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite<-Vals in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
exists dst;split;[|exact End].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal(fun opt=>match opt with Some(_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end))in Lookup.
symmetry;exact Lookup.
Qed.
End QxK.

Module QAO.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QbX Qbu Qo0 QJ Qbl QaCv Qa12 QaP.
Definition YcNl byte k:prog 64:=if byte:bool then StoreByte(YaXN k) (Const(n2w 0))else Store(YaXN k) (Const(n2w 0)).
Inductive zero_block(d:N):prog 64->Prop:=
|zero_advance:zero_block d(Assign Local(strlit "i") (increment(strlit "i") (n2w d)))
|YauX byte k tail:k<d ->zero_block d tail ->zero_block d(Seq(YcNl byte k)tail).
Ltac check_zero_block:=first[apply zero_advance|
lazymatch goal with|-zero_block _(Seq(StoreByte(Op _[_;_;Const(n2w ?k)])_)_)=>apply(YauX _ true k)
| |-zero_block _(Seq(StoreByte _ _)_)=>apply(YauX _ true 0)
| |-zero_block _(Seq(Store(Op _[_;_;Const(n2w ?k)])_)_)=>apply(YauX _ false k)
| |-zero_block _(Seq(Store _ _)_)=>apply(YauX _ false 0)end;[lia|check_zero_block]].
Theorem YcNm {F} d p:zero_block d p ->forall(s:state 64 F)dst x size addr,
Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 ->w2n dst+size<=w2n addr ->YLg addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply YZ0;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(YaXO s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
apply Y54.
+apply YZ0;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn[YcNl YbeB].
*intros v V;rewrite A in V;injection V as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8)in Eq;lia.
*intros v val V Read;rewrite A in V;injection V as<-.
injection Read as<-.
split;[intro Eq;apply(f_equal w2n)in Eq;lia|exact Logic.I].
+intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(YEE _ _ _ _ _ _ _ A Inside Put))|exact(proj1(Ybj _ _ _ _ Put))]. }
apply(IHzero_block u dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.

Definition YcNn {F} dst size addr p:=
(forall s t:state 64 F,Y4O s dst size ->evaluate(p,s)=(None,t) ->Y4O t dst size) /\
(forall s:state 64 F,Y4O s dst size ->YLg addr p s).
Import QdR.
Lemma YcNo {F} d p:zero_block d p ->store_body p=true ->@Ya7Q F(strlit "dst")p.
Proof.
induction 1;intro Ordinary.
- apply Ybk;reflexivity.
- intros s t r E Flow;pose proof(Ya3b _ s Ordinary)as Done;rewrite E in Done.
destruct r as[[| | | | | | ]|];try contradiction.
destruct(Ya4 _ _ _ _ E)as(u&Put&Tail).
assert(L:locals u=locals s)by(destruct byte;[exact(Yb91 _ _ _ _ Put)|exact(proj1(Ybj _ _ _ _ Put))]).
rewrite<-(L);apply(IHzero_block ltac:(destruct byte;exact Ordinary)u t None Tail Logic.I).
Qed.
Lemma YcNp {F} dst size addr full d p:
zero_block d p ->Ya0Y(strlit "i")(strlit "n")d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->w2n dst+size<=w2n addr ->
@YcNn F dst size addr(While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Check Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ intros s t(x&Bound&Cur&D)E.
pose proof(Ya0Z(strlit "i")(strlit "n")x size d full p Bound Pos Fits Unit Check s Cur)as End.
rewrite E in End;exists(YAE x size d);split;[apply Ya0X,Bound|split;[exact(proj2 End eq_refl)|]].
unfold Ya;rewrite(Ya7R _ _ _(YcNo d p Shape Ordinary)s t None E Logic.I);exact D. }
intros s(x&Bound&Cur&D);remember(size-x)as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x ->s Bound Cur D q t At.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
pose proof(YYF s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as<-;contradiction]. }
inversion Edge;subst.
- eapply(YcNm d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue|- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Ya3b p(dec_clock s)Ordinary)as Bad;rewrite B in Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I&Narg).
pose proof(YoX _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;cbn[YuV]in NI;rewrite word_add_n2w in NI.
pose proof(YoX _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;cbn[YuV]in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(YoX _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;cbn[YuV]in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.

Lemma YcNq {F} dst size addr p q:@YcNn F dst size addr p ->
@YcNn F dst size addr q ->@YcNn F dst size addr(Seq p q).
Proof.
intros(L&A)(R&B);split.
- intros s t C E;destruct(Ya4 _ _ _ _ E)as(u&U&T);exact(R u t(L s u C U)T).
- intros s C;apply Y54;[exact(A s C)|intros u U;exact(B u(L s u C U))].
Qed.
Lemma YcNr {F} dst size addr g p:@YcNn F dst size addr p ->@YcNn F dst size addr(If g p Skip).
Proof.
intros(L&A);split.
- intros s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exact(L s t C E)|rewrite evaluate_eqn in E;injection E as<-;exact C].
- intros s C;apply YbeD;[exact(A s C)|apply YZ0;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma YcNs {F} dst size addr p q:@YcNn F dst size addr p ->
(forall s:state 64 F,Y4O s dst size ->YLg addr q s) ->
forall s:state 64 F,Y4O s dst size ->YLg addr(Seq p q)s.
Proof. intros(L&A)R s Cur;apply Y54;[exact(A s Cur)|intros u E;exact(R u(L s u Cur E))]. Qed.
Theorem YcNt {F}(s:state 64 F)dst size addr:
Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=w2n addr ->YeW(Yh guestFn_memzero)s addr.
Proof.
intros D Nw Fits Beyond;assert(Room:w2n dst+size<=dimword 64)by(pose proof(w2n_lt addr);lia).
apply YbeC;intros q t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(p&u&Edge&More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with(Y3X(strlit "i")(strlit "n")zero_parts)in Edge end.
unfold Y3X in Edge;inversion Edge;subst.
match goal with H:eval s(Const _)=Some _|- _=>injection H as<- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(C:Y4O en dst size)by(exists 0;split;[lia|];unfold cursor,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,Y4O st dst size ->YLg addr cmd st)by exact(Safe en C q t More)end.
apply(YcNs dst size addr).
2:{ apply YcNs;[|apply YcNs;[|intros st _;apply YZ0;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first[apply(YcNp dst size addr true 8)|apply(YcNp dst size addr false 1)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte zero_parts Y3E guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate||reflexivity|lia|exact Room|exact Beyond]. }
apply YcNr,YcNq.
all:first[apply(YcNp dst size addr true 32)|apply(YcNp dst size addr true 8)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte zero_parts Y3E guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End QAO.

Module Qyp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QxK QAO QFJ QAq QjD Qbl Qay QaZ Qo9 Qdt Qbu Qam QaK QaP QaO.
Import asm.
Import lemmas.
Import panLang.
Definition YI3:=strlit "acct_out".
Definition decoder_body:=Yh guestFn_decode_account_from_leaf.
Definition YcNu(offset:N):exp 64:=Op Add[Var Local YI3;Const(n2w offset)].
Definition YcNv:=[YcNu 8;Const(n2w 32)].
Definition YcNw:prog 64:=Call(Some(None,None))(strlit "memzero")YcNv.
Definition YcNx(p:prog 64):=match p with
|Store(Op Add[Var Local k;Const _])_=>bool_decide(k=YI3)
|Call _ f[Op Add[Var Local k;Const _];Const _]=>bool_decide(k=YI3)&&bool_decide(f=strlit "memzero")
|_=>false end.
Definition YcNy:=Eval vm_compute in grow_preparation 12(source_callees decoder_body).
Definition Y4V f:=existsb(fun g=>bool_decide(f=g))YcNy.
Example decode_output_sites:forallb(YaG YcNx Y4V)(functions guestAst)=true/\
local_path_check YI3 Y4V account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YcNz:=Yafm 20(strlit "it")(strlit "rlp_decode_fully")[Var Local(strlit "p");Var Local(strlit "n")].
Example caught_excludes_output:excludes_site YcNx Y4V YcNz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque account_tail Yi.
Lemma YcO0 {F}(s u:state 64 F):code s=Yi ->evaluate(YcNz,s)=(None,u) ->
FLOOKUP(locals u)YI3=FLOOKUP(locals s)YI3.
Proof.
intros C E;unfold YcNz,Yafm in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
rewrite C in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:R;[destruct r|];try discriminate E.
- destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E].
injection E as<-;unfold YI3;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E].
exfalso;eapply Y5A;[|exact E|exact Logic.I];exact(eq_trans(evaluate_code_invariant _ _ _ _ R)C).
Qed.
Lemma YcO1 {F} name sh e body(s u:state 64 F)q:
reached(Dec name sh e body)s q u ->YcNx q=true ->
exists v,reached body(set_var name v s)q u.
Proof.
intros At Mark;destruct(Ya2 _ _ _ _ At)as[(<- &_)|(p&en&Edge&More)];[discriminate|].
inversion Edge;subst;eauto.
Qed.
Theorem YcO2 {F}(s u:state 64 F)q:
code s=Yi ->reached decoder_body s q u ->YcNx q=true ->
FLOOKUP(locals u)YI3=FLOOKUP(locals s)YI3.
Proof.
intros C At Mark;unfold decoder_body in At.
destruct(YcO1 _ _ _ _ _ _ _ At Mark)as(it&A).
destruct(YcO1 _ _ _ _ _ _ _ A Mark)as(e&B).
set(en:=set_var(strlit "e")e(set_var(strlit "it")it s))in*.
change(reached(Seq YcNz account_tail)en q u)in B.
destruct(Ya2 _ _ _ _ B)as[(<- &_)|(p&z&Edge&More)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 decode_output_sites)_ en _ _ C caught_excludes_output More);congruence.
- lazymatch goal with E:evaluate(_,_)=_|- _=>rename E into Prefix end.
rewrite(YbkG _ _ _ account_tail z(proj1 decode_output_sites) (eq_trans(evaluate_code_invariant _ _ _ _ Prefix)C)
(proj2 decode_output_sites)_ _ More Mark),(YcO0 en z C Prefix).
unfold en,YI3;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qyp.

Module QaMi.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE Qwe Qkw QjB QBF.
Lemma YcO3 {F} f args dst catch key h:
(catch=strlit "EvmErr" \/@Y83 F f) ->@YDu F h ->
@YDu F(panLang.Call(Some(dst,Some(catch,(key,h))))f args).
Proof.
intros Allowed Safe s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];destruct dst as[[vk name]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
- destruct(bool_decide(tag=catch))eqn:Tag in E.
+destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exact(Safe(set_var key exn(set_locals(locals s)z))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E).
+injection E as -> ->_;destruct Allowed as[->|Fn];[discriminate Tag|rewrite C in L;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B)].
Qed.
Fixpoint caught_error_free(allow:mlstring->bool)(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>caught_error_free allow a&&caught_error_free allow b
|Dec _ _ _ b|While _ b=>caught_error_free allow b
|DecCall _ _ f _ b=>allow f&&caught_error_free allow b
|panLang.Call(Some(_,Some(tag,(_,h))))f _=>(bool_decide(tag=strlit "EvmErr") ||allow f) &&caught_error_free allow h
|_=>evm_error_free allow p end.
Lemma YcO4 {F} allow:(forall f,allow f=true ->@Y83 F f) ->
forall p,caught_error_free allow p=true ->@YDu F p.
Proof.
intros Env;fix IH 1;intro p;destruct p;intro Q;try solve[exact(YAd allow Env _ Q)].
all:cbn[caught_error_free]in Q.
all:try solve[apply YbNd,IH,Q|apply YbNf,IH,Q].
all:try solve[apply andb_true_iff in Q as[A B];apply YbNc;apply IH;assumption|apply andb_true_iff in Q as[A B];apply YbNe;apply IH;assumption|apply andb_true_iff in Q as[A B];apply YbNg;[apply Env,A|apply IH,B]].
destruct o as[[dst[[tag[key h]]|]]|];try solve[apply(YAd allow Env);exact Q].
apply andb_true_iff in Q as[Either Body];apply YcO3.
- apply orb_true_iff in Either as[T|A];[left;exact(proj1(bool_decide_spec _)T)|right;exact(Env _ A)].
- exact(IH h Body).
Qed.
Fixpoint safe_caught_callee(fuel:nat)(name:mlstring):bool:=match fuel with O=>false|S k=>match FLOOKUP Yi name with Some(_,(p,_))=>caught_error_free(safe_caught_callee k)p|None=>false end end.
Lemma YcO5 {F} k f:safe_caught_callee k f=true ->@Y83 F f.
Proof.
revert f;induction k as[|k IH];intros f Q;[discriminate Q|].
cbn[safe_caught_callee]in Q;intros vs p ls rt L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:Fn;[|discriminate Q].
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L];exact(YcO4 _(fun f=>IH f)b Q).
Qed.
End QaMi.

Module QaMj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QaO QrC Qa1C Qay QKJ Qa7g Qhq Qdd QaU Qkw Qwe QqE QaMi Qbw Qav.
Definition YcO6:=List.map strlit["rlp_decode_fully";"rlp_item";"rlp_list_to_slices"].
Example decoder_rlp_errors:forallb(safe_caught_callee 15)YcO6=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcO7 {F}(s t:state 64 F)f args b ls sh r hp fp sp:
List.In f YcO6 ->mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
exists next,YaL t next fp sp/\YbI next fp sp/\Yu2 s t(w2n sp).
Proof.
intros In M Ptr Ord(vs&Args&L&Tick)Run Flow;rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;
exact(YcO5 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _ In)_ _ _ _ L en t ex(proj1 M)Run). }
assert(F0:QrC.framed en en hp fp sp)by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;[split;[reflexivity|split;[reflexivity|intros;reflexivity]]|intros a Bound;reflexivity]]]]).
destruct In as[<-|[<-|[<-|[]]]].
- destruct(YaHW vs b ls sh L en en t hp fp sp v F0 Run)as(_&O&P&_&Hi);exists hp;auto.
- destruct(YXr vs b ls sh L en en t hp fp sp v F0 Run)as(_&O&P&_&Hi);exists hp;auto.
- assert(Fn:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
assert(Ls:lookup_code(code s)(strlit "rlp_list_to_slices")vs=Some(b,(ls,sh)))by(rewrite(proj1 M);exact L).
pose proof(Qam.Yai s _ _ _ _ _ _ _ _(proj1 M)Fn Ls)as ->.
destruct(YbBF en t hp fp sp v M Ptr Ord Run)as(count&_&_&_&P&O&_&Hi);eexists;exact(conj P(conj O Hi)).
Qed.
End QaMj.

Module QaMk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QxK QAO QFJ QAq QjD Qbl Qay QaZ Qo9 Qdt Qbu Qam QaK QaP QaO.
Import asm.
Import lemmas.
Import panLang.
Import QZ QAO QaCv Qyp QaMj QrC QaMi Qwe Qkw QqE QaU Qbq QaO Qav Qo9 Qbw.
Example mpt_fail_safe:safe_caught_callee 4(strlit "mpt_fail")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Lemma YcO8 {F}(s t:state 64 F)args r:code s=Yi ->
evaluate(Call(Some(None,None))(strlit "mpt_fail")args,s)=(r,t) ->YaW r ->False.
Proof.
intros C E Flow;destruct r as[[| | | |v|tag ex|evt]|];try contradiction;
try solve[exact(Y5A _ _ _ _ C E Logic.I)].
change(tag=strlit "EvmErr")in Flow;subst tag.
exact(YbNh _ args None(YcO5 4 _ mpt_fail_safe)s t ex C E).
Qed.
Lemma YcO9 {F}(s t:state 64 F)hp fp sp r:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(YcNz,s)=(r,t) ->YaW r ->
exists next,YaL t next fp sp/\YbI next fp sp/\QKJ.Yu2 s t(w2n sp).
Proof.
intros M Ptr Ord E Flow;pose proof(proj1 M)as C.
unfold YcNz,Yafm in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as<- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
exact(YcO7 s z _ _ b ls sh _ hp fp sp(or_introl eq_refl)M Ptr Ord
(ex_intro _ vs(conj A(conj L Zero)))Body Logic.I).
- destruct(bool_decide _)in E.
+destruct(FLOOKUP _ _)in E;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
exfalso;eapply YcO8;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(YcO5 15 _
((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
End QaMk.

Module QaMl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QxK QAO QFJ QAq QjD Qbl Qay QaZ Qo9 Qdt Qbu Qam QaK QaP QaO.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qyp QAO QaCv.
Example decoder_code:FLOOKUP Yi(strlit "decode_account_from_leaf")=
Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(decoder_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YcOA {F}(start s u:state 64 F)p args b ls rt q:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YN p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
reached b(set_locals ls(dec_clock s))q u ->YcNx q=true ->
exists dst,Ya u YI3 dst/\w2n dst+56<=scratchStart.
Proof.
intros M Base At Here Enter Visit Mark;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcNk start s p args b ls rt M Base At Here Enter)as(dst&Ptr&Fit).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
exists dst;split;[unfold Ya;rewrite(YcO2(set_locals ls(dec_clock s))u q C Visit Mark);exact Ptr|exact Fit].
Qed.
Lemma YcOB {F}(s:state 64 F)dst off:
Ya s YI3 dst ->eval s(YcNu off)=Some(ValWord(dst+n2w off)%w).
Proof.
intro Ptr;unfold YcNu;cbn[eval extra.OPT_MMAP];rewrite Ptr.
change(Some(ValWord(dst+(n2w off+n2w 0))%w)=Some(ValWord(dst+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Local Opaque Yi Yh.
Theorem YcOC {F}(start s u:state 64 F)p args b ls rt body loc sh addr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YN p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
reached b(set_locals ls(dec_clock s))YcNw u ->
QJ.entry_call u(strlit "memzero")YcNv body loc sh ->
scratchStart<=w2n addr ->YeW body(set_locals loc(dec_clock u))addr.
Proof.
intros M Base At Here Enter Visit Clear Floor.
destruct(YcOA _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit eq_refl)as(dst&Ptr&Fit).
destruct Clear as(vs&Args&Look&Tick).
cbn[YcNv extra.OPT_MMAP]in Args;rewrite(YcOB u dst 8 Ptr)in Args;injection Args as<-.
assert(C:code u=Yi)by exact(YP b(set_locals ls(dec_clock s)) (YP _ _(proj1 M)_ _ At)_ _ Visit).
rewrite C in Look.
unfold lookup_code in Look.
rewrite YWj in Look.
lazymatch type of Look with(if ?guard then _ else _)=_=>destruct guard eqn:Ok end;[|discriminate Look].
injection Look as Program Locals Shape.
subst body loc sh.
apply(YcNt _(dst+n2w 8)%w 32 addr);try reflexivity.
rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Fit;lia);lia.
Qed.
Theorem YcOD {F}(start s u:state 64 F)p args b ls rt off e addr dst(v:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
reached b(set_locals ls(dec_clock s))(Store(YcNu off)e)u ->
off+8<=56 ->scratchStart<=w2n addr ->eval u(YcNu off)=Some(ValWord dst) ->
misses_words addr dst(flatten(ValWord v)).
Proof.
intros M Base At Here Enter Visit Small Floor Read.
destruct(YcOA _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit eq_refl)as(out&Ptr&Fit).
rewrite(YcOB u out off Ptr)in Read;injection Read as<-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by
(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Fit;lia);lia.
Qed.
End QaMl.

Module QaMm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QxK QAO QFJ QAq QjD Qbl Qay QaZ Qo9 Qdt Qbu Qam QaK QaP QaO.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qyp QAO QaCv QaMj QaMk QaMl QdP QcD Qab QQv QaU Qbw Qbq Qow QgI Qbg Qag Qav.
Import panLang.
Definition YcOE:list N:=[0;40;48].
Definition YcOF(a e:exp 64):=
existsb(fun i=>bool_decide(a=YcNu i))YcOE||
(bool_decide(a=Var Local(strlit "lp")) &&Yae6 e).
Definition YcOG(p:prog 64):=Ylh p||match p with
|Store a e=>YcOF a e
|Call(Some(None,None))f _=>bool_decide(f=strlit "mpt_fail") ||bool_decide(p=YcNw)
|Call(Some(_,Some _))_ _=>bool_decide(p=YcNz)
|_=>false end.
Definition YcOH f:=existsb(fun g=>bool_decide(f=g))YcO6.
Example decoder_plan:YeR YcOG YcOH decoder_body=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.


Definition YcOI {F}(en:state 64 F):=
(forall i e u v,List.In i YcOE ->reached decoder_body en(Store(YcNu i)e)u ->
eval u e=Some v ->exists w,v=ValWord w) /\
(forall e u dst,reached decoder_body en(Store(Var Local(strlit "lp"))e)u ->
eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n dst<scratchStart).
Lemma field_fits i:List.In i YcOE ->i+8<=56.
Proof. intros[<-|[<-|[<-|[]]]];lia. Qed.
Import Qm2 QKJ.
Definition YcOJ {F}(u:state 64 F)(addr:word 64):=
exists hp fp sp,YaL u hp fp sp/\ YbI hp fp sp/\ w2n sp<=w2n addr.
Lemma YcOK {F}(u z:state 64 F)addr:globals z=globals u ->
YcOJ u addr ->YcOJ z addr.
Proof.
intros G(hp&fp&sp&Ptr&Ord&Hi);exists hp,fp,sp;split;[|auto].
unfold YaL in*;rewrite G;exact Ptr.
Qed.


Theorem YcOL {F}(start s t:state 64 F)p args b ls rt r addr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
let en:=set_locals ls(dec_clock s)in scratchStart<=w2n addr ->
YcOJ en addr ->YcOI en ->
evaluate(b,en)=(r,t) ->Yaf r ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter en Floor Arenas(Fields&Lane)Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(P:=fun u:state 64 F=>YcOJ u addr/\ Ymt addr(memory s addr)u).
assert(Same:forall u z,Yy z=Yy u ->P u ->P z).
{ intros u z E(Room&Cell);split.
- exact(YcOK u z addr(f_equal snd E)Room).
- exact(YwX addr(memory s addr)u z E Cell). }
assert(Caught:YdW decoder_body en P YcNz).
{ intros u o z Visit Prior E Good.
destruct Prior as[(hp&fp&sp&Ptr&Ord&Hi)Cell].
destruct(YcO9 u z hp fp sp o(path_mapped _ en _ _ Ms Visit)Ptr Ord E Good)as(next&Pz&Oz&Keep).
split;[exists next,fp,sp;auto|unfold Ymt in*;rewrite(Keep addr Hi);exact Cell]. }
assert(Keep:YdW decoder_body en P decoder_body).
{ refine(Yyl decoder_body en P Same YcOG YcOH _ _ decoder_body decoder_plan).
- intros q Check;unfold YcOG in Check;apply orb_true_iff in Check as[Pure|Action].
{ intros u o z Visit Prior E _;apply(Same _ _(Ydk _(@Yg5 F)_ Pure _ _ _(YP _ en C _ _ Visit)E)Prior). }
destruct q;try discriminate Action.
+intros u o z Visit Prior E _.
assert(Sep:forall dst v,eval u e=Some(ValWord dst) ->eval u e0=Some v ->misses_words addr dst(flatten v)).
{ intros dst val D V;unfold YcOF in Action;apply orb_true_iff in Action as[Fix|Dyn].
- apply existsb_exists in Fix as(i&In&Eq);apply bool_decide_spec in Eq;subst e.
destruct(Fields _ _ _ _ In Visit V)as(w& ->);exact(YcOD _ _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit(field_fits i In)Floor D).
- apply andb_true_iff in Dyn as[Eq Scalar];apply bool_decide_spec in Eq;subst e.
destruct(Yae7 e0 u val Scalar V)as(w& ->);split;[|exact Logic.I];intro Eq;subst dst;pose proof(Lane _ _ _ Visit D);lia. }
unfold P,Ymt in*;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[[[dst]| | ]|]eqn:D in E;try solve[injection E as<- <-;exact Prior].
destruct(eval u e0)as[val|]eqn:V in E;[|injection E as<- <-;exact Prior].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|exact Prior].
split;[exact(proj1 Prior)|change(m addr=memory s addr)];rewrite(YB3 _ _ _ _ _ _(Sep dst val D V)Put);exact(proj2 Prior).
+destruct o as[[[dst|][[tag[key h]]|]]|];try discriminate Action.
all:try solve[apply bool_decide_spec in Action;rewrite Action;exact Caught].
apply orb_true_iff in Action as[Fail|Clear].
*apply bool_decide_spec in Fail;subst;intros u o z Visit Prior E Good;exfalso;exact(YcO8 u z _ o(YP _ en C _ _ Visit)E Good).
*apply bool_decide_spec in Clear;rewrite Clear.
refine(YbMf _ _ P Same None _ _ eq_refl _).
intros u body loc sh o z Visit Prior Call E _;pose proof(YP _ en C _ _ Visit)as Cu.
pose proof(YcOC _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit Call Floor)as W.
split.
{ pose proof Call as(vs' &_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cu YWj L)as ->.
exact(YcOK u z addr(YbS0(set_locals loc(dec_clock u))z o Cu E) (proj1 Prior)). }
unfold Ymt;rewrite(YgR body(set_locals loc(dec_clock u))addr Cu W(_,_) (reached_root _ _)
(Qbu.checked_callee _ _ _ _ _ _ Cu Call)o z E);exact(proj2 Prior).
- intros q f xs Name Site u body loc sh o z Visit Prior Call E Good.
unfold YcOH in Name;apply existsb_exists in Name as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
destruct Prior as[(hp&fp&sp&Ptr&Ord&Hi)Cell].
destruct(YcO7 u z f xs body loc sh o hp fp sp In(path_mapped _ en _ _ Ms Visit)Ptr Ord Call E Good)as(next&Pz&Oz&Keep).
split;[exists next,fp,sp;auto|unfold Ymt in*;rewrite(Keep addr Hi);exact Cell]. }
assert(G:YaW r)by(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction).
exact(proj2(Keep en r t(reached_root _ _) (conj Arenas eq_refl)Run G)).
Qed.
End QaMm.

Module QaMn.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbl Qbx Qpr QU QbD.
Open Scope N_scope.
Import QaAD Qyp QxK QjD QAq.
Import words.
Import panProps.
Open Scope N_scope.
Definition YcOM(p:prog 64):=match p with
|Store a(Var Global _)=>false
|Store a e=>YcNx p
|_=>false end.
Definition YcON known e:=YbR1 known e||match e with
|RField i(Var Local k)=>bool_decide(i=1) &&match FLOOKUP known k with Some(Comb[One;One;One;One])=>true|_=>false end
|_=>false end.
Lemma YcOO {F} known e(s:state 64 F)v:YbQz known s ->
YcON known e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env Q V;unfold YcON in Q;apply orb_true_iff in Q as[Scalar|Field];[exact(YbR2 _ _ _ _ Env Scalar V)|].
destruct e;try discriminate Field;destruct e;try discriminate Field;destruct v0;try discriminate Field.
apply andb_true_iff in Field as[Index Kind];apply bool_decide_spec in Index;subst n.
destruct(FLOOKUP known m)as[sh|]eqn:T;try discriminate Kind.
destruct sh as[|xs|];try discriminate Kind;do 4(destruct xs as[|a xs];[discriminate Kind|destruct a;try discriminate Kind]);destruct xs;try discriminate Kind.
specialize(Env _ _ T);unfold YIQ in Env;destruct(FLOOKUP(locals s)m)as[w|]eqn:At;try discriminate.
injection Env as Shape;destruct w as[w|xs|nm fs];try discriminate Shape.
destruct xs as[|a[|b[|c[|d[|h tl]]]]];try discriminate Shape.
cbn[shape_of list.MAP]in Shape;injection Shape as A B C D.
cbn[eval]in V;rewrite At in V;injection V as<-;apply Ye9,B.
Qed.
Section Fields.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Fixpoint local_field_scope(known:YbQy)(p:prog 64):bool:=match p with
|Seq a b=>shape_checked a&&local_field_scope known a&&local_field_scope known b
|If _ a b=>local_field_scope known a&&local_field_scope known b
|Dec k sh _ b=>local_field_scope(known|+ (k,sh))b
|DecCall k sh f _ b=>allow f&&local_field_scope(known|+ (k,sh))b
|Store a e=>negb(mark p) ||YcON known e
|_=>excludes_site mark allow p end.
Local Opaque evaluate Yi.
Theorem YcOP {F} p:forall known,local_field_scope known p=true ->forall(s t:state 64 F)a e,
code s=Yi ->YbQz known s ->reached p s(Store a e)t ->mark(Store a e)=true ->
forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;
try solve[exfalso;pose proof(YaT mark allow closed _ _ _ _ C Q At);congruence];
destruct(Ya2 _ _ _ _ At)as[(Eq& ->)|(a&u&Step&More)];try discriminate Eq;
cbn[local_field_scope]in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply Yfb;eassumption|apply(YbR0 _ st st);[exact Keys|reflexivity|| (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(YcOO _ _ _ _ Keys Q E).
- inversion Step.
- destruct Q as((Shape&L) &R);inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|eapply Yfb;eassumption|eapply lexical_after;[exact Keys|exact Shape|eassumption|exact Logic.I]|exact More|exact W].
- destruct Q as(L&R);inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;
[eapply IHp1|eapply IHp2];eassumption.
- destruct Q as(Allowed&Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaT mark allow closed _ _ _ _(Yfb _ _ _ _ C Step)Safe More);congruence.
+eapply IHp;[exact Ok|eapply Yfb;eassumption|eapply YbR0;[exact Keys|reflexivity||assumption]|exact More|exact W].
Qed.
End Fields.

Example local_field_plan:forallb(YaG YcOM Y4V)(functions guestAst)=true/\
local_field_scope YcOM Y4V FEMPTY account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YcOQ {F}(en u:state 64 F)a e v:
code en=Yi ->reached decoder_body en(Store a e)u ->
YcOM(Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C Visit Mark V;assert(Output:YcNx(Store a e)=true).
{ unfold YcOM in Mark;destruct e;try exact Mark;destruct v0;exact Mark||discriminate Mark. }
destruct(YcO1 _ _ _ _ _ _ _ Visit Output)as(it&A).
destruct(YcO1 _ _ _ _ _ _ _ A Output)as(err&B).
set(st:=set_var(strlit "e")err(set_var(strlit "it")it en))in*.
change(reached(Seq YcNz account_tail)st(Store a e)u)in B.
destruct(Ya2 _ _ _ _ B)as[(Bad&_)|(p&z&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 decode_output_sites)_ st _ _ C caught_excludes_output More);congruence.
- eapply(YcOP YcOM Y4V(proj1 local_field_plan)account_tail FEMPTY(proj2 local_field_plan)z u a e).
+eapply eq_trans;[eapply evaluate_code_invariant;eassumption|exact C].
+intros k sh Bad;discriminate Bad.
+exact More.
+exact Mark.
+exact V.
Qed.
End QaMn.

Module Qva.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QxK QAO QFJ QAq QjD Qbl Qay QaZ Qo9 Qdt Qbu Qam QaK QaP QaO.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qyp QAO QaCv QaMn QaMl QbI.
Import SourceSemantics.
Definition YzD:=List.map strlit["empty_trie_root";"empty_code_hash"].
Definition YcOR(p:prog 64):=match p with Store a(Var Global k)=>
YcNx p&&negb(existsb(fun g=>bool_decide(k=g))YzD)
|_=>false end.
Example decoder_field_globals:forallb(YaG YcOR Y4V)(functions guestAst)=true/\
excludes_site YcOR Y4V decoder_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcOS a e:YcNx(Store a e)=true ->
YcOM(Store a e)=true \/exists key,e=Var Global key.
Proof. intros H;destruct e;try(left;exact H);destruct v;[left;exact H|right;eauto]. Qed.
Lemma YZg input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
forall key,List.In key YzD ->YhL(set_clock k s0)key.
Proof.
intros D key In;change(YhL s0 key);eapply(Y08 key guestAst _ s0 false);
[discriminate|exact D|destruct In as[<-|[<-|[]]];vm_compute;reflexivity].
Qed.
Theorem YcOT {F}(start s u:state 64 F)p xs b ls rt off e val:
code start=Yi ->(forall key,List.In key YzD ->YhL start key) ->
reached QG.entry_call start p s ->YN p(strlit "decode_account_from_leaf")xs ->
QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
reached b(set_locals ls(dec_clock s))(Store(YcNu off)e)u ->
eval u e=Some val ->exists w,val=ValWord w.
Proof.
intros C Constants At Here Enter Visit Read;pose proof(YP _ _ C _ _ At)as Cs.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YcOS(YcNu off)e eq_refl)as[Local|(key& ->)].
- exact(YcOQ en u _ _ _ Cs Visit Local Read).
- pose proof(YaT _ _(proj1 decoder_field_globals)decoder_body en _ _ Cs(proj2 decoder_field_globals)Visit)as K.
change(negb(existsb(fun g=>bool_decide(key=g))YzD)=false)in K.
apply Bool.negb_false_iff,existsb_exists in K as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
assert(Body:reached QG.entry_call start decoder_body en).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YqJ _ _ _ _ key(Yn _ _ _ _ _ _ Body Visit)(Constants key In))as(w&W).
change(FLOOKUP(globals u)key=Some val)in Read;rewrite W in Read;injection Read as<-;eauto.
Qed.
End Qva.

Module QaMo.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO Qyp QaEv QaMm Qva QaMl.
Definition YcOU {F}(en:state 64 F):=forall e u dst,
reached decoder_body en(Store(Var Local(strlit "lp"))e)u ->
eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n dst<scratchStart.


Definition YcOV {F}(en:state 64 F)addr initial:=forall p f args,List.In f YbeX ->YN p f args ->
YcE YaI en(Ymt addr initial)p f args.
End QaMo.

Module QaMp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QxK QAO QFJ QAq QjD Qbl Qay QaZ Qo9 Qdt Qbu Qam QaK QaP QaO.
Import asm.
Import lemmas.
Import panLang.
Import QZ QAO QaCv Qyp QaMl QaMo QFJ QjD Qbx Qfa.
Import asm.
Import panLang.
Definition YcOW(p:prog 64):=match p with Store(Var Local k)_=>bool_decide(k=strlit "lp")|_=>false end.
Example no_nested_lane:forallb(YaG YcOW Y4V)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint decoder_suffix n(p:prog 64):option(prog 64):=match n with
|O=>Some p|S k=>match p with Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>decoder_suffix k q|_=>None end end.
Fixpoint only_suffix n(p:prog 64):bool:=match n with
|O=>true|S k=>match p with Seq a q=>excludes_site YcOW Y4V a&&only_suffix k q
|Dec _ _ _ q=>only_suffix k q|DecCall _ _ f _ q=>Y4V f&&only_suffix k q|_=>false end end.
Lemma YcOX {F} n:forall p cut(s u:state 64 F)q,
decoder_suffix n p=Some cut ->only_suffix n p=true ->code s=Yi ->
reached p s q u ->YcOW q=true ->exists z,reached p s cut z/\reached cut z q u.
Proof.
induction n;intros p cut s u q Cut Check C At Mark.
- injection Cut as<-;exists s;split;[constructor|exact At].
- destruct p;try discriminate Cut;cbn[decoder_suffix]in Cut;cbn[only_suffix]in Check;
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(a&en&Edge&More)];try discriminate Mark.
all:assert(Ce:code en=Yi)by exact(Yfb _ _ _ _ C Edge).
all:assert(First:reached _ s a en)by exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge).
all:inversion Edge;subst.
all:try apply andb_true_iff in Check as[L R].
all:try solve[pose proof(YaT _ _ no_nested_lane _ _ _ _ C L More);congruence].
all:try solve[match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yeq _ _ no_nested_lane _ _ _ _ _ _ C E L)as Off end;
pose proof(YaT _ _ no_nested_lane _ _ _ _ Ce Off More);congruence].
all:destruct(IHn _ _ _ _ _ Cut ltac:(assumption)Ce More Mark)as(z&Path&Last);
exists z;split;[exact(Yn _ _ _ _ _ _ First Path)|exact Last].
Qed.
Definition YcOY:exp 64:=RField 2(Var Local(strlit "f1")).
Definition YcOZ:prog 64:=If(Cmp Lower(Const(n2w 32))YcOY)
(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w 22)])Skip.
Definition guard_header(p:prog 64):=match p with
|Seq(If(Cmp Lower(Const n)(RField _(Var Local k)))_ _)_=>bool_decide(n=n2w 32)&&bool_decide(k=strlit "f1")
|_=>false end.
Definition YcOa:=Eval vm_compute in List.find(fun n=>match decoder_suffix n decoder_body with
|Some p=>guard_header p|None=>false end)(List.seq 0 42).
Definition YcOb:=match YcOa with Some n=>n|None=>O end.
Definition YcOc:=match decoder_suffix YcOb decoder_body with Some p=>p|_=>Skip end.
Definition YcOd:=match YcOc with Seq _ tail=>tail|_=>Skip end.
Example guard_shape:decoder_suffix YcOb decoder_body=Some YcOc/\
only_suffix YcOb decoder_body=true/\YcOc=Seq YcOZ YcOd/\
excludes_site YcOW Y4V YcOZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YcOc YcOd YcOZ.
Theorem YcOe {F}(en u:state 64 F)q:
code en=Yi ->reached decoder_body en q u ->YcOW q=true ->
exists st z,reached decoder_body en YcOc st/\evaluate(YcOZ,st)=(None,z) /\
reached YcOd z q u.
Proof.
intros C At Mark;destruct guard_shape as(Cut&Check&Shape&Outside).
destruct(YcOX YcOb _ _ _ _ _ Cut Check C At Mark)as(st&Region&Within).
pose proof(YP _ _ C _ _ Region)as Cs.
rewrite Shape in Within.
destruct(Ya2(Seq YcOZ YcOd)st q u Within)as[(Eq&_)|(a&z&Edge&More)].
{ rewrite<-Eq in Mark;discriminate Mark. }
inversion Edge;subst.
- pose proof(YaT _ _ no_nested_lane _ _ _ _ Cs Outside More);congruence.
- eexists;eexists;split;[exact Region|split;eassumption].
Qed.

Local Transparent YcOZ.
Local Opaque YcOY.
Lemma YcOf {F}(s z:state 64 F):code s=Yi ->
evaluate(YcOZ,s)=(None,z) ->z=s/\ exists len,eval s YcOY=Some(ValWord len) /\w2n len<=32.
Proof.
intros C E;unfold YcOZ in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(eval s YcOY)as[[[len]| | ]|]eqn:Len;try discriminate E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 32:word 64))with 32 in E.
destruct(N.ltb_spec 32(w2n len))as[Big|Fit].
- exfalso;exact(Y5A _ _ _ _ C E Logic.I).
- rewrite evaluate_eqn in E;injection E as<-;split;[reflexivity|exists len;auto].
Qed.
End QaMp.

Module QaMq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QxK QAO QFJ QAq QjD Qbl Qay QaZ Qo9 Qdt Qbu Qam QaK QaP QaO.
Import asm.
Import lemmas.
Import panLang.
Import QZ QAO QaCv Qyp QaMl QaMo QFJ QjD Qbx Qfa.
Import asm.
Import panLang.
Import QZ QaMp Qab.
Definition YcOg:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition YcOh:=match YcOd with Seq _(Seq _(Seq scan _))=>scan|_=>Skip end.
Definition YcOi:=match YcOd with Seq _(Seq _(Seq _ tail))=>tail|_=>Skip end.
Example scan_prefix_shape:YcOd=Seq YcNw(Seq YcOg(Seq YcOh YcOi)) /\
excludes_site YcOW Y4V YcNw=true/\excludes_site YcOW Y4V YcOg=true/\
excludes_site YcOW Y4V YcOi=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YcOh YcOi decoder_body YcOd YcNw.
Lemma YcOj {F}(s u:state 64 F)a b q:code s=Yi ->excludes_site YcOW Y4V a=true ->
reached(Seq a b)s q u ->YcOW q=true ->exists z,evaluate(a,s)=(None,z) /\reached b z q u.
Proof.
intros C Left At Mark;destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(p&z&Edge&More)].
{ rewrite<-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[pose proof(YaT _ _ no_nested_lane _ _ _ _ C Left More);congruence|eauto].
Qed.
Lemma YcOk {F}(s t:state 64 F):FLOOKUP(locals t)(strlit "f1")=FLOOKUP(locals s)(strlit "f1") ->
eval t YcOY=eval s YcOY.
Proof. intros H;cbn[YcOY eval];rewrite H;reflexivity. Qed.
Theorem YcOl {F}(start s u:state 64 F)p xs b ls rt q:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YN p(strlit "decode_account_from_leaf")xs ->QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
reached b(set_locals ls(dec_clock s))q u ->YcOW q=true ->
exists x out len,code x=Yi/\reached YcOh x q u/\Ya x YI3 out/\w2n out+56<=scratchStart/\
eval x YcOY=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Visit Mark;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YcOe en u q C Visit Mark)as(st&z&Region&Guard&Tail).
pose proof(YP _ en C _ _ Region)as Cs;destruct(YcOf st z Cs Guard)as(-> &len&Len&Fit).
destruct scan_prefix_shape as(Shape&Clear&Reset&End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en YcNw st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(YcOA start s st p xs decoder_body ls rt YcNw M Base At Here Enter ClearAt eq_refl)as(out&Out&Ext).
destruct(YcOj _ _ _ _ _ Cs Clear Tail Mark)as(mid&Z&After).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Z)Cs)as Cm.
destruct(YcOj _ _ _ _ _ Cm Reset After Mark)as(x&Init&Last).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cm)as Cx.
assert(Scan:reached YcOh x q u).
{ destruct(Ya2 _ _ _ _ Last)as[(Eq&_)|(a&y&Edge&More)].
{ rewrite<-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[exact More|].
match goal with E:evaluate(YcOh,_)=_|- _=>pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)Cx)as Cy end.
pose proof(YaT _ _ no_nested_lane YcOi y _ _ Cy End More);congruence. }
assert(Keep:forall k,k=YI3 \/k=strlit "f1" ->FLOOKUP(locals x)k=FLOOKUP(locals st)k).
{ intros k Name;assert(Bind:framed k YcOg=true/\framed k YcNw=true)by(destruct Name as[->| ->];vm_compute;split;reflexivity).
rewrite(Ybk k YcOg(proj1 Bind)mid x None Init Logic.I);exact(Ybk k YcNw(proj2 Bind)st mid None Z Logic.I). }
exists x,out,len;split;[exact Cx|];split;[exact Scan|split;[unfold Ya;rewrite Keep by(left;reflexivity);exact Out|]].
split;[exact Ext|split;[rewrite(YcOk st x(Keep _(or_intror eq_refl)));exact Len|exact Fit]].
Qed.
End QaMq.

Module QaMr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QxK QAO QFJ QAq QjD Qbl Qay QaZ Qo9 Qdt Qbu Qam QaK QaP QaO.
Import asm.
Import lemmas.
Import panLang.
Import QZ QAO QaCv Qyp QaMl QaMo QFJ QjD Qbx Qfa.
Import asm.
Import panLang.

Import Qab QaMq QaMp Qyp Qwz QqA QU Qa5u QZ.
Definition scan_test:=Cmp Lower(Var Local(strlit "i"))YcOY.
Definition scan_body:=match YcOh with While _ body=>body|_=>Skip end.
Definition YcOm:=Op Sub[Op Sub[YcOY;Const(n2w 1)];Var Local(strlit "i")].
Definition YcOn:exp 64:=Op Add[Var Local YI3;Const(n2w 8);
Panop Mul[panLang.Shift ast.Lsr(Var Local(strlit "pos"))(Const(n2w 3));Const(n2w 8)]].
Definition YcOo:=match scan_body with Dec _ _ _(Dec _ _ _(Seq a _))=>a|_=>Skip end.
Definition YcOp:=match scan_body with Dec _ _ _(Dec _ _ _(Seq _ b))=>b|_=>Skip end.
Example decoder_scan_shape:YcOh=While scan_test scan_body/\
scan_body=Dec(strlit "pos")One YcOm(Dec(strlit "lp")One YcOn(Seq YcOo YcOp)) /\
framed(strlit "f1")scan_body=true/\framed YI3 scan_body=true/\
excludes_site YcOW Y4V YcOp=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YcOY evaluate.
Lemma scan_live {F}(x:state 64 F)len flag:eval x YcOY=Some(ValWord len) ->
eval x scan_test=Some(ValWord flag) ->flag<>n2w 0 ->
exists i,Ya x(strlit "i")i/\w2n i<w2n len.
Proof.
intros L E NZ;cbn[scan_test eval]in E;rewrite L in E.
destruct(FLOOKUP(locals x)(strlit "i"))as[[[i]| | ]|]eqn:I;try discriminate E.
exists i;split;[exact I|].
change(Some(ValWord(if word_lo i len then n2w 1 else n2w 0))=Some(ValWord flag))in E.
rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n len));[assumption|injection E as<-;contradiction].
Qed.
Lemma YcOq {F}(x u:state 64 F)q out len:
code x=Yi ->Ya x YI3 out ->eval x YcOY=Some(ValWord len) ->
reached YcOh x q u ->YcOW q=true ->exists entry i,code entry=Yi/\reached scan_body entry q u/\
Ya entry YI3 out/\eval entry YcOY=Some(ValWord len) /\
Ya entry(strlit "i")i/\w2n i<w2n len.
Proof.
remember(clock x)as k;revert x Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros x ->C Out Len At Mark;rewrite(proj1 decoder_scan_shape)in At.
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(a&y&Edge&More)].
{ rewrite<-Eq in Mark;discriminate Mark. }
inversion Edge;subst.
- match goal with G:eval _ scan_test=_,NZ:_<>n2w 0|- _=>
destruct(scan_live _ _ _ Len G NZ)as(i&I&Small)end.
exists(dec_clock x),i;split;[exact C|];split;[exact More|split;[exact Out|split;[exact Len|split;[exact I|exact Small]]]].
- lazymatch goal with E:evaluate(scan_body,dec_clock ?st)=(?r,?z),Good:?r=None \/?r=Some panSem.Continue|- _=>
assert(Sm:clock z<clock st)by(pose proof(evaluate_clock _ _ _ _ E);cbn[dec_clock set_clock clock]in*;lia);
assert(Flow:resumes r)by(destruct Good as[->| ->];exact Logic.I);
destruct decoder_scan_shape as(Shape&_&F1&Fo&_);
rewrite<-Shape in More;
refine(IH(clock z)Sm z eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ E)C)_ _ More Mark);
[unfold Ya;rewrite(Ybk _ _ Fo _ _ _ E Flow);exact Out|
rewrite(YcOk(dec_clock st)z(Ybk _ _ F1 _ _ _ E Flow));exact Len]end.
Qed.
Lemma YcOr {F}(s:state 64 F)len i:
eval s YcOY=Some(ValWord len) ->Ya s(strlit "i")i ->
eval s YcOm=Some(ValWord((len-n2w 1)-i)%w).
Proof. intros L I;cbn[YcOm eval extra.OPT_MMAP];rewrite L,I;reflexivity. Qed.
Lemma YcOs len i:w2n i<w2n len ->w2n len<=32 ->w2n(((len-n2w 1)-i):word 64)%w<32.
Proof.
intros LT B;assert(P:w2n(len-n2w 1)%w=w2n len-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n len);lia);reflexivity).
rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
Lemma YcOt {F}(s:state 64 F)out pos:
Ya s YI3 out ->Ya s(strlit "pos")pos ->
eval s YcOn=Some(ValWord(out+n2w(8+(w2n pos/8)*8))%w).
Proof.
intros D P;cbn[YcOn eval extra.OPT_MMAP];rewrite D,P.
change(Some(ValWord(out+(n2w 8+(word_lsr pos 3*n2w 8+n2w 0)))%w)=Some(ValWord(out+n2w(8+(w2n pos/8)*8))%w)).
rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n(word_lsr pos 3))at 1;rewrite word_mul_n2w,word_add_n2w,w2n_lsr;reflexivity.
Qed.
End QaMr.

Module QaMs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QxK QAO QFJ QAq QjD Qbl Qay QaZ Qo9 Qdt Qbu Qam QaK QaP QaO.
Import asm.
Import lemmas.
Import panLang.
Import QZ QAO QaCv Qyp QaMl QaMo QFJ QjD Qbx Qfa.
Import asm.
Import panLang.

Import Qab QaMr QaMq QaMp QaMo QZ.
Lemma YcOu {F} k sh e p(s t:state 64 F)q:
reached(Dec k sh e p)s q t ->YcOW q=true ->
exists v,eval s e=Some v/\reached p(set_var k v s)q t.
Proof.
intros At Mark;destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(a&z&Edge&More)].
{ rewrite<-Eq in Mark;discriminate Mark. }
inversion Edge;subst;eauto.
Qed.
Lemma YcOv {F}(s t:state 64 F)e out len i dst:
code s=Yi ->Ya s YI3 out ->w2n out+56<=scratchStart ->
eval s YcOY=Some(ValWord len) ->Ya s(strlit "i")i ->w2n i<w2n len ->w2n len<=32 ->
reached scan_body s(Store(Var Local(strlit "lp"))e)t ->eval t(Var Local(strlit "lp"))=Some(ValWord dst) ->
w2n dst<scratchStart.
Proof.
intros C Out Ext Len I Active Bound At Read;destruct decoder_scan_shape as(_&Body&_&_&End).
rewrite Body in At.
destruct(YcOu _ _ _ _ _ _ _ At eq_refl)as(pos&Pos&Mid).
rewrite(YcOr s len i Len I)in Pos;injection Pos as<-.
set(pos:=((len-n2w 1)-i)%w);set(mid:=set_var(strlit "pos")(ValWord pos)s)in*.
assert(O:Ya mid YI3 out)by(unfold mid,YI3,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(P:Ya mid(strlit "pos")pos)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcOu _ _ _ _ _ _ _ Mid eq_refl)as(lp&Lp&Seq).
change(eval mid YcOn=Some lp)in Lp;rewrite(YcOt mid out pos O P)in Lp;injection Lp as<-.
set(ptr:=(out+n2w(8+(w2n pos/8)*8))%w);set(entry:=set_var(strlit "lp")(ValWord ptr)mid)in*.
assert(Ptr:Ya entry(strlit "lp")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Put:exists rhs,YcOo=Store(Var Local(strlit "lp"))rhs)by(eexists;reflexivity).
assert(Same:t=entry).
{ destruct(Ya2 _ _ _ _ Seq)as[(Bad&_)|(a&z&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ More)as[(_&Eq)|(a&z&Bad&_)];[symmetry;exact Eq|].
destruct Put as(rhs&Eq);rewrite Eq in Bad;inversion Bad.
- match goal with E:evaluate(YcOo,_)=_|- _=>
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)end.
pose proof(YaT _ _ no_nested_lane YcOp z _ _ Cz End More);discriminate. }
subst t;change(FLOOKUP(locals entry)(strlit "lp")=Some(ValWord dst))in Read;rewrite Ptr in Read;injection Read as<-.
assert(Small:w2n pos<32)by exact(YcOs len i Active Bound).
unfold ptr;rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Ext;lia);lia.
Qed.
Theorem YcOw {F}(start s:state 64 F)p args b ls rt:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YN p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
YcOU(set_locals ls(dec_clock s)).
Proof.
intros M Base At Here Enter e u dst Visit Read.
pose proof(YP _ _(proj1 M)_ _ At)as C;pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
destruct(YcOl _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit eq_refl)
as(x&out&len&Cx&Scan&Out&Ext&Len&Bound).
destruct(YcOq x u _ out len Cx Out Len Scan eq_refl)as(entry&i&Ce&In&O&L&I&Active).
exact(YcOv entry u e out len i dst Ce O Ext L I Active Bound In Read).
Qed.
End QaMs.

Module QaMt.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv Qc6 Qgj Qve QaMo Qa7 Qbi QaMl Qva QaMs QiW QaMm.
Definition YcOx f:=YbpP f||bool_decide(f=strlit "htab_set").
Definition YcOy f:=account_writer f&&negb(YcOx f).
Example setter_account_frames:forallb(call_frame_check YcOx YcOy 12 10)YbeX=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcOz input ctxt s0 k en addr initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaI en ->scratchStart<=w2n addr ->
(forall p args,YN p(strlit "htab_set")args ->YcE YaI en(Ymt addr initial)p(strlit "htab_set")args) ->
(forall p args,YN p(strlit "decode_account_from_leaf")args ->
YcE YaI en(Ymt addr initial)p(strlit "decode_account_from_leaf")args) ->
forall p f args,List.In f YbeX ->YN p f args ->
YcE YaI en(Ymt addr initial)p f args.
Proof.
intros D start Root Floor Data Decode p f args Query Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
refine(YbpN YcOx YcOy 12 YaI en addr C initial _ _ 10 p f args
((proj1(forallb_forall _ _))setter_account_frames f Query)Here).
- intros q g xs Hash Call u b ls rt r t Visit Val Enter E Flow;unfold YcOx in Hash;apply orb_true_iff in Hash as[Hash|Setter].
2:{ apply bool_decide_spec in Setter;subst g;exact(Data q xs Call u b ls rt r t Visit Val Enter E Flow). }
unfold YbpP in Hash;apply orb_true_iff in Hash as[Hash|Dec].
2:{ apply bool_decide_spec in Dec;subst g;exact(Decode q xs Call u b ls rt r t Visit Val Enter E Flow). }
apply bool_decide_spec in Hash;subst g.
exact(YbpM start en u t q xs b ls rt r M Base Root Visit Call Enter E Flow
(YiB addr initial)ltac:(intros a Eq;change(a=addr)in Eq;subst;exact Floor)Val).
- intros q u g xs b ls rt Visit Call Class Enter;pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
unfold YcOy in Class;apply andb_true_iff in Class as[Class NoHash].
destruct(Ybo8 _ Class)as[Eq|[Eq|Other]].
+subst g;assert(G:YhL start(strlit "empty_trie_root")).
{ change(YhL s0(strlit "empty_trie_root"));eapply(Y08 _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(Ybo7 start u q xs b ls rt addr M Base G All Call Enter Floor).
+subst g;destruct(Ybnv start M Base(Ybnw _ _ D)q u All)as(buf&Buf&End).
destruct Enter as(vs&A&L&Tick);pose proof(YP _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Ybny(set_locals ls(dec_clock u))buf addr Cu Buf ltac:(lia)).
+unfold account_remaining in Other;apply existsb_exists in Other as(z&In&Eq);apply bool_decide_spec in Eq;subst z.
destruct In as[<-|[<-|[<-|[<-|[]]]]].
*discriminate NoHash.
*discriminate NoHash.
*discriminate NoHash.
*exact(YboS input ctxt s0 k _ _ _ _ _ _ _ addr D Root Visit Call Enter Floor).
Qed.
End QaMt.

Module QaMu.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qck QaT QgM QpO QG QU QbD Qac Qbz.
Open Scope N_scope.

Local Abbreviation root:=QG.entry_call.
Local Abbreviation truncate:= (Yh guestFn_htab_truncate).
Local Abbreviation rollback:= (Yh guestFn_rollback_child_access).
Definition storage_tail:=Seq(YVo 176 272) (panLang.Return(panLang.Const(n2w 0))).
Definition YcP0(f:funname) :=bool_decide(f=strlit "htab_truncate").
Definition YcP1(p:prog 64) :=match p with
|Call _ f _|DecCall _ _ f _ _=>YcP0 f
|_=>false end.
Definition YcP2(p:prog 64) :=match p with
|Dec a One _(Seq(While(Cmp Lower(Var Local b)_)_) (panLang.Return _)) =>
bool_decide(a=strlit "stride" /\ b=strlit "n")
|_=>false end.
Definition YcP3(p:prog 64) :=match p with
|Seq(Call _ f _) (panLang.Return _) =>YcP0 f
|_=>YcP1 p end.

Example truncate_call_catalogue:
YeZ YcP1 root= [YVo 168 264;YVo 176 272].
Proof. vm_compute;reflexivity. Qed.
Example truncate_entry_checks:
forallb(YqF YcP2 YcP0) (functions guestAst)=true/\
forallb(YaG(YhU YcP2(fun _=>false)) (fun _=>true))
(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example rollback_parent_catalogue:
YeZ(YiZ YcP3)root= [rollback;storage_tail].
Proof. vm_compute;reflexivity. Qed.
Example rollback_part_checks:
forallb(YqF YcP3(fun _=>false)) (functions guestAst)=true/\
forallb(YaG(YhU YcP3(YiZ YcP3)) (fun _=>true))
(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque Yi evaluate.
Lemma YcP4 {F} (start s:state 64 F)p:
code start=Yi ->reached root start p s ->YcP3 p=true ->
exists q u,reached root start q u/\ child_run q u p s/\ (q=rollback \/q=storage_tail).
Proof.
intros Code At Part. destruct rollback_part_checks as[Decl Parents].
destruct(Yf8 YcP3(YiZ YcP3) (fun _=>false)
Decl Parents root start s p Code eq_refl eq_refl At Part)
as(q&u&R&Edge& [Mark|(f&args&ls&rt&Bad&_)]).
2:discriminate Bad.
pose proof(Yc5 _ _ _ _ _ Code R Mark)as Found.
rewrite rollback_parent_catalogue in Found. exists q,u;split;[exact R|split;[exact Edge|]]. destruct Found as[<-|[<-|[]]];auto.
Qed.

Lemma YcP5 {F} (start s:state 64 F) :
code start=Yi ->reached root start storage_tail s ->
exists u,reached root start rollback u/\ evaluate(YVo 168 264,u)=(None,s).
Proof.
intros Code At. destruct(YcP4 start s storage_tail Code At eq_refl)
as(q&u&Parent&Edge& [->| ->]);inversion Edge;subst;eauto.
Qed.

Definition YcP6 {F} (start caller:state 64 F) (YwV saved_slot:N) :=
(YwV=168/\ saved_slot=264/\ reached root start rollback caller) \/
(YwV=176/\ saved_slot=272/\
exists before,reached root start rollback before/\ evaluate(YVo 168 264,before)=(None,caller)).

Lemma YcP7 {F} (start caller:state 64 F)site:
code start=Yi ->reached root start site caller ->YcP1 site=true ->
exists ti ni,site=YVo ti ni/\ YcP6 start caller ti ni.
Proof.
intros Code R Mark. pose proof(Yc5 _ _ _ _ _ Code R Mark)as Found.
rewrite truncate_call_catalogue in Found.
destruct Found as[<-|[<-|[]]].
- exists 168,264;split;[reflexivity|left;repeat split].
destruct(YcP4 start caller _ Code R eq_refl)
as(q&u&At&Edge& [->| ->]);inversion Edge;subst;assumption.
- exists 176,272;split;[reflexivity|right;repeat split].
destruct(YcP4 start caller _ Code R eq_refl)
as(q&u&At&Edge& [->| ->]);inversion Edge;subst.
eapply YcP5;eassumption.
Qed.

Example truncate_decl:FLOOKUP Yi(strlit "htab_truncate") =
Some([(strlit "t",One);(strlit "n",One)],(truncate,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YcP8 {F} (s:state 64 F)off v:
eval s(YkV off)=Some v ->exists child,Ya s(strlit "child")child.
Proof.
unfold YkV;cbn[eval extra.OPT_MMAP].
destruct(FLOOKUP(locals s) (strlit "child"))as[[[child]| | ]|]eqn:C;try discriminate.
intro;exists child;exact C.
Qed.

Lemma YcP9 {F} (s:state 64 F)child off value:
Ya s(strlit "child")child ->eval s(YkV off)=Some value ->
memaddrs s(child+n2w off)%w/\ value=ValWord(Yaa(memory s)child off).
Proof.
intros C E. change(eval s(panLang.Load One(increment(strlit "child") (n2w off)))=Some value)in E.
cbn[eval]in E;rewrite(Ybd s _ _ _ C)in E.
cbn[mem_load mem_load_f ValWord is_wf_shape]in E.
destruct(classical_dec _)as[Dom|];[|discriminate E].
rewrite(loaded_word(memory s) (child+n2w off)%w)in E. injection E as<-;auto.
Qed.

Theorem YcPA {F} (start entry:state 64 F) :
code start=Yi ->reached root start truncate entry ->
exists caller child ti ni,
YcP6 start caller ti ni/\ reached root start(YVo ti ni)caller/\
Ya caller(strlit "child")child/\
memaddrs caller(child+n2w ti)%w/\ memaddrs caller(child+n2w ni)%w/\
memory entry=memory caller/\
Ya entry(strlit "t") (Yaa(memory caller)child ti) /\
Ya entry(strlit "n") (Yaa(memory caller)child ni).
Proof.
intros Code R. destruct truncate_entry_checks as[Decl Parents].
destruct(Yf8 YcP2(fun _=>false)YcP0 Decl Parents
root start entry truncate Code eq_refl eq_refl R eq_refl)
as(site&caller&At&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]).
{ discriminate Bad. }
unfold YcP0 in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:YcP1 site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YcP7 start caller site Code At Mark)as(ti&ni& -> &Prefix).
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals&Args&Lookup&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(YkV ti))as[tab|]eqn:T;[|discriminate].
destruct(eval caller(YkV ni))as[saved|]eqn:N;[|discriminate].
injection Args as<-. destruct(YcP8 caller ti tab T)as(child&C).
destruct(YcP9 caller child ti tab C T)as(Dt& ->).
destruct(YcP9 caller child ni saved C N)as(Dn& ->).
unfold lookup_code in Lookup;rewrite(YP _ _ Code _ _ At),truncate_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate].
exists caller,child,ti,ni;repeat split;assumption.
Qed.
End QaMu.

Module QaMv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU QaMu QG QJ QQ QaJt QaJr Qbz QaJY QsB.
Open Scope N_scope.

Definition YcPB {F}(start:state 64 F):=forall caller child ti ni entry,
YcP6 start caller ti ni ->Ya caller(strlit "child")child ->
reached QG.entry_call start(Yh guestFn_htab_truncate)entry ->
memory entry=memory caller ->
let m:=memory caller in let tab:=Yaa m child ti in let saved:=Yaa m child ni in
Ya entry(strlit "t")tab ->Ya entry(strlit "n")saved ->
w2n saved<w2n(Yaa m tab 24) ->Yaa m tab 56<>n2w 0 ->
(exists fuel depth n,rollback_pass_bound fuel depth m tab saved=Some n/\ N.of_nat n<=2^64) \/
YcAk(Yh guestFn_htab_truncate)entry.

Theorem YcPC {F}(start:state 64 F):
code start=Yi ->YcPB start ->
Yb2 QG.entry_call start(Yh guestFn_htab_truncate)(8+Yaa7(2^64)).
Proof.
intros Code Active s r t k At Map Run Done Work.
destruct(YcPA start s Code At)as(c&child&i&j&Prefix&Call&Ch&_&_&Mem&T&N).
set(tab:=Yaa(memory c)child i)in*;set(saved:=Yaa(memory c)child j)in*.
assert(Replay:forall fuel depth n,rollback_pass_bound fuel depth(memory c)tab saved=Some n ->
N.of_nat n<=2^64 ->k<=8+Yaa7(2^64)).
{ intros fuel depth n Calc Cap;rewrite<-Mem in Calc.
pose proof(YcBl s t tab saved fuel depth r k n Map T N Calc Run Done Work)as B.
unfold YcBj,Yaa7 in*;lia. }
destruct(w2n(Yaa(memory c)tab 24)<=?w2n saved)eqn:Paid.
- apply(Replay O O O);[cbn[rollback_pass_bound];rewrite Paid;reflexivity|cbn;lia].
- destruct(classical_dec(Yaa(memory c)tab 56=n2w 0))as[Empty|Live].
+apply(Replay 1%nat O 1%nat);[cbn[rollback_pass_bound];rewrite Paid,Empty;reflexivity|cbn;lia].
+apply N.leb_gt in Paid.
destruct(Active c child i j s Prefix Ch At Mem T N Paid Live)as[(fuel&depth&n&Calc&Cap)|Repairs].
*exact(Replay fuel depth n Calc Cap).
*exact(YcAn _ _ Repairs s r t k(reached_root _ _)Map Run Done Work).
Qed.
End QaMv.

Module QaMw.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI QaAn.
Import alignment.
Lemma YcPD {F} key off width q cap stride d(s t:state 64 F)tab heap ret:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,Yw7 s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
YJX s tab heap cap stride ->
evaluate(YaaN key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(w fin:state 64 F),YJX w tab next cap stride/\ w2n heap+(2*cap+1)*d<=w2n next/\
Yj w tab off=panSem.Word heap/\ aligned 3 next/\ (forall cell,(w2n cell+8<=w2n heap \/w2n Yz<=w2n cell) ->cell<>(tab+n2w off)%w ->memory w cell=memory s cell) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small(Code&T&Loc&N&Hp&Below&Limit)E.
destruct(YbWR key _ _ s t heap _ ret Code Hp Limit(Yabn _ _ _ _ _ N(Width _ Loc))E)
as(u&fin&next&Exact&Lu&Mu&Cu&Hu&Space&Lim&Run&Result).
assert(U:Ya u(strlit "t")tab/\ Yw7 u cap stride/\ Ya u(strlit "ncap") (n2w(2*cap)) /\ Ya u key heap).
{ destruct Loc as(Old&Str);unfold Yw7,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu&Locu&Nu&Dest).
destruct(Ydq _ _ _ _ _(Ymh(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key) (Yez off)_ heap((cap+1)*d)Cu Dest(YaaU _ _ _ _(proj1 Locu) (Width _ Locu))Small Room Copy)as(Lv&Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YAF(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbH _ _ _(Var Local key)_ _(Ybd v _ _(n2w off)Tv)Dv Put)as(_&Slot&Other).
destruct(Ybj _ _ _ _ Put)as(Lw&Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:Yw7 w cap stride)by(unfold Yw7,Ya in*;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yo w next)by(unfold Yo;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold YJX;repeat first[assumption|solve[lia]|split]|].
split;[exact Space|split;[exact Slot|split;[rewrite Exact;apply aligned_align|split;[|auto]]]].
intros cell Low Diff;rewrite Other by exact Diff;rewrite Outside by(destruct Low;[left;lia|right;nia]);rewrite Mu;reflexivity.
Qed.
End QaMw.

Module QaMx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv QaBb QaBd QaO QaDs QaMw.
Theorem YcPE {F}(s t:state 64 F)tab heap cap stride ret:
YJX s tab heap cap stride ->Yjs cap stride ->YjC cap stride ->
evaluate(YPl,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n Yz<=w2n cell) ->
(forall off,YF1 off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Entry Fit Large Run cell Low Apart;unfold YPl in Run.
pose proof Entry as(_&_&_&_&_&Before&Limit).
destruct(YcPD(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry Run)as(nodes&w&fin&Ew&KRoom&_&_&KeepK&R1&F1).
destruct(YcPD(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w fin tab nodes ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew R1)as(order&x&z&Ex&NRoom&_&_&KeepN&R2&F2).
destruct(YcPD(strlit "order")48(panLang.Const(n2w 8))_ cap stride 8 x z tab order ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex R2)as(stop&y&last&Ey&ORoom&_&_&KeepO&R3&F3).
destruct Ey as(_&Ty&_&Ny&_&_&_).
pose proof(YbZk y last tab cap ret Ty Ny R3)as End.
rewrite<-F1,<-F2,<-F3,End,KeepO,KeepN,KeepK;auto;try(apply Apart;unfold YF1;tauto);lia.
Qed.
Theorem YcPF {F}(s t:state 64 F)tab heap cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n Yz<=w2n cell) ->
(forall off,YF1 off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(oldcap&z&R&Body& ->).
rewrite(Ydg _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydg pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YcPE st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YJX;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaMx.

Module QaMy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv QaBh Qec QaDn.
Import Parameters SourceSemantics.
Import QB7 QaBL Q4J QaBy QaBz QjO Qlp QaDo QaH QaDp QaBe QJn QmX Qdj Qjx QaDq QfK QBa QdM.

Import QaBC Qm4 Qlj QaG Ql6 QiG QaDs QaDr Qlw QsS Qa6 QaMx.
Lemma YcPG {F}(s t:state 64 F)tab heap cap stride idx:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
Yan s tab 80(n2w cap) ->Yan s tab 8(n2w stride) ->Yan s tab 64 idx ->
Yjs cap stride ->YjC cap stride ->evaluate(Yuq,s)=(None,t) ->
Yan t tab 64 idx/\(forall cell,(w2n cell+8<=w2n heap \/w2n Yz<=w2n cell) ->
(forall off,YF1 off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Low Lim(Dc&Cap) (Ds&Str) (Dn&Idx)Fit Large E.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
split.
- split;[change(memaddrs mid(tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn|].
pose proof(Yabr en mid tab heap cap stride 64 ret ltac:(auto)Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body)as Keep.
change(Yj mid tab 64=panSem.Word idx);change(Yj mid tab 64=Yj en tab 64)in Keep;exact(eq_trans Keep Idx).
- exact(YcPF en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body).
Qed.
Theorem YcPH {F}(s t:state 64 F)tab heap cap stride next ret:
code s=Yi ->Ya s(strlit "t")tab ->Ydf s tab(n2w 0)next cap stride ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->cap<dimword 64 ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall cell,(w2n cell+8<=w2n heap \/w2n Yz<=w2n cell) ->
(forall off,(YF1 off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run cell Below Apart.
assert(Dist:cell<>(tab+n2w 64)%w)by(apply Apart;right;reflexivity).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydg _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YHK=Some(ValWord(n2w 0)))by(unfold one;cbn[YHK eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Yez 64)=Some n)in Read;rewrite(Ydg _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(Ydq _ _ _ _ _(fun a b r R=>QcK.Yio(If YzS Yuq panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).

destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(Test:eval two YzS=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold YzS;cbn[eval];rewrite(Ydg two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next))as[Grow|No].
- change(evaluate(Yuq,two)=(None,u))in Guard.
destruct(YcPG two u tab heap cap stride next Code T2 Hp Low Lim(conj Dc C) (conj Ds S) (conj Dn Nv)Fit Large Guard)as(Slot&Frame).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxT _ _ _ _ Guard));exact T2).
exact(eq_trans(YbjV u finish tab next ret Tu Slot End cell Dist)(Frame cell Below(fun off H=>Apart off(or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u))in Guard;rewrite evaluate_eqn in Guard;injection Guard as<-.
exact(YbjV two finish tab next ret T2(conj Dn Nv)End cell Dist).
Qed.
End QaMy.

Module QaMz.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT Qa1 Qeg Q9E Qxy QaBJ QaDt Q23 Qlt QaCj QBa QyE QaCO QNA QaCk Q3Z QaDu QBI QgV QaO QaDs QaMy.
Theorem YcPI {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Ydf s tab(n2w 0)idx cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
2<=cap ->cap<w2n idx<=cap+1 ->YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx/\ (exists ns ord,YlW tab ns ord(2*cap) /\w2n heap<=w2n ns/\Yan t tab 40 ns) /\
(forall cell,w2n Yz<=w2n cell ->memory t cell=memory s cell).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y22,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.


assert(Fit:Yjs cap stride/\ YjC cap stride).
{ unfold Yjs,YjC;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacJ entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbYS entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(Yac2 entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold Yac0 in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
pose proof Lz as(Range&_&_&_&_&_&_&_&Ns&_).
destruct(YbbS pre fin tab ns idx bit ret Tp(YaS _ _ _)Bp Ns Tail)as(Id&Domains&Writes).
split;[exact Id|split].
- exists ns,ord;split;[exact Range|]. split;[pose proof Lz as(_&_&Space&_);lia|split].
+change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+pose proof(YbW0 pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia)
(Ydg pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaS _ _ _)Bp Tail)as(_&_&Hdr).
exact(eq_trans(Hdr 40 ltac:(lia))(proj2 Ns)).
- intros cell High;transitivity(memory pre cell).
+change(memory fin cell=memory pre cell);rewrite Writes,YTb;[reflexivity|].
apply(Ybje tab ns ord(2*cap)idx cell Range ltac:(lia));right;destruct Range as(_&NR&OR);lia.
+apply(YcPH entry z tab heap cap stride idx _(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node cell(or_intror High)).
intros off A E;apply(f_equal w2n)in E;unfold YF1 in A;rewrite Yq in E by(pose proof(w2n_lt heap);lia);lia.
Qed.
End QaMz.

Module QaN0.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N QaCc QaCM Qlj Qlp Q2O QJn QaC2 QLY QBa QaCg QaCk Qlt QBI QaDw QgV QaO QaDv Qi9 QaBK QaDx QsS QaMz QaCj.
Theorem YcPJ {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->forall cell,w2n Yz<=w2n cell ->memory t cell=memory s cell.
Proof.
intros(Layout&Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YcPI entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> & (ns&ord&Range&After&Ns) &Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Yez 40)=Some(ValWord ns))by(exact(Ydg pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
intros cell High;transitivity(memory pre cell).
- assert(NodeOut:YvA cell ns((2*cap+1)*32))by(right;destruct Range as(_&NR&OR);lia).
eapply(Ybjg pre fin tab ns ord(2*cap)ni nl n p ret cell Range ltac:(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt heap);lia);lia)NodeOut ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Tp Read(YaS _ _ _));[apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact N]|apply Yat;[discriminate|exact P]|exact Tail].

- exact(Frame cell High).
Qed.
Theorem YcPK {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n Yz<=w2n cell ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5j entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &Globals&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yz)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros cell High;transitivity(memory pre cell).
- assert(Heap:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Globals;exact Hp).
exact(YcPJ pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YQ _ _ _ _ Call M)
ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail cell High).
- apply(YbcI entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia)Pos Lay Call);right;change(w2n Yz)with 2952790016 in High;lia.
Qed.
End QaN0.

Module QaN1.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O QBa QaCh QaCl Qlt QaDy Qi9 QaO QgV QaN0.
Theorem YcPL {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
YCz s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YJ6 s nodes live tag stored bits ->YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n Yz<=w2n cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M T D V Key Cut Leaf Parts Query Opp Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yz)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaL s t Yjy nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 nodes T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell High;change(memory(Yl t)cell=memory(Yl s)cell);rewrite<-Final,<-Fr.
assert(Hpu:Yo u heap)by(change(Yo(Yl u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
destruct(N.lt_ge_cases(w2n next)cap)as[Free|Edge].
- apply(YbcP u fin tab keys nodes order pos size stride cap next i p d value ret LayU ltac:(lia)Pos BN BP Mu Tu Du Vu I P Tail);right;change(w2n Yz)with 2952790016 in High;lia.
- exact(YcPK u fin tab heap keys nodes order pos size stride cap next i p d value ret LayU Hpu Low Lim Min ltac:(lia)Pos BN BP Mu Tu Du Vu I P Tail cell High).
Qed.
End QaN1.

Module Q3h.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O QfK QBa QaCm Qlt QaCk QaDz Qi9 QBI QaE0 Qdz QaO QgV QaN1.
Theorem YcPM {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->YuM s tab nodes order root size pos cap live tag stored ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n Yz<=w2n cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
intros cell High;change(memory(Yl t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range&_&_&_&_&_&_&_&Ns&_).
apply(Ybjq pre fin nodes leaf value(Some(panSem.Return ret))cell).
+apply(Ydg pre tab 40 nodes);[unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+intro Eq;apply(Ybje tab nodes order cap leaf cell Range ltac:(pose proof(Before leaf Live);lia)ltac:(right;destruct Range as(_&NR&OR);lia));exists 8;split;[cbn;tauto|exact Eq].
+exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YbbE _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros cell High;change(memory(Yl t)cell=memory s cell);rewrite Frame.
exact(YcPL pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)Side Opp Path New cell High).
Qed.
Theorem YcPN {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next value key ret:
YvD s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n Yz<=w2n cell ->memory t cell=memory s cell.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Min Hp Low Lim M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Y9M entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(stored leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros cell High;change(memory last cell=memory(Yl s)cell);rewrite<-F0.
apply(YcPM st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdE(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbN s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydf(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(Yo(Yl st0)heap);rewrite F0;exact Hp.
- exact Low.
- exact Lim.
- exact Before.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact High.
Qed.
End Q3h.

Module QaN2.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv Qc6 Qgj Qve QaMo Qa7 Qbi QaMl Qva QaMs QiW QaMm Qad Qae Q3h QcC Qgb Qqr QbQ Qdz QfK.
Definition YcPO {F}(s:state 64 F)(tab:word 64):=exists hp limit size stride,
Yo s hp/\w2n tab+88<=w2n limit/\w2n limit<=w2n hp/\w2n hp<=w2n Yz/\Yky size/\
(Yzt s limit tab size stride YzV \/YHe s limit tab size stride).
Lemma YcPP {F}(s t:state 64 F)field holder tab key addr r:
mapped s ->YDA s field holder tab key ->YcPO s tab ->w2n Yz<=w2n addr ->
evaluate(Yh guestFn_htab_set,s)=(r,t) ->Yaf r ->memory t addr=memory s addr.
Proof.
intros M Fields(hp&limit&size&stride&H&Fit&Floor&Hi&W&Shape)High E Done.
destruct(YcNe s t r(proj1 M)E Done)as(rv& ->).
unfold YDA in Fields;destruct(YTW field)as[[g off]name];destruct Fields as(_&_&_&T&K&V).
destruct Shape as[(ks&ns&ord&half&Lay&Head&Empty&Min&_&_&_&End&_)|(ks&ns&ord&half&pos&next&R&Range&Count&Min&_)].
- apply(YbcK s t tab(n2w 1)size stride ks ns ord(n2w 0)(2*half)_ rv M T V Empty Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay E);right;lia.
- exact(YcPN s t tab hp ks ns ord pos size stride(2*half)next _ key rv R(proj1 Range)(proj2 Range)ltac:(lia)ltac:(lia)H ltac:(lia)Hi M T V K W E addr High).
Qed.
End QaN2.

Module QWO.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb Qb2 QdA QcC QOI QWl.
Section UnionFootprint.
Context {F:Type}(initial start:state 64 F)(src dst:word 64)(size stride lanes:N)(segments:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Reach:reached QG.entry_call initial union_body start.
Hypothesis S:Ya start(strlit "src")src.
Hypothesis D:Ya start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:Yky size.
Hypothesis Str:stride=8*lanes.






End UnionFootprint.
End QWO.

Module Q3p.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl.
Definition YcPQ(small large:word 64->N->Prop):=
forall b len a,small b len ->YB b len a ->exists c n,large c n/\YB c n a.
Lemma YcPR {F}(s:state 64 F)src size small large:
Yblj src size small s ->YcPQ small large ->Yblj src size large s.
Proof.
intros View Cover t Dom Same.
destruct(View t Dom ltac:(intros b n a H A;destruct(Cover b n a H A)as(c&len&C&W);exact(Same c len a C W)))as(cnt&Count&Rows).
exists cnt;split;[exact Count|];intros i I.
destruct(Rows i I)as(ks&stride&ord&leaf&K&S&O&V&Fits&Words).
exists ks,stride,ord,leaf;repeat first[split;[assumption|]|exact Fits].
intros a W;destruct(Words a W)as(b&n&B&A);exact(Cover b n a B A).
Qed.
Theorem YcPS {F}(s:state 64 F)src size(segments:word 64->N->Prop):
w2n src+88<=dimword 64 ->Yan s src 24(n2w 0) ->
(exists b n,segments b n/\YB b n(src+n2w 24)%w) ->Yblj src size segments s.
Proof.
intros Fit[D V] (b&n&B&A)t Dom Same;exists(n2w 0);split.
- split;[rewrite Dom;exact D|unfold Yj in*;rewrite(Same b n _ B A);exact V].
- intros i I;change(w2n i<0)in I;lia.
Qed.
Theorem YcPT {F}(s:state 64 F)src ks ns ord size stride lanes cap pos next segments:
YvD s src ks ns ord size stride cap pos next ->w2n next<=cap ->aligned 3 ks ->stride=8*lanes ->
YcPQ(YtE src ks ns ord cap stride)segments ->Yblj src size segments s.
Proof.
intros R Nx Al St Cov;eapply YcPR;[|exact Cov].
apply(Ybll s src ks ns ord size stride lanes cap pos next _ R Nx Al St);unfold YtE;auto.
Qed.
End Q3p.

Module QaN3.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl.
Definition YcPU tab ks ns ord cap stride(a:word 64):=
exists b len,YtE tab ks ns ord cap stride b len/\YB b len a.
Definition YcPV {F}(st:state 64 F) (tab ks ns ord:word 64) (size stride lanes cap:N) (pos next:word 64)
(Nx:w2n next<=cap)(Al:aligned 3 ks)(Step:stride=8*lanes)(Width:Yky size):heap_assertion.
Proof.
refine {|cells:=YcPU tab ks ns ord cap stride;
holds:=fun mem=>YvD(set_memory mem st)tab ks ns ord size stride cap pos next|}.
intros m m' Same R;apply(Yblm(set_memory m st)(set_memory m' st)tab ks ns ord size stride lanes cap pos next R Nx Al Step Width eq_refl eq_refl).
intros b len a Reg Word;apply Same;exists b,len;auto.
Defined.
End QaN3.

Module QoK.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv QY QaH.

Import Qbo Qih Qa0.
Local Abbreviation Yblv:= (Yh guestFn_htab_new).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Definition YcPW name off:exp 64:=panLang.Load One(YQm name(n2w off)).
Definition YAc off:prog 64:=panLang.Call(Some(None,None))(strlit "htab_union_into")
[YcPW(strlit "bs")off;YcPW(strlit "ts")off].
Definition YYP:list N:=[24;8;40;16;48].
Definition YvK:=match Yh guestFn_merge_tx_into_block with
Seq _(Seq _(Seq _(Seq _(Seq _ tail))))=>tail|_=>panLang.Skip end.
Example installed_union_order:Yh guestFn_merge_tx_into_block=
fold_right(fun off tail=>Seq(YAc off)tail)YvK YYP.
Proof. reflexivity. Qed.
Lemma YcPX {F}(s:state 64 F)name base off tab:
FLOOKUP(globals s)name=Some(ValWord base) ->Yan s base off tab ->
eval s(YcPW name off)=Some(ValWord tab).
Proof.
intros G(D&H);change(eval s(Yba name off)=Some(ValWord tab)).
apply(YKW s(Yfn name off)_ tab(Ydx s _ base off G)D H).
Qed.
Lemma YcPY {F}(s t:state 64 F)off bs ts src dst:
code s=Yi ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) ->
Yan s bs off dst ->Yan s ts off src ->evaluate(YAc off,s)=(None,t) ->
exists en finish ret,child_run(YAc off)s union_body en/\
Ya en(strlit "dst")dst/\Ya en(strlit "src")src/\Yl en=Yl s/\
evaluate(union_body,en)=(Some(panSem.Return ret),finish) /\Yl t=Yl finish.
Proof.
intros Code B T Dest Source Run;destruct(Yc1 s t None _ _ Run)as(p&ls&sh&ret&fin&Enter&E&Frame&_).
pose proof Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP]in Args;rewrite(YcPX s _ bs off dst B Dest),(YcPX s _ ts off src T Source)in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Code,union_decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?x)=_=>exists x,fin,ret end;split;[eapply called_run;exact Enter|].
repeat first[split;[reflexivity|]|split;[exact E|]|exact Frame].
Qed.
End QoK.

Module Qeb.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC.


Import QoK Qbo.
Definition YdX off key:prog 64:=Call(Some(None,None))(strlit "htab_set")
[YcPW(strlit "ts")off;Var Local(strlit key);panLang.Const(n2w 1)].
Definition YmO body:=match body:prog 64 with Seq _ tail=>tail|_=>Skip end.
Example installed_account_marks:
Yh guestFn_get_account_optional=Seq(YdX 8 "addr")(YmO(Yh guestFn_get_account_optional)) /\
Yh guestFn_get_pre_state_account_optional=Seq(YdX 8 "addr")(YmO(Yh guestFn_get_pre_state_account_optional)).
Proof. split;reflexivity. Qed.
Lemma Yk9 {F}(s t:state 64 F)off name base src key:
code s=Yi ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord base) ->
Yan s base off src ->Ya s(strlit name)key ->evaluate(YdX off name,s)=(None,t) ->
exists en fin ret,Ya en(strlit "t")src/\Ya en(strlit "key")key/\Ya en(strlit "value")(n2w 1) /\
Yl en=Yl s/\evaluate(setter,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros C G Cell Key Run;destruct(Yc1 s t None _ _ Run)as(p&ls&sh&ret&fin& (vs&Args&Lookup&Tick) &E&Frame&_).
cbn[extra.OPT_MMAP]in Args;rewrite(YcPX s _ base off src G Cell)in Args.
change(eval s(Var Local(strlit name)))with(FLOOKUP(locals s)(strlit name))in Args.
unfold Ya in Key;rewrite Key in Args;cbn[eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>exists st,fin,ret end;repeat first[split;[reflexivity|]|split;[exact E|]|exact Frame].
Qed.
End Qeb.

Module Qno.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Definition YcPZ:=Call(Some(None,None))(strlit "htab_set")(Ym2 block_reads).

Lemma YoQ {F}(s t:state 64 F)owner tab ret:
code s=Yi ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->Yan s owner 72 tab ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists en fin v key,Yl en=Yl s/\Yl t=Yl fin/\
Ya s(strlit "addr")key/\Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")(n2w 1) /\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),fin).
Proof.
intros C Bs Slot Run.
change(evaluate(Seq YcPZ(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD YcPZ _ _ _ _ eq_refl Run)as(u&Mark&Done).
rewrite evaluate_eqn in Done;injection Done as _<-.
destruct(Yc1 s u None _ _ Mark)as(p&ls&sh&v&fin&Enter&Body&Exit&_).
destruct(Yz6 s block_reads p ls sh C Enter)as(-> &h&actual&key&Fields&Addr).
set(en:=set_locals ls(dec_clock s))in*.
change(YDA en block_reads h actual key)in Fields;pose proof Fields as(G&Dom&Cell&T&K&V).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord h))in G;rewrite Bs in G;injection G as<-.
change(Yj s owner 72=panSem.Word actual)in Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
exists en,fin,v,key;exact(conj eq_refl(conj Exit(conj Addr(conj T(conj K(conj V Body)))))).
Qed.
Theorem YcPa {F}(s t:state 64 F)owner tab frontier size stride ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->Yan s owner 72 tab ->
Yzt s frontier tab size stride YzV ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\YHe t frontier tab size stride/\
forall a,w2n frontier<=w2n a ->memory t a=memory s a.
Proof.
intros M Bs Slot Empty Run.
destruct(YoQ s t owner tab ret(proj1 M)Bs Slot Run)as(en&fin&v&key&Entry&Exit&_&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
change(Yzt(Yl s)frontier tab size stride YzV)in Empty;rewrite<-Entry in Empty.
destruct Empty as(ks&ns&ord&half&Lay&Head&Zero&Min&Ak&An&Ao&End&_).
set(cap:=2*half)in*.
destruct(YbWh en fin tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word(n2w 1))v Me T V Zero Head
ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Body)as(Gl&Ready).
split;[change(globals(Yl t)=globals s);rewrite Exit,<- (f_equal(@globals _ _)Entry:globals en=globals s);exact Gl|split].
- change(YHe(Yl t)frontier tab size stride);rewrite Exit.
exists ks,ns,ord,half,(n2w 1),(n2w 2);split;[exact(YbcU fin tab ks ns ord size stride cap ltac:(unfold cap;lia)Ready)|].
change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in*;repeat split;assumption||lia.
- intros a Bound;change(memory(Yl t)a=memory s a);rewrite Exit,<- (f_equal(@memory _ _)Entry:memory en=memory s).
exact(YbcK en fin tab(n2w 1)size stride ks ns ord(n2w 0)cap _ v Me T V Zero Head
ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Body a(or_intror(N.le_trans _ _ _ End Bound))).
Qed.
End Qno.

Module Qn4.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC.


Import QoK Qbo Qeb QaB.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Y4d:=match Yh guestFn_process_unchecked_system_transaction with Seq _ q=>q|_=>Skip end.
Definition fresh_tx_call:prog 64:=Call(Some(None,None))(strlit "state_fresh_tx")[].
Lemma YcPb {F}(s t:state 64 F)bind sh fn key tail callee psh val ret:
FLOOKUP(code s)fn=Some([(strlit "addr",One)],(callee,psh)) ->Ya s key val ->
evaluate(DecCall bind sh fn[Var Local key]tail,s)=(Some(panSem.Return ret),t) ->
exists en fin v,Ya en(strlit "addr")val/\Yl en=Yl s/\evaluate(callee,en)=(Some(panSem.Return v),fin).
Proof.
intros Decl K Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&z&u&Args&Lookup&Entry&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in K;rewrite K in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Entry with evaluate(_,?st)=_=>exists st,z,v end;split;[reflexivity|split;[reflexivity|exact Entry]].
Qed.
End Qn4.

Module Qc1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qab QaKQ QaQ QaW Qd2 QcF Qay.
Definition fresh_tx_call:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition fresh_tx_site(p:prog 64):=match p with panLang.Call _ f[]=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example fresh_tx_writers_exclusion:forallb(YaG fresh_tx_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fresh_tx_init_exclusion:forallb(YaG fresh_tx_site Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fresh_tx_site_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
fresh_tx_site p=true ->reached QG.entry_call s p u ->Ygd u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YfX YnD)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT fresh_tx_site Yje fresh_tx_init_exclusion YfX(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YfX,?st)=(None,?a) |- _=>
pose proof(YxV st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);
pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);
assert(InitRange:Ygd a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YTD YnD a 0)by
(apply(Yb2I YnD a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YbL2 YnD a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Ybcu YnD a 0 C B Rel fresh_tx_site fresh_tx_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.

Theorem YcPc {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start fresh_tx_call s ->
evaluate(fresh_tx_call,s)=(None,t) ->
exists base stop,FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
Yo t stop/\aligned 3 stop/\w2n base+72<=w2n stop<=w2n Yz/\
records_in_order t base(Yab base(n2w 72))stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(fresh_tx_site_heap start s fresh_tx_call M B eq_refl Site)as(base&Ptr&Low&Fit&Al).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&u&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(YcEX st u base v Ms Ptr(conj Low Fit)Exec)as(Ts&stop&H&A&R&Rows)end.
exists base,stop;split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]].
exact(YbnY u(set_locals(locals s)u)_ _ _ _ eq_refl Rows).
Qed.
End Qc1.

Module QaN4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qjc.
Definition YcPd(w:word 64):=w2n w mod 32.
Lemma YcPe n:YcPd(n2w n)=n mod 32.
Proof.
unfold YcPd;rewrite w2n_n2w;set(d:=dimword 64).
pose proof(N.div_mod n d ltac:(unfold d;discriminate))as D.
replace n with(n mod d+ ((n/d)*576460752303423488)*32)at 2 by(unfold d in*;change(dimword 64)with 18446744073709551616 in*;lia).
rewrite N.mod_add by lia;reflexivity.
Qed.
Lemma YcPf(a b:word 64):YcPd(a+b)%w=(YcPd a+YcPd b)mod 32.
Proof. unfold word_add;rewrite YcPe;unfold YcPd;apply N.add_mod;lia. Qed.
Lemma YcPg(i:word 64):YcPd(i*n2w 32)%w=0.
Proof. unfold word_mul;rewrite YcPe;change((w2n i*32)mod 32=0);apply N.mod_mul;lia. Qed.
End QaN4.

Module QPJ.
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
Import QT QU Qak QgM Qej Qbf QgP Qn8 QaG QaK QY.
Open Scope N_scope.
Import QgT Qae Qaw QaD QN Qa6 Qec.
Local Opaque evaluate Yi.
Import Qad QvH Qgs QaZ QaAo QaAn Qys QaN4.
Import alignment.
Lemma YcPh p chunks:w2n p mod 8=0 ->w2n p+8*chunks+7<dimword 64 ->
w2n(Yab p(n2w(8*chunks)))=w2n p+8*chunks.
Proof.
intros A Room;unfold Yab;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7.
change(dimword 64)with 18446744073709551616 in*;change(2^3)with 8;rewrite !N.mod_small by lia.
pose proof(N.div_mod(w2n p)8 ltac:(lia));pose proof(N.div_mod(w2n p+(8*chunks+7))8 ltac:(lia));pose proof(N.mod_lt(w2n p+(8*chunks+7))8 ltac:(lia));lia.
Qed.
End QPJ.

Module QaN5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YcPi {F}(s t:state 64 F)owner hp src frontier dst stop first later name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->
88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n dst ->
w2n stop<=w2n hp<=w2n Yz ->record_offset later+8<=72 ->
YAq s owner src frontier first ->YAq s owner dst stop later ->
Ya s(strlit name)key ->evaluate(YdX(record_offset first)name,s)=(None,t) ->
globals t=globals s/\YAq t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff(Slot&Sh&First) (Field&Dh&Later)Key Mark.
destruct(Yk9 s t _ _ owner src key(proj1 M)G Slot Key Mark)
as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(Yzt(Yl s)frontier src(record_key_size first)(record_stride first)YzV)in First;rewrite<-Entry in First.
destruct First as(ks&ns&ord&half&Lay&Head&Empty&Min&_&_&_&End&_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(YbWh en fin src(n2w 1) (record_key_size first)(record_stride first)ks ns ord
(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl&_).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->
forall a,YB base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yble en fin src ks ns ord(n2w 0) (record_key_size first)(record_stride first)cap(n2w 1)hp key
(n2w 1)rv base bytes Me Hp ltac:(lia) (proj2 Bound)ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold YnB,YU;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
split;[change(globals(Yl t)=globals(Yl s));rewrite Exit,<-Entry;exact Gl|].
destruct Field as(D&WordAt);split.
- split;[rewrite Dom;exact D|]. unfold Yj;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+exact WordAt.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(YNo s t stop stop dst _ _ _ Later(N.le_refl _)Dom).
intros off Small;unfold Yj;apply(Frame dst 88);try lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaN5.

Module Qa9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Definition YcPj(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "state_init")|_=>false end.
Definition YcPk:=match prefix_target YcPj[] (Yh guestFn_run_attempt)with Some q=>q|_=>Skip end.
Definition Yem:=match YcPk with Seq _ q=>q|_=>Skip end.
Definition Ydj f:=negb(existsb(fun n=>bool_decide(f=strlit n))["state_init";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"main"]).
Example initialized_tail_checked:
YcPj YcPk=true/\ YCI Yem=true/\
output_flow false Yem=true/\checked_output_tails Yem=true/\
keeps_key sk_key Ydj Yem=true/\
forallb(entry_ok sk_key Ydj)(functions guestAst)=true/\
forallb(YaG YbiK QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qa9.

Module Qbk.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa9 QbO QaT.
Section Dominance.
Variables cut target:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint Ye7(p:prog 64):bool:=cut p|| (negb(target p) &&
match p with
|Seq a b|If _ a b=>Ye7 a&&Ye7 b
|While _ b|Dec _ _ _ b=>Ye7 b
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>allowed f&&Ye7 b
|Call _ f _=>allowed f|_=>true end).
Definition cut_entry(item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allowed(fst item)) ||Ye7(fst(snd(snd item))).
Hypothesis closed:forallb cut_entry(functions guestAst)=true.
Lemma YcPl fs f ps q sh:
forallb cut_entry fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(q,sh)) ->
allowed f=true ->Ye7 q=true.
Proof.
intros T D A.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E).
unfold cut_entry in T;cbn[fst snd]in T;rewrite A in T;exact T.
Qed.
Local Opaque guestAst.
Local Transparent Yi.
Lemma YcPm {F}(s:state 64 F)f args b ls rt:
code s=Yi ->QJ.entry_call s f args b ls rt ->allowed f=true ->Ye7 b=true.
Proof.
intros C(vs&_&L&_)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
unfold Yi in D;exact(YcPl(functions guestAst)f ps q sh closed D A).
Qed.
Lemma YcPn {F} p(s:state 64 F)q t:code s=Yi ->child_run p s q t ->
cut p=false ->Ye7 p=true ->Ye7 q=true.
Proof.
intros C Step Off H;destruct Step;try exact H;cbn[Ye7]in H;rewrite Off in H;
apply andb_true_iff in H as[_ H];try exact H.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;destruct(negb _);tauto.
- eapply YcPm;[exact C|eassumption|].
destruct kind as[[dst[[tag[k h]]|]]|];try exact H;apply andb_true_iff in H;tauto.
- eapply YcPm;[exact C|eassumption|];apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
Qed.
Theorem Yfm {F} root(start:state 64 F)p s:
code start=Yi ->Ye7 root=true ->Ye7 p=false ->reached root start p s ->
exists q u,cut q=true/\reached root start q u/\reached q u p s.
Proof.
intros C Init Bad At.
assert(All:forall q u,reached root start q u ->Ye7 q=true \/
exists b v,cut b=true/\reached root start b v/\ reached b v q u).
{ intros q u Visit;induction Visit as[|a x b v Prefix IH Edge];[left;exact Init|].
destruct IH as[Safe|(cmd&en&K&From&Path)].
- destruct(cut a)eqn:K;[right;exists a,x;split;[exact K|split;[exact Prefix|eapply reached_child;[apply reached_root|exact Edge]]]|].
left;exact(YcPn _ _ _ _(YP _ _ C _ _ Prefix)Edge K Safe).
- right;exists cmd,en;split;[exact K|split;[exact From|eapply reached_child;eassumption]]. }
destruct(All _ _ At)as[Q|Passed];[congruence|exact Passed].
Qed.
End Dominance.

Definition Yd3(p:prog 64):bool:=match p with
|Seq Skip(Dec k _ _(Dec n _ _ _))=>bool_decide(k=strlit "txs") &&bool_decide(n=strlit "ntx")
|_=>false end.
Definition YcPo(p:prog 64):bool:=match p with
|Seq(Call _ f _)_=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Definition outside_names(bad:list mlstring)f:=negb(existsb(fun n=>bool_decide(f=n))bad).
Definition YMJ:=outside_names(map strlit
["execute_block";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example unique_initialized_tail:YeZ Yd3 QG.entry_call=[Yem].
Proof. vm_compute;reflexivity. Qed.
Example system_tail_dominance_checked:
forallb(cut_entry Yd3 YcPo YMJ)(functions guestAst)=true/\
Ye7 Yd3 YcPo YMJ QG.entry_call=true/\
Ye7 Yd3 YcPo YMJ Yfc=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qbk.

Module Qf2.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qby QaEp QcG QaN Qe6 Qbd QlA Qae Qad QaS Qag Qah Qcv Qaf QgN Qab Qdt QaB QuX Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcPp:=match Qbd.journal_tail with Seq _ q=>q|_=>Skip end.
Definition YcPq(p:prog 64):=match p with Seq a _=>Ybns a|_=>false end.
Example initializer_to_key:
prefix_target YcPq[] (Yh guestFn_state_init)=Some Qbd.journal_tail.
Proof. vm_compute;reflexivity. Qed.

Theorem YcPr {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)(strlit "sk_buf")=Some(ValWord buf) /\
YaJ(w2n buf+64)(globals t).
Proof.
intros M Base Site Run.
destruct(YgF _ _ _ _ initializer_to_key _ _ _ _ _ Site Run)
as(u&last&Path&At&_&Body).
destruct(Yrs _ _ _ _ _ Path _ _ Body)as(final&E&Eq).
rewrite Run in E;injection E as<-;pose proof(f_equal snd Eq)as G;change(globals t=globals last)in G;rewrite G.
assert(Here:reached QG.entry_call start Ybnr u)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YBN Ybns(proj1 sk_alloc_heap_observer)(proj2 sk_alloc_heap_observer)
eq_refl eq_refl eq_refl start u Ybnr M Base(Ybnk _ _)Here)
as(hp&H&_&Lim&_).
change(evaluate(Seq Ybnr YcPp,u)=(Some(panSem.Return ret),last))in Body.
destruct(YaD Ybnr YcPp u last ret eq_refl Body)as(mid&A&Tail).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M At).
pose proof(YQ _ _ _ _ A Mu)as Mm.
pose proof(proj1 Mu)as C.
unfold Ybnr,Ybni in A;rewrite evaluate_eqn in A;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in A.
destruct(lookup_code(code u)(strlit "alloc")[ValWord(n2w 64)])as[[p[ls rt]]|]eqn:L;[|discriminate A].
destruct(clock u=?0);[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock u)))as[[r|]fin]eqn:Allocate;[destruct r|];try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(YdT st fin(n2w 64)v C eq_refl Allocate)
as(buf&AtHeap&Room&Bound& -> &Mem&Globals)end.
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord buf))in AtHeap;rewrite H in AtHeap;injection AtHeap as<-.
exists hp;split.
- change(FLOOKUP(globals last)sk_key=Some(ValWord hp));rewrite(Yap _ _ sk_alloc_callees(YcPp,set_global sk_key(ValWord hp)(set_locals(locals u)fin)) (proj1 Mm) (eq_refl:keeps_key sk_key QcG.writer_family YcPp=true)_ _ Tail).
change(FLOOKUP(globals fin|+ (sk_key,ValWord hp))sk_key=Some(ValWord hp));rewrite FLOOKUP_UPDATE;reflexivity.
- refine(Y14 _ _ YcPp _ _ eq_refl Mm _ Tail(or_intror(ex_intro _ ret eq_refl))).
exists(Yab hp(n2w 64));split.
+change(FLOOKUP(globals fin|+ (sk_key,ValWord hp))(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 64))));rewrite FLOOKUP_UPDATE,Globals,FLOOKUP_UPDATE;reflexivity.
+exact(conj(Room Lim)Bound).
Qed.
End Qf2.

Module QaN6.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaw QaN QJ QaZ.
Definition YcPs:=Yh guestFn_ssz_split_var_list.
Definition YcPt:=match YcPs with Seq _ q=>q|_=>panLang.Skip end.
Definition count_binding:=match YcPt with Seq _(Dec _ _ _(Seq _ b))=>b|_=>panLang.Skip end.
Definition count_body:=match count_binding with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition YcPu:=match count_binding with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition count_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "count")|_=>false end.
Definition YcPv(p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Definition result_pair:=panLang.RStruct[Var Local(strlit "arr");Var Local(strlit "count")]:exp 64.
Definition YcPw bound(ret:panSem.v 64):=exists a c,ret=panSem.RStruct[a;ValWord c] /\w2n c<bound.
Definition YcPx:=match YcPt with Seq _ q=>q|_=>panLang.Skip end.
Definition YcPy(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "first")|_=>false end.
Definition YcPz:=match YcPx with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition YcQ0:=match YcPx with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition YcQ1 limit:=forall F(s:state 64 F)v,eval s YcPz=Some v ->
exists w,v=ValWord w/\w2n(word_lsr w 2)<limit.
Lemma YcQ2 {F}(s t:state 64 F)ret limit:YcQ1 limit ->
evaluate(YcPt,s)=(Some(panSem.Return ret),t) ->YcPw limit ret.
Proof.
intros Limit E;assert(P0:prefix_target YcPy[]YcPt=Some YcPx)by reflexivity.
destruct(checked_prefix _ _ _ _ P0 _ _ _ _ _(reached_root _ _)E)as(q&fin0&_&_&Enter).
destruct(returned_decl(strlit "first")One YcPz YcQ0 q fin0 ret Enter)as(raw&last0&Raw&Tail&_).
destruct(Limit F q raw Raw)as(first& -> &Small).
assert(P:prefix_target count_mark[strlit "first"]YcQ0=Some count_binding)by reflexivity.
destruct(checked_prefix _ _ _ _ P _ _ _ _ _(reached_root _ _)Tail)as(b&fin&_&Kept&Dec).
assert(Fst:Ya b(strlit "first")first)by(unfold Ya;rewrite(Kept _(or_introl eq_refl));apply YaS).
destruct(returned_decl(strlit "count")One YcPu count_body b fin ret Dec)as(value&z&Read&Body&_).
cbn[YcPu count_binding YcPt YcPs Yh guestFn_ssz_split_var_list body eval]in Read;rewrite Fst in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
assert(Q:prefix_target YcPv[strlit "count"]count_body=Some(panLang.Return result_pair))by reflexivity.
destruct(checked_prefix _ _ _ _ Q _ _ _ _ _(reached_root _ _)Body)as(u&last&_&Slots&Last).
assert(Count:FLOOKUP(locals u)(strlit "count")=Some(ValWord(word_lsr first 2)))by(rewrite(Slots _(or_introl eq_refl));apply YaS).
rewrite evaluate_eqn in Last;cbn[evaluate_body]in Last.
cbn[result_pair eval extra.OPT_MMAP option_map]in Last;destruct(FLOOKUP(locals u)(strlit "arr"))as[a|];[|discriminate Last].
rewrite Count in Last;cbn[option.OPTION_BIND]in Last;destruct(_<=?_)in Last;[injection Last as<- _|discriminate].
exists a,(word_lsr first 2);auto.
Qed.
Theorem YcQ3 {F}(s t:state 64 F)ret limit:0<limit ->YcQ1 limit ->
evaluate(YcPs,s)=(Some(panSem.Return ret),t) ->YcPw limit ret.
Proof.
intros Pos Bound E;change(evaluate(Seq(If(Cmp Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)YcPt,s)=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp Equal(Var Local(strlit "len"))(panLang.Const(n2w 0))))as[[[w]| | ]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip)in E;apply(YcQ2 _ _ _ _ Bound E)].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option_map option.OPTION_BIND]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
exists(ValWord(n2w 0)),(n2w 0);split;[reflexivity|exact Pos].
Qed.
Import QZd.
Lemma YcQ4:YcQ1(2^30).
Proof.
intros F s v E;destruct(installed_split_first F s v E)as(w& -> &Small).
exists w;split;[reflexivity|rewrite w2n_lsr;change(w2n w/4<1073741824);change(w2n w<4294967296)in Small;lia].
Qed.
End QaN6.

Module QaN7.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaw QaN QJ QaZ.
Definition YcQ5(p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Definition YcQ6:=match Yh guestFn_decode_bytes_list with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma YcQ7 {F}(s t:state 64 F)value ret:
FLOOKUP(locals s)(strlit "r")=Some value ->
evaluate(YcQ6,s)=(Some(panSem.Return ret),t) ->ret=value.
Proof.
intros R E.
assert(P:prefix_target YcQ5[strlit "r"]YcQ6=Some(panLang.Return(Var Local(strlit "r"))))by reflexivity.
destruct(checked_prefix _ _ _ _ P YcQ6 s s t ret(reached_root _ _)E)as(b&last&_&Slots&Run).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite(Slots _(or_introl eq_refl)),R in Run;destruct(_<=?_)in Run;congruence.
Qed.
Lemma YcQ8 f ps body sh(vs:list(panSem.v 64))p ls rt:
FLOOKUP Yi f=Some(ps,(body,sh)) ->lookup_code Yi f vs=Some(p,(ls,rt)) ->p=body.
Proof. intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;congruence. Qed.
Lemma YcQ9 {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists entry z:state 64 F,code entry=Yi/\evaluate(Yh guestFn_ssz_split_var_list,entry)=(Some(panSem.Return ret),z).
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&_).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Yh guestFn_ssz_split_var_list,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(YcQ8 _ _ _ _ _ _ _ _ Fn Look)as Eq;subst b.
lazymatch type of Tail with evaluate(_,?bound)=_=>assert(V:FLOOKUP(locals bound)(strlit "r")=Some val)by(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(YcQ7 bound last val ret V Tail)as ->end.
exists(set_locals ls(dec_clock s)),z;split;[exact C|exact Call].
Qed.
Import QaN6.
Theorem YcQA {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists a n,ret=panSem.RStruct[a;ValWord(n2w n)] /\n<1073741824.
Proof.
intros C E;destruct(YcQ9 s t ret C E)as(entry&z&_&Split).
destruct(YcQ3 entry z ret(2^30)eq_refl YcQ4 Split)as(a&c& -> &Small).
exists a,(w2n c);rewrite n2w_w2n;auto.
Qed.
End QaN7.

Module QaN8.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ QaEk QaHV QaHW QpD QMG Qc9 QGz.
Definition db_result:=panLang.Return(Var Local(strlit "t")):prog 64.
Definition db_iter:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq row_loop db_result).
Definition db_iter_price n:=2+(1+(counted_database_work n+2)).
Definition db_count_price n:=2+(1+(Yc2X+(YI Ya6C+(163065+db_iter_price n)))).
Lemma counted_database_iter {F}(s:state 64 F)total:mapped s ->Ya s(strlit "n")total ->
YbL s db_iter(db_iter_price(w2n total)).
Proof.
intros M N r t k E Nt W;unfold db_iter_price;apply(YqP(strlit "i")One(panLang.Const(n2w 0)) (Seq row_loop db_result)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
intros fin0 out0 k0;refine(Yzh row_loop db_result en _ _ _ _ out0 fin0 k0).
- intros o u h;apply(counted_database_rows en u total o h M);apply Yat;[discriminate|exact N].
- intros u Pass;intros o t0 h;apply(@Ye6 F Yc2a Yc2d db_result 2 eq_refl u o t0 h(YQ _ en _ _ Pass M)).
Qed.
End QaN8.

Module QaN9.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ QaEk QaHV QaHW QpD QMG Qc9 QGz QaN7 QaN8 QY QQ7 QcX QJ Qa0B.
Definition witness_database_args off:=[Ykn(strlit "si")off;Ykn(strlit "si")(off+8)].


Import QcS.
Definition YcQB key:=match find_binding key(Yh guestFn_run_attempt)with Some b=>b|None=>panLang.Skip end.
End QaN9.

Module QaNA.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcQC:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq row_loop(panLang.Return(Var Local(strlit "t")))).
Lemma YcQD:Ya6C=DecCall(strlit "t")One(strlit "htab_new")[panLang.Const(n2w 32);Var Local(strlit "cap")]YcQC.
Proof. reflexivity. Qed.
Theorem YcQE {F}(s t:state 64 F)tab keys nodes order cap total base st pad out a ret:
mapped s ->YKP s tab keys nodes order cap 0 ->
Ya s(strlit "n")total ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
2*w2n total+2<=cap ->cap<dimword 64 ->
evaluate(YcQC,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab/\ memory t a=memory s a/\YKP t tab keys nodes order cap(w2n total).
Proof.
intros M Idx Nn T Base St Pad Out As Ap S P O Lo Room Cap Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z& [= <-] &SeqRun& ->).
set(b:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(row_loop,b))as[[r|]u]eqn:Loop in SeqRun.
{ injection SeqRun as ->_;exact(False_rect _(YfQ row_loop eq_refl _ _ _ Loop)). }
assert(Slot:forall k w,k<>strlit "i" ->Ya s k w ->Ya b k w).
{ unfold Ya,b;cbn[set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Tb:Ya b(strlit "t")tab)by(apply Slot;[discriminate|exact T]).
destruct(Ybn1 b u tab keys nodes order cap total base st pad out a M Idx
ltac:(unfold Ya,b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)
(Slot(strlit "n")total ltac:(discriminate)Nn)Tb(Slot(strlit "slice_arr")base ltac:(discriminate)Base)St Pad Out As Ap S P O Lo Room Cap Loop)as(Mem&Final).
pose proof(Ybk(strlit "t")row_loop eq_refl b u None Loop Logic.I)as Fixed.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body eval]in SeqRun;rewrite Fixed,Tb in SeqRun.
destruct(_<=?_)in SeqRun;[|discriminate];injection SeqRun as<- <-.
split;[reflexivity|];split;[exact Mem|].
apply(Ybmo u _ tab keys nodes order cap(w2n total)Final);reflexivity.
Qed.
End QaNA.

Module QaNB.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfG Qa09.
Lemma capacity_test_value {F}(s:state 64 F)n cap:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")cap ->
2*n+2<dimword 64 ->
eval s Ya4Y=Some(ValWord(if w2n cap<? 2*n+2 then n2w 1 else n2w 0)).
Proof.
intros N C Fit;cbn[Ya4Y YO8 Yh guestFn_nodedb_build body eval extra.OPT_MMAP];rewrite C,N.
change(Some(@ValWord 64(if word_cmp Lower cap((n2w 2*n2w n)+(n2w 2+n2w 0))%w then n2w 1 else n2w 0))=Some(ValWord(if w2n cap<? 2*n+2 then n2w 1 else n2w 0))).
cbn[word_cmp];try rewrite(proj1 WORD_ADD_0);try rewrite word_mul_n2w,word_add_n2w;rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit.
destruct(w2n cap<? 2*n+2);reflexivity.
Qed.
Theorem YcQF {F}(s t:state 64 F)n cap ceiling:Ya s(strlit "n")(n2w n) ->
Ya s(strlit "cap")cap ->2*n+2<dimword 64 ->w2n cap<=ceiling ->2*(2*n+2)<=ceiling ->evaluate(YO8,s)=(None,t) ->
exists final,Ya t(strlit "cap")final/\2*n+2<=w2n final<=ceiling/\Ya t(strlit "n")(n2w n).
Proof.
intros Len Cap Fit Hi Max;remember(clock s)as fuel;revert s cap Heqfuel Len Cap Hi;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s cap ->Len Cap Hi Run;change(evaluate(While Ya4Y(Ya4R(strlit "cap")),s)=(None,t))in Run.
rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(capacity_test_value s n cap Len Cap Fit)in Run.
destruct(N.ltb_spec(w2n cap)(2*n+2))as[Small|Room].
- cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite(Ya4S(dec_clock s)(strlit "cap")cap Cap)in Run.
eapply(IH(clock s-1)ltac:(lia) (set_var(strlit "cap")(ValWord(word_lsl cap 1))(dec_clock s)) (word_lsl cap 1)eq_refl);[apply Yat;[discriminate|exact Len]|apply YaS| |exact Run].
change(w2n(n2w(w2n cap*2):word 64)<=ceiling);rewrite w2n_n2w;apply N.le_trans with(w2n cap*2);[apply N.Div0.mod_le|lia].
- injection Run as<-;exists cap;auto.
Qed.
End QaNB.

Module QaNC.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O QfK QBa Qdz QfB QcN Qlt QeT Qqr QhN QpF Qg0 QZ Qad QaH Qae QY Qa1 QfE QaEe QaEf Qbc Q3F QaO Qsw Qex Qcb Qul QaEh Qay Qa0B.
Import Parameters.
Import Qgf QSe QaNB Qa09 QfG QaEo.
Lemma YcQG {F}(s t:state 64 F)n:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")(n2w 4) ->n<1073741824 ->
evaluate(YO8,s)=(None,t) ->
exists cap,Ya t(strlit "cap")(n2w cap) /\2*n+2<=cap<=4294967296/\Ya t(strlit "n")(n2w n).
Proof.
intros N C Limit E;destruct(YcQF s t n(n2w 4)4294967296 N C
ltac:(change(2*n+2<18446744073709551616);lia)ltac:(change(4<=4294967296);lia)ltac:(lia)E)as(w&Out&Bounds&Len).
exists(w2n w);rewrite n2w_w2n;auto.
Qed.
Theorem YcQH {F}(s t:state 64 F)tab n cap ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab<=w2n Yz ->w2n tab mod 8=0 ->
Ya s(strlit "key_len")(n2w 32) ->Ya s(strlit "cap")(n2w cap) ->2*n+2<=cap<=4294967296 ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab/\(exists keys nodes order,YKP t tab keys nodes order cap 0) /\
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M H(Low&High)Al Key Cap Bounds E.
destruct(YbWV s t tab 32 32 cap ret M H Low High Al Key Cap ltac:(lia)
ltac:(change((cap+1)*32<18446744073709551616);lia)eq_refl ltac:(lia)
ltac:(change((cap+1)*32<18446744073709551616);lia)E)as(-> &keys&nodes&order&Lay&Header&Empty).
split;[reflexivity|];split;[exists keys,nodes,order;left;split;[reflexivity|exact(conj Empty(conj Lay Header))]|exact(Ybn8 s t tab _ M H High E)].
Qed.
End QaNC.

Module QaND.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaNA QaNC QaEi Qaw Qad Qae QZ Qa0B Qa3 QiZ QN Qa0 Qbf.
Theorem YcQI {F}(s t:state 64 F)tab cap total base st pad out a ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab<=w2n Yz ->w2n tab mod 8=0 ->
Ya s(strlit "cap")(n2w cap) ->Ya s(strlit "n")total ->Ya s(strlit "slice_arr")base ->
2*w2n total+2<=cap<=4294967296 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
evaluate(Ya6C,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab/\ memory t a=memory s a/\ exists keys nodes order,YKP t tab keys nodes order cap(w2n total).
Proof.
intros M Hp Range Al Cp Nn Base Bounds St Pad Out As Ap S P O Lo Run.
rewrite YcQD in Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(vs&pc&ls&rt&v&mid&z&Args&Look&Call&Fill& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 M),Fn in Look. destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT. subst pc ls rt.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in*end.
destruct(YcQH en mid tab(w2n total)cap v M Hp Range Al eq_refl eq_refl Bounds Call)
as(-> & (keys&nodes&order&Index) &Old).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in*.
assert(Mid:mapped mid)by(exact(YQ _ _ _ _ Call M)).
assert(IndexB:YKP b tab keys nodes order cap 0)by(apply(Ybmo mid b tab keys nodes order cap 0 Index);reflexivity).
assert(Slot:forall k w,k<>strlit "t" ->Ya s k w ->Ya b k w).
{ unfold Ya,b;cbn[set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(G:forall k,call_global_check k(preserves_key k 6)(Yh guestFn_htab_new)=true ->
FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k K;exact(YbG k _(Ybx k 6)_ K en mid _(proj1 M)Call). }
destruct(YcQE b z tab keys nodes order cap total base st pad out a ret Mid IndexB
(Slot(strlit "n")total ltac:(discriminate)Nn)ltac:(unfold Ya,b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)
(Slot(strlit "slice_arr")base ltac:(discriminate)Base)
ltac:(rewrite(G(strlit "keccak_st")eq_refl);exact St)
ltac:(rewrite(G(strlit "keccak_pad")eq_refl);exact Pad)
ltac:(rewrite(G(strlit "mpt_hash_scratch")eq_refl);exact Out)As Ap S P O Lo(proj1 Bounds)
ltac:(change(cap<18446744073709551616);lia)Fill)as(Value&Saved&Final).
split;[exact Value|];split;[exact(eq_trans Saved(Old a Lo))|].
exists keys,nodes,order;apply(Ybmo z _ tab keys nodes order cap(w2n total)Final);reflexivity.
Qed.
End QaND.

Module QaNE.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaNA QaNC QaEi Qaw Qad Qae QZ Qa0B Qa3 QiZ QN Qa0 Qbf QaND QfG QaB Qag.
Theorem YcQJ {F}(s t:state 64 F)tab n base st pad out a ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab<=w2n Yz ->w2n tab mod 8=0 ->
Ya s(strlit "n")(n2w n) ->n<1073741824 ->Ya s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
evaluate(Yh guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab/\ memory t a=memory s a/\ exists cap keys nodes order,
2*n+2<=cap<=4294967296/\ YKP t tab keys nodes order cap n.
Proof.
intros M Hp Range Al Nn Small Base St Pad Out As Ap S P O Lo Run.
change(evaluate(Dec(strlit "cap")One(panLang.Const(n2w 4))(Seq YO8 Ya6C),s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z& [= <-] &Body& ->).
set(b:=set_var(strlit "cap")(ValWord(n2w 4))s)in*.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YO8,b))as[[r|]mid]eqn:Loop in Body.
{ injection Body as ->_;exact(False_rect _(YfQ YO8 eq_refl _ _ _ Loop)). }
rename Body into Tail.
assert(Slot:forall k w,k<>strlit "cap" ->Ya s k w ->Ya b k w).
{ unfold Ya,b;cbn[set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YcQG b mid n(Slot(strlit "n")_ ltac:(discriminate)Nn)
ltac:(unfold Ya,b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Small Loop)as(cap&Cp&Bounds&Count).
pose proof(Yf5(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H))YO8 eq_refl b mid None(proj1 M)Loop)as Data.
pose proof(f_equal fst Data)as Mem;change(memory mid=memory s)in Mem.
pose proof(f_equal snd Data)as G;change(globals mid=globals s)in G.
assert(Size:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small by(change(n<18446744073709551616);lia);reflexivity).
destruct(YcQI mid z tab cap(n2w n)base st pad out a ret(YQ _ _ _ _ Loop M)
ltac:(unfold Yo;rewrite G;exact Hp)Range Al Cp Count
ltac:(unfold Ya;rewrite(Ybk(strlit "slice_arr")YO8 eq_refl b mid None Loop Logic.I);exact(Slot(strlit "slice_arr")_ ltac:(discriminate)Base))
ltac:(rewrite Size;exact Bounds)ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)ltac:(rewrite G;exact Out)As Ap S P O Lo Tail)
as(V&Kept&keys&nodes&order&Idx).
split;[exact V|];split;[change(memory z a=memory s a);rewrite Kept,Mem;reflexivity|].
exists cap,keys,nodes,order;split;[exact Bounds|];rewrite Size in Idx.
apply(Ybmo z _ tab keys nodes order cap n Idx);reflexivity.
Qed.
End QaNE.

Module QaNF.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ QaEk QaHV QaHW QpD QMG Qc9 QGz QaN7 QaN8 QY QQ7 QcX QJ Qa0B QaN9.
Import alignment.
Import QaNE Qae Qad QaEe.
Theorem YcQK {F}(s t:state 64 F)si off n tab st pad out a p ls rt ret:
mapped s ->Ya s(strlit "si")si ->Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->
Yo s tab ->sourceBase<=w2n tab<=w2n Yz ->w2n tab mod 8=0 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
ret=ValWord tab/\memory t a=memory s a/\exists cap keys nodes order,2*n+2<=cap<=4294967296/\YKP t tab keys nodes order cap n.
Proof.
intros M Si Cell Small Hp Range Al St Pad Out As Ap S P O Lo(vs&Args&Look&Fuel)Run.
cbn[witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(Ykn(strlit "si")off))as[arr|]eqn:A;[|discriminate Args].
destruct(Yg0 _ _ _ A)as(base& ->).
destruct(eval s(Ykn(strlit "si")(off+8)))as[v|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(Yg0 _ _ _ B)as(cnt& ->).
pose proof(Ymk _ _ _ _(Ybd _ _ _(n2w(off+8))Si)B)as Match.
change(Yj s si(off+8)=panSem.Word cnt)in Match;rewrite Cell in Match;injection Match as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst p ls rt.
lazymatch type of Run with evaluate(_,?entry)=_=>set(en:=entry)in*end.
exact(YcQJ en t tab n base st pad out a ret M Hp Range Al eq_refl Small eq_refl St Pad Out As Ap S P O Lo Run).
Qed.
End QaNF.

Module QaNG.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ QaEk QaHV QaHW QpD QMG Qc9 QGz QaN7 QaN8 QY QQ7 QcX QJ Qa0B QaN9.
Import alignment.
Import QaNE Qae Qad QaEe QaNF Qa3K QbK Qav Qgh QlA QaS Qdo Qa3 Qc2.
Definition YcQL:=List.fold_left Yqa(List.map strlit
["memzero";"keccak_f1600";"keccak_absorb_block";"keccak256"])Ybca.
Lemma YcQM {F}(s t:state 64 F)low ret:
mapped s ->YaJ low(globals s) ->evaluate(Yh guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
YaJ low(globals t).
Proof.
intros M Floor Run;refine(YpB _(YsE low)YcQL _
(Yh guestFn_nodedb_build)_ s t _ M Floor Run Logic.I).
- exact(Yoz Yqa(@Yso(YaJ low)F)
(@YCx(YaJ low)(YsE low)F)_ _(Ybcb low)).
- vm_compute;reflexivity.
Qed.
Definition Ysp {F}(s:state 64 F)low st pad out:=
Y8 s/\YaJ low(globals s) /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out).
Theorem YcQN {F}(s t:state 64 F)low st pad out args p ls rt ret key:
mapped s ->Ysp s low st pad out ->
QJ.entry_call s(strlit "nodedb_build")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
Ysp(set_var key ret(set_locals(locals s)t))low st pad out.
Proof.
intros M(A&Floor&St&Pad&Out) (vs&Args&L&_)Run.
rewrite(proj1 M)in L;pose proof(Yafh vs p ls rt L(dec_clock s)t ret M A Run)as At.
pose proof L as D;unfold lookup_code in D;rewrite(proj2(proj2 database_declarations))in D;destruct(_&&_)%bool in D;[|discriminate D].
injection D as P _ _;subst p.
assert(G:forall k,call_global_check k(preserves_key k 6)(Yh guestFn_nodedb_build)=true ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(YbG k _(Ybx k 6)_ K(set_locals ls(dec_clock s))t _(proj1 M)Run). }
split;[exact At|];split;[exact(YcQM(set_locals ls(dec_clock s))t low ret M Floor Run)|].
cbn[set_var set_locals globals].
rewrite(G(strlit "keccak_st")eq_refl),(G(strlit "keccak_pad")eq_refl),(G(strlit "mpt_hash_scratch")eq_refl);auto.
Qed.
End QaNG.

Module QaNH.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ QaEk QaHV QaHW QpD QMG Qc9 QGz QaN7 QaN8 QY QQ7 QcX QJ Qa0B QaN9.
Import alignment.
Import QaNE Qae Qad QaEe QaNF Qa3K QbK Qav Qgh QlA QaS Qdo Qa3 Qc2 QaNG.
Theorem YcQO {F}(s t:state 64 F)si off n low high st pad out key p ls rt ret:
mapped s ->Ysp s high st pad out ->Ya s(strlit "si")si ->
Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=low ->w2n pad+136<=low ->w2n out+32<=low ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
let b:=set_var key ret(set_locals(locals s)t)in
mapped b/\Ysp b high st pad out/\
(forall a,low<=w2n a ->w2n a+8<=high ->memory b a=memory s a) /\
(forall k,k<>key ->FLOOKUP(locals b)k=FLOOKUP(locals s)k).
Proof.
intros M W Si V Small As Ap S P O Site Run b.
split;[exact(YQ _ _ _ _ Run M)|].
split;[exact(YcQN s t high st pad out _ p ls rt ret key M W Site Run)|].
split.
- intros a L H;destruct W as((tab&fp&sp& (Hp&_) &Base&Limit&A&B&C&Al&_) & (hp&Ptr&End&Cap) &St&Pad&Out).
rewrite Hp in Ptr;injection Ptr as<-;apply aligned_iff in Al.
exact(proj1(proj2(YcQK s t si off n tab st pad out a p ls rt ret M Si V Small Hp
(conj Base Cap)Al St Pad Out As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Site Run))).
- intros k Ne;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaNH.

Module Qf9.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ QaEk QaHV QaHW QpD QMG Qc9 QGz QaN7 QaN8 QY QQ7 QcX QJ Qa0B QaN9.
Import alignment.
Import QaNE Qae Qad QaEe QaNF Qa3K QbK Qav Qgh QlA QaS Qdo Qa3 Qc2 QaNG QaNH QFN Qfq Qbl Qax.
Definition YcQP:=match YcQB(strlit "codedb")with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example database_bindings_shape:YcQB(strlit "nodedb")=
DecCall(strlit "nodedb")One(strlit "nodedb_build")(witness_database_args 40)
(DecCall(strlit "codedb")One(strlit "nodedb_build")(witness_database_args 56)YcQP).
Proof. reflexivity. Qed.
End Qf9.

Module QaNI.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo Qad Qae QaS QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK Qah QfV Qcb Qa1.
Definition YcQQ {F}(p:prog 64):=forall(s t:state 64 F)(a:word 64)ret,mapped s ->
YaJ(w2n a+8)(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma YcQR {F} key size p:key<>strlit "heap_ptr" ->size<dimword 64 ->
@YbnF F key p ->@YcQQ F(Seq(Ylk key size)p).
Proof.
intros NotHeap Small Tail s t a ret M Floor E;destruct(YaD(Ylk key size)p s t ret eq_refl E)as(u&Do&End).
destruct Floor as(hp&Hp&Low&Hi).
destruct(Ysj s u key size hp(proj1 M)Hp Hi Small Do)as(Room&High&Al&G).
assert(New:YaJ(w2n a+8)(globals u)).
{ exists(Yab hp(n2w size));split;[rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence|lia]. }
rewrite(Tail u t a hp ret(YQ _ _ _ _ Do M)New
ltac:(rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence)Low Hi End).
exact(YbnA Global key(strlit "alloc")_(or_intror eq_refl)s u a M(ex_intro _ hp(conj Hp(conj Low Hi)))Do).
Qed.
Lemma YcQS {F} key p:@YcQQ F p ->@YbnF F key p.
Proof. intros Tail s t a ptr ret M F0 K L Hi E;exact(Tail s t a ret M F0 E). Qed.
Lemma YcQT {F} key name sh args p:
call_global_check key(preserves_key key 6)(Yh guestFn_htab_new)=true ->
@YbnF F key p ->@YbnF F key(DecCall name sh(strlit "htab_new")args p).
Proof.
intros Check Tail s t a ptr ret M Floor K L Hi Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&tab&z&y&_&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as P _ _;subst pc.
set(en:=set_locals ls(dec_clock s))in*;set(b:=set_var name tab(set_locals(locals s)z))in*.
pose proof(Y14 en z(Yh guestFn_htab_new)_(w2n a+8)eq_refl M Floor Call(or_intror(ex_intro _ _ eq_refl)))as Fz.
pose proof(YbG key _(Ybx key 6)_ Check en z _(proj1 M)Call)as G.
change(memory y a=memory s a);rewrite(Tail b y a ptr ret(YQ _ en _ _ Call M)Fz
ltac:(change(FLOOKUP(globals z)key=Some(ValWord ptr));rewrite G;exact K)L Hi Body).
destruct Floor as(hp&Hp&Below&Cap);exact(Ybn8 en z hp _ M Hp Cap Call a Below).
Qed.
Definition root_binding:=match Yh guestFn_state_init with Seq _(Seq _(Seq _(Seq _ p)))=>p|_=>panLang.Skip end.
Definition YcQU:=match root_binding with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Example world_state_unchanged_by_tables:List.forallb(entry_ok(strlit "ws")YRG)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcQV {F}:@YbnF F(strlit "ws")YcQU.
Proof.
unfold YcQU,root_binding,Yh;cbn[guestFn_state_init body].
apply YbnH;[reflexivity|vm_compute;reflexivity|exact world_state_unchanged_by_tables|reflexivity|apply YbnE;reflexivity|].
apply YcQT;[reflexivity|].
apply YbnH;[reflexivity|vm_compute;reflexivity|exact world_state_unchanged_by_tables|reflexivity|apply YbnE;reflexivity|].
apply YcQS;apply(YcQR(strlit "bs")80 YAZ);[discriminate|reflexivity|exact YbnI].
Qed.
End QaNI.

Module QaNJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b QbL Qa1I Qa1E Qa18 Qa0Z Qa0X QnN Qa0Y Qa0 QfU Qa1J Qa1D Q7v Qa10 Qa19 Qa1Y Qav QfR QcK QiS Qa7N Qa7P Qa7G Qgv Qhq QaD Qbc.
Import lemmas.

Definition YcQW:prog 64:=
DecCall(strlit "h")One(strlit "alloc") [panLang.Const(n2w 32)]
(Seq(copy_call(Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32)))
(panLang.Store(increment(strlit "nd") (n2w 24)) (Var Local(strlit "h")))).



Lemma YcQX {F} (s t:state 64 F)hp fp sp root a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "nd")root ->w2n a+8<=w2n hp ->a<>(root+n2w 24)%w ->
evaluate(YcQW,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M P O Nd Below Away E.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u& [= <-] &L&Run&Body& ->).
rewrite(proj1 M)in L.
destruct(YAw(n2w 32)pc ls rt(dec_clock s)z hp fp sp v(proj1 M)P O L Run)
as(-> &Room&Pt&Ot&Mem).
destruct(Ya4 _ _ _ _ Body)as(mid&Copy&Store).
set(start:=set_var(strlit "h") (ValWord hp) (set_locals(locals s)z))in*.
assert(H:Ya start(strlit "h")hp)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:Ya start(strlit "nd")root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(C:code start=Yi)by exact(proj1(YQ _ _ _ _ Run M)).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
destruct(copy_call_range start mid(Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32))hp 32 C H eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(Yab hp(n2w 32)));lia)Copy)as(Loc&Preserve).
assert(R':Ya mid(strlit "nd")root)by(unfold Ya;rewrite Loc;exact R).
assert(H':Ya mid(strlit "h")hp)by(unfold Ya;rewrite Loc;exact H).
destruct(YbH mid u _(Var Local(strlit "h"))_ _(Ybd _ _ _ _ R')H' Store)as(_&_&Other).
change(memory u a=memory s a);rewrite Other by exact Away;rewrite Preserve by(left;exact Below).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaNJ.

Module QaNK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b QbL Qa1I Qa1E Qa18 Qa0Z Qa0X QnN Qa0Y Qa0 QfU Qa1J Qa1D Q7v Qa10 Qa19 Qa1Y Qav QfR QcK QiS Qa7N.
Lemma YcQY {F} (s:state 64 F)hp fp sp a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->Yb86 s(Yh guestFn__decode_witness_node_mpt)a(memory s a).
Proof.
intros M P O Fit Away v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd&z&_&T& ->).
destruct(Yadg _ _ _ _ _ _ _ _ _ _ _ T)as(vs&pc&ls&rt&rv&mid&L&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply YK1 in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact(Yb88 entry hp fp sp a M P O Fit Away _ _ Run)end.
Qed.

Lemma YcQZ {F} (s t:state 64 F)hp fp sp v a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M Ptr Ord E Fit Away.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(Yadg _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_&&_)%bool;[injection L0 as<- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>pose proof(YcQY entry hp fp sp a M Ptr Ord Fit Away _ _ Run)as Kept end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct(YbC _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(Ydq _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbC _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YQ _ _ _ _ Run M))in Look.
destruct(YaCu _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YK1 in Finish;subst endst.
change(memory done0 a=memory s a);rewrite Mem;exact Kept.
Qed.
End QaNK.

Module QaNL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b QbL Qa1I Qa1E Qa18 Qa0Z Qa0X QnN Qa0Y Qa0 QfU Qa1J Qa1D Q7v Qa10 Qa19 Qa1Y Qav QfR QcK QiS Qa7N Qa7P Qa7G QaNJ Qa7Q QaNK Qa0y.
Definition YcQa:prog 64:=If(Cmp NotEqual(Var Local(strlit "nd")) (panLang.Const(n2w 0)))YcQW panLang.Skip.
Lemma YcQb {F} (s t:state 64 F)hp fp sp root a v:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "nd")root ->w2n a+8<=w2n hp ->a<>(root+n2w 24)%w ->
evaluate(Seq YcQa(panLang.Return(Var Local(strlit "nd"))),s)=(Some(panSem.Return v),t) ->
memory t a=memory s a.
Proof.
intros M P O Nd Fit Away E.
assert(Fall:forall(u z:state 64 F)w,evaluate(YcQa,u)<>(Some(panSem.Return w),z)).
{ intros u z w R;exact(Yio YcQa eq_refl _ _ _ R). }
destruct(Ydq _ _ _ _ _ Fall E)as(mid&Prefix&Ret).
apply YK1 in Ret;subst t;change(memory mid a=memory s a).
unfold YcQa in Prefix;rewrite evaluate_eqn in Prefix;cbn[evaluate_body]in Prefix.
destruct(eval s _)as[[[w]| | ]|];try discriminate Prefix;destruct(negb _).
- exact(YcQX s mid hp fp sp root a M P O Nd Fit Away Prefix).
- rewrite evaluate_eqn in Prefix;injection Prefix as<-;reflexivity.
Qed.

Theorem YcQc {F} (s t:state 64 F)hp fp sp v a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M P O E Fit Away.
assert(Low:w2n a<w2n fp)by(destruct O as(_&A&B&_);lia).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&empty&z&u&Args&L&Run&Rest& ->).
rewrite(proj1 M)in L.
assert(Pre:QrC.framed s(set_locals ls(dec_clock s))hp fp sp)
by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(YaFj _ _ _ _ L s _ z hp fp sp empty Pre Run)as Post.
destruct(Y3N _(panLang.Return(panLang.Const(n2w 0)))_ _ _ _ eq_refl Rest)as[Early|DB].
- rewrite evaluate_eqn in Early;cbn[evaluate_body eval]in Early;destruct(_<=?_)in Early;try discriminate Early;injection Early as _<-.
exact(proj2(proj2(proj1(proj2(proj2(proj2 Post)))))a Low).
- destruct(Ya8 _ _ _ _ _ _ _ _ DB)as(vs1&pc1&ls1&rt1&r&looked&u1&A1&L1&R1&Next& ->).
cbn[set_var set_locals code]in L1;rewrite(proj1(proj1 Post))in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(YaFl _ _ _ _ L1 s entry looked hp fp sp r Post R1)as PostDB end.
destruct PostDB as(M1&O1&P1&Below&High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _(proj1 M1)Next)as Decode end.
destruct(Ya8 _ _ _ _ _ _ _ _ Decode)as(vs2&pc2&ls2&rt2&nd&parsed&u2&A2&L2&R2&Cache& ->).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L2;cbn[set_var set_locals code]in L2;rewrite(proj1 M1),D in L2;destruct(_&&_)%bool;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(YcQd:=entry)in R2 end.
pose proof(YcQZ YcQd parsed hp fp sp nd a M1 P1 O1 R2 Fit Away)as Keep.
destruct(Yb8H YcQd parsed hp fp sp nd a M1 P1 O1 R2 Fit Away)as(root&next& -> &Other&H&Rise).
destruct(Yadi YcQd parsed hp fp sp _ M1 P1 O1 R2)as(h&Pt&Ot).
unfold heap_mark in H;rewrite(proj1 Pt)in H;injection H as<-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Nd:Ya start(strlit "nd")root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YcQb start u2 h fp sp root a v(YQ _ _ _ _ R2 M1)Pt Ot Nd ltac:(lia)Other Cache)as End.
change(memory u2 a=memory s a);rewrite End;change(memory parsed a=memory s a);rewrite Keep;exact(proj2(proj2 Below)a Low).
Qed.


Import lemmas.
End QaNL.

Module QaNM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b QbL Qa1I Qa1E Qa18 Qa0Z Qa0X QnN Qa0Y Qa0 QfU Qa1J Qa1D Q7v Qa10 Qa19 Qa1Y Qav QfR QcK QiS Qa7N Qa7P Qa7G QaNJ Qa7Q QaNK Qa0y QaNL QlA QaS Qa3M QbK Qdo QZ Qad.
Theorem YcQe {F} (s t:state 64 F)hp fp sp v:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
YaJ(w2n hp)(globals t).
Proof.
intros M P O E.
assert(Fit:w2n(n2w 0:word 64)+8<=w2n hp)by(destruct O as(L&_);change(2701131776<=w2n hp)in L;change(8<=w2n hp);lia).
assert(Away:(n2w 0:word 64)<>(n2w 0+n2w 24)%w)by discriminate.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&empty&z&u&Args&L&Run&Rest& ->).
rewrite(proj1 M)in L.
assert(Pre:QrC.framed s(set_locals ls(dec_clock s))hp fp sp)
by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(YaFj _ _ _ _ L s _ z hp fp sp empty Pre Run)as Post.
destruct(Y3N _(panLang.Return(panLang.Const(n2w 0)))_ _ _ _ eq_refl Rest)as[Early|DB].
- rewrite evaluate_eqn in Early;cbn[evaluate_body eval]in Early;destruct(_<=?_)in Early;try discriminate Early;injection Early as _<-.
destruct Post as(_&Os& (Hz&_) &_);exists hp;split;[exact Hz|destruct Os as(_&Cap&_);split;[lia|exact Cap]].
- destruct(Ya8 _ _ _ _ _ _ _ _ DB)as(vs1&pc1&ls1&rt1&r&looked&u1&A1&L1&R1&Next& ->).
cbn[set_var set_locals code]in L1;rewrite(proj1(proj1 Post))in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(YaFl _ _ _ _ L1 s entry looked hp fp sp r Post R1)as PostDB end.
destruct PostDB as(M1&O1&P1&Below&High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _(proj1 M1)Next)as Decode end.
destruct(Ya8 _ _ _ _ _ _ _ _ Decode)as(vs2&pc2&ls2&rt2&nd&parsed&u2&A2&L2&R2&Cache& ->).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L2;cbn[set_var set_locals code]in L2;rewrite(proj1 M1),D in L2;destruct(_&&_)%bool;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(YcQd:=entry)in R2 end.
destruct(Yb8H YcQd parsed hp fp sp nd(n2w 0)M1 P1 O1 R2 Fit Away)as(root&next& -> &Other&H&Rise).
destruct(Yadi YcQd parsed hp fp sp _ M1 P1 O1 R2)as(h&Pt&Ot).
unfold heap_mark in H;rewrite(proj1 Pt)in H;injection H as<-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Floor:YaJ(w2n hp)(globals start)).
{ exists h;split;[exact(proj1 Pt)|destruct Ot as(_&Cap&_);split;[exact Rise|exact Cap]]. }
exact(Y14 start u2(Seq YcQa(panLang.Return(Var Local(strlit "nd"))))_(w2n hp)eq_refl(YQ _ YcQd _ _ R2 M1)Floor Cache(or_intror(ex_intro _ _ eq_refl))).
Qed.
End QaNM.

Module Qm1.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo Qad Qae QaS QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK Qah QfV Qcb Qa1 QaNI QaNL QaNM Qav QaK Qa3K Qax Qa50 Qbf.
Definition YcQf {F}(p:prog 64):=forall(s t:state 64 F)a ptr ret,mapped s ->Y8 s ->
sourceBase<=w2n a ->YaJ(w2n a+8)(globals s) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ptr) ->
w2n a+8<=w2n ptr ->w2n ptr<=w2n Yz ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Example decoder_keeps_ws:
List.forallb(entry_ok(strlit "ws")Ynj)(functions guestAst)=true/\
keeps_key(strlit "ws")Ynj(Yh guestFn_decode_witness_to_mpt)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcQg {F}:@YcQf F root_binding.
Proof.
intros s t a ptr ret M(hp&fp&sp&P&O)Base Floor Ws L Hi Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&mid&z&_&Look&Call&Body& ->).
assert(D:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in*end.
lazymatch type of Body with evaluate(_,?zz)=_=>set(b:=zz)in*end.
destruct Floor as(h&H&Fit&Cap);rewrite(proj1 P)in H;injection H as<-.
destruct(YcQe en mid hp fp sp v M P O Call)as(next&Hn&Ge&Top).
assert(Not:a<>(n2w 0+n2w 24)%w)by(intro Eq;rewrite Eq in Base;change(2701131776<=24)in Base;lia).
pose proof(YcQc en mid hp fp sp v a M P O Call Fit Not)as Saved.
destruct decoder_keeps_ws as(Closed&Check).
pose proof(Yap _ _ Closed(_,en) (proj1 M)Check _ _ Call)as G.
change(memory z a=memory s a);rewrite(YcQV b z a ptr ret(YQ _ en _ _ Call M)
ltac:(exists next;split;[exact Hn|lia])ltac:(change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ptr));rewrite G;exact Ws)L Hi Body);exact Saved.
Qed.
Lemma YcQh {F} w e tail:w2n w<128 ->@YcQf F tail ->
@YcQf F(Seq(Store(YQm(strlit "ws")w)e)tail).
Proof.
intros Small Next s t a ptr ret M A Base Floor Ws L Hi E.
set(h:=Store(YQm(strlit "ws")w)e)in*.
destruct(YaD h tail s t ret eq_refl E)as(u&Put&End).
destruct(Ybj _ _ _ _ Put)as(_&G).
assert(Au:Y8 u)by(destruct A as(hp&fp&sp&P&Ord);exists hp,fp,sp;split;[unfold YaL;rewrite G;exact P|exact Ord]).
rewrite(Next u t a ptr ret(YQ _ _ _ _ Put M)Au Base ltac:(rewrite G;exact Floor)ltac:(rewrite G;exact Ws)L Hi End).
exact(YbnE(strlit "ws")w e Small s u a ptr M Floor Ws L Hi Put).
Qed.
Theorem YcQi {F}(s t:state 64 F)a ret:
mapped s ->Y8 s ->sourceBase<=w2n a ->YaJ(w2n a+8)(globals s) ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M A Base Floor Run.
destruct(YaD(Ylk(strlit "ws")40)_ s t ret eq_refl Run)as(u&Alloc&Tail).
destruct Floor as(hp&Hp&Low&Hi).
destruct(Ysj s u _ 40 hp(proj1 M)Hp Hi eq_refl Alloc)as(Room&High&Al&G).
assert(Au:Y8 u)by(exact(Yamf s u M A Alloc)).
assert(Next:@YcQf F(Seq(Store(YQm(strlit "ws")(n2w 0))(Var Local(strlit "nodedb")))
(Seq(Store(YQm(strlit "ws")(n2w 8))(Var Local(strlit "state_root")))
(Seq(Store(YQm(strlit "ws")(n2w 16))(Var Local(strlit "codedb")))root_binding))))by(repeat apply YcQh;try reflexivity;exact YcQg).
rewrite(Next u t a hp ret(YQ _ _ _ _ Alloc M)Au Base ltac:(exists(Yab hp(n2w 40));split;[rewrite G,!FLOOKUP_UPDATE;reflexivity|lia])
ltac:(rewrite G,!FLOOKUP_UPDATE;reflexivity)Low Hi Tail).
exact(YbnA Global(strlit "ws")(strlit "alloc")_(or_intror eq_refl)s u a M(ex_intro _ hp(conj Hp(conj Low Hi)))Alloc).
Qed.
End Qm1.

Module QaNN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QqY QFn QdG Qa6r Qgu QoD QaN QJ QN QU QT Qak QaG Qap Qa6 QaZ QZ QaK QaD QlX QQ Qgp QkY QbF QY Qnu Qzt Qay Qgw.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YcQj {F} g tag e(s t:state 64 F):
evaluate(If g(Raise tag e)panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]|vs|nm vs]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];[|congruence].
destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_&&_)%bool;discriminate.
Qed.

Definition YcQk:=match Yh guestFn_start_child with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end.
Definition YcQl:prog 64:=panLang.Call(Some(None,None))(strlit "frame_open")[Var Local(strlit "cm");Var Local(strlit "kind")].
Definition YcQm:=Seq YcQk(Seq panLang.Skip(Seq YcQl YmC)).



Import QcZ Qnu.
End QaNN.

Module Qwg.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qce QCI QjB Qpe Qph Qbu QbX Qrg QJ Qay Qcx Qm0 Q57 Qag.
Fixpoint is_raise_guard(p:prog 64):bool:=match p with
|panLang.Skip|Raise _ _=>true|If _ l r=>is_raise_guard l&&is_raise_guard r|_=>false end.
Lemma YcQn {F} p:is_raise_guard p=true ->forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) ->completed r ->r=None/\t=s.
Proof.
induction p;cbn[is_raise_guard];intros H st t r E Good;try discriminate H.
- rewrite evaluate_eqn in E;injection E as<- <-;auto.
- apply andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;destruct Good as[Bad|[x Bad]];discriminate Bad].
destruct(negb _);[exact(IHp1 A _ _ _ E Good)|exact(IHp2 B _ _ _ E Good)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval st e);try destruct(_&&_)%bool;injection E as<- <-;destruct Good as[Bad|[x Bad]];discriminate Bad.
Qed.
Lemma YcQo {F} p q(s t:state 64 F)ret:is_raise_guard p=true ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->evaluate(q,s)=(Some(panSem.Return ret),t).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:Body.
- injection E as -> ->;destruct(YcQn p H _ _ _ Body(or_intror(ex_intro _ ret eq_refl)))as(Bad&_);discriminate.
- destruct(YcQn p H _ _ _ Body(or_introl eq_refl))as(_& ->);exact E.
Qed.
Lemma YcQp {F} p q(s t:state 64 F)ret:is_raise_guard p=true ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->evaluate(p,s)=(None,s).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:B.
- injection E as -> ->;destruct(YcQn p H _ _ _ B(or_intror(ex_intro _ ret eq_refl)))as(Bad&_);discriminate.
- destruct(YcQn p H _ _ _ B(or_introl eq_refl))as(_& ->);reflexivity.
Qed.
Definition YcQq:=match Yh guestFn_create_finish with
|Dec _ _ _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
End Qwg.

Module QaNO.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qfq QFN Qax Qaa Qk2 Qab Qtw Qbl Qbx QaHE QY QcX QQ7 QdR QaHG QaNN Qak Qwg QoV.


Definition payload_gas_suffix:=match headers_after with
|Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _ tail))))))=>tail|_=>panLang.Skip end.


Definition array_suffix {F}(a b:prog 64)(s:state 64 F)p u:
code s=Yi ->excludes_site transaction_array_mark outside_array_callers a=true ->
reached(Seq a b)s p u ->transaction_array_mark p=true ->
exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros C X Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.












Lemma guard_zero_on_fallthrough {F} g tag arg(s t:state 64 F):
evaluate(If g(Raise tag arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst;reflexivity|].
cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
End QaNO.

Module QDc.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo Qad Qae QaS QlA Qdo Qa3 QcK QaB Qdd QZ Qaw QAK Qah QfV Qcb Qa1 QaNI QaNL QaNM Qav QaK Qa3K Qax Qa50 Qbf Qab Qm1 Qa3M QaN Qe6 Qch Qbr Qag QJ QbK.
Definition YcQr(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition YcQs(f:funname):=YagC f||Yafe f.
Lemma YcQt {F}:@YN3 F YcQs.
Proof. intros f H;unfold YcQs in H;apply orb_true_iff in H as[V|V];[exact(YagD f V)|exact(Yaff f V)]. Qed.
Theorem YcQu {F}(s t:state 64 F)low ret:
mapped s ->Y8 s ->YaJ low(globals s) ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
Y8 t/\YaJ low(globals t).
Proof.
intros M A Floor Run;split.
- exact(YvZ _ YcQt(Yh guestFn_state_init)ltac:(vm_compute;reflexivity)s t _ M A Run Logic.I).
- set(root:=Yh guestFn_state_init)in*.
assert(Q:prefix_target YcQr[]root=Some root_binding)by reflexivity.
destruct(YgF _ _ _ _ Q root s s t ret(reached_root _ _)Run)as(b&last&Trace&Site&Loc&E).
destruct(YfH _ _ _ _ _ Trace)as(pre&Cut&Data).
set(prefix:=before_mark YcQr root)in*.
pose proof(Y14 s pre prefix _ low ltac:(vm_compute;reflexivity)M Floor Cut(or_introl eq_refl))as F0.
pose proof(YvZ _ Yaff prefix ltac:(vm_compute;reflexivity)s pre _ M A Cut Logic.I)as Ap.
pose proof(f_equal snd Data)as G;change(globals pre=globals b)in G.
destruct Ap as(hp&fp&sp&Ptr&Ord);unfold YaL in Ptr;rewrite G in Ptr,F0.
destruct F0 as(h&H&Bound&Cap);rewrite(proj1 Ptr)in H;injection H as<-.
destruct(Yrs _ _ _ _ _ Trace _ _ E)as(z&Whole&Keep);rewrite Run in Whole;injection Whole as<-.
pose proof(f_equal snd Keep)as EndG;change(globals t=globals last)in EndG;rewrite EndG.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&mid&end_&_&Look&Call&Body& ->).
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(D:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),D in Look;destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in*end.
destruct(YcQe en mid hp fp sp v Mb Ptr Ord Call)as(h&Hp&Lo&Top).
lazymatch type of Body with evaluate(_,?st)=_=>set(b1:=st)in*end.
assert(Available:YaJ low(globals b1))by(exists h;split;[exact Hp|lia]).
exact(Y14 b1 end_ YcQU _ low ltac:(vm_compute;reflexivity) (YQ _ en _ _ Call Mb)Available Body(or_intror(ex_intro _ _ eq_refl))).
Qed.
End QDc.

Module QfC.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ QaEk QaHV QaHW QpD QMG Qc9 QGz QaN7 QaN8 QY QQ7 QcX QJ Qa0B QaN9.
Import alignment.
Import QaNE Qae Qad QaEe QaNF Qa3K QbK Qav Qgh QlA QaS Qdo Qa3 Qc2 QaNG QaNH QFN Qfq Qbl Qax Qf9 Qm1 Qay Qa1 QaNO QG.
Definition YcQv:=match YcQP with Seq _ q=>q|_=>panLang.Skip end.
Definition YGo:=[Var Local(strlit "nodedb");Ykn(strlit "parent")32;Var Local(strlit "codedb")].
Example state_setup_shape:YcQP=Seq(discard "state_init" YGo)YcQv.
Proof. reflexivity. Qed.
Import QDc.
End QfC.

Module Qdb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ.
Example initialized_tail_parent:YpH Yd3 YcPk.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example initialize_then_tail_shape:
YcPk=Seq(Call(Some(None,None))(strlit "state_init")YGo)Yem.
Proof. reflexivity. Qed.
Lemma YkC {F} f args(s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Local Opaque Yem YcPk Yi evaluate.
End Qdb.

Module QdS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YNr {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
exists base stop,88<=w2n base/\ w2n(Yab base(n2w 72))=w2n base+72/\ FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
Yo t stop/\aligned 3 stop/\w2n base+72<=w2n stop<=w2n Yz/\
records_in_order t base(Yab base(n2w 72))stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(fresh_tx_site_heap start s Qc1.fresh_tx_call M B eq_refl Site)as(base&Ptr&Low&Fit&Al).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&u&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(YcEX st u base v Ms Ptr(conj Low Fit)Exec)as(Ts&stop&H&A&R&Rows)end.
exists base,stop;split;[unfold sourceBase in Low;lia|split].
- change 72 with(8*9);apply YcPh;[apply aligned_w2n in Al;exact Al|change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia].
- split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]].
exact(YbnY u(set_locals(locals s)u)_ _ _ _ eq_refl Rows).
Qed.

Lemma YcQw {F}(s:state 64 F)owner lo hi rows row:
List.In row rows ->records_in_order s owner lo hi rows ->
exists tab stop,w2n lo<=w2n tab/\YAq s owner tab stop row/\w2n stop<=w2n hi.
Proof.
revert lo;induction rows as[|r rs IH];intros lo Mem Rows;[contradiction|].
destruct Rows as(tab&stop&L&Table&End&More).
destruct Mem as[<-|InTail];[exists tab,stop;auto|].
destruct(IH stop InTail More)as(q&last&Next&Own&Bound).
destruct Table as(_&Size&_);exists q,last;split;[lia|auto].
Qed.
End QdS.

Module QiB.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC.


Import QoK Qbo Qeb QaB.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QbD Qdi QaY Qn4 Qdn QdS QaW QbE.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yla:=local_tail Y4d.
Definition YF9:=spine_route YLS Yla.
Example system_prefix_to_out:unique_route(seq_second::binding_tail::YF9)YLS system_body Yhe.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcQx {F}(ex ef:state 64 F)target ev:
code ex=Yi ->Ya ex(strlit "addr")target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
exists mark done_,Ya mark(strlit "addr")target/\Yl mark=Yl ex/\
evaluate(YdX 8 "addr",mark)=(None,done_) /\
exists result value,evaluate(YmO(Yh guestFn_get_account_optional),done_)=(Some(panSem.Return value),result).
Proof.
intros Cex A Call.
assert(Get:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Opt:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail(Yh guestFn_ext_code_of)),ex)=(Some(panSem.Return ev),ef))in Call.
destruct(YcPb ex ef _ _ _ _ _ _ _ target ev ltac:(rewrite Cex;exact Get)A Call)
as(get&gf&gv&B&G&Call2).
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(Yh guestFn_get_account)),get)=(Some(panSem.Return gv),gf))in Call2.
assert(Cget:code get=Yi)by(change(code(Yl get)=Yi);rewrite G;exact Cex).
destruct(YcPb get gf _ _ _ _ _ _ _ target gv ltac:(rewrite Cget;exact Opt)B Call2)
as(mark&fin&rv&K&Entry&Body).
rewrite(proj1 installed_account_marks)in Body.
destruct(YaD(YdX 8 "addr")_ _ _ _ eq_refl Body)as(done_&Mark&Tail).
exists mark,done_;split;[exact K|split;[now rewrite Entry,G|split;[exact Mark|eauto]]].
Qed.

Theorem YcQy {F}(start wrapper:state 64 F):
code start=Yi ->reached QG.entry_call start Yhe wrapper ->
exists sys mid ex ef target ev mark after,
reached QG.entry_call start system_body sys/\follows_route(seq_second::binding_tail::YF9)system_body sys Yhe wrapper/\evaluate(Qn4.fresh_tx_call,sys)=(None,mid) /\
Yl ex=Yl mid/\evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
Ya sys(strlit "target")target/\Ya mark(strlit "addr")target/\Yl mark=Yl mid/\evaluate(YdX 8 "addr",mark)=(None,after) /\
exists result value,evaluate(YmO(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result).
Proof.
intros C Site;destruct(YeF _ _ _ _ _ _ system_prefix_to_out C Site)as(sys&At&Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::YF9)
(Seq Qn4.fresh_tx_call Y4d)sys Yhe wrapper)in Steps.
destruct Steps as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yla)
mid Yla z)in Binding.
assert(Cm:code mid=Yi)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YP _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_&&_)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(Ye9 target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
destruct(YcQx entry fin target v Cm eq_refl E)as(mark&after&K&Same&Mark&Tail);
exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(Yc1 sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;assumption.
Qed.
End QiB.

Module Qcw.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC.


Import QoK Qbo Qeb QaB.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qn4 QXl Quz.
Local Abbreviation optional_tail:=(YmO(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import Qno Qam.
Definition block_lookup_tail:=YmO pre.
Definition after_block_read:=match block_lookup_tail with DecCall _ _ _ _(Seq _(Seq _ tail))=>tail|_=>Skip end.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
End Qcw.

Module QzI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Lemma YcQz name:name=strlit "ts" \/name=strlit "bs" ->
forallb(Qah.entry_ok name setter_member)(functions guestAst)=true/\
keeps_key name setter_member(Yh guestFn_record_pre_state_read)=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.
Theorem YcR0 {F}(s t:state 64 F)owner tab heap key ret owns:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->Yan s owner 72 tab ->Ya s(strlit "addr")key ->
YGN s heap tab 20 24(YvH owns tab 24) ->
(forall base bytes,owns base bytes ->88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n heap) ->
(forall a,Ycy key 20 a ->exists base bytes,owns base bytes/\YB base bytes a) ->
w2n key+20<=dimword 64 ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yz ->sourceBase<=w2n tab ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(exists stop,Yo t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yz/\YGN t stop tab 20 24(YvH owns tab 24)) /\
(forall name,name=strlit "ts" \/name=strlit "bs" ->FLOOKUP(globals t)name=FLOOKUP(globals s)name) /\
forall base bytes a,owns base bytes ->YB base bytes a ->memory t a=memory s a.
Proof.
intros M Bs Slot Key Owned Ranges Query Fit Hp Al Limit Tab Run.
destruct(YoQ s t owner tab ret(proj1 M)Bs Slot Run)as(en&fin&v&actual&Entry&Exit&A&T&K&V&Body).
unfold Ya in Key,A;rewrite Key in A;injection A as<-.
assert(Start:mapped en/\Yo en heap/\YGN en heap tab 20 24(YvH owns tab 24)).
{ change(mapped(Yl en) /\Yo(Yl en)heap/\YGN(Yl en)heap tab 20 24(YvH owns tab 24));rewrite Entry;auto. }
destruct Start as(Me&H&In).
destruct(Ybli en fin tab heap key(n2w 1)v 20 24 3 owns In Ranges Query Fit H Al Limit Tab ltac:(unfold Yky;lia)eq_refl Me T K V Body)as(Post&Keep).
split.
- destruct Post as(stop&Ptr&Align&Growth&Table);exists stop;split;[change(Yo(Yl t)stop);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Growth|change(YGN(Yl t)stop tab 20 24(YvH owns tab 24));rewrite Exit;exact Table]]].
- split.
+intros name N;destruct(YcQz name N)as(Closed&Safe);exact(Yap name setter_member Closed(Yh guestFn_record_pre_state_read,s) (proj1 M)Safe _ _ Run).
+intros b n a Seg Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Keep b n a Seg Cell).
Qed.

Lemma YcR1 {F}(s t:state 64 F)owner tab stop row(heap:word 64) (owns:word 64 ->N ->Prop):
memaddrs t=memaddrs s ->YAq s owner tab stop row ->record_offset row+8<=72 ->
owns owner 72 ->owns tab 88 ->
(forall base bytes,owns base bytes ->88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n heap) ->
(forall base bytes a,owns base bytes ->YB base bytes a ->memory t a=memory s a) ->
YAq t owner tab stop row.
Proof.
intros Dom(Slot&Fit&Empty)Small Own Header Ranges Keep.
destruct(Ranges _ _ Own)as(_&_&Bound);destruct(Ranges _ _ Header)as(_&_&BoundTab).
split;[split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite(Keep owner 72 _ Own);[exact(proj2 Slot)|unfold YB;rewrite Yq by(pose proof(w2n_lt heap);lia);lia]]|split;[exact Fit|]].
apply(YNo s t stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Sm;unfold Yj;apply(Keep tab 88 _ Header);unfold YB;rewrite Yq by(pose proof(w2n_lt heap);lia);lia.
Qed.
End QzI.

Module QaNP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qpy.
Section Target.
Variable ptr:word 64.
Variable pos:N.
Hypothesis Pos:pos+8<=176.
Definition target_fact {F}(paid:bool)(s:state 64 F)msg:=mapped s/\Ya s(strlit "m")msg/\Ypq s msg/\ Ya s(strlit "target")ptr/\
(paid=true ->Yj s msg pos=panSem.Word ptr).
Definition target_phase {F} paid ds p:=forall(s last:state 64 F)msg,target_fact paid s msg ->
follows_route ds p s Yhe last ->target_fact true last msg.
Definition target_effect {F} paid next p:=forall(s t:state 64 F)msg,target_fact paid s msg ->evaluate(p,s)=(None,t) ->target_fact next t msg.
Lemma target_sequence {F} paid next a b ds:a<>b ->@target_effect F paid next a ->
@target_phase F next ds b ->@target_phase F paid(seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact(q&u& [= <-] &Edge&Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma target_written {F} paid next s t msg off rhs:
target_fact paid(s:state 64 F)msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->Yj t msg pos=panSem.Word ptr) ->target_fact next t msg.
Proof.
intros(Map&M&Region&Target&_)W Keep;destruct(Ybj _ _ _ _ W)as(L&G).
split;[eapply YQ;eassumption|split;[unfold Ya;rewrite L;exact M|split;[exact(YZP s t msg G Region)|split;[unfold Ya;rewrite L;exact Target|exact Keep]]]].
Qed.
Lemma before_target_store {F} off rhs:@target_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros s t msg H W;eapply target_written;[exact H|exact W|discriminate]. Qed.
Lemma target_write {F}:@target_effect F false true(Store(increment(strlit "m")(n2w pos))(Var Local(strlit "target"))).
Proof.
intros s t msg H W;eapply target_written;[exact H|exact W|intro _H].
exact(proj1(proj2(YbH _ _ _ _ _ _(Ybd _ _ _ _(proj1(proj2 H))) (proj1(proj2(proj2(proj2 H))) :eval s(Var Local(strlit "target"))=Some(ValWord ptr))W))).
Qed.
Lemma later_target_store {F} off e:pos<off<176 ->@target_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply target_written;[exact H|exact W|intro _H].
destruct H as(Map&M& (hp&fp&sp&Ptr&Ord&End) &_&Gas).
specialize(Gas eq_refl);unfold Yj in Gas|-*;rewrite<-Gas.
assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(YrW s t _ _(msg+n2w off)%w(w2n msg+off)Map(Ybd _ _ _ _ M)ltac:(rewrite Yq by lia;lia)W).
rewrite Yq by lia;lia.
Qed.
Lemma target_skip {F}:@target_effect F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as<-;exact H. Qed.
Lemma target_end {F}:@target_phase F true[]Yhe.
Proof. intros s last msg H(_& <-);exact H. Qed.
Lemma target_table {F} key args b ds:key<>strlit "m" ->key<>strlit "target" ->b<>Yh guestFn_htab_new ->
@target_phase F true ds b ->@target_phase F true(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Nt Dist More s last msg(Map&M& (hp&fp&sp&Ptr&Ord&End) &Target&Paid) (q&u& [= <-] &Edge&Steps).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);exfalso;apply Dist;exact(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);
pose proof(proj1(YbDE _ _ _ _ _ _ _(msg+n2w pos)%w L Map B))as Frame;
pose proof(YQ _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next&P&O&Grow&Clean).
eapply More;[|exact Steps];split;[exact Mt|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Target]|].
intro _H;unfold Yj;cbn[set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.

End Target.
Ltac install_target_field:=

repeat first[apply target_end|
eapply target_sequence;[discriminate|first[apply target_write|apply before_target_store|apply later_target_store;first[split;reflexivity|apply N.leb_le;reflexivity]|apply target_skip]|]|
eapply target_table;[apply N.leb_le;reflexivity|discriminate|discriminate|discriminate| ]] .

Lemma YcR2 {F} ptr: @target_phase ptr 24 F false system_field_steps system_fields.
Proof. install_target_field. Qed.
Lemma YcR3 {F} ptr: @target_phase ptr 104 F false system_field_steps system_fields.
Proof. install_target_field. Qed.
End QaNP.

Module QAo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qpy QaNP.
Section Target.
Variable ptr:word 64.
Definition target_fact {F}:= @QaNP.target_fact ptr 24 F.
Definition target_phase {F}:= @QaNP.target_phase ptr 24 F.
Definition target_effect {F}:= @QaNP.target_effect ptr 24 F.
Lemma target_sequence {F} paid next a b ds:a<>b ->@target_effect F paid next a ->
@target_phase F next ds b ->@target_phase F paid(seq_second::ds)(Seq a b).
Proof. apply QaNP.target_sequence;try(apply N.leb_le;reflexivity). Qed.
Lemma target_written {F} paid next s t msg off rhs:
target_fact paid(s:state 64 F)msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->Yj t msg 24=panSem.Word ptr) ->target_fact next t msg.
Proof. apply QaNP.target_written;try(apply N.leb_le;reflexivity). Qed.
Lemma before_target_store {F} off rhs:@target_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. apply QaNP.before_target_store;try(apply N.leb_le;reflexivity). Qed.
Lemma target_write {F}:@target_effect F false true(Store(increment(strlit "m")(n2w 24))(Var Local(strlit "target"))).
Proof. apply QaNP.target_write;try(apply N.leb_le;reflexivity). Qed.
Lemma later_target_store {F} off e:24<off<176 ->@target_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof. apply QaNP.later_target_store;try(apply N.leb_le;reflexivity). Qed.
Lemma target_skip {F}:@target_effect F true true panLang.Skip.
Proof. apply QaNP.target_skip;try(apply N.leb_le;reflexivity). Qed.
Lemma target_end {F}:@target_phase F true[]Yhe.
Proof. apply QaNP.target_end;try(apply N.leb_le;reflexivity). Qed.
Lemma target_table {F} key args b ds:key<>strlit "m" ->key<>strlit "target" ->b<>Yh guestFn_htab_new ->
@target_phase F true ds b ->@target_phase F true(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof. apply QaNP.target_table;try(apply N.leb_le;reflexivity). Qed.

Lemma YcR4 {F}:@target_phase F false system_field_steps system_fields.
Proof. apply QaNP.YcR2. Qed.
End Target.
End QAo.

Module QaNQ.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qhu Qac QJ QaN.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint init_falls_through(p:prog 64):bool:=match p with
|Seq a b=>init_falls_through a&&init_falls_through b|While _ b=>init_falls_through b
|StoreByte _ _=>true|_=>all_returns(fun _=>false)p end.
Lemma YcR5 {F} p:init_falls_through p=true ->@YaMi F(fun _=>False)p.
Proof.
induction p;try solve[intro H;lazymatch goal with|- YaMi _ ?q=>exact(@YL3 F(fun _=>false)(fun _=>False)ltac:(intros x K;discriminate K)q H)end].
- intros _ st0 t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate.
- cbn[init_falls_through];intros H s t v E;apply andb_true_iff in H as(A&B);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[[r|]u]eqn:R;[injection E as -> ->;exact(IHp1 A s t v R)|exact(IHp2 B u t v E)].
- intro H;exact(YaMj _ _ _(IHp H)).
Qed.
Fixpoint initializer_target(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Seq a b=>if init_falls_through a then initializer_target mark b else None
|Dec _ _ _ b=>initializer_target mark b|_=>None end.
Theorem YcR6 {F} mark p target:initializer_target mark p=Some target ->
forall root(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path mark target u p s/\reached root start target u/\evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st t ret At Run;cbn[initializer_target]in Check;
match type of Check with context[if ?x then _ else _]=>destruct x eqn:Marked end;
try solve[injection Check as<-;exists st,t;split;[apply at_mark;exact Marked|auto]|discriminate Check].
- pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[v|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as ->_.
destruct(IHp Check root start _ z ret(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ V Shape))Body)as(u&last&Path&R&B).
exists u,last;split;[eapply after_dec;eassumption|auto].
- destruct(init_falls_through p1)eqn:A;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]v]eqn:E;[injection Run as -> ->;exfalso;exact(YcR5 p1 A st t ret E)|].
destruct(IHp2 Check root start v t ret(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Run)as(u&last&Path&R&B).
exists u,last;split;[eapply after_seq;eassumption|auto].
Qed.
End QaNQ.

Module QqF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import Qp8 QcK QqZ Qq2 QaS Qgh ProtectedGlobal Qdo Qys.
Import Qab Qaa QaNQ QaCo QuX QcG QfM Qcb QaKR Qau QiY Qe6.
Definition YtX:=List.map strlit["beacon_roots_address";"history_storage_address";"withdrawal_request_address";
"consolidation_request_address";"builder_deposit_address";"builder_exit_address"].
Definition YcR7 k(p:prog 64):=match p with
|Seq(Call(Some(Some(Global,g),None))f[Const n])_=>bool_decide(k=g)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)
|_=>false end.
Definition YcR8 k:=match initializer_target(YcR7 k)YAe with Some(Seq _ tail)=>tail|_=>Skip end.
Lemma YcR9 key:List.In key YtX ->
initializer_target(YcR7 key)YAe=Some(Seq(Ylk key 24)(YcR8 key)).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity. Qed.
Definition Y16 k:bool:=
let tail:=YcR8 k in let site:=Seq(Ylk k 24)tail in
forallb(YaG(YcR7 k)QcG.writer_family)(functions guestAst) &&
forallb(YaG(YcR7 k)Yje)(functions guestAst) &&
forallb(entry_ok k YDY)(functions guestAst) &&
keeps_key k YDY tail&&arena_check Ybd1 tail&&
negb(bool_decide(k=strlit "heap_ptr")) &&YcR7 k site.
Example verify_system_target_allocations:forallb Y16 YtX=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcRA {F}(k:mlstring)(s:state 64 F):=exists ptr,
FLOOKUP(globals s)k=Some(ValWord ptr) /\sourceBase<=w2n ptr/\YaJ(w2n ptr+24)(globals s).
Theorem YcRB {F}(start s t:state 64 F)key ret:
List.In key YtX ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YAe s ->evaluate(YAe,s)=(Some(panSem.Return ret),t) ->YcRA key t.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y16 in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcR9 key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcR6 _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(Yrs _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YBN(YcR7 key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(YaD(Ylk key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ysj u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YQ _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yap _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split;[exact Low|]].
exact(YpB _(YsE _)_(Ybd2 _)_ Effects v last _ Mv Floor Tail Logic.I).
Qed.
End QqF.

Module QaNR.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qah QT QN QG QJ Qaf Qao Qck QaT Qdi QaY Qbx QqF Qax QQ Qlm Qq2 ProtectedGlobal Qam QbE.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation checked_name:=(strlit "process_checked_system_transaction").
Local Abbreviation unchecked_name:=(strlit "process_unchecked_system_transaction").
Definition YcRC(is_checked:bool)(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g _ tail)=>bool_decide(f=strlit "state_fresh_tx")&&bool_decide(g=strlit "ext_code_of")&&
match tail with Seq _ _=>is_checked|DecCall _ _ _ _ _=>negb is_checked|_=>false end
|_=>false end.
Definition YcRD is_checked f:=bool_decide(f=if is_checked:bool then checked_name else unchecked_name).
Lemma YcRE b:
forallb(YqF(YcRC b)(YcRD b))(functions guestAst)=true/\
forallb(YaG(YhU(YcRC b)(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. destruct b;vm_compute;split;reflexivity. Qed.
Definition YcRF(p:prog 64):=match p with DecCall _ _ f(Var Local k::_)_|Call _ f(Var Local k::_)=>
bool_decide(f=unchecked_name)&&bool_decide(k=target)|_=>false end.
Definition YY5:=List.hd Skip(YeZ YcRF QG.entry_call).
Definition YcRG:=spine_route YcRF checked.
Example system_forward_ancestry:
YeZ YcRF QG.entry_call=[YY5] /\
unique_route YcRG YcRF checked YY5/\slot_route target YcRG checked=true/\
forallb(fun k=>keeps_key k YDY checked)YtX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcRH is_checked scope k:bool:=
match scope with Global=>existsb(fun g=>bool_decide(g=k))YtX
|Local=>negb is_checked&&bool_decide(k=target)end.
Definition YcRI is_checked(p:prog 64):=let classify f args:=
YcRD is_checked f&&negb(match args with Var scope k::_=>YcRH is_checked scope k|_=>false end)in
match p with Call _ f args|DecCall _ _ f args _=>classify f args|_=>false end.
Lemma YcRJ b:forallb(YaG(YcRI b)(fun _=>true))(functions guestAst)=true.
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma YcRK {F} (b:bool)(start s:state 64 F)p args:
code start=Yi ->reached QG.entry_call start p s ->
YN p(if b then checked_name else unchecked_name)args ->
exists scope k rest,args=Var scope k::rest/\YcRH b scope k=true.
Proof.
intros C At Here;pose proof(YaT _ _(YcRJ b)QG.entry_call start p s C ltac:(destruct b;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
cbn[YcRI]in Good;
assert(Name:YcRD b(if b then checked_name else unchecked_name)=true)by(destruct b;reflexivity);
rewrite Name in Good;cbn[andb]in Good;apply Bool.negb_false_iff in Good.
all:destruct args as[|arg rest];[discriminate Good|destruct arg;try discriminate Good;do 3 eexists;split;[reflexivity|exact Good]].
Qed.
End QaNR.

Module QpM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qah QbC QaNR QT QN QG QJ Qaf Qao QaT Qck Qdi Qbx QaY QqF Qax QQ Qq2 ProtectedGlobal Qam QbE QbD QU Qaa.
Local Opaque evaluate guestAst Yi.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation ch:=(strlit "process_checked_system_transaction").
Local Abbreviation un:=(strlit "process_unchecked_system_transaction").
Definition YcRL(b:bool):=if b then checked else unchecked.
Lemma YcRM {F}(b:bool)(s:state 64 F)scope key rest ls rt ptr:
code s=Yi ->QJ.entry_call s(if b then ch else un)(Var scope key::rest)(YcRL b)ls rt ->
Ya(set_locals ls(dec_clock s))target ptr ->eval s(Var scope key)=Some(ValWord ptr).
Proof.
intros C(vs&A&L&_)Ptr;cbn[extra.OPT_MMAP]in A.
destruct(eval s(Var scope key))as[val|]eqn:Read;[|discriminate A].
destruct(extra.OPT_MMAP(eval s)rest)as[vals|];[injection A as<-|discriminate A].
unfold lookup_code in L;rewrite C in L;destruct b.
- assert(Fn:FLOOKUP Yi ch=Some([(target,One)],(checked,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as Loc _|discriminate L].
subst ls;change(Some val=Some(ValWord ptr))in Ptr;exact Ptr.
- assert(Fn:FLOOKUP Yi un=Some([(target,One);(strlit "data",One);(strlit "data_n",One)],(unchecked,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as Loc _|discriminate L];subst ls.
destruct vals as[|v1[|v2 rem]];change(Some val=Some(ValWord ptr))in Ptr;exact Ptr.
Qed.
Lemma YcRN {F} (b:bool)(start u:state 64 F)ptr:
code start=Yi ->reached QG.entry_call start(YcRL b)u ->Ya u target ptr ->
exists site caller scope key rest,reached QG.entry_call start site caller/\
YN site(if b then ch else un)(Var scope key::rest) /\YcRH b scope key=true/\
eval caller(Var scope key)=Some(ValWord ptr) /\globals u=globals caller.
Proof.
intros C At Ptr;destruct(YcRE b)as(D&Parents).
destruct(Yf8(YcRC b)(fun _=>false)(YcRD b)D Parents QG.entry_call start u(YcRL b)
C ltac:(destruct b;reflexivity)ltac:(destruct b;reflexivity)At ltac:(destruct b;reflexivity))
as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YcRD in Name;apply bool_decide_spec in Name;subst fn.
destruct(YcRK b start caller site args C Visit Here)as(scope&key&rest& -> &Good).
exists site,caller,scope,key,rest;split;[exact Visit|split;[exact Here|split;[exact Good|split;[|reflexivity]]]].
exact(YcRM b caller scope key rest ls rt ptr(YP _ _ C _ _ Visit)Enter Ptr).
Qed.
Lemma YcRO b k:YcRH b Global k=true ->List.In k YtX.
Proof. intro H;apply existsb_exists in H as(g&In&Eq);apply bool_decide_spec in Eq;now subst. Qed.
Theorem YcRP {F}(start s:state 64 F)ptr:
code start=Yi ->reached QG.entry_call start unchecked s ->Ya s target ptr ->
exists key,List.In key YtX/\FLOOKUP(globals s)key=Some(ValWord ptr).
Proof.
intros C At Ptr;destruct(YcRN false start s ptr C At Ptr)as(site&caller&scope&key&rest&Visit&Here&Good&Arg&G).
destruct scope.
- change(bool_decide(key=target)=true)in Good;apply bool_decide_spec in Good;subst key.
assert(Mat:YcRF site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct system_forward_ancestry as(Catalog&Unique&Safe&Stable).
pose proof(Yc5 _ _ _ _ _ C Visit Mat)as Member;rewrite Catalog in Member;destruct Member as[<-|[]].
destruct(YeF _ _ _ _ _ _ Unique C Visit)as(entry&Entry&Steps).
pose proof(Yl6 _ _ _ _ target entry caller Unique Safe(YP _ _ C _ _ Entry)Steps)as Slot.
change(FLOOKUP(locals caller)target=Some(ValWord ptr))in Arg;rewrite Slot in Arg.
destruct(YcRN true start entry ptr C Entry Arg)as(p&u&sc&k&args&V&Call&Allow&A&Gl).
destruct sc;[discriminate Allow|].
pose proof(YcRO true k Allow)as Key;exists k;split;[exact Key|].
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations k Key)as Check.
unfold Y16 in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite G,(proj2(Yak _ _ Closed _ _ _ _(YP _ _ C _ _ Entry)
((proj1(forallb_forall _ _))Stable k Key)(YdO _ _ _ _ _ Steps))),Gl;exact A.
- exists key;split;[exact(YcRO false key Good)|rewrite G;exact Arg].
Qed.
End QpM.

Module Qfs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbl Qp8 QJ Qaf QT QN Qaa QaCo Qq2 QaCp Qax QG Qau QQ Qam Qbo Qac QaL Qgq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YcRQ {F} n p(s t:state 64 F):
evaluate(fst(split_sequence n p),s)=(None,t) ->reached p s(snd(split_sequence n p))t.
Proof.
revert p s t;induction n as[|n IH];intros p s t Run.
- change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as<-;apply reached_root.
- destruct p;try solve[change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as<-;apply reached_root].
cbn[split_sequence]in*;destruct(split_sequence n p2)as[a b]eqn:Parts;cbn[fst snd]in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[res|]mid]eqn:E;[discriminate Run|].
specialize(IH p2 mid t);rewrite Parts in IH;refine(Yn _ _ _ _ _ _ _(IH Run)).
eapply reached_child;[apply reached_root|apply seq_right_run;exact E].
Qed.
Definition YHr(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g _ _)=>bool_decide(f=strlit "state_fresh_tx")&&bool_decide(g=strlit "ext_code_of")
|_=>false end.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Example before_system_fork:forallb(YaG YHr YPk)(functions guestAst)=true/\
init_spine YHr YPk 13 Yo7=true/\
snd(split_sequence 13 Yo7)=Seq Y48 YCJ/\YHr sys=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcRR {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start sys s ->
exists u v ret last,reached QG.entry_call start YAe u/\evaluate(YAe,u)=(Some(panSem.Return ret),v) /\
globals last=globals v/\reached YCJ last sys s/\code last=Yi.
Proof.
intros C Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct before_system_fork as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybcx _ _ 13 Yo7 main sys s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcRQ 13 Yo7 main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y48 YCJ)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YP _ _ C _ _ From).
destruct(Ya2 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _ Closed Y48 _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y48,x)=(None,_) |- _=>destruct(Yc1 x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YAe,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact(f_equal(@globals 64 F)Frame)|split;[exact Rest|exact(YP _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
End Qfs.

Module QpH.
Import Base Classical.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Ast.
Import Qah Qcs Qfs QqF Qq2 QT QN QG QQ QJ Qax Qft Ql3 Qla QcY QcG Qdx QbN Qao QaM Qlm ProtectedGlobal Qae QaS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Example sys_heap_checks:
forallb(YaG YHr QcG.writer_family)(functions guestAst)=true/\
excludes_site YlQ YDY YCJ=true/\YjS[]YCJ=true/\YhI YCJ=true/\
forallb(fun k=>keeps_key k YDY YCJ)YtX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcRS {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->
List.In key YtX ->YcRA key s.
Proof.
intros M B At Member;destruct(YcRR start s(proj1 M)At)as(en&mid&ret&last&Reach&Run&Globals&Post&C).
destruct(YcRB start en mid key ret Member M B Reach Run)as(ptr&Ptr&Low&Floor).
destruct sys_heap_checks as(Table&NoInit&Marks&Pure&All).
destruct output_floor_checks as(_&Closed&_).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y16 in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_&_) &Stable) &_) &_) &_) &_).
exists ptr;split.
- rewrite(proj2(Yak _ _ Stable _ _ _ _ C((proj1(forallb_forall _ _))All key Member)Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(Ym9 YCJ last(w2n ptr+24)C _ YHr Table Marks Pure _ _ _ Post(proj2(proj2(proj2 before_system_fork)))).
+intros p u args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
+change(YaJ(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End QpH.

Module QvI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs Qaa QfQ QrR Qkh Qiq QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qaf QaX Qbe Qyu Qai QxD QbH Qcz QlR QaCt Qfa Qud Qdi Qde Qcn.
Definition YcRT p:=Ybdj p||YbQP p.
Example message_alloc_excludes_writers:forallb(YaG YcRT YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example message_alloc_excludes_initializers:forallb(YaG YcRT Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcRU {F}(s u:state 64 F)p lower:
mapped s ->base_addr s=n2w sourceBase ->
YD QG.entry_call s lower ->YC QG.entry_call s lower ->
YcRT p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y8 u.
Proof.
apply(YkR YcRT s u p lower message_alloc_excludes_writers message_alloc_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma YLH {F}(start:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9i start lower.
Proof. intros M B U P p s H At Low;destruct H as[H|H];subst p;lazymatch type of At with reached _ _ ?q _=>exact(YcRU start s q lower M B U P eq_refl At Low)end. Qed.
End QvI.

Module QaNS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw.
Definition system_fields:=match YbSK with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YLS system_fields.
Import QaM Qpy QAo QpM QpH QqF QiB Qbx QvI Qai QbH Qud Qaa Qab QbC QaNP.
Local Lemma YcRV {F} ptr: @QaNP.target_phase ptr 32 F false Qpy.system_field_steps Qpy.system_fields.
Proof. QaNP.install_target_field. Qed.
Theorem YcRW {F}(start last:state 64 F)msg lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yhe last ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->
exists ptr,Ya last(strlit "target")ptr/\sourceBase<=w2n ptr/\Ypq last msg/\Yj last msg 24=panSem.Word ptr/\Yj last msg 32=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M;pose proof(proj1 Map0)as C.
destruct(YcQy start last C Site)as(sys&mid&ex&ef&ptr&ev&mark&after&Root&Route&_&_&_&Target&_).
destruct(YcRP start sys ptr C Root Target)as(key&Member&Actual).
destruct(YcRS start sys key Map0 B Root Member)as(other&G&Low&Floor);rewrite Actual in G;injection G as<-.
assert(Last:Ya last(strlit "target")ptr).
{ unfold Ya;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YP _ _ C _ _ Root)Route);exact Target. }
destruct(YeF _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdO _ _ _ _ _ Steps)as Reach.
pose proof(YaE _ _ _ _ Reach)as Order.
pose proof(YLH start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 YbSW),(proj2 YbSW)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YQ _ _ _ _ B Map)as Mu;
destruct(YbSA st _ _(proj1 Map)Arena B)as(m& -> &Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:QaNP.target_fact ptr 24 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
assert(Fact32:QaNP.target_fact ptr 32 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(YcRV ptr entry last m Fact32 Rest)as(_&_&_&_&Rec).
destruct(QaNP.YcR2 ptr entry last m Fact Rest)as(_&Ml&R&_&Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exists ptr;exact(conj Last(conj Low(conj R(conj(Cell eq_refl)(Rec eq_refl))))).
Qed.
End QaNS.

Module QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Definition Ysn {F}(s:state 64 F)owner tab stop:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\YAq s owner tab stop code_row.




Definition YcRX {F}(s:state 64 F)(owner tab:word 64):=exists bs block frontier,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72 block/\Yzt s frontier block 20 24 YzV/\
w2n frontier<=w2n(owner+n2w 40)%w/\w2n frontier<=w2n tab.
Lemma YcRY {F}(s t:state 64 F)owner tab stop ret:
mapped s ->Ysn s owner tab stop ->YcRX s owner tab ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ysn t owner tab stop.
Proof.
intros M(Ts& (Dom&Handle) &Fit&Table) (bs&block&frontier&Bs&Slot&Empty&Lower&Before)Run.
destruct(YcPa s t bs block frontier 20 24 ret M Bs Slot Empty Run)as(Gl&Live&Keep).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Same.
split;[rewrite Gl;exact Ts|split;[split;[rewrite Same;exact Dom|unfold Yj;rewrite Keep by exact Lower;exact Handle]|split;[exact Fit|]]].
apply(YNo s t stop stop tab _ _ _ Table(N.le_refl _)Same);intros off Sm;unfold Yj;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt stop);lia);lia].
Qed.
Import QaNS Qaf Qbx QaM QbH Qai Qb7.
End QeK.

Module Qek.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qio Qlb QkH Qc1 QdS Qaf Qav.


Definition older_words {F}(s t:state 64 F)(base:word 64):=forall a,88<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a.
End Qek.

Module QaNT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI QiS QdU QaK Qad QaAF Qm2 QaZ QaG Qdt Qae.
Local Opaque evaluate Yi.
Import alignment.
Import Qa5o Qa5n QNK.
Theorem YcRZ {F}(s t:state 64 F)te ret:
code s=Yi ->Yo s te ->aligned 3 te ->w2n te+200<=dimword 64 ->
evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord te/\YauV t te 25.
Proof.
intros C H Align Fit E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdT st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(YtR _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YK1 in End;subst last;unfold Yo in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hp;rewrite H in Hp;injection Hp as<-.
split;[reflexivity|].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YWj in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
change(YauV z te 25).
refine(Yaug 200 _ z te _ ltac:(vm_compute;reflexivity)eq_refl _ _ Align Fit Clear).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord te) |+ (strlit "n",ValWord(n2w 200)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Corollary YcRa {F}(s t:state 64 F)te ret:
code s=Yi ->Yo s te ->aligned 3 te ->w2n te+200<=dimword 64 ->
evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord te/\Yj t te 152=panSem.Word(n2w 0).
Proof.
intros C H A Room Run;destruct(YcRZ s t te ret C H A Room Run)as[Result Words].
split;[exact Result|exact(Words 19 eq_refl)].
Qed.
End QaNT.

Module Q9F.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI QiS QdU QaK Qad QaAF Qm2 QaZ QaG Qdt Qae.
Local Opaque evaluate Yi.
Import QdL Qdi QeB QaNT.
Definition YcRb:=match find_binding(strlit "te")(Yh guestFn_process_unchecked_system_transaction)
with Some(DecCall _ _ _ _ b)=>b|_=>Skip end.
Definition YcRc:=List.repeat seq_second 5.
Section Setup.
Context {F:Type}(te sender target:word 64).
Definition YcRd(s:state 64 F):=Ya s(strlit "te")te/\ Ya s(strlit "target")target/\
FLOOKUP(globals s)(strlit "vm_system_address")=Some(ValWord sender) /\Yo s(Yab te(n2w 200)) /\Yj s te 152=panSem.Word(n2w 0).
Definition YcRe ds p:=forall s t,YcRd s ->follows_route ds p s YbSK t ->YcRd t.
Lemma setup_store_step ds p off rhs:off<=88 ->p<>Store(increment(strlit "te")(n2w off))rhs ->
w2n te+200<=dimword 64 ->
(forall s v,YcRd s ->eval s rhs=Some v ->N.of_nat(List.length(flatten v))<=4) ->
YcRe ds p ->YcRe(seq_second::ds)(Seq(Store(increment(strlit "te")(n2w off))rhs)p).
Proof.
intros Small Diff Room Width More s last H(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
destruct H as(T&K&G&Heap&Z);apply(More u last);[|exact Tail].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybj _ _ _ _ W)as[L Gl];
destruct(YLh _ _ s u None _ 32(Ybd s _ te(n2w off)T)
ltac:(rewrite Yq by lia;lia)ltac:(intros v V;pose proof(Width s v(conj T(conj K(conj G(conj Heap Z))))V);lia)W)as(_&Keep)end.
unfold YcRd,Ya,Yj,Yo in*;rewrite L,Gl,Keep;[auto|right;rewrite !Yq by lia;lia].
Qed.
Lemma YcRf(s:state 64 F)a v:eval s(panLang.Load(Comb[One;One;One;One])a)=Some v ->
N.of_nat(List.length(flatten v))<=4.
Proof.
cbn[eval];destruct(eval s a)as[[[w]| |]|];intro E;try discriminate E.
destruct(is_wf_shape _ _)eqn:Q in E;try discriminate E.
pose proof((proj1 mem_loads_some_shape_eq)_ _ _ _ _ _ E)as Sh.
assert(Len:forall(xs:list(panSem.word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)
by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,length_flatten_eq_size_of_shape;rewrite Sh;reflexivity.
Qed.
Lemma YcRg:w2n te+200<=dimword 64 ->YcRe YcRc YcRb.
Proof.
intro Room;unfold YcRb,YcRc;cbn[List.repeat].
repeat first[apply setup_store_step;[lia|discriminate|exact Room| |]|
solve[intros s v(T&K&G&Z)E;first[change(FLOOKUP(globals s)(strlit "vm_system_address")=Some v)in E;rewrite G in E;injection E as<-;change(1<=4);lia
|change(FLOOKUP(locals s)(strlit "target")=Some v)in E;unfold Ya in K;rewrite K in E;injection E as<-;change(1<=4);lia
|eapply YcRf;exact E|injection E as<-;change(1<=4);lia]]].
intros s t H(_& <-);exact H.
Qed.
End Setup.
End Q9F.

Module QaNU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI QiS QdU QaK Qad QaAF Qm2 QaZ QaG Qdt Qae.
Local Opaque evaluate Yi.
Import QdL Qdi QeB QaNT.
Import alignment.
Import SourceSemantics.
Import Q9F QNK QEH Qcv Qdy QbI Qau Qaj Qab Qbx QiB.
Definition YcRh:=DecCall(strlit "te")One(strlit "te_new")[]YcRb.
Definition YcRi:=binding_tail::YcRc.
Definition YcRj:=YNH YbSL YLS.
Example environment_message_route:unique_route YcRi YcRj YcRh YbSK.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcRk {F}(s t:state 64 F)te ret:
code s=Yi ->Yo s te ->w2n te<=scratchStart ->
evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
w2n te+200<=w2n(Yab te(n2w 200))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdT st u(n2w 200)val C eq_refl B)as(p&Old&Space&Lim&_)end.
change(Yo s p)in Old;unfold Yo in Old,Hp;rewrite Hp in Old;injection Old as<-.
exact(conj(Space Hi)Lim).
Qed.
Local Opaque guestAst.
Theorem YcRl input ctxt s0 k last target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start YbSK last ->
Ya last(strlit "target")target ->
exists te,Ya last(strlit "te")te/\sourceBase<=w2n te/\w2n te+200<=scratchStart/\aligned 3 te/\
Yj last te 152=panSem.Word(n2w 0) /\Yo last(Yab te(n2w 200)) /\w2n te+200<=w2n(Yab te(n2w 200)).
Proof.
intros D start At Last.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YeF _ _ _ _ _ _ environment_message_route(proj1 M)At)as(s&Site&Path).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Target:Ya s(strlit "target")target).
{ unfold Ya in Last|-*;rewrite(Yl6 _ _ _ _(strlit "target")_ _ environment_message_route ltac:(vm_compute;reflexivity) (proj1 Me)Path)in Last;exact Last. }
destruct(Ybx7 start s YcRh M Base eq_refl Site)as(te&Hp&Lo&Hi&Al).
destruct Path as(q&b& [= <-] &Edge&Tail).
destruct(Yl4 _ _ _ _ _ _ _ _ s b environment_message_route(proj1 Me)Edge)as(pc&ls&rt&ret&z& (vs&Args&Lookup&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn Lookup)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YbxA st z ret(proj1 Me)Run)as(p&Old&Eq&Next&Space);
change(Yo s p)in Old;unfold Yo in Old;rewrite Hp in Old;injection Old as<-;
pose proof(YcRk st z te ret(proj1 Me)Hp Hi Run)as Bounds;
destruct(YcRa st z te ret(proj1 Me)Hp Al ltac:(change(dimword 64)with 18446744073709551616;change(w2n te<=2952790016)in Hi;lia)Run)as[->Zero]end.
lazymatch type of Tail with follows_route _ _ ?entry _ _=>set(b:=entry)in*end.
assert(Rb:reached QG.entry_call start YcRb b)by(eapply reached_child;[exact Site|exact Edge]).
assert(Sender:YhL b(strlit "vm_system_address")).
{ apply(YqJ _ _ _ _ _ Rb);change(YhL s0(strlit "vm_system_address")).
eapply(Y08 _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
destruct Sender as(sender&Sender).
assert(Fields:YcRd te sender target b).
{ split;[unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Target.
- exact(conj Sender(conj Next Zero)). }
destruct(YcRg te sender target ltac:(change(dimword 64)with 18446744073709551616;change(w2n te<=2952790016)in Hi;lia)b last Fields Tail)as(AtTe&_&_&HpLast&Value).
exists te;split;[exact AtTe|split;[exact Lo|split;[lia|auto 6]]].
Qed.
End QaNU.

Module Qf1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qah QbC QaNR QT QN QG QJ Qaf Qao QaT Qck Qdi Qbx QaY QqF Qax QQ Qq2 ProtectedGlobal Qam QbE QbD QU Qaa.
Local Opaque evaluate guestAst Yi.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation ch:=(strlit "process_checked_system_transaction").
Local Abbreviation un:=(strlit "process_unchecked_system_transaction").
Import QpM.
Theorem YcRm {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start unchecked s ->
exists t d n,Ya s target t/\Ya s(strlit "data")d/\Ya s(strlit "data_n")n.
Proof.
intros C At;destruct(YcRE false)as(D&Parents).
destruct(Yf8(YcRC false)(fun _=>false)(YcRD false)D Parents QG.entry_call start s(YcRL false)
C eq_refl eq_refl At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YcRD in Name;apply bool_decide_spec in Name;subst fn.
destruct Enter as(vs&_&Lookup&_);unfold lookup_code in Lookup;rewrite(YP _ _ C _ _ Visit)in Lookup.
assert(Fn:FLOOKUP Yi un=Some([(target,One);(strlit "data",One);(strlit "data_n",One)],(unchecked,One)))by(vm_compute;reflexivity).
rewrite Fn in Lookup;change(YcRL false)with unchecked in Lookup.
destruct(_&&_)%bool eqn:Shapes in Lookup;[|discriminate Lookup].
pose proof(f_equal(fun x=>match x with Some(_, (l,_))=>l|None=>ls end)Lookup)as Loc;cbn iota beta in Loc;subst ls.
apply andb_true_iff in Shapes as(_&Sh);apply bool_decide_spec in Sh.
inversion Sh as[|a x b xs X Rest];subst;inversion Rest as[|a y b ys Y Tail];subst;inversion Tail as[|a z b zs Z Nil];subst;inversion Nil;subst.
destruct(Ye9 _(eq_sym X))as[t ->];destruct(Ye9 _(eq_sym Y))as[d ->];destruct(Ye9 _(eq_sym Z))as[n ->].
exists t,d,n;repeat split;reflexivity.
Qed.

Import QiB QaNU Q9F QeB.
Definition before_message:=seq_second::binding_tail::YcRi.
Example argument_path:unique_route before_message YcRj unchecked YbSK.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcRn {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start YbSK s ->
exists t d n c len,Ya s target t/\Ya s(strlit "data")d/\Ya s(strlit "data_n")n/\
FLOOKUP(locals s)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord len]).
Proof.
intros C At;destruct(YeF _ _ _ _ _ _ argument_path C At)as(sys&Site&Route).
destruct(YcRm _ _ C Site)as(t&d&n&T&D&N).
pose proof(YP _ _ C _ _ Site)as Cs.
assert(Keep:forall key,List.In key[target;strlit "data";strlit "data_n"] ->
FLOOKUP(locals s)key=FLOOKUP(locals sys)key).
{ intros key[<-|[<-|[<-|[]]]];eapply(Yl6 _ _ _ _ _ _ _ argument_path);first[exact Cs|exact Route|vm_compute;reflexivity]. }
destruct Route as(q&mid& [= <-] &First&q2&after& [= <-] &Binding&Rest).
assert(Cm:code mid=Yi)by(eapply Yfb;[exact Cs|exact First]).
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local target]Yla)
mid Yla after)in Binding.
assert(Ca:code after=Yi)by(eapply Yfb;[exact Cm|exact Binding]).
pose proof(Yl6 _ _ _ _(strlit "code")_ _ environment_message_route ltac:(vm_compute;reflexivity)Ca Rest)as KeptCode.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cm Fn L)as Bad;discriminate Bad end.
- match goal with H:shape_of ?v=Comb[One;One] |- _=>destruct(YH2 v H)as(c&len& ->)end.
exists t,d,n,c,len;unfold Ya;rewrite(Keep target),(Keep(strlit "data")),(Keep(strlit "data_n")),KeptCode;
try solve[cbn[List.In];tauto];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qf1.

Module QDD.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qak Qd2 Qah QAK QfV Qub QcF QDp Qib QbK Qbd QrM QY.
Definition YcRo(base a:word 64):=a<>(base+n2w 56)%w/\a<>(base+n2w 64)%w/\a<>(base+n2w 72)%w.
Lemma YcRp {F}(s t:state 64 F)base off:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->evaluate(Ybnd off,s)=(None,t) ->
globals t=globals s/\forall a,a<>(base+n2w off)%w ->memory t a=memory s a.
Proof.
intros G Run;destruct(Ybj _ _ _ _ Run)as(_&Gl);split;[exact Gl|].
assert(Addr:eval s(YQm(strlit "bs")(n2w off))=Some(ValWord(base+n2w off)%w)).
{ unfold YQm;cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(Yblo s t _(panLang.Const(n2w 0))_(Word(n2w 0))Addr eq_refl Run))).
Qed.
Theorem YcRq {F}(s t:state 64 F)base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->Yo s hp ->
aligned 3 hp ->sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n Yz ->
evaluate(Ybnf,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
records_in_order t base hp stop[YaF] /\
forall a,w2n a+8<=w2n hp ->YcRo base a ->memory t a=memory s a.
Proof.
intros M G Hp Al Low Room Limit Run;destruct(YcO _ _ _ _ _ _ Run)as(u&W1&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(v&W2&Last).
destruct(YcRp s u base 56 G W1)as(G1&F1).
destruct(YcRp u v base 64 ltac:(rewrite G1;exact G)W2)as(G2&F2).
assert(C:@YbnS F(strlit "bs")80[YaF](YbnR(strlit "bs")YaF journal_tail)).
{ apply YbnW;[now right|vm_compute;reflexivity|intros r[<-|[]];vm_compute;discriminate|intros r[]|apply Ybnh]. }
destruct(C v t base hp ret(YQ _ _ _ _ W2(YQ _ _ _ _ W1 M))ltac:(rewrite G2,G1;exact G)
ltac:(unfold Yo;rewrite G2,G1;exact Hp)Al Low Room Limit Last)as(stop&H&A&End&Result&Frame).
exists stop;split;[exact H|split;[exact A|split;[exact End|split;[exact Result|]]]].
intros a Bound(D1&D2&D3);rewrite(Frame a Bound),F2,F1;try assumption;[reflexivity|].
intros r[<-|[]];exact D3.
Qed.
End QDD.

Module QDE.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QrM QbQ QY QaH.

Import QaB Qak Qah QAK QfV Qub QcF QaQ Qd2.
Lemma YcRr {F}(s t:state 64 F)base lo hi rows width(untouched:word 64->Prop):
records_in_order s base lo hi rows ->w2n base+width<=w2n lo ->
memaddrs t=memaddrs s ->
(forall r,List.In r rows ->record_offset r+8<=width/\untouched(base+n2w(record_offset r))%w) ->
(forall a,w2n base+width<=w2n a ->untouched a) ->
(forall a,w2n a+8<=w2n hi ->untouched a ->memory t a=memory s a) ->
records_in_order t base lo hi rows.
Proof.
intros Table;revert lo Table;induction rows as[|r rs IH];intros lo Table Begin Dom Fields High Frame;[exact Table|].
destruct Table as(tab&stop&L& (Slot&Bound&Empty) &R&Tail).
destruct(Fields r(or_introl eq_refl))as(Offset&Safe).
pose proof(w2n_lt hi)as Lim.
exists tab,stop;split;[exact L|split;[|split;[exact R|apply(IH stop Tail ltac:(lia)Dom);[intros r' I;apply Fields;now right|exact High|exact Frame]]]].
split;[destruct Slot as(D&Read);split;[rewrite Dom;exact D|unfold Yj;rewrite Frame;[exact Read|rewrite Yq by lia;lia|exact Safe]]|split;[exact Bound|]].
apply(YNo s t stop stop tab _ _ _ Empty ltac:(lia)Dom).
intros k K;unfold Yj;apply Frame;[rewrite Yq by lia;lia|apply High;rewrite Yq by lia;lia].
Qed.


Lemma YcRs {F}(s:state 64 F)base lo mid hi rows more:
w2n mid<=w2n hi ->records_in_order s base lo mid rows ->records_in_order s base mid hi more ->
records_in_order s base lo hi(rows++more).
Proof.
intros Grow;revert lo;induction rows as[|r rs IH];intros lo H T.
- change(w2n lo<=w2n mid)in H;cbn[app];destruct more as[|x xs];[cbn[records_in_order]in*;lia|].
destruct T as(tab&stop&A&Table&B&Tail);exists tab,stop;split;[lia|auto].
- destruct H as(tab&stop&L&Table&E&Tail);exists tab,stop;split;[exact L|split;[exact Table|split;[lia|exact(IH stop Tail T)]]].
Qed.
End QDE.

Module QDL.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qak Qd2 Qah QAK QfV Qub QcF QDp Qib QbK Qbd QrM QY QDD QDE.
Theorem YcRt {F}(s t:state 64 F)base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->Yo s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n Yz ->
evaluate(YAZ,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\exists stop,Yo t stop/\aligned 3 stop/\
w2n hp<=w2n stop<=w2n Yz/\records_in_order t base hp stop(block_rows++[YaF]).
Proof.
intros M G P Al Low B Limit Run.
split;[rewrite(Yap _ _ block_state_unchanged_by_tables(YAZ,s) (proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact G|].
rewrite block_initializer_shape in Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Store&Tail).
destruct(Ybj _ _ _ _ Store)as(_&Gu).
destruct(Ybnc(strlit "bs")80 block_rows Ybnf u t base hp ret(or_intror eq_refl)block_rows_checked
(YQ _ _ _ _ Store M)ltac:(rewrite Gu;exact G)ltac:(unfold Yo;rewrite Gu;exact P)Al Low B Limit Tail)
as(mid&after& (Ptr&A&Grow&Prefix&_) &Map&_&Bind&Extra).
destruct(YcRq mid t base after ret Map Bind Ptr A ltac:(lia)ltac:(lia)ltac:(lia)Extra)
as(stop&Final&Aligned&End&Last&Same).
exists stop;split;[exact Final|split;[exact Aligned|split;[lia|]]].
apply(YcRs t base hp after stop block_rows[YaF]ltac:(lia));[|exact Last].
apply(YcRr mid t base hp after block_rows 80(YcRo base)Prefix B(proj1(evaluate_invariants _ _ _ _ Extra))).
- intros r In;pose proof(Yiz 80 block_rows block_rows_checked r In)as Width;split;[exact Width|].
assert(L:w2n base+80<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Small:record_offset r<=48)by(cbv[block_rows List.In]in In;repeat destruct In as[<-|In];try contradiction;vm_compute;discriminate).
unfold YcRo;repeat split;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
- intros a H;unfold YcRo;repeat split;intro E;subst a;rewrite Yq in H by(pose proof(w2n_lt hp);lia);lia.
- exact Same.
Qed.
End QDL.

Module Qey.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qak Qd2 Qah QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE Qab QDL Qbr Qch QDc Qe6 QaN Qcb Qav QbK.
Definition YHz(p:prog 64):=match p with
|Seq(panLang.Call(Some(Some(Global,k),None))f _)_=>bool_decide(k=strlit "bs" /\ f=strlit "alloc")
|_=>false end.
Definition YN7:=Seq(Ylk(strlit "bs")80)YAZ.
Example block_factory_position:prefix_target YHz[] (Yh guestFn_state_init)=Some YN7.
Proof. reflexivity. Qed.
Theorem YcRu {F}(s t:state 64 F)ret:
mapped s ->Y8 s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base stop,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\sourceBase<=w2n base/\
Yo t stop/\aligned 3 stop/\w2n base+80<=w2n stop<=w2n Yz/\
records_in_order t base(Yab base(n2w 80))stop(block_rows++[YaF]).
Proof.
intros M Arenas Run;set(root:=Yh guestFn_state_init)in*.
destruct(YgF _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)
as(u&last&Path&At&_&Whole).
destruct(YfH _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(YvZ _ YcQt(before_mark YHz root)
ltac:(vm_compute;reflexivity)s pre _ M Arenas Cut Logic.I)as(base&fp&sp&Ptr&Ord).
pose proof(f_equal snd Data)as G;change(globals pre=globals u)in G;unfold YaL in Ptr;rewrite G in Ptr.
destruct Ord as(Low&Limit&_);pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaD(Ylk(strlit "bs")80)YAZ u last ret eq_refl Whole)
as(mid&Alloc&Init).
destruct(Ysj u mid _ 80 base(proj1 Mu)(proj1 Ptr)Limit eq_refl Alloc)as(Room&High&Al&Gl).
set(h:=Yab base(n2w 80))in*.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:Yo mid h)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(YcRt mid last base h ret(YQ _ _ _ _ Alloc Mu)B H Al ltac:(lia)Room High Init)
as(Binding&stop&Post&A&End&Tables).
destruct(Yrs _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal fst Keep)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd Keep)as G2;change(globals t=globals last)in G2.
pose proof(YQ _ _ _ _ Run M)as Mt;pose proof(YQ _ _ _ _ Whole Mu)as Ml.
assert(Dom:memaddrs t=memaddrs last)by(rewrite(proj2 Mt),(proj2 Ml);reflexivity).
exists base,stop;split;[rewrite G2;exact Binding|split;[exact Low|split;[unfold Yo;rewrite G2;exact Post|split;[exact A|split;[lia|]]]]].
apply(YcRr last t base h stop _ 80(fun _=>True)Tables Room Dom).
- intros r Inside;split;[|exact Logic.I];apply in_app_or in Inside as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- intros;exact Logic.I.
- intros a _ _;rewrite Mem;reflexivity.
Qed.
End Qey.

Module QDd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QfO Qey.
Example block_record_floor_checks:
forallb(YaG YHz YJe)(functions guestAst)=true/\
forallb(YaG YHz writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcRv {F} a b(s dest:state 64 F)p:
code s=Yi ->YHz(Seq a b)=false ->excludes_site YHz YJe a=true ->YHz p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 block_record_floor_checks)_ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YcRw {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YHz p=true ->reached QG.entry_call s p u ->YaJ(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YcRv YfX _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YcRv Yml _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcRv YmS _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwl entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(Ym9 YD0 c(w2n YG)Cc _ YHz(proj2 block_record_floor_checks)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QDd.

Module QaNV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qpy.
Section Environment.
Variable ptr slot:word 64.
Variable contents:panSem.word_lab 64.
Definition YcRx {F}(paid:bool)(s:state 64 F)msg:=mapped s/\Ya s(strlit "m")msg/\Ypq s msg/\ Ya s(strlit "te")ptr/\
(paid=true ->Yj s msg 8=panSem.Word ptr) /\w2n slot<w2n msg/\memory s slot=contents.
Definition YcRy {F} paid ds p:=forall(s last:state 64 F)msg,YcRx paid s msg ->
follows_route ds p s Yhe last ->YcRx true last msg.
Definition YcRz {F} paid next p:=forall(s t:state 64 F)msg,YcRx paid s msg ->evaluate(p,s)=(None,t) ->YcRx next t msg.
Lemma YcS0 {F} paid next a b ds:a<>b ->@YcRz F paid next a ->
@YcRy F next ds b ->@YcRy F paid(seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact(q&u& [= <-] &Edge&Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma YcS1 {F} paid next s t msg off rhs:
off<176 ->YcRx paid(s:state 64 F)msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->Yj t msg 8=panSem.Word ptr) ->YcRx next t msg.
Proof.
intros Off(Map&M&Region&Environment&_&Small&Old)W Keep;destruct(Ybj _ _ _ _ W)as(L&G).
split;[eapply YQ;eassumption|split;[unfold Ya;rewrite L;exact M|split;[exact(YZP s t msg G Region)|split;[unfold Ya;rewrite L;exact Environment|split;[exact Keep|split;[exact Small|]]]]]].
destruct Region as(hp&fp&sp&P&Ord&Top);rewrite<-Old;apply(YrW s t _ _(msg+n2w off)%w(w2n msg)Map(Ybd s _ msg(n2w off)M)ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia)W slot Small).
Qed.
Lemma YcS2 {F} off rhs:off<176 ->@YcRz F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros Off s t msg H W;eapply YcS1;[exact Off|exact H|exact W|discriminate]. Qed.
Lemma YcS3 {F}:@YcRz F false true(Store(increment(strlit "m")(n2w 8))(Var Local(strlit "te"))).
Proof.
intros s t msg H W;eapply YcS1 with(off:=8);[lia|exact H|exact W|intro _H].
exact(proj1(proj2(YbH _ _ _ _ _ _(Ybd _ _ _ _(proj1(proj2 H))) (proj1(proj2(proj2(proj2 H))) :eval s(Var Local(strlit "te"))=Some(ValWord ptr))W))).
Qed.
Lemma YcS4 {F} off e:8<off<176 ->@YcRz F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply YcS1 with(off:=off);[lia|exact H|exact W|intro _H].
destruct H as(Map&M& (hp&fp&sp&Ptr&Ord&End) &_&Gas&_).
specialize(Gas eq_refl);unfold Yj in Gas|-*;rewrite<-Gas.
assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(YrW s t _ _(msg+n2w off)%w(w2n msg+off)Map(Ybd _ _ _ _ M)ltac:(rewrite Yq by lia;lia)W).
rewrite Yq by lia;lia.
Qed.
Lemma YcS5 {F}:@YcRz F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as<-;exact H. Qed.
Lemma YcS6 {F}:@YcRy F true[]Yhe.
Proof. intros s last msg H(_& <-);exact H. Qed.
Lemma YcS7 {F} key args b ds:key<>strlit "m" ->key<>strlit "te" ->b<>Yh guestFn_htab_new ->
@YcRy F true ds b ->@YcRy F true(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Nt Dist More s last msg(Map&M& (hp&fp&sp&Ptr&Ord&End) &Environment&Paid&Small&Old) (q&u& [= <-] &Edge&Steps).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);exfalso;apply Dist;exact(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);
pose proof(proj1(YbDE _ _ _ _ _ _ _(msg+n2w 8)%w L Map B))as Frame;
pose proof(proj1(YbDE _ _ _ _ _ _ _ slot L Map B))as SlotFrame;
pose proof(YQ _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next&P&O&Grow&Clean).
destruct(SlotFrame _ _ _ Ptr Ord ltac:(lia))as(_&_&_&_&Kept).
eapply More;[|exact Steps];split;[exact Mt|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Environment]|].
split;[|split;[exact Small|cbn[set_var set_locals memory];rewrite Kept;exact Old]].
intro _H;unfold Yj;cbn[set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.

Lemma YcS8 {F}:@YcRy F false system_field_steps system_fields.
Proof.
repeat first[exact YcS6|
eapply YcS0;[discriminate|first[apply YcS3|apply YcS2;reflexivity|apply YcS4;split;reflexivity|apply YcS5]|]|
apply YcS7;[discriminate|discriminate|discriminate|]].
Qed.
End Environment.
End QaNV.

Module QaNW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI QiS QdU QaK Qad QaAF Qm2 QaZ QaG Qdt Qae.
Local Opaque evaluate Yi.
Import alignment.
Import QaKN Qa5o Qa5n.
Theorem YcS9 {F}(s t:state 64 F)m ret:
code s=Yi ->Yo s m ->aligned 3 m ->w2n m+176<=dimword 64 ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m/\YauV t m 22.
Proof.
intros C Hp Al Room E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdT st u(n2w 176)val C eq_refl B)as(base&At&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")base)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(YtR _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YK1 in End;subst last.
unfold Yo in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as<-.
split;[reflexivity|].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
exact(YcDU entry z m p ls2 rt2 val Ce L2 Al Room Clear).
Qed.
End QaNW.

Module QaNX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qpy QdL.
Definition YcSA:list(exp 64):=[
Var Global(strlit "be");Var Local(strlit "te");Var Global(strlit "vm_system_address");
Var Local(strlit "target");Var Local(strlit "data");Var Local(strlit "data_n");
RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"));
Const(n2w 30000000);Panop Mul[Const(n2w 97920);Const(n2w 16)]].
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Definition scalar_inputs:=forall(s:state 64 F),locals s=locals entry ->globals s=globals entry ->
forall e,List.In e YcSA ->forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=1.
Definition YcSB(early:bool)(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\Ypq s msg/\
Yj s msg 136=Yj entry msg 136/\(early=true ->locals s=locals entry/\globals s=globals entry).
Definition YcSC early ds p:=forall s last,YcSB early s ->follows_route ds p s Yhe last ->Yj last msg 136=Yj entry msg 136.
Lemma YcSD early off e ds b:
(early=true/\ off+8<=136/\List.In e YcSA \/136<off<176) ->
Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs ->
YcSC early ds b ->YcSC early(seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last(Map&M&Region&Old&Eq) (q&u& [= <-] &Edge&Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybj _ _ _ _ W)as(L&G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply YQ;eassumption|split;[unfold Ya;now rewrite L|split;[eapply YZP;eassumption|split]]].
- destruct Region as(hp&fp&sp&Ptr&Ord&End);pose proof(w2n_lt hp)as Top;rewrite<-Old;unfold Yj.
destruct Bound as[(-> &Small&Member)|Large].
+destruct(Eq eq_refl)as(Le&Ge).
destruct(YLh _ _ s u None _ 8(Ybd s _ msg(n2w off)M)
ltac:(rewrite Yq by lia;lia)ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia)Run)as(_&Keep).
apply Keep;right;rewrite !Yq by lia;lia.
+apply(YrW s u _ _(msg+n2w off)%w(w2n msg+off)Map(Ybd _ _ _ _ M)ltac:(rewrite Yq by lia;lia)Run);rewrite Yq by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma YcSE early key args b ds:key<>strlit "m" ->b<>Yh guestFn_htab_new ->
YcSC false ds b ->YcSC early(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last(Map&M& (hp&fp&sp&Ptr&Ord&End) &Old&Eq) (q&u& [= <-] &Edge&Tail).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);exfalso;apply Dist;exact(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);pose proof(proj1(YbDE _ _ _ _ _ _ _(msg+n2w 136)%w L Map B))as Frame;
pose proof(YQ _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next&P&O&Grow&Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold Yj;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma YcSF early ds b:Skip<>b ->YcSC early ds b ->YcSC early(seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end;eapply More;eassumption.
Qed.
Theorem YcSG:scalar_inputs ->YcSC true system_field_steps system_fields.
Proof.
intro Width;repeat first[apply YcSD;[first[right;split;reflexivity|left;split;[reflexivity|split;[apply N.leb_le;reflexivity|cbn[YcSA List.In];tauto]]]|discriminate|exact Width|]|
apply YcSE;[discriminate|discriminate|]|apply YcSF;[discriminate|]].
intros s last(_&_&_&Old&_) (_& <-);exact Old.
Qed.
End Flag.

Theorem YcSH {F}(entry last:state 64 F)msg te target data len be sender c n:
mapped entry ->Ya entry(strlit "m")msg ->Ypq entry msg ->
Ya entry(strlit "te")te ->Ya entry(strlit "target")target ->
Ya entry(strlit "data")data ->Ya entry(strlit "data_n")len ->
FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->
FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->
FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->
follows_route system_field_steps system_fields entry Yhe last ->
Yj last msg 136=Yj entry msg 136.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(YcSG entry msg _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold Ya in*;cbn[YcSA List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;
cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;
injection V as<-;reflexivity.
Qed.
End QaNX.

Module QaNY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw QaM Qpy QAo QpM QpH QqF QiB Qbx QvI Qai QbH Qud Qaa Qab QbC Qad QaNU QaNV Qw5 QbI Qau Qaj.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaNW.
Lemma YcSI {F}(s t:state 64 F)ret:code s=Yi ->Y8 s ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m/\Ypq t m/\Yj t m 136=panSem.Word(n2w 0).
Proof.
intros C Arena Run;destruct(YbSA s t ret C Arena Run)as(m& -> &R).
destruct(Ybvn s t _ C Run)as(p&Hp&V&_);injection V as<-.
destruct Arena as(hp&fp&sp& (H&_) &Ord);unfold Yo in Hp;rewrite H in Hp;injection Hp as<-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h&f&a&_&_&Bound);pose proof(w2n_lt h);lia).
destruct(YcS9 s t hp _ C H ltac:(unfold YbI in Ord;tauto)Fit Run)as(_&Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero 17 eq_refl)]].
Qed.
End QaNY.

Module Q41.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw QaM Qpy QAo QpM QpH QqF QiB Qbx QvI Qai QbH Qud Qaa Qab QbC Qad QaNU QaNV Qw5 QbI Qau Qaj.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaNW QaNX Qf1 QaNY.
Local Abbreviation fields:=Qpy.system_fields.
Local Abbreviation steps:=Qpy.system_field_steps.
Example message_flag_route:unique_route steps YLS fields Yhe.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YcSJ input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yhe last ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->Yj last msg 136=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YeF _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Steps))as Order.
pose proof(YLH start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(YcRn _ _ C At)as(ptr&d&n&c&len&T&Data&Len&Code).
destruct(YcRl input ctxt s0 k en ptr D At T)as(te&Te&_).
rewrite(proj1 YbSW),(proj2 YbSW)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached QG.entry_call start fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,YhL s0 key ->YhL u key).
{ intros key H;apply(YqJ _ _ _ _ _ Ru);exact H. }
assert(Be:YhL u(strlit "be"))by(apply Glob;eapply(Y08 _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:YhL u(strlit "vm_system_address"))by(apply Glob;eapply(Y08 _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be&Be);destruct Send as(sender&Send).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YQ _ _ _ _ B Map)as Mu;destruct(YcSI st _ _(proj1 Map)Arena B)as(m& -> &Region&Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in*end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(Yl6 _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as<-.
rewrite(YcSH entry last m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End Q41.

Module Qi2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import Qzr QbF QcK QD9 Qa0 Qo9.
Local Opaque create_branch YCq YsT evaluate Yi.
Import QPA QaF1 QaF0 Qae QaF2 QaO QgV QG QMm QbI Qaj QgS QfW.
Import SourceSemantics Parameters.
Import alignment.
Import QcI Qac Qaf Qad Qsh Qau QaO.
Import ffi.





Definition YcSK {F}(t:state 64 F)out:=
exists sp fp,holds(YYe out sp fp)(memory t) /\
(sp=n2w 0 \/ (w2n sp<=scratchEnd/\ aligned 3 sp/\YWC sp fp)).
Definition returned_frame_marks {F}(mid:state 64 F)frame:=
w2n Yz<=w2n frame/\w2n frame+280<=dimword 64/\
exists sp fp,Yj mid frame 208=panSem.Word sp/\Yj mid frame 224=panSem.Word fp/\
w2n sp<=scratchEnd/\aligned 3 sp/\YWC sp fp.
Lemma YA5 {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro R;induction R;[reflexivity|eapply N.le_trans;[exact IHR|eapply YD2;eassumption]]. Qed.
End Qi2.

Module QaNZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QbE QaY QaP Qbx QcI Qfk.
Fixpoint route_keeps_local key ds(p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_first::rest,Seq a _=>framed key a&&route_keeps_local key rest a
|seq_second::rest,Seq a b=>framed key a&&route_keeps_local key rest b
|conditional_yes::rest,If _ a _=>route_keeps_local key rest a
|conditional_no::rest,If _ _ b=>route_keeps_local key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&route_keeps_local key rest b
|_,_=>false end.
Theorem YcSL {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
route_keeps_local key ds p=true ->code s=Yi ->follows_route ds p s goal t ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(Yfb _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;try apply andb_true_iff in Frame as(Safe&Next).
all:rewrite(IH _ _ Tail ltac:(eassumption)Cu Steps).
1,2:inversion Edge;subst;[reflexivity|];eapply(Ybk _ _ Safe);[eassumption|exact Logic.I].
1,2:inversion Edge;subst;reflexivity.
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y1X;exact Safe.
+destruct(Yl4 _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y1X;exact Safe.
Qed.
Example msg_routes_keep_pointer:route_keeps_local(strlit "msg")YYr Yhm=true/\
route_keeps_local(strlit "msg")YbRu Yhm=true/\route_keeps_local(strlit "msg")YbRv creation_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaNZ.

Module Q1W.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC QaM QwM Q17 Qzt QaCr QaCs Qpy.
Local Opaque Yi guestAst evaluate Yhm creation_body Ye1.
Import QaNZ Qud Qi1.
Lemma YcSM {F} ds mark body goal(start last:state 64 F)msg:
unique_route ds mark body goal ->route_keeps_local(strlit "msg")ds body=true ->code start=Yi ->
reached QG.entry_call start goal last ->Ya last(strlit "msg")msg ->
exists en,clock last<=clock en/\ reached QG.entry_call start body en/\Ya en(strlit "msg")msg.
Proof.
intros U K C At Msg;destruct(YeF _ _ _ _ _ _ U C At)as(en&R&Steps).
exists en;split;[exact(YMo _ _ _ _ _ Steps)|split;[exact R|]].
unfold Ya in*;rewrite<-(YcSL _ _ _ _ _ en last U K(YP _ _ C _ _ R)Steps);exact Msg.
Qed.
Theorem YcSN {F}(start s:state 64 F)ptr lower:mapped start ->Y9i start lower ->
lower<=clock s ->reached QG.entry_call start Yhm s ->Ya s(strlit "msg")ptr ->w2n ptr+176<=scratchStart.
Proof.
intros Map Constructors Low Site Msg.
destruct(YbdV _ _ _ _ _ _ _ _ route_callers(proj1 Map)Site Msg)as(p&u&Time&Calls&At&Arg&Same).
destruct Calls as[<-|[<-|[]]].
- assert(Env:forall x,reached QG.entry_call start YbSK x ->clock u<=clock x ->mapped x/\Y8 x).
{ intros x Rx Earlier;split;[split;[exact(YP _ _(proj1 Map)_ _ Rx)|rewrite(YbD _ _ _ _ Rx);exact(proj2 Map)]|exact(Constructors _ x(or_introl eq_refl)Rx ltac:(lia))]. }
destruct(proj1(Ybdk start u ptr(proj1 Map)At Arg Env))as(hp&fp&sp&_&Ord&End&_);unfold YbI in Ord;lia.
- destruct(Ybdl start u ptr Map ltac:(intros x Rx Earlier;exact(Constructors _ x(or_intror eq_refl)Rx ltac:(lia)))At Arg)
as(hp&fp&sp&_&Ord&End);unfold YbI in Ord;lia.
Qed.
Theorem YcSO {F}(start s:state 64 F)msg lower:mapped start ->Y9i start lower ->
lower<=clock s ->reached QG.entry_call start Ych s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart.
Proof.
intros Map Constructors Low Site Msg.
destruct(YbdV _ _ _ _ _ _ _ _ process_callers(proj1 Map)Site Msg)as(p&u&Time&Calls&At&Arg&Same).
destruct msg_routes_keep_pointer as(Ord&Cre&Child);destruct Calls as[<-|[<-|[]]].
- destruct(YcSM _ _ _ _ start u msg child_route_checked Child(proj1 Map)At Arg)as(en&Before&Entry&Ptr).
destruct(YbdV _ _ _ _ _ _ _ _ creation_callers(proj1 Map)Entry Ptr)as(q&z&Early& [<-|[]] &Visit&Z&_).
destruct(YcSM _ _ _ _ start z msg create_route_checked Cre(proj1 Map)Visit Z)as(rt&Earlier&Rt&Word).
exact(YcSN start rt msg lower Map Constructors ltac:(lia)Rt Word).
- destruct(YcSM _ _ _ _ start u msg ordinary_route_checked Ord(proj1 Map)At Arg)as(rt&Earlier&Rt&Word).
exact(YcSN start rt msg lower Map Constructors ltac:(lia)Rt Word).
Qed.
End Q1W.

Module QA4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs Qaa QfQ QrR Qkh Qiq QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qaf QaX Qbe Qyu Qai QxD QbH Qcz Qe0 QdN Qbv Qaw Qsh Qae QmA.
Import alignment.

Import Qdu Qfc Qap QCW QaL Qi2 Qac QU QcI.
Definition YcSP(p:prog 64):=match p with
|Dec _ _ _(DecCall k One f _ _) =>bool_decide(k=strlit "child") &&bool_decide(f=strlit "frame_new")
|_=>false end.
Example opening_entry_excludes_writers:forallb(YaG YcSP YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_entry_excludes_setup:forallb(YaG YcSP Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Y3l {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start Yfs s ->lower<=clock s ->Y8 s.
Proof.
intros M B U P At Bound.
refine(YkR YcSP start s Yfs lower opening_entry_excludes_writers opening_entry_excludes_setup
eq_refl eq_refl _ _ _ M B U P eq_refl At Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.


Lemma YWn {F}(s t:state 64 F)v:
evaluate(Yfs,s)=(Some(panSem.Return v),t) ->clock t<clock s.
Proof.
intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&z&_&Bind& ->).
exact(YZU _ _ _ _ _ _ _ _ Bind).
Qed.
Theorem YcSQ {F}(start s t:state 64 F)body frame lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
(body=Ych \/body=creation_body) ->reached QG.entry_call start body s ->
evaluate(body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
YH frame.
Proof.
intros M B U P Kind At Run Time.
assert(Origin:exists en opened,reached body s Yfs en/\
evaluate(Yfs,en)=(Some(panSem.Return(ValWord frame)),opened)).
{ destruct Kind as[->| ->].
- destruct(Ybpv _ s s t frame(YP _ _(proj1 M)_ _ At) (reached_root _ _)Run)
as(en&opened&Reach&Call&_);exists en,opened;auto.
- destruct(Ybpw _ s s t frame(YP _ _(proj1 M)_ _ At) (reached_root _ _)Run)
as(mid& (en&opened&Reach&Call&_) &_);exists en,opened;auto. }
destruct Origin as(en&opened&Reach&Call).
pose proof(YA5 _ _ _ _ Reach)as Bound;rewrite Run,Call in Bound;cbn[snd]in Bound.
pose proof(YWn _ _ _ Call)as Strict.
pose proof(Yn _ _ _ _ _ _ At Reach)as Site.
destruct(Y3l start en(lower+1)M B U P Site ltac:(lia))
as(hp&fp&sp& (_&Fp&Sp) &_&_&Low&Ord&End&_).
assert(Arena:YbQH en)by(exists fp,sp;auto).
destruct(YbQI _ _ _(YP _ _(proj1 M)_ _ Site)Arena Call)as(ptr&R&Record).
injection R as ->;exact Record.
Qed.
End QA4.
