From Candidate Require Import ProofBatch0095 ProofBatch0098 ProofBatch0096 ProofBatch0054 ProofBatch0084 ProofBatch0000 ProofBatch0022 ProofBatch0034 ProofBatch0007 ProofBatch0063 ProofBatch0018 ProofBatch0036 ProofBatch0083 ProofBatch0058 ProofBatch0055 ProofBatch0039 ProofBatch0085 ProofBatch0025 ProofBatch0002 ProofBatch0003 ProofBatch0013 ProofBatch0024 ProofBatch0090 ProofBatch0089 ProofBatch0070 ProofBatch0001 ProofBatch0097 ProofBatch0006 ProofBatch0010 ProofBatch0032 ProofBatch0023 ProofBatch0008 ProofBatch0035 ProofBatch0021 ProofBatch0057 ProofBatch0012 ProofBatch0005 ProofBatch0009 ProofBatch0004 ProofBatch0056 ProofBatch0046 ProofBatch0045 ProofBatch0014 ProofBatch0043 ProofBatch0028 ProofBatch0037 ProofBatch0026 ProofBatch0081 ProofBatch0086 ProofBatch0059 ProofBatch0092 ProofBatch0075 ProofBatch0067 ProofBatch0091 ProofBatch0062 ProofBatch0080 ProofBatch0066 ProofBatch0093 ProofBatch0082 ProofBatch0047 ProofBatch0011 ProofBatch0077 ProofBatch0038 ProofBatch0041 ProofBatch0052 ProofBatch0072 ProofBatch0040 ProofBatch0044 ProofBatch0073 ProofBatch0064 ProofBatch0065 ProofBatch0078 ProofBatch0087 ProofBatch0088 ProofBatch0069 ProofBatch0053 ProofBatch0051 ProofBatch0049 ProofBatch0076 ProofBatch0030 ProofBatch0074 ProofBatch0019 ProofBatch0029 ProofBatch0068 ProofBatch0042 ProofBatch0020 ProofBatch0061 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0071.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module QbdB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QbcO QbcN Q0S QbbS QbcK QbcR QTC Qar QxQ QT Qd3 Qan Qap QAX Qbr Qf5 QgF Qk3 QQ Qa8 Qfv Qai QbEz Qao QJ Qag QN QG QAh Qav Qaa Qab QU QHK Qx2 Qm5 Qkd Qaj QaC Qam Qbd9 QPx QbdA QbbK QbVz Q7r QaF QQ6 Qac Q3s.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).


Definition YgeX(h:S)f0 ev:Prop:=
exists u a site args x p ls rt val z,
YH ev/\w2n u+104<=w2n ev/\
Yex ev u a/\YeC ev u a/\cellP s ev u a(memory s a) /\
YN site(strlit "is_account_alive")args/\
reached(before_mark YbX(Yh f0))h site x/\Live ev u a x/\
QJ.entry_call x(strlit "is_account_alive")args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w/\
~Live ev u a z.


Theorem YgeY(h:S)op ev:
(op=241 \/op=242) ->mapped h ->YF h ev ->Yl h=Yl s ->
Y8 s ->YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
YjZ bs pl rows n bo arr tx log buf msg fence first s ->Yyc s ev msg bs ->
YgeV s bs pl rows n bo arr tx log buf address msg fence first lo h(Yaz op)ev ->
YgeX h(Yaz op)ev.
Proof.
intros Op M Ev E Ga Root Tables Loc
(rec&a&site&f&args&x&p&ls&rt&val&z&
Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Bad&Site&Lost).
destruct Names as[->| ->].
- exfalso;apply(Bad eq_refl).
refine(YgZW op h x ev bs site args p ls rt Op M Fr Ev At(Site eq_refl)Here Enter _).
exact(YgNm s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX))))).
- exists rec,a,site,args,x,p,ls,rt,val,z;repeat first[assumption|split].
exact(YV1 op h ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr
(YJB bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)
site x args p ls rt At Here Enter).
Qed.
End Loss.
End QbdB.

Module QbdC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QbcO QbcN Q0S QbbS QbcK QbcR QTC Qar QxQ QT Qd3 Qan Qap QAX Qbr Qf5 QgF Qk3 QQ Qa8 Qfv Qai QbEz Qao QJ Qac Qag QN QG QAh Qav Qaa Qab QU QHK Qx2 Qm5 Qkd Qaj QaC Qam Qbd9 QPx QbdB QbcI Qae QZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem YgeZ input ctxt s0 k sys h f0 ev lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YgeX s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout
(rec&a&site&args&x&p&ls&rt&val&z&
Fr&Gap&Clear&Hand&Cell&Here&At&LiveX&Enter&Run&Addr&Lost).
apply Lost.
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgI YbX _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
refine(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr _ Le Run).
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Loss.
End QbdC.

Module QbdD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import Qs4 Qady Qbg.
Example single_quote_read_only:arithmetic_read_only(arithmetic_reader 5)(Yh guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygea {F}(s t:state 64 F)key sh es q rv:
mapped s ->evaluate(DecCall key sh(strlit "extend_memory_cost1")es q,s)=(Some(panSem.Return rv),t) ->
exists f d(mid last:state 64 F),mapped mid/\Yy mid=Yy s/\
locals mid=locals s|+ (key,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\
w2n d<137438953472/\w2n d mod 32=0/\
forall ev cur a b c h i j k l,YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
extra.OPT_MMAP(eval s)es=Some[Yi6 a b c h;Yi6 i j k l] ->f<>YjY ->
Yhy i j k l=n2w 0 \/w2n(Yhy a b c h)+w2n(Yhy i j k l)<=w2n cur+w2n d.
Proof.
intros M Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yg9);(strlit "size",Yg9)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YdHA entry z val(proj1 M)Body)as(f&d& -> &Bound).
destruct(YdI0 entry z _(proj1 M)Body)as(f' &d' &Eq&Al);injection Eq as<- <-.
pose proof(Ydk _(YbQ 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end.
split;[exact(YQ _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[exact Bound|split;[exact Al|]]]]]].
intros ev cur a b c h i j k l Fr Ev Cell A Operands Fin;rewrite Args in Operands;injection Operands as ->.
exact(YdIu entry z ev cur a b c h i j k l f d M Fr Ev Cell A eq_refl eq_refl Body Fin).
Qed.
End QbdD.

Module QbdE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import QbdD Qadt QaB QaK Qak Qcg.
Theorem Ygeb {F}(s t:state 64 F)ev cur a b c h i j k l fee delta:
mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->
w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "s2")=Some(Yi6 a b c h) ->FLOOKUP(locals s)(strlit "n2")=Some(Yi6 i j k l) ->
evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>YjY ->Yhy i j k l=n2w 0 \/
w2n(Yhy a b c h)+w2n(Yhy i j k l)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Roof Al Off Size Run Fin.
destruct(Ygea _ _ _ _ _ _ _ M Run)as(f&x&m&u&Mm&Dm&Lm&Tail&X&AX&_).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=YjY)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=YjY))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved&q&Read&B&_).
assert(Em:YF m ev)by(unfold YF;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:Yj m ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(Ygk 32)=Some saved)in Read;rewrite(YeI m ev 32 cur Em(Ycf m ev 32 Mm Fr ltac:(lia)eq_refl)LenM)in Read;injection Read as<-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaD store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Sv:Ya entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(YbH entry v _ _ _ _(Ydx entry _ ev 32 Em)W First)))as Cell.
destruct(Ybj _ _ _ _ First)as(Lv&Gv).
assert(EvV:YF v ev)by(unfold YF;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(Ygea _ _ _ _ _ _ _(YQ _ entry _ _ First Mm)After)as(g&y&m2&u2&Mm2&D2&Lm2&Rest2&Y&AY&Cover).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(YaD store _ _ _ _ eq_refl Rest2)as(fin&Second&Last)end.
pose proof(proj1(Ybj _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _)_,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=YjY)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=YjY))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply YtR in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as<- <-.
assert(NZ:g<>YjY)by(intro Eq;assert(T:bool_decide(g=YjY)=true)by(now apply bool_decide_spec);congruence).
specialize(Cover ev(cur+x)%w a b c h i j k l Fr EvV Cell Align).
assert(Args:extra.OPT_MMAP(eval v)[Var Local(strlit "s2");Var Local(strlit "n2")]=Some[Yi6 a b c h;Yi6 i j k l]).
{ cbn[extra.OPT_MMAP eval];rewrite Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;rewrite Lm,!FLOOKUP_UPDATE;cbn;rewrite Off,Size;reflexivity. }
destruct(Cover Args NZ)as[Z|H];[now left|right];rewrite Add in H;unfold word_add;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbdE.

Module QbdF.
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
Definition log_base_expr:exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].


Import Qa1 QsK QdU Qr1 QrF Qag QbdE QaF.
Definition Ygec tail:=DecCall(strlit "need")One(strlit "add_sat")
[Var Local(strlit "access_cost");RField 0(Var Local(strlit "x"))]
(Seq(discard "charge_gas"[Var Local(strlit "need")])tail).
Theorem Yged {F}(s t:state 64 F)ev gas access fee delta tail rv:
code s=Yi ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
Ya s(strlit "access_cost")access ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(Ygec tail,s)=(Some(panSem.Return rv),t) ->
fee<>YjY/\exists after:word 64,w2n after+w2n access+w2n fee=w2n gas.
Proof.
intros C Ev Gas Budget X Q Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Add&Tail&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite X,Q in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Add with evaluate(_,?st)=_=>set(entry:=st)in Add end.
destruct(YaL4 entry mid access v eq_refl Add)as(need& -> &_).
pose proof(@Yf5 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _ C Add)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Need:Ya u(strlit "need")need)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Tail)as(args&sub&lx&rt&ret&paid&Arg&Lookup&Pay&Rest).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Need in Arg;injection Arg as<-.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)C)).
rewrite Cu,YaTF in Lookup;injection Lookup as<- <- <-.
lazymatch type of Pay with evaluate(_,?st)=_=>set(pay:=st)in Pay end.
destruct(Yadc _ _ _ Pay)as(e&before&Active&Read&Old).
assert(Eu:YF pay ev)by(unfold YF;rewrite(f_equal snd Data:globals pay=globals s);exact Ev).
unfold YF in Eu;rewrite Eu in Active;injection Active as<-.
unfold Yj in Gas,Old;rewrite(f_equal fst Data:memory pay=memory s),Gas in Old;injection Old as<-.
destruct(Y2w pay paid ev gas need ret Eu eq_refl Read Pay)as(after&Cell&Debit).
assert(NZ:ValWord need<>ValWord YjY)by(intros Eq;injection Eq as ->;change(w2n after+18446744073709551615=w2n gas)in Debit;lia).
destruct(Y9T entry mid access fee(ValWord need)eq_refl eq_refl Add NZ)as(sum&Eq&Total);injection Eq as<-.
split;[intro Max;subst fee;change(w2n need=w2n access+18446744073709551615)in Total;lia|exists after;lia].
Qed.
End QbdF.

Module QbdG.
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
Definition log_base_expr:exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].


Import Qa1 QsK QdU Qr1 QrF QbdE QaF QbdF Qa53 Qap Qpe Qabv Qag QeY.
Lemma Ygee {F}(s t:state 64 F)ev gas fee delta tail rv:
code s=Yi ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(Y2d tail,s)=(Some(panSem.Return rv),t) ->
fee<>YjY/\w2n fee+100<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init&last& [= <-] &Run& ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
destruct(Ydq _ _ _ _ _(Qhu.YL3(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Yao6 eq_refl)Run)as(after&Step&Next).
assert(Data:=@Yf5 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Yao6 eq_refl first after _ C Step).
assert(Ea:YF after ev)by(unfold YF;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yj after ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(Ylt(strlit "x")Yao6 eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
assert(Access:exists a,Ya after(strlit "access_cost")a/\100<=w2n a).
{ rewrite(evaluate_eqn Yao6)in Step;unfold Yao6 at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]| |]|];try discriminate Step;destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[injection Step as<-|discriminate Step].
exists(n2w 3000);split;[unfold Ya;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|change(100<=3000);lia].
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as<-;exists(n2w 100);split;[unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|reflexivity]. }
destruct Access as(a&A&Floor);destruct(Yged after last ev gas a fee delta tail rv Ca Ea Ga Small A Xa Next)as(Fin&bal&Total);split;[exact Fin|lia].
Qed.
End QbdG.

Module QbdH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.

Import QaeA Qae9 Qae7 Qady Qs4 QaeC QaeB.
Definition Ygef(cur fee delta:word 64)(gas:N):=let extent:=w2n cur+w2n delta in
YTj(extent/32)+(gas-w2n fee)<=200000000/\extent<=10215424.
Lemma Ygeg cur fee delta gas:
w2n cur mod 32=0 ->w2n delta mod 32=0 ->
YTj((w2n cur+w2n delta)/32)=YTj(w2n cur/32)+w2n fee ->
YTj(w2n cur/32)+gas<=200000000 ->w2n fee<=gas ->Ygef cur fee delta gas.
Proof.
intros Al D Price Budget Paid;unfold Ygef.
assert(B:YTj((w2n cur+w2n delta)/32)<=200000000)by lia.
pose proof(YdIw _ _ B)as Words;rewrite block_memory_words_checked in Words.
assert(A:(w2n cur+w2n delta)mod 32=0)by(rewrite N.add_mod by discriminate;rewrite Al,D;reflexivity).
pose proof(N.div_mod(w2n cur+w2n delta)32 ltac:(discriminate));split;lia.
Qed.
End QbdH.

Module QbdI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import QbdD Qadt QaB QaK Qak Qcg QaeD QaeB Qae9 QbdH.
Theorem Ygeh {F}(s t:state 64 F)ev cur fee delta gas:
mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
YTj(w2n cur/32)+gas<=200000000 ->w2n fee<=gas ->Ygef cur fee delta gas.
Proof.
intros M Fr Ev Len Roof Al Run Budget Paid.
assert(Fin:fee<>YjY)by(intro E;subst fee;change(w2n YjY)with 18446744073709551615 in Paid;lia).
destruct(YdJA _ _ _ _ _ _ _ M Run)as(f&x&m&u&Mm&Dm&Lm&Tail&X&AX&FirstPrice).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=YjY)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=YjY))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved&q&Read&B&_).
assert(Em:YF m ev)by(unfold YF;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:Yj m ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(Ygk 32)=Some saved)in Read;rewrite(YeI m ev 32 cur Em(Ycf m ev 32 Mm Fr ltac:(lia)eq_refl)LenM)in Read;injection Read as<-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaD store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Sv:Ya entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(YbH entry v _ _ _ _(Ydx entry _ ev 32 Em)W First)))as Cell.
destruct(Ybj _ _ _ _ First)as(Lv&Gv).
assert(EvV:YF v ev)by(unfold YF;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(YdJA _ _ _ _ _ _ _(YQ _ entry _ _ First Mm)After)as(g&y&m2&u2&Mm2&D2&Lm2&Rest2&Y&AY&SecondPrice).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(YaD store _ _ _ _ eq_refl Rest2)as(fin&Second&Last)end.
pose proof(proj1(Ybj _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _)_,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=YjY)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=YjY))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply YtR in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as<- <-.
assert(NZ:g<>YjY)by(intro Eq;assert(T:bool_decide(g=YjY)=true)by(now apply bool_decide_spec);congruence).
assert(NF:f<>YjY)by(intro Eq;assert(T:bool_decide(f=YjY)=true)by(now apply bool_decide_spec);congruence).
destruct(FirstPrice ev cur Fr Ev Len Al NF)as(Px&Fx).
destruct(SecondPrice ev(cur+x)%w Fr EvV Cell Align NZ)as(Py&Gy).
assert(Fsum:w2n(f+g)%w=w2n f+w2n g)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Dsum:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Axy:w2n(x+y)%w mod 32=0)by(rewrite Dsum,N.add_mod by discriminate;rewrite AX,AY;reflexivity).
apply(Ygeg cur(f+g)%w(x+y)%w gas Al Axy);try assumption.
rewrite Add in Py;rewrite Dsum,Fsum,N.add_assoc,Py,Px;lia.
Qed.

Import QbdE.
End QbdI.

Module QbdJ.
Import Qac.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import QbdD Qadt QaB QaK Qak Qcg QbdE QbdG Qa53 QhL Qajb QaMh Qabv QcA Qf5 QAh QaN Qbm Ql5 QeJ QJ QbdI.
Definition Ygei key tail:=DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost2")
[Var Local(strlit "in_start");Var Local(strlit "in_size");Var Local(strlit "out_start");Var Local(strlit "out_size")]
(DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local key](Y2d tail)).
Definition Ygej(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "extend_memory_cost2")|_=>false end.


Theorem Ygek {F}(s t:state 64 F)ev gas cur key tail rv:
mapped s ->YH ev ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Ygei key tail,s)=(Some(panSem.Return rv),t) ->
exists a b c d i j k l fee delta(u last:state 64 F),
FLOOKUP(locals s)(strlit "out_start")=Some(Yi6 a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(Yi6 i j k l) /\
reached(Ygei key tail)s(Y2d tail)u/\
FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y2d tail,u)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\YAS[strlit "out_start";strlit "out_size"]s u/\ Yy u=Yy s/\
w2n fee+100<=w2n gas/\w2n delta<274877906944/\
(Qae9.YTj(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(Ygei key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Yg9);(strlit "n1",Yg9);(strlit "s2",Yg9);(strlit "n2",Yg9)],(Y65,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yg9)=shape_of ?v|- _=>destruct(YIP v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yg9)=shape_of ?v|- _=>destruct(YIP v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdHD entry z value C Body)as(f&delta& -> &Limit).
pose proof(Ydey entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd8D st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yy u=Yy s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygee u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin&Paid).
assert(Slots:YAS[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(Qae9.YTj(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(Ygeh entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(Ygeb entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End QbdJ.

Module QbdK.
Import Qac.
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
Lemma Ygel {F}(s t:state 64 F)key f args ev cost:
YrE f=Some cost ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YxA s t key f args ->globals t=globals s/\forall off,off<232 ->off<>16 ->Yj t ev off=Yj s ev off.
Proof.
intros Check M Fm Ev(vs&b&ls&sh&rv&z&Args&Look&Run& ->).
assert(Room:w2n ev+280<=dimword 64)by(destruct Fm as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold YrE in Check;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*;destruct(Yj en ev 16)as[sp]eqn:S.
assert(R:eval en(Ygk 16)=Some(ValWord sp))by(apply(YeI en ev 16 sp Ev);[apply(Ycf en ev 16 M Fm);lia|exact S]).
destruct(YEq en z ev sp rv Ev R Run)as(G&_&Other);split;[exact G|intros off Bound Diff].
change(memory z(ev+n2w off)%w=memory en(ev+n2w off)%w).
apply(Other(ev+n2w off)%w);intro Eq;apply(f_equal w2n)in Eq;rewrite !QZ.Yq in Eq by lia;lia.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YwW(set_locals ls(dec_clock s))z ev rv(proj1 M)Ev ltac:(lia)Run)as(G&Mem);split;[exact G|intros off Bound Diff].
change(memory z(ev+n2w off)%w=memory s(ev+n2w off)%w).
apply(Mem(ev+n2w off)%w);left;rewrite YvQ by lia;lia.
Qed.
Theorem Ygem {F} fuel p root(start s t:state 64 F)ev ret tail n:
scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\globals u=globals s/\
forall off,off<232 ->off<>16 ->Yj u ev off=Yj s ev off.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Site E.
Ltac same_pricing_scan S st last:=injection S as<- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]].
- same_pricing_scan Scan s t.
- destruct p;try solve[same_pricing_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scan_message_operands]in Scan;destruct(YrE f)as[cost|]eqn:Price;[|same_pricing_scan Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:YxA s mid key f es)by(exists vs,b,ls,rt,val,z;auto)end.
destruct(Ygel s mid _ f _ ev cost Price M Fm Ev Bind)as(G&Keep).
destruct(IH rest mid last q consumed Next(YQ _ _ _ _ Call M)Fm(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))G)Ev)At Body)as(u&final&R&Tail&Exit&Gu&Cells).
exists u,final;split;[exact R|split;[exact Tail|split;[rewrite End;exact Exit|split;[exact(eq_trans Gu G)|intros off B D;rewrite Cells,Keep by assumption;reflexivity]]]].
Qed.
End QbdK.

Module QbdL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q7E Qm2 Qpa QQ QaK QadW QaG Qak Qap Qav Qat Qag QG Qbw QaB QbU QEa.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qadr QU QT QaZ Qbf QY Qbn Qc0 QhR QcA Qk7 QaBO Qh2 Qcg QN.
Local Opaque evaluate.
Import Q39 Qpe QcA Qah Qce QaB Qcg QaF Qmd Qay Q9H.
Theorem Ygen {F}(s t:state 64 F)ev len delta rv:
mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word len ->
Ya s(strlit "expand_by")delta ->evaluate(Yc9,s)=(Some(panSem.Return rv),t) ->
Yj t ev 32=panSem.Word(len+delta)%w.
Proof.
intros M Fr Ev L D Run;rewrite expansion_split in Run.
assert(G:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(delta=n2w 0)then n2w 1 else n2w 0)))by(cbn[expand_quantity eval];rewrite D;reflexivity).
destruct(Y5f s t _(panLang.Return(panLang.Const(n2w 0)))expansion_decls rv eq_refl Run)as(w&Test&Path);rewrite G in Test;injection Test as<-.
destruct(bool_decide(delta=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst delta;rewrite(proj1 WORD_ADD_0).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return rv),t))in Path.
apply Ypb in Path;subst t;exact L.
- change(evaluate(expansion_decls,s)=(Some(panSem.Return rv),t))in Path;unfold expansion_decls in Path.
destruct(returned_decl _ _ _ _ _ _ _ Path)as(v1&u1&R1&B1& ->).
rewrite(YeI s ev 32 len Ev(Ycf s ev 32 M Fr ltac:(lia)eq_refl)L)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cs:=st)in R3 end.
assert(CL:Ya cs(strlit "len")len)by(apply Yat;[discriminate|apply YaS]).
assert(CD:Ya cs(strlit "expand_by")delta)by(apply Yat;[discriminate|apply Yat;[discriminate|exact D]]).
change(eval cs(Y4t "len" "expand_by")=Some v3)in R3;rewrite(Y2h _ _ _ _ _ CL CD)in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?st)=_=>set(entry:=st)in B3 end.
assert(New:Ya entry(strlit "nlen")(len+delta)%w)by apply YaS.
unfold capacity_body,YdH0 in B3.
destruct(YaD(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(v&Grow&Tail).
destruct(YaD(YFg clear_address expand_quantity)_ _ _ _ eq_refl Tail)as(z&Clear&End).
destruct(YcO _ _ _ _ _ _ End)as(final&Put&Ret);apply Ypb in Ret;subst u3.
assert(NE:Ya z(strlit "nlen")(len+delta)%w).
{ unfold Ya;rewrite(Ylt(strlit "nlen")(YFg clear_address expand_quantity)eq_refl v z None Clear Logic.I),(Ylt(strlit "nlen")(If expansion_cond growth_arm panLang.Skip)eq_refl entry v None Grow Logic.I);exact New. }
pose proof(Yap(strlit "ev")YmA(proj1 active_writer_table) ((If expansion_cond growth_arm panLang.Skip),entry) (proj1 M)eq_refl _ _ Grow)as Ev1.
pose proof(Yap(strlit "ev")YmA(proj1 active_writer_table) (YFg clear_address expand_quantity,v) (eq_trans(evaluate_code_invariant _ _ _ _ Grow)(proj1 M))eq_refl _ _ Clear)as Ev2.
assert(Ez:YF z ev)by(exact(eq_trans Ev2(eq_trans Ev1 Ev))).
exact(proj1(proj2(YbH z final _(Var Local(strlit "nlen"))_(len+delta)%w(Ydx z _ ev 32 Ez)NE Put))).
Qed.
End QbdL.

Module QbdM.
Import Qac QjP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import QbdD Qadt QaB QaK Qak Qcg QbdE QbdG Qa53 QhL Qajb QaMh Qabv Qf5 QAh QaN Qbm Ql5.
Import QbdJ QU2 Qch Qbr QJ QQu Qa3 QbU Qbu ProtectedGlobal QjD Q0D Qaa Qab Qce Qah QcA Qa6.
Import QbdK QQH QjE QbdL Qtb Qgu QadU Qh2 Qdt Qyl Qa7.
Definition YqW(p:prog 64):=match p with
|Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "extend_memory")
|_=>false end.
Definition Ygeo:=[strlit "x";strlit "out_start";strlit "out_size"].
Definition Ygep op:=Y2d(after_access(Yh(Yaz op))).
Definition Ygeq op:=match prefix_target YqW Ygeo(Ygep op)with
|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Lemma Yger op:op=244 \/op=250 ->
prefix_target YqW Ygeo(Ygep op)=Some(Seq(discard "extend_memory"[Y1E])(Ygeq op)).
Proof. intros[->| ->];reflexivity. Qed.
Theorem Yges {F} op(s t:state 64 F)rv fee delta:
(op=244 \/op=250) ->code s=Yi ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(Ygep op,s)=(Some(panSem.Return rv),t) ->
exists caller en closed next last result,
reached(Ygep op)s(Seq(discard "extend_memory"[Y1E])(Ygeq op))caller/\
YAS Ygeo s caller/\reached(Ygep op)s Yc9 en/\
Ya en(strlit "expand_by")delta/\evaluate(Yc9,en)=(Some(panSem.Return result),closed) /\
reached(Ygep op)s(Ygeq op)next/\Yy next=Yy closed/\
locals next=locals caller/\ evaluate(Ygeq op,next)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\(exists finish,evaluate(before_mark YqW(Ygep op),s)=(None,finish) /\Yy finish=Yy en).
Proof.
intros Op C Qu Run.
destruct(YgF _ _ _ _(Yger op Op)_ _ _ _ _(reached_root _ s)Run)as(caller&endc&Path&At&Slots&Site).
destruct(YjO _ _ _ _ _ Path _ _ Site)as(z&Z&Exit);rewrite Run in Z;injection Z as<-.
destruct(YfH _ _ _ _ _ Path)as(finish&Prefix&Data).
destruct(Yql _ _ _ _ _ _ Site)as(vs&p&ls&rt&result&closed&Args&Look&Body&Rest).
pose proof(YdAd _ _ _ _ _ _ _ _ _ _ _ _ Site Args Look Body)as Normal.
assert(X:FLOOKUP(locals caller)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]))by(rewrite(Slots(strlit "x")ltac:(cbn;auto));exact Qu).
assert(Tick:clock caller<>0)by(intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate).
assert(Enter:QJ.entry_call caller(strlit "extend_memory")[Y1E]p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[Y1E]=Some vs)in Args;unfold Y1E,Y7Y in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Cc:code caller=Yi)by(now rewrite(Yll _ _ _ _ At)).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|exists finish;split;[exact Prefix|exact Data]]]]]].
Qed.
End QbdM.

Module QbdN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmw Qeo Qbg QhY QbVy QCx QbXp QOu QH6 Qbb9 QbYC QPx QSF QbXo QxQ QyK QY QT Qon Qd3 QcA QZ Qap QbU Qbr QbM QgF QT3 QD5 Qbq QqH QpW Qyx QQ QjE Qe8 QeF Qab Q3O Qao QJ Qbw Qag Qbz Qkw QN Qam Qav Q0T Qkd QbdM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykx o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeC ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Yo2 x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).


Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).

Theorem Yget(e y:state 64 F)f0 r mark:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(mark=sender_site \/mark=YqW) ->
(forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
YcE(before_mark YbX(Yh f0))e Inv site f args) ->
Inv e ->evaluate(before_mark mark(before_mark YbX(Yh f0)),e)=(r,y) ->YaW r ->Inv y.
Proof.
intros Kind M Cut Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YgZS o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ YgTS extra Ypt r _ _ M _ _).
- destruct Kind as[->| ->];destruct Cut as[->| ->];vm_compute;reflexivity.
- intros f B;unfold YgTS in B;apply andb_true_iff in B as[B Ne].
unfold YNc,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+apply bool_decide_spec in H;subst f;discriminate Ne.
- intros q f args Name Call x0 p0 ls0 rt0 rr last R0.
destruct(YgI mark _ _ _ _ _ _ _ _(reached_root _ e)R0 Call)as(site&Full&Here).
assert(W:YcE(before_mark YbX(Yh f0))e Inv site f args).
2:{ exact(W x0 p0 ls0 rt0 rr last Full). }
destruct Name as[Wr|Ext].
+refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
*apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
*apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&W)En Body Flow.
split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QT3.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YGl(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite<-(W i I);unfold Yj;apply Keep;intros j J Eq.
pose proof(YgZQ ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No;congruence.
Qed.
End Prefix.
End QbdN.

Module QbdO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmw Qbg QhY QbVy QCx QOu QSF QbXo QUX QyK QY QT Qon Qd3 QcA QZ Qap QaG QbU Qbr QaF QbM QgF Qbq QqH QpW Qyx QQ QjE Qe8 QeF Qab QbdM Qao QJ Qbw Qag Qbz Qkw Qk5 QN QD8 Qam Qav Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Definition Ygeu p:=before_mark YqW(YdK p).
Definition Ygev:=List.map strlit["warm_address";"calculate_delegation_cost";"ext_code_of"].
Definition Ygew f:=YHp f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||
bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked") ||Ydr Ygev f.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykx o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeC ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Yo2 x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).


Lemma Ygex(x z:state 64 F)dst val r:
Yvn[72;184]dst val=true ->YF x ev ->
evaluate(panLang.Store dst val,x)=(r,z) ->YaW r ->Yj z ev 32=Yj x ev 32.
Proof.
intros Sq Ev Run Flow.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev ptr v Sq Ev A V)as(i&wv&In& -> & ->).

unfold Yj;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run))).
intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.

Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Inv:=(fun x=>Live x/\Yj x ev 32=Yj o ev 32).

Lemma Ygey(e y:state 64 F)code r(extra:mlstring->bool):
Yj3 Ypt(effect_function(fun f=>Ygew f||extra f)5)code=true ->
mapped e ->
(forall site f args,(Ydr Ygev f=true \/extra f=true) ->YN site f args ->
YcE code e Inv site f args) ->
Inv e ->evaluate(code,e)=(r,y) ->YaW r ->Inv y.
Proof.
intros Check M Writers Ie Run Flow.
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:Yle x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YUZ o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Ypg;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact W. }
refine(YAa _ e Inv T0 _(YoW _ _ Inv T0(fun f=>Ygew f||extra f)_ M 5)M Ypt _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix&W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:(f=strlit "stack_pop" \/f=strlit "charge_gas") ->Yj z ev 32=Yj o ev 32).
{ intros[->| ->];rewrite<-W.
- pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r0 Mx Fr Ev Body Fl 32(or_intror(or_introl eq_refl))).
- exact(YGm x z(strlit "charge_gas")args p ls rt ev r0 ltac:(vm_compute;reflexivity)Mx Ev Enter Body 32(or_intror(or_introl eq_refl))). }
apply orb_true_iff in B as[B|Ex].
2:{ exact(Writers site f args(or_intror Ex)Here x p ls rt r0 z At Full Enter Body Fl). }
unfold Ygew in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split;[split|apply Step;tauto].
*exact(YgSM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Yvs _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split;[split|apply Step;tauto].
*exact(YgSM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Yvs _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ rewrite<-W;unfold Yj.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgNl o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
+exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At(Ix&W0)Body Fl;destruct q;try discriminate Sp.
split.
2:{ rewrite<-W0.
exact(Ygex x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(Yfys x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Lemma length_step(e y:state 64 F)f0 r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,Ydr Ygev f=true ->YN site f args ->
YcE(Ygeu(Yh f0))e Inv site f args) ->
Inv e ->evaluate(Ygeu(Yh f0),e)=(r,y) ->YaW r ->Inv y.
Proof.
intros Kind M Writers.
refine(Ygey e y _ r(fun _=>false)_ M _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- intros site f args[W|E];[exact(Writers site f args W)|discriminate].
Qed.
End Prefix.
End QbdO.

Module QbdP.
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
Import Qdt Qa2S QY QT QU Qgw Qak QaF Qpe QdU Qhu QsK Qaw Qr1 QrF Qag QN QaZ Qa53 Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Theorem Ygez {F}(s t:state 64 F)ev gas fee delta tail rv:
code s=Yi ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(YaTG tail,s)=(Some(panSem.Return rv),t) ->
fee<>YjY/\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Budget Q Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Add&Tail&End).
cbn[extra.OPT_MMAP eval YHI]in Args;rewrite Q in Args.
destruct(FLOOKUP(locals s)(strlit "access_cost"))as[[[a]| |]|]in Args;
destruct(FLOOKUP(locals s)(strlit "transfer_cost"))as[[[b]| |]|]in Args;try discriminate Args.
change(Some[ValWord(a+(b+n2w 0))%w;ValWord fee]=Some vs)in Args.
set(access:=(a+(b+n2w 0))%w)in*;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Add with evaluate(_,?st)=_=>set(entry:=st)in Add end.
destruct(YaL4 entry mid access v eq_refl Add)as(need& -> &_).
pose proof(@Yf5 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _ C Add)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Need:Ya u(strlit "need")need)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Tail)as(args&sub&lx&rt&ret&paid&Arg&Lookup&Pay&Rest).
cbn[YHI extra.OPT_MMAP eval]in Arg;rewrite Need in Arg;injection Arg as<-.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)C)).
rewrite Cu,YaTF in Lookup;injection Lookup as<- <- <-.
lazymatch type of Pay with evaluate(_,?st)=_=>set(pay:=st)in Pay end.
destruct(Yadc _ _ _ Pay)as(e&before&Active&Read&Old).
assert(Eu:YF pay ev)by(unfold YF;rewrite(f_equal snd Data:globals pay=globals s);exact Ev).
unfold YF in Eu;rewrite Eu in Active;injection Active as<-.
unfold Yj in Gas,Old;rewrite(f_equal fst Data:memory pay=memory s),Gas in Old;injection Old as<-.
destruct(Y2w pay paid ev gas need ret Eu eq_refl Read Pay)as(after&Cell&Debit).
assert(NZ:ValWord need<>ValWord YjY)by(intros Eq;injection Eq as ->;change(w2n after+18446744073709551615=w2n gas)in Debit;lia).
destruct(Y9T entry mid access fee(ValWord need)eq_refl eq_refl Add NZ)as(sum&Eq&Total);injection Eq as<-.
split;[intro Max;subst fee;change(w2n need=w2n access+18446744073709551615)in Total;lia|lia].
Qed.

Definition Ygf0:=If(Cmp Equal(YHI "vz") (panLang.Const(n2w 0)))
(Assign Local(strlit "transfer_cost") (panLang.Const(n2w 11300)))panLang.Skip.
Definition YZD(cc:bool)tail:=
Dec(strlit "access_cost")One(panLang.Const(n2w 100)) (Seq Yao6
(if cc then DecCall(strlit "vz")One(strlit "u256_is_zero") [YHI "value"] (YaTH tail)
else YaTH tail)).
Lemma Ygf1 {F}(s t:state 64 F)ev gas fee delta tail rv:
code s=Yi ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(YaTH tail,s)=(Some(panSem.Return rv),t) ->
fee<>YjY/\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init&last& [= <-] &Run& ->).
set(first:=set_var(strlit "transfer_cost")(ValWord(n2w 0))s)in*.
destruct(Ydq _ _ _ _ _(Qhu.YL3(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Ygf0 eq_refl)Run)as(after&Step&Next).
assert(Data:=@Yf5 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Ygf0 eq_refl first after _ C Step).
assert(Ea:YF after ev)by(unfold YF;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yj after ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(Ylt(strlit "x")Ygf0 eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
exact(Ygez after last ev gas fee delta tail rv Ca Ea Ga Small Xa Next).
Qed.

Lemma Ygf2 {F} cc(s t:state 64 F)ev gas fee delta tail rv:
code s=Yi ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(YZD cc tail,s)=(Some(panSem.Return rv),t) ->
fee<>YjY/\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init&last& [= <-] &Run& ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
destruct(Ydq _ _ _ _ _(Qhu.YL3(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Yao6 eq_refl)Run)as(after&Step&Next).
assert(Data:=@Yf5 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Yao6 eq_refl first after _ C Step).
assert(Ea:YF after ev)by(unfold YF;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yj after ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(Ylt(strlit "x")Yao6 eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
destruct cc.
- destruct(Ya8 _ _ _ _ _ _ _ _ Next)as(vs&pc&ls&sh&v&mid&fin&Args&L&Body&Tail&End).
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Ca,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@Yf5 F(fun _=>false)
ltac:(intros f Bad;discriminate Bad)(Yh guestFn_u256_is_zero)eq_refl st mid _ Ca Body)as D end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
refine(Ygf1 u fin ev gas fee delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Body)Ca)_ _ Small _ Tail).
+unfold YF;rewrite(f_equal snd D:globals u=globals after);exact Ea.
+unfold Yj;rewrite(f_equal fst D:memory u=memory after);exact Ga.
+unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Xa.
- exact(Ygf1 after last ev gas fee delta tail rv Ca Ea Ga Small Xa Next).
Qed.
End QbdP.

Module QbdQ.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbx QbE Qax QN QT Q2N Qbl.
Import words.
Import QbdM Qbr Qch QbRI QbU Qaa Qa7 Qf5 Qk5 Qbm Qag.
Local Opaque evaluate Yi guestAst.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_sequence_spine(p:prog 64):bool:=
if mark p then match p with Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a&&checked_sequence_spine b
|Dec _ _ _ b=>checked_sequence_spine b|DecCall _ _ f _ b=>allowed f&&checked_sequence_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Lemma sequence_spine_path {F} p:checked_sequence_spine p=true ->forall(s t:state 64 F)goal,
code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(Ya2 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];
pose proof(Yfb _ _ _ _ C Edge)as Cu;
cbn[checked_sequence_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+pose proof(YaT mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.

Open Scope N_scope.
Import ListNotations.
Definition expansion_bad:=Eval vm_compute in grow_bad YqW[]20.
Definition Ygf3 f:=negb(Ydr expansion_bad f).
Example expansion_closed:forallb(YaG YqW Ygf3)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example expansion_path_checked op:(op=244 \/op=250) ->
checked_sequence_spine YqW Ygf3(Yh(Yaz op))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Fixpoint expansion_first(p:prog 64):bool:=
if Yg6 p then false else
if YqW p then true else
match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>expansion_first b|_=>false end.

Lemma Ygf4 p:expansion_first p=true ->
before_mark YqW(YdK p)=before_mark YqW p.
Proof.
unfold YdK.
induction p;cbn[expansion_first before_mark Yg6 YqW];try discriminate.
- intro H;now rewrite IHp.
- destruct p1;cbn[before_mark YqW];try(intro H;now rewrite IHp2).
destruct(bool_decide _);[reflexivity|intro H;now rewrite IHp2].
- destruct(bool_decide _);[discriminate|cbn[before_mark YqW];intro H;now rewrite IHp].
Qed.

Lemma Ygf5 {F} op(h site:state 64 F)q:
(op=244 \/op=250) ->code h=Yi ->
reached(Yh(Yaz op))h q site ->YqW q=true ->
exists z,evaluate(before_mark YqW(YdK(Yh(Yaz op))),h)=(None,z) /\
Yy z=Yy site.
Proof.
intros Op C R Mark.
pose proof(sequence_spine_path _ _ expansion_closed _(expansion_path_checked op Op)h site q C R Mark)as Path.
rewrite Ygf4;[exact(YfH _ _ _ _ _ Path)|destruct Op as[->| ->];reflexivity].
Qed.

Lemma Ygf6 {F} op(h site paid finish en:state 64 F)q:
(op=244 \/op=250) ->code h=Yi ->
reached(Yh(Yaz op))h(Ygep op)paid ->
reached(Ygep op)paid q site ->YqW q=true ->
evaluate(before_mark YqW(Ygep op),paid)=(None,finish) ->
Yy finish=Yy en ->
exists z,evaluate(before_mark YqW(YdK(Yh(Yaz op))),h)=(None,z) /\
Yy z=Yy en.
Proof.
intros Op C R At Mark Run Data.
assert(Check:checked_sequence_spine YqW Ygf3(Ygep op)=true)
by(destruct Op as[->| ->];reflexivity).
pose proof(sequence_spine_path _ _ expansion_closed _ Check paid site q
(eq_trans(Yll _ _ _ _ R)C)At Mark)as Path.
destruct(YfH _ _ _ _ _ Path)as(z&Body&Eq).
rewrite Run in Body;injection Body as<-.
destruct(Ygf5 op h site q Op C(Yn _ _ _ _ _ _ R At)Mark)as(t&E&D).
exists t;exact(conj E(eq_trans D(eq_trans(eq_sym Eq)Data))).
Qed.
End QbdQ.

Module QbdR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbdP QbdQ Qch Qdt QjP Qyl QT QU Qh2 Qbr Qf5 Qtb Qa1 QaN QbdM Qae8 QJ Qac Qag Qa7 QN Qa53.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YRE.
Definition Ygf7 op:=YZD(op=?242) (after_access(Yh(Yaz op))).
Definition Y4w op:=match prefix_target YqW Ygeo(Ygf7 op)with
|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Lemma Ygf8 op:op=241 \/op=242 ->
prefix_target YqW Ygeo(Ygf7 op)=Some(Seq(discard "extend_memory"[Y1E])(Y4w op)).
Proof. intros[->| ->];reflexivity. Qed.
Theorem Ygf9 {F} op(s t:state 64 F)rv fee delta:
(op=241 \/op=242) ->code s=Yi ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(Ygf7 op,s)=(Some(panSem.Return rv),t) ->
exists caller en closed next last result,
reached(Ygf7 op)s(Seq(discard "extend_memory"[Y1E])(Y4w op))caller/\
YAS Ygeo s caller/\reached(Ygf7 op)s Yc9 en/\
Ya en(strlit "expand_by")delta/\evaluate(Yc9,en)=(Some(panSem.Return result),closed) /\
reached(Ygf7 op)s(Y4w op)next/\Yy next=Yy closed/\
locals next=locals caller/\ evaluate(Y4w op,next)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\Yy caller=Yy en.
Proof.
intros Op C Qu Run.
destruct(YgF _ _ _ _(Ygf8 op Op)_ _ _ _ _(reached_root _ s)Run)as(caller&endc&Path&At&Slots&Site).
destruct(YjO _ _ _ _ _ Path _ _ Site)as(z&Z&Exit);rewrite Run in Z;injection Z as<-.
destruct(Yql _ _ _ _ _ _ Site)as(vs&p&ls&rt&result&closed&Args&Look&Body&Rest).
pose proof(YdAd _ _ _ _ _ _ _ _ _ _ _ _ Site Args Look Body)as Normal.
assert(X:FLOOKUP(locals caller)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]))by(rewrite(Slots(strlit "x")ltac:(cbn;auto));exact Qu).
assert(Tick:clock caller<>0)by(intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate).
assert(Enter:QJ.entry_call caller(strlit "extend_memory")[Y1E]p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[Y1E]=Some vs)in Args;unfold Y1E,Y7Y in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Cc:code caller=Yi)by(now rewrite(Yll _ _ _ _ At)).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|reflexivity]]]]].
Qed.

Lemma YgfA {F} op(h site:state 64 F)q:
(op=241 \/op=242) ->code h=Yi ->
reached(Yh(Yaz op))h q site ->YqW q=true ->
exists z,evaluate(before_mark YqW(Yh(Yaz op)),h)=(None,z) /\
Yy z=Yy site.
Proof.
intros Op C R Mark.
assert(Check:checked_sequence_spine YqW Ygf3(Yh(Yaz op))=true)
by(destruct Op as[->| ->];vm_compute;reflexivity).
exact(YfH _ _ _ _ _(sequence_spine_path _ _ expansion_closed _ Check h site q C R Mark)).
Qed.
End QbdR.

Module QbdS.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.

Import Qbg Qxg QbdO QPx QbdR Qch Qb1I QxQ QY QT Qap Qak Qbr QaF Qf5 QaN Qao QJ Qa7 Qaa QN.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Import ListNotations.


Fixpoint YgfB(p:prog 64):bool:=
negb(YbX p) && (sender_site p||
match p with Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>YgfB q|_=>false end).

Lemma YgfC {F} target(x:state 64 F)p h:
caller_path sender_site target x p h ->YgfB p=true ->
caller_path sender_site(before_mark YbX target)x(before_mark YbX p)h.
Proof.
intros Path;induction Path.
- intro;destruct target;try discriminate H;apply at_mark;exact H.
- cbn[YgfB];intro A;eapply after_dec;[reflexivity|exact H0|exact H1|apply IHPath;exact A].
- cbn[YgfB];rewrite H;intro A;apply andb_true_iff in A as[B A];apply negb_true_iff in B.
cbn[before_mark];rewrite B;eapply after_seq;[reflexivity|exact H0|apply IHPath;exact A].
- cbn[YgfB];rewrite H;intro A;eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|apply IHPath;exact A].
Qed.

Definition sender_binding op:=match Y4w op with
|Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Definition sender_args op:=match sender_binding op with
|DecCall _ _ _ args _=>args|_=>[]end.
Definition sender_body op:=match sender_binding op with
|DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YgfD:=panLang.Store(Yfn(strlit "ev")72)(panLang.Const(n2w 0)).
Lemma YgfE op:(op=241 \/op=242) ->
Y4w op=Dec(strlit "reservoir")One(Yba(strlit "ev")72)
(Seq YgfD(sender_binding op)) /\
sender_binding op=DecCall(strlit "sender")One(strlit "get_account")(sender_args op)(sender_body op) /\
arithmetic_read_only(arithmetic_reader 12)(before_mark YbX(sender_body op))=true/\
checked_binding_spine sender_site YgTQ(Yh(Yaz op))=true/\
YgfB(Yh(Yaz op))=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma YgfF {F} target(u x:state 64 F)args q:
caller_path YbX target u(DecCall(strlit "sender")One(strlit "get_account")args q)x ->
exists b ls rt v z,QJ.entry_call x(strlit "get_account")args b ls rt/\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\
caller_path YbX target u q(set_var(strlit "sender")v(set_locals(locals x)z)).
Proof. intros P;inversion P;subst;[discriminate|do 5 eexists;split;[eassumption|split;eassumption]]. Qed.

Lemma YgfG {F} target(u next:state 64 F)q ev(rec:word 64):
YH ev ->w2n rec+104<=w2n ev ->YF next ev ->
caller_path YbX target u
(Dec(strlit "reservoir")One(Yba(strlit "ev")72)(Seq YgfD q))next ->
exists x,reached(Dec(strlit "reservoir")One(Yba(strlit "ev")72)(Seq YgfD q))next q x/\
caller_path YbX target u q x/\Yj x ev 32=Yj next ev 32.
Proof.
intros Fr Gap Ev Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_|- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(YgfD,?st)=(None,?last) |- _=>
exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];
exact(Ygex ev rec Fr Gap st last(Yfn(strlit "ev")72) (panLang.Const(n2w 0))None eq_refl Ev E Logic.I)
end.
Qed.

Definition YgfH {F} op(h:state 64 F)ev:Prop:=
forall site x args b ls rt val z,
caller_path sender_site site x(YeA op)h ->sender_site site=true ->
YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Yj z ev 32=Yj x ev 32.

Lemma YgfI {F} op(h next u:state 64 F)ev(rec:word 64)target:
(op=241 \/op=242) ->code h=Yi ->YH ev ->w2n rec+104<=w2n ev ->
YgfH op h ev ->
reached(Yh(Yaz op))h(Y4w op)next ->
YF next ev ->caller_path YbX target u(Y4w op)next ->
Yj u ev 32=Yj next ev 32.
Proof.
intros Op C Fr Gap Keep R Ev Path.
destruct(YgfE op Op)as(Layout&Bind&Pure&Check&First).
rewrite Layout in R,Path.
destruct(YgfG _ _ _ _ _ _ Fr Gap Ev Path)as(x&Site&Tail&Len).
pose proof(Yn _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(YgfC _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(YgfF _ _ _ _ _ Tail)as(b&ls&rt&val&z&Entry&Run&After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run)as Same.
destruct(YfH _ _ _ _ _ After)as(y&Eval&Data).
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(Yll _ _ _ _ At)C)).
pose proof(Ydk _(YbQ 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
rewrite<-Len,<-Same;unfold Yj;now rewrite(f_equal fst(eq_trans(eq_sym Data)Back):memory u=memory z).
Qed.
End QbdS.

Module QbdT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbr QxQ QbdM.
Open Scope N_scope.
Fixpoint expansion_before_funds(p:prog 64):bool:=
if YbX p then false else
if YqW p then true else
match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>expansion_before_funds b|_=>false end.

Lemma YgfJ p:expansion_before_funds p=true ->
before_mark YqW(before_mark YbX p)=before_mark YqW p.
Proof.
induction p;cbn[expansion_before_funds before_mark YbX YqW];try discriminate.
- intro H;now rewrite IHp.
- destruct p1;cbn[before_mark YqW];try(intro H;now rewrite IHp2).
all:repeat match goal with|- context[if ?b then _ else _] =>destruct b;cbn[before_mark YqW];try discriminate end;
first[reflexivity|intro H;now rewrite IHp2].
- intro H;now rewrite IHp.
Qed.
End QbdT.

Module QbdU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmw Qeo Qbg QhY QbVy QCx QbXp QOu QH6 Qbb9 QbYC QPx QSF QbXo QxQ QyK QY QT Qon Qd3 QcA QZ Qap QbU Qbr QbM QgF QT3 QD5 Qbq QqH QpW Qyx QQ QjE Qe8 QeF Qab Q3O Qao QJ Qbw Qag Qbz Qkw QN Qam Qav QbdO Q0T Qkd Qa6 QbdM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykx o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeC ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Yo2 x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).


Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Inv:=(fun x=>Live x/\Yj x ev 32=Yj o ev 32).

Lemma YgfK(e y:state 64 F)f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(Ydr Ygev f=true \/f=strlit "is_account_alive") ->YN site f args ->
YcE(before_mark YbX(Yh f0))e Inv site f args) ->
Inv e ->evaluate(before_mark YqW(before_mark YbX(Yh f0)),e)=(r,y) ->YaW r ->Inv y.
Proof.
intros Kind M Writers.
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:Yle x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YUZ o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Ypg;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact W. }

set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")||bool_decide(f=strlit "u256_is_zero")).
refine(Ygey o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ r extra _ M _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- intros q f args Name Call x p ls rt r0 z At Full En Body Flow.
destruct(YgI YqW _ _ _ _ _ _ _ _(reached_root _ e)At Call)as(site&R&Here).
destruct Name as[Wr|Ext].
+exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z R Full En Body Flow).
+unfold extra in Ext;rewrite !orb_true_iff in Ext;destruct Ext as[[A|C]|Z].
*apply bool_decide_spec in A;exact(Writers site f args(or_intror A)Here x p ls rt r0 z R Full En Body Flow).
*apply bool_decide_spec in C;subst f;destruct Full as(Ix&W);split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z R Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M R)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QT3.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YGl(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
rewrite<-W;unfold Yj;apply Keep;intros j J Eq.
apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
*apply bool_decide_spec in Z;subst f.
exact(reader_invocation _ e Inv(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)T0 M site args Here x p ls rt r0 z R Full En Body Flow).
Qed.
End Prefix.
End QbdU.

Module QbdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx Qxg Qbb8 QbcJ QbVz Q0S QbbS Q0T QbcS QQ6 Q7U QbcK Q6e QH6 Q4o QNC QbXt QbXu QTC QSF Qx2 Qar QxQ QY QT Qkd QYd QEs Qb3 Qan Qap QbU Qbr QaF Qf5 QbM Qaj QaC Qbq QpW QdH Qk3 QQ Qa8 Qe8 Qab Qai Qao QJ Qac Qag Qaa QN QG QAh Qam QbRI Qav Qa6 QbdN QbdS QPx Qka Qch Qbh Qbw QjE QbdT QaU QZ QbdO QbdU QbdM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YgfL input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(before_mark YbX(Yh f0),h)=(r,pre) ->YaW r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
YgTU s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->Yyc s ev msg bs ->(Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec) /\YgfH op h ev/\
(forall z,evaluate(before_mark YqW(Yh f0),h)=(None,z) ->
YF z ev/\Yj z ev 32=Yj h ev 32).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YgcU s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YgcV input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Fr Gap)as Lookup.
assert(Ev:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ygc1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YGQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YGP x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Yo2 x z ev ->(Links ev x/\Tables x/\Yln s x ev msg) ->(Links ev z/\Tables z/\Yln s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yp8 s x z ev msg Saved(YPR x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxn _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyL x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(High32:scratchStart<=w2n(ev+n2w 32)%w).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo.
pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Step:forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
forall x p ls rt v z,reached(before_mark YbX(Yh f0))h site x ->
Live ev rec a x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yaf v ->
Live ev rec a z/\record_words x z rec/\(f<>strlit "extend_memory" ->Yj z ev 32=Yj x ev 32)).
{ intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ split;[|tauto];exact(Y3D start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YWF start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3t _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yp8 s x z ev msg Saved(conj Low High))).
- exact(proj2(YFm start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

enough(Live ev rec a z/\record_words x z rec/\Yj z ev 32=Yj x ev 32)as(J0&J1&J2)by exact(conj J0(conj J1(fun _=>J2))).
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymc in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YN q(strlit "ext_code_of")args' ->reached(before_mark YbX(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\Yj z' ev 32=Yj y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YEO bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|Other].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
exact(conj Lz(conj W Len)). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YE1(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgTG op h x site args Op Mh Visit Here _).
destruct(wmark(YgJ op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y59 x ev ls Fr(proj2(proj2 I0))).
exact(YgTF op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YJB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y34 s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgTC x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|exact(conj(YQX x z ev rec(proj1(proj2 Wa))Gap High)(High _ High32))].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yp8 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.

+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark YbX(Yh f0))h YiM en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y1A en z val(fun y=>Live ev rec a y/\record_words x y rec/\Yj y ev 32=Yj x ev 32)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Len);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split;[intros i I|];unfold Yj;rewrite(f_equal fst E:memory y=memory u);[exact(Ru i I)|exact Len].
*intros u y Fresh(Lu&Ru&Len);split.
-- exact(YgZz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
split;[|exact(eq_trans(Hi _ High32)Len)];exact(Yqf x u y rec Ru(YQX u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiM en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly Kp).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz Kp). }
assert(Writers:forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
YcE(before_mark YbX(Yh f0))h Inv site f args).
{ intros site f args Name Here Sender x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(Step site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good)as(Lz&W&_).
exact(conj Lz(Yqf s x z rec Rx W)). }
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxn _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBI s h H));split;auto|].
exact(YNR s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split.
- exact(YgZT s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x/\Tables x/\Yln s x ev msg)Move h pre f0 r Kind Mh Writers InitH Run Flow).
- split.
2:{ intros z Exec.
assert(Cut:before_mark YqW(before_mark YbX(Yh f0))=
before_mark YqW(Yh f0))by(apply YgfJ;destruct Kind as[->| ->];vm_compute;reflexivity).
rewrite<-Cut in Exec.
assert(Init32:Yj h ev 32=Yj s ev 32)by(unfold Yj;now rewrite(f_equal memory H:memory h=memory s)).
rewrite Init32.
unshelve epose proof(YgfK s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x/\Tables x/\Yln s x ev msg)Move h z f0 None Kind Mh _
(conj(proj1 InitH)Init32)Exec Logic.I)as(Iz&Len).
- intros site f args Name Here x p ls rt v y At(I0&Lx)Enter Body Good.
assert(N:f<>strlit "extend_memory" /\f<>strlit "get_account" /\
(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")).
{ destruct Name as[Name| ->];[apply Ymc in Name;cbn in Name;destruct Name as[<-|[<-|[<-|[]]]]|];
(split;[discriminate|split;[discriminate|first[left;reflexivity|right;right;reflexivity]]]). }
destruct N as(Ne&Ng&F).
destruct(Step site f args F Here ltac:(tauto)x p ls rt v y At I0 Enter Body Good)as(Ly&_&L).
exact(conj Ly(eq_trans(L Ne)Lx)).
- exact(conj(proj1(proj1(proj1(proj2(proj1(proj1 Iz))))))Len). }
intros site x args p ls rt val z Path Mark Here Enter Body.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YfH _ _ _ _ _ Path)as(y&Exec&Eq).
destruct(Yget s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x/\Tables x/\Yln s x ev msg)Move h y f0 None sender_site
Kind Mh(or_introl eq_refl)Writers InitH Exec Logic.I)as(Iy&_).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x
Fr Gap Cls Before After(eq_sym Eq) (eq_trans(proj2 Mx)(eq_sym(proj2(YQ _ _ _ _ Exec Mh))))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Iy)as Ix.
exact(proj2(proj2(Accounts Cls Cell site _ args x p ls rt val z(or_introl eq_refl)Here At Ix Enter Body(fun _=>Mark)))).
Qed.
End Loss.
End QbdV.

Module QbdW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbg QdZ QC2 QY QT QU Q2y QOr QJd QD5 QaD Qel QJ Qac Qag QN QlW Q7r QoS QeY QnL Qbd0.
Open Scope N_scope.

Local Opaque evaluate Yi.
Lemma YgfM {F} root(start s t:state 64 F)key name tail a b c d:
code s=Yi ->
reached root start(DecCall key One(strlit "sat_word")[Var Local name]tail)s ->
FLOOKUP(locals s)name=Some(Yi6 a b c d) ->
evaluate(DecCall key One(strlit "sat_word")[Var Local name]tail,s)=(None,t) ->
exists en last,reached root start tail en/\Yy en=Yy s/\
code en=Yi/\evaluate(tail,en)=(None,last) /\
t=YcQ s last key/\locals en=locals s|+ (key,ValWord(Yhy a b c d)).
Proof.
intros C At V Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,_))as[[r|]u]eqn:H8;[destruct r|];try discriminate Run.
destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(tail,_))as[r last]eqn:Rq;injection Run as<- <-.
do 2 eexists;split;[eapply reached_child;[exact At|eapply continuation_run;[exists vs;exact(conj Args(conj L Tick))|exact H8|exact S|exact T]]|].
cbn[extra.OPT_MMAP eval]in Args;rewrite V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yg9)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of H8 with evaluate(_,?st)=_=>pose proof(YdIr st u a b c d _ eq_refl H8)as Result;
pose proof(@Yf5 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yh guestFn_sat_word)ltac:(vm_compute;reflexivity)st u _ C H8)as Data end.
refine(conj Data(conj(eq_trans(evaluate_code_invariant _ _ _ _ H8)C)(conj Rq(conj eq_refl _)))).
cbn[set_var set_locals locals];now rewrite Result.
Qed.

Lemma YgfN {F} pay(s:state 64 F)vs pc ls rt off size:
(pay=cc_pay \/pay=YuT) ->Ya s(strlit "os")off ->Ya s(strlit "osz")size ->
extra.OPT_MMAP(eval s)(call_args(dc_q(dc_q(dc_q(dc_q pay)))))=Some vs ->
lookup_code Yi(strlit "generic_call")vs=Some(pc,(ls,rt)) ->
pc=Yh guestFn_generic_call/\ FLOOKUP ls(strlit "out_start")=Some(ValWord off) /\FLOOKUP ls(strlit "out_size")=Some(ValWord size).
Proof.
intros Op O Z Args Look.
assert(A:List.nth_error vs 10=Some(ValWord off))by(eapply YdFR;[exact Args|destruct Op as[->| ->];reflexivity|exact O]).
assert(B:List.nth_error vs 11=Some(ValWord size))by(eapply YdFR;[exact Args|destruct Op as[->| ->];reflexivity|exact Z]).
unfold lookup_code in Look;rewrite generic_formals_lookup in Look;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdFQ in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
injection Look as<- <- <-;split;[reflexivity|exact(conj A B)].
Qed.

Lemma YgfO {F} pay root(start u m:state 64 F)ev a b c d i j k l:
(pay=cc_pay \/pay=YuT) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->
FLOOKUP(locals u)(strlit "out_start")=Some(Yi6 a b c d) ->
FLOOKUP(locals u)(strlit "out_size")=Some(Yi6 i j k l) ->
(Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=
w2n(theWord(Yj u ev 32))) ->
exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag/\YEh u en/\Y94 en ev.
Proof.
intros Pay C R Run O Z Fits.
assert(Sh:Yg0J pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(Yg0I _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& -> &Slots1).
rewrite E2 in R1,Run1;destruct(Yg0I _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& -> &Slots2).
assert(S3:dc_q(dc_q pay)=DecCall(strlit "os")One(strlit "sat_word")[Var Local(strlit "out_start")](dc_q(dc_q(dc_q pay))))by(destruct Pay as[->| ->];reflexivity).
assert(S4:dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")One(strlit "sat_word")[Var Local(strlit "out_size")](dc_q(dc_q(dc_q(dc_q pay)))))by(destruct Pay as[->| ->];reflexivity).
rewrite S3 in R2,Run2.
destruct(YgfM _ _ _ _ _ _ _ a b c d C2 R2 ltac:(rewrite Slots2,Slots1 by discriminate;exact O)Run2)
as(e3&l3&R3&M3&C3&Run3& -> &L3).
rewrite S4 in R3,Run3.
destruct(YgfM _ _ _ _ _ _ _ i j k l C3 R3 ltac:(rewrite L3,FLOOKUP_UPDATE;rewrite Slots2,Slots1 by discriminate;exact Z)Run3)
as(e4&l4&R4&M4&C4&Run4& -> &L4).
rewrite E5 in R4,Run4.
destruct(Ydii _ _ _ e4 l4 Run4)as(p&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&Args&Look&_);rewrite C4 in Look.
assert(Os:Ya e4(strlit "os")(Yhy a b c d))by(unfold Ya;rewrite L4,L3,!FLOOKUP_UPDATE;reflexivity).
assert(Oz:Ya e4(strlit "osz")(Yhy i j k l))by(unfold Ya;rewrite L4,FLOOKUP_UPDATE;reflexivity).
destruct(YgfN pay e4 vs p ls rt _ _ Pay Os Oz Args Look)as(-> &Off&Size).
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yy e4=Yy u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ split.
{ pose proof Entry as(vs' &Eval&L&_);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A3:List.nth_error args 3=Some YS4 \/List.nth_error args 3=Some to_target)
by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(Yg0G _ _ _ _ _ _ A3 A4 Eval L)as(sender&recipient&From&To&LocalTo&Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite L4,L3,!FLOOKUP_UPDATE in LocalTo;rewrite Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yj;rewrite<-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold Ya;rewrite L4,L3,!FLOOKUP_UPDATE;rewrite Slots2,Slots1 by discriminate;exact Mm. }
eexists _,_;refine(conj Off(conj Size _)).
rewrite M3,M2,M1 in M4.
change(Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n(theWord(Yj e4 ev 32))).
unfold Yj;rewrite(f_equal fst M4:memory e4=memory u);exact Fits.
}

rewrite !YfZE by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.

Definition YgfP {F}(u:state 64 F)ev:Prop:=
exists a b c d i j k l,
FLOOKUP(locals u)(strlit "out_start")=Some(Yi6 a b c d) /\
FLOOKUP(locals u)(strlit "out_size")=Some(Yi6 i j k l) /\
(Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=
w2n(theWord(Yj u ev 32))).

 
Lemma YgfQ {F} pay root(start u m:state 64 F)ev:
(pay=cc_pay \/pay=YuT) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->
exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag/\YEh u en/\
(YgfP u ev ->Y94 en ev).
Proof.
intros Pay C R Run;destruct(classic(YgfP u ev))as[(a&b&c&d&i&j&k&l&O&Z&Fits)|Bad].
- destruct(YgfO pay root start u m ev a b c d i j k l Pay C R Run O Z Fits)
as(en&flag&mid&A&B&G&D&E&H&Fout).
exists en,flag,mid;exact(conj A(conj B(conj G(conj D(conj E(conj H(fun _=>Fout))))))).
- destruct(Yg0K pay root start u m Pay C R Run)as(en&flag&mid&A&B&G&D&E&H).
exists en,flag,mid;exact(conj A(conj B(conj G(conj D(conj E(conj H(fun X=>False_rect _(Bad X)))))))).
Qed.
End QbdW.

Module QbdX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbdP QnL QY QT Qajb Qabv Qap QaF QhL QbdE QaN QQ QaMh QeY Qaw QbdI Qae9 Qae8 Qadt QJ Qac Qag QoS QN QeJ.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YRE.
Definition YgfR cc key tail:=DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost2")
[Var Local(strlit "in_start");Var Local(strlit "in_size");Var Local(strlit "out_start");Var Local(strlit "out_size")]
(DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local key](YZD cc tail)).
Theorem YgfS {F} cc(s t:state 64 F)ev gas cur key tail rv:
mapped s ->YH ev ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(YgfR cc key tail,s)=(Some(panSem.Return rv),t) ->
exists a b c d i j k l fee delta(u last:state 64 F),
FLOOKUP(locals s)(strlit "out_start")=Some(Yi6 a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(Yi6 i j k l) /\
reached(YgfR cc key tail)s(YZD cc tail)u/\
FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(YZD cc tail,u)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\YAS[strlit "out_start";strlit "out_size"]s u/\ Yy u=Yy s/\
w2n fee<=w2n gas/\w2n delta<274877906944/\
(Qae9.YTj(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(YgfR cc key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Yg9);(strlit "n1",Yg9);(strlit "s2",Yg9);(strlit "n2",Yg9)],(Y65,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yg9)=shape_of ?v|- _=>destruct(YIP v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yg9)=shape_of ?v|- _=>destruct(YIP v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdHD entry z value C Body)as(f&delta& -> &Limit).
pose proof(Ydey entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd8D st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yy u=Yy s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygf2 cc u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin&Paid).
assert(Slots:YAS[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(Qae9.YTj(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(Ygeh entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(Ygeb entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End QbdX.

Module QbdY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbdP QbdX Qa2S QnL QY QT Qap QaF Qf5 Qhu QaN QQ QjE Qaw QiG Qab Qae9 Qae8 QJ Qac Qag Qa7 Qaa QoS QN QQH QbdK QaZ Qa53 QhR QAh QeJ Qay.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YRE.
Definition YgfT:=match Yot 241 with
|Dec _ _ _(DecCall _ _ _ _(Seq guard _))=>guard
|_=>panLang.Skip end.
Definition YgfU:=match Yot 242 with
|Dec _ _ _(Dec _ _ e _)=>e
|_=>panLang.Const(n2w 0)end.
Definition paid_quote op:=YgfR(op=?242) (YgJ op)
(after_access(Yh(Yaz op))).
Definition YgfV op:=
if(op=?242)then Dec(strlit "to")One YgfU(paid_quote op)
else DecCall(strlit "vz")One(strlit "u256_is_zero")[YHI "value"]
(Seq YgfT(paid_quote op)).
Example paid_quote_scan op:op=241 \/op=242 ->
scan_message_operands 8(Yh(Yaz op))=
(Dec(strlit "msg")One(Ygk 112)(YgfV op),7).
Proof. intros[->| ->];reflexivity. Qed.

Lemma YgfW {F} op root(start s t:state 64 F)rv:
code s=Yi ->reached root start(YgfV op)s ->
evaluate(YgfV op,s)=(Some(panSem.Return rv),t) ->
exists u last,reached root start(paid_quote op)u/\
evaluate(paid_quote op,u)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\Yy u=Yy s.
Proof.
intros C At Run;unfold YgfV in At,Run;destruct(op=?242).
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&Body& ->).
destruct(QiG.YQU _ _ _ Read)as([w] & ->).
exists(set_var(strlit "to")(ValWord w)s),z.
exact(conj(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Read eq_refl))(conj Body(conj eq_refl eq_refl))).
- destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Body&Tail&End).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mid At Run Args L Body)as Guard.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@Yf5 F(fun _=>false)
ltac:(intros f Bad;discriminate Bad)(Yh guestFn_u256_is_zero)eq_refl st mid _ C Body)as D end.
destruct(Ydq _ _ _ _ _(Qhu.YL3(fun _=>false)(fun _=>False)
ltac:(intros e H;discriminate H)YgfT eq_refl)Tail)as(u&Step&Next).
exists u,last;refine(conj(reached_child _ _ _ _ _ _ Guard(seq_right_run _ _ _ _ Step))(conj Next(conj _ _))).
+rewrite End;reflexivity.
+exact(eq_trans(@Yf5 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)
YgfT eq_refl(set_var(strlit "vz")v(set_locals(locals s)mid))u _(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)Step)D).
Qed.

Theorem YgfX {F} op(s t:state 64 F)ev gas cur rv:
(op=241 \/op=242) ->mapped s ->YH ev ->YF s ev ->Yj s ev 64=panSem.Word gas ->
w2n gas<=200000000 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
let prog:=Yh(Yaz op)in let tail:=after_access prog in
exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,
reached prog s(paid_quote op)at_quote/\
FLOOKUP(locals at_quote)(strlit "out_start")=Some(Yi6 a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(Yi6 i j k l) /\
reached prog s(YZD(op=?242)tail)at_payment/\
FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(YZD(op=?242)tail,at_payment)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\YAS[strlit "out_start";strlit "out_size"]at_quote at_payment/\ YF at_payment ev/\ Yj at_payment ev 32=panSem.Word cur/\
w2n fee<=w2n gas/\w2n delta<274877906944/\
(Qae9.YTj(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(Ygem 8 prog prog s s t ev rv _ 7(paid_quote_scan op Op)M Fr Ev(reached_root _ s)Run)as(v&e&Reach&Body&Eouter&Globals&Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg&z&Read&Exec&DeclEnd).
destruct(QiG.YQU _ _ _ Read)as([w] & ->).
set(msgst:=set_var(strlit "msg")(ValWord w)v)in*.
assert(Entry:reached prog s(YgfV op)msgst)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
destruct(YgfW op prog s msgst z rv(eq_trans(Yll _ _ _ _ Entry)(proj1 M))Entry Exec)
as(u&fin&At&QuoteRun&Close&U).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals v),Globals;exact Ev).
assert(Keep:forall i,List.In i[32;64] ->Yj u ev i=Yj s ev i).
{ intros i[<-|[<-|[]]];unfold Yj;rewrite(f_equal fst U:memory u=memory v);apply Cells;lia. }
destruct(YgfS(op=?242)u fin ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al QuoteRun)
as(a&b&c&d&i&j&k&l&fee&delta&paid&last&Off&Size&Visit&Quote&Payment&Equote&Slots&Data&Fee&Delta&Capped&Extent).
assert(Lp:Yj paid ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YF paid ev)by(unfold YF;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yl t=Yl last)by(rewrite Eouter,DeclEnd;exact(eq_trans Close Equote)).
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj(Yn _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent))))))))))))).
Qed.
End QbdY.

Module QbdZ.
Import Qac.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import QbdD Qadt QaB QaK Qak Qcg QbdE QbdG Qa53 QhL Qajb QaMh Qabv Qf5 QAh QaN Qbm Ql5.
Import QbdJ QU2 Qch Qbr QJ QQu Qa3 QbU Qbu ProtectedGlobal QjD Q0D Qaa Qab Qce Qah QcA Qa6.
Import QbdK QQH QjE.
Definition YgfY op:=Dec(strlit "msg")One(Ygk 112)
(Ygei(YgJ op)(after_access(Yh(Yaz op)))).
Example scanned_to_quote op:op=244 \/op=250 ->
scan_message_operands 8(Yh(Yaz op))=(YgfY op,6).
Proof. intros[->| ->];reflexivity. Qed.
Theorem YgfZ {F} op(s t:state 64 F)ev gas cur rv:
(op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yj s ev 64=panSem.Word gas ->
w2n gas<=200000000 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
let prog:=Yh(Yaz op)in let tail:=after_access prog in
exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,
reached prog s(Ygei(YgJ op)tail)at_quote/\
FLOOKUP(locals at_quote)(strlit "out_start")=Some(Yi6 a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(Yi6 i j k l) /\
reached prog s(Y2d tail)at_payment/\
FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y2d tail,at_payment)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\YAS[strlit "out_start";strlit "out_size"]at_quote at_payment/\ YF at_payment ev/\ Yj at_payment ev 32=panSem.Word cur/\
w2n fee+100<=w2n gas/\w2n delta<274877906944/\
(Qae9.YTj(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(Ygem 8 prog prog s s t ev rv(YgfY op)6(scanned_to_quote op Op)M Fr Ev(reached_root _ s)Run)as(v&e&Reach&Body&Eouter&Globals&Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg&z&Read&Exec&DeclEnd).
destruct(QiG.YQU _ _ _ Read)as([w] & ->).
set(u:=set_var(strlit "msg")(ValWord w)v)in*.
assert(At:reached prog s(Ygei(YgJ op)tail)u)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
assert(Eu:YF u ev)by(unfold YF;change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev));now rewrite Globals).
assert(Keep:forall i,List.In i[32;64] ->Yj u ev i=Yj s ev i)by(intros i[<-|[<-|[]]];apply Cells;lia).
destruct(Ygek u z ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al Exec)
as(a&b&c&d&i&j&k&l&fee&delta&paid&last&Off&Size&Visit&Quote&Payment&Equote&Slots&Data&Fee&Delta&Capped&Extent).
assert(Lp:Yj paid ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YF paid ev)by(unfold YF;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yl t=Yl last)by(rewrite Eouter,DeclEnd;exact Equote).
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj(Yn _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent))))))))))))).
Qed.
End QbdZ.

Module Qbda.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import QbdD Qadt QaB QaK Qak Qcg QbdE QbdG Qa53 QhL Qajb QaMh Qabv Qf5 QAh QaN Qbm Ql5.
Import QbdJ QU2 Qch Qbr QJ QQu Qa3 QbU Qbu ProtectedGlobal QjD Q0D Qaa Qab Qce Qah QcA Qa6.
Import QbdK QQH QjE QbdZ QbdL Qtb Qgu QadU Qh2 Qdt Qyl Qa7 QbdM QOr QMT Qk5 QEN Qbg Qii QaG Qaf Qaw QDT QcD Qao Qam.
Definition price_prefix op:=before_mark YqW(Ygep op).
Definition price_leaf(p:prog 64):=arithmetic_read_only(fun _=>false)p||
match p with Store a e=>Yvn[184]a e|_=>false end.










Definition length_at {F}(s:state 64 F)ev cur:=YF s ev/\Yj s ev 32=panSem.Word cur.
Lemma Ygfa {F}(s t:state 64 F)ev cur:Yy t=Yy s ->length_at s ev cur ->length_at t ev cur.
Proof. unfold length_at,YF,Yj;intros E;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);auto. Qed.
End Qbda.

Module Qbdb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import BBCopy QbdY QbdR QnL QY QT Qah Qh2 Qce Qap Qbr QaF Qf5 QbM QQ Qab QbdM Qbda QJ Qac Qbz QbdL Qa7 Qaa QoS QN Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.

Lemma Ygfb {F} op(s t:state 64 F)ev rv:
(op=241 \/op=242) ->mapped s ->YH ev ->YF s ev ->
Yad s ev ->Y8 s ->Yd8 s ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
(forall z,evaluate(before_mark YqW(Yh(Yaz op)),s)=(None,z) ->
YF z ev/\Yj z ev 32=Yj s ev 32) ->
exists next last a b c d i j k l,
reached(Yh(Yaz op))s(Y4w op)next/\
evaluate(Y4w op,next)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\YF next ev/\
FLOOKUP(locals next)(strlit "out_start")=Some(Yi6 a b c d) /\
FLOOKUP(locals next)(strlit "out_size")=Some(Yi6 i j k l) /\
(Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=
w2n(theWord(Yj next ev 32))).
Proof.
intros Op M Fr Ev Buf Arena Range Run Watch.
destruct(YuG s ev Buf Arena(Range ev Ev))as(Len&Gas&Cap&Al&Roof).
set(cur:=Yaa(memory s)ev 32)in*.
set(gas:=Yaa(memory s)ev 64)in*.
destruct(YgfX op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)
as(q&paid&endc&a&b&c&d&i&j&k&l&fee&delta&At&Off&Size&Pay&X&Body&OuterExit&Args&Ep&Lp&Fee&Limit&Capped&Fits).
destruct(Ygf9 op paid endc rv fee delta Op(eq_trans(Yll _ _ _ _ Pay)(proj1 M))X Body)
as(site&en&closed&next&last&result&Site&Slots&Visit&Arg&Expand&After&Data&Loc&Tail&InnerExit&Snapshot).
pose proof(Yn _ _ _ _ _ _ Pay Visit)as Reach.
destruct(YgfA op s site _ Op(proj1 M) (Yn _ _ _ _ _ _ Pay Site)eq_refl)as(z&Cut&Before).
pose proof(eq_trans Before Snapshot)as View.
destruct(Watch z Cut)as(A&Cell).
destruct(Ygfa z en ev cur(eq_sym View)(conj A(eq_trans Cell Len)))as(Active&L).
assert(Length:Yj next ev 32=panSem.Word(cur+delta)%w).
{ unfold Yj;rewrite(f_equal fst Data:memory next=memory closed).
exact(Ygen en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active L Arg Expand). }
assert(Enext:YF next ev).
{ unfold YF;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yap _ _(proj1 active_writer_table)(Yc9,en) (eq_trans(Yll _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active). }
assert(O0:FLOOKUP(locals next)(strlit "out_start")=Some(Yi6 a b c d)).
{ rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off. }
assert(Z0:FLOOKUP(locals next)(strlit "out_size")=Some(Yi6 i j k l)).
{ rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size. }
pose proof(Yn _ _ _ _ _ _ Pay After)as Later.
exists next,last,a,b,c,d,i,j,k,l.
refine(conj Later(conj Tail(conj(eq_trans OuterExit InnerExit)(conj Enext(conj O0(conj Z0 _)))))).
rewrite Length;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End Qbdb.

Module Qbdc.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbx QbE Qax QN QT Q2N Qbl.
Import words.
Import QbdM Qbr Qch QbRI QbU Qaa Qa7 Qf5 Qk5 Qbm Qag.
Local Opaque evaluate Yi guestAst.
Import QbdQ QbdR QbdW QxQ Qaw1 QnL QaF QoS Qac.
Import Qbdb QQ Qap QbM Qav BBCopy QY.
Open Scope N_scope.
Import ListNotations.

Definition Ygfc:=Eval vm_compute in grow_bad YbX[]20.
Definition Ygfd f:=negb(Ydr Ygfc f).
Example funds_closed:forallb(YaG YbX Ygfd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Ygfe {F} mark keys p target q(s u:state 64 F):
caller_path mark q u p s ->prefix_target mark keys p=Some target ->q=target.
Proof.
intros Path;induction Path.
{ destruct q;cbn[prefix_target];rewrite H;congruence. }
all:cbn[prefix_target];rewrite H.
all:match goal with|-context[if ?c then _ else _]=>destruct c;try discriminate;auto end.
Qed.

Lemma Ygff {F} op(h next last u:state 64 F)target rv:
(op=241 \/op=242) ->code h=Yi ->
reached(Yh(Yaz op))h(Y4w op)next ->
evaluate(Y4w op,next)=(Some(panSem.Return rv),last) ->
caller_path YbX target u(Yh(Yaz op))h ->
YAS[strlit "out_start";strlit "out_size"]next u/\
caller_path YbX target u(Y4w op)next.
Proof.
intros Op C R Run Path.
set(keys:=[strlit "out_start";strlit "out_size"]).
assert(Check:checked_sequence_spine YbX Ygfd(Yh(Yaz op))=true)
by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Cut:exists q,prefix_target YbX[] (Yh(Yaz op))=Some q/\
prefix_target YbX keys(Y4w op)=Some q)
by(destruct Op as[->| ->];eexists;split;reflexivity).
destruct Cut as(q&A&B).
pose proof(Ygfe _ _ _ _ _ _ _ Path A)as ->.
destruct(YgF _ _ _ _ B _ _ _ _ _ R Run)as(x&z&P&At&Slots&E).
assert(Mark:YbX q=true)by(clear - P;induction P;auto).
pose proof(sequence_spine_path _ _ funds_closed _ Check h x q C At Mark)as P0.
rewrite(YYB _ _ _ _ _ _ Path P0);auto.
Qed.

Lemma Ygfg {F} op(s t u:state 64 F)ev rv target:
(op=241 \/op=242) ->mapped s ->YH ev ->YF s ev ->
Yad s ev ->Y8 s ->Yd8 s ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
(forall z,evaluate(before_mark YqW(Yh(Yaz op)),s)=(None,z) ->
YF z ev/\Yj z ev 32=Yj s ev 32) ->
caller_path YbX target u(Yh(Yaz op))s ->
(forall next,reached(Yh(Yaz op))s(Y4w op)next ->
YF next ev ->caller_path YbX target u(Y4w op)next ->
Yj u ev 32=Yj next ev 32) ->
YgfP u ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run Watch Path After.
destruct(Ygfb op s t ev rv Op M Fr Ev Buf Arena Range Run Watch)
as(next&last&a&b&c&d&i&j&k&l&Reach&Tail&Exit&Active&Off&Size&Fits).
destruct(Ygff op s next last u target rv Op(proj1 M)Reach Tail Path)as(Slots&At).
exists a,b,c,d,i,j,k,l;rewrite(After next Reach Active At).
rewrite(Slots(strlit "out_start")ltac:(cbn;auto)),(Slots(strlit "out_size")ltac:(cbn;auto));auto.
Qed.
End Qbdc.

Module Qbdd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx Qxg Qbb8 QbcJ QbVz Q0S QbbS Q0T QbcS QQ6 Q7U QbcK Q6e QH6 Q4o QNC QbXt QbXu QTC QSF Qx2 Qar QxQ QY QT Qkd QYd QEs Qb3 Qan Qap QbU Qbr QaF Qf5 QbM Qaj QaC Qbq QpW QdH Qk3 QQ Qa8 Qe8 Qab Qai Qao QJ Qac Qag Qaa QN QG QAh Qam QbRI Qav Qa6 Qbw QZ QaU QJj QXU Qbc7 QqH QjE QbEU QeF QyK Qbz QbbL Qbc6 QaN Qb1I Qch Qbd5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).



Definition early:=before_mark account_mark(creation_prefix false).
Definition Ygfh f:=(Ywq f&&negb(Ydr YhW f)) ||YfZj f||
bool_decide(f=strlit "extend_memory").
Lemma early_checked:Yj3 Ypt(effect_function Ygfh 5)early=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Ygfi(start h pre:S)r ev rec:
code start=Yi ->
reached QG.entry_call start
(Yh guestFn_op_create)h ->
mapped h ->Yl h=Yl s ->
evaluate(early,h)=(r,pre) ->YaW r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Init Seed.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YGQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YGP x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Yo2 x z ev ->(Links ev x/\Tables x/\Yln s x ev msg) ->(Links ev z/\Tables z/\Yln s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yp8 s x z ev msg Saved(YPR x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxn _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyL x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxn _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBI s h H));split;auto|].
exact(YNR s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(YgZR s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x/\Tables x/\Yln s x ev msg)Move h pre _ _(fun _=>false)
_ r early_checked _ Mh _ _ InitH Run Flow).
- intros f B;unfold Ygfh in B;rewrite !orb_true_iff in B.
destruct B as[[Core|Rd]|Ex].
+left;apply andb_true_iff in Core;exact(proj1 Core).
+right;left;unfold YfZj in Rd;rewrite !orb_true_iff in Rd.
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity.
+apply bool_decide_spec in Ex;subst f;left;reflexivity.
- intros site f args B[W|W]Here x p ls rt v z Visit(I0&Rx)Enter Body Good;[|discriminate W].
assert(Ex:f=strlit "extend_memory").
{ unfold Ygfh in B;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R];[|now apply bool_decide_spec in R].
unfold YfZj in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W. }
subst f.
destruct(YgI account_mark _ _ _ _ _ _ _ _(reached_root(creation_prefix false)h)Visit Here)as(local&Reach&Call).
{ destruct(YgI Yjh _ _ _ _ _ _ _ _ Hit Reach Call)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(Yqf s x z rec Rx);exact(Y3D start x z site' ev rec args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YWF start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3t _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yp8 s x z ev msg Saved(conj Low High))).
- exact(proj2(YFm start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

- intros q Sp Off;congruence.
Qed.

Lemma Ygfj(start h x:S)ev rec site args:
code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->
mapped h ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->reached(creation_prefix false)h site x ->YN site(strlit "get_account")args ->
Yj x ev 112=Yj s ev 112.
Proof.
intros Cs R M E B A Buf Ga Fr Gap Stack Init Seed At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(binding_spine_path account_mark YgZY YWS _(proj1 YgZZ)h x site(proj1 M)At Site)as Path.
destruct(YfH _ _ _ _ _ Path)as(t&Run&Same).
pose proof(Ygfi start h t None ev rec Cs R M E Run Logic.I B A Buf Ga Fr Gap Stack Init Seed)as((((_&_&_&Slot) &_) &_) &_).
unfold Yj;rewrite<-(f_equal fst Same:memory t=memory x);exact Slot.
Qed.
End Loss.
End Qbdd.

Module Qbde.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3s QCx QbcD QbcI QHK QbVz Q0S QbbS QQ6 QH6 QbbK QPx QTC Qx2 Qar QxQ QT QU Qkd Qan QZ Qap Qbr QaF Qf5 Qaj Qm5 QaC QgL QgF Qk3 QQ Qa8 Qab Qai Qao QJ Qac Qaa QN QG Qam Qav Qae QY Qbd5 QJj QXU.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem Ygfk input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Yl h=Yl s ->
YjZ bs pl rows n bo arr tx log buf msg fence first s ->Yyc s ev msg bs ->
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->
forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->
QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec a z/\record_words x z rec/\Yj z ev 32=Yj x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\YcL bs addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YgeN h x ev bs site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YgNm s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX))))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgI Yjh _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:Yd5 en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoN en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgTX input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(Ygbu input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qbde.

Module Qbdf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg Qbb8 QbcJ QbVz Q0S QbbS Q0T QbcS QQ6 Q7U QbcK Q6e QH6 Q4o QNC QbXt QbXu QTC QSF Qx2 Qar QxQ QY QT Qkd QYd QEs Qb3 Qan Qap QbU Qbr QaF Qf5 QbM Qaj QaC Qbq QpW QdH Qk3 QQ Qa8 Qe8 Qab Qai Qao QJ Qac Qag Qaa QN QG QAh Qam QbRI Qav Qa6 Qbw QZ QaU QJj QXU Qbdd Qbde QbcT QbEW QbEU QgF Qd3 QCx.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem Ygfl input ctxt s0 k sys lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Yl h=Yl s ->
evaluate(Qbc7.creation_cut early second,h)=(r,pre) ->YaW r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Yex ev rec watch ->YeC ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Yyc s ev msg bs ->YgcW s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch ->
Live ev rec watch pre/\record_words s pre rec.
Proof.
intros D start main Sys Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target Fresh.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
refine(YgcY s bs pl rows n bo arr tx log buf address msg fence first lo start h pre early second r ev rec watch
(proj1 M0)Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Fresh _).
intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct Name as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygfj s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(Ygfk s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb watch
D Sys Handler U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz&W&_).
exact(conj Lz W).
Qed.
End Loss.
End Qbdf.

Module Qbdg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcV Qbcb Qbca Qbdf QJj QbcU QbVz Q0S QQ6 QH6 QbXt QTC Qx2 Qar QT Qah Qau Qb3 Qan QaJ Qap QbM Qaj QaC QbEJ Qcb Qbq Qk3 QQ Qa8 Qab Qai QJ Qac Qaa Qj2 QN QG Qav QgF Qd3 QCx.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem Ygfm input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys YA d ->
reached YA d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Yl h=Yl s ->
evaluate(Qbc7.creation_cut early second,h)=(r,pre) ->YaW r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Yex ev rec watch ->YeC ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Yyc s ev msg bs ->
Live ev rec watch pre/\record_words s pre rec.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
refine(Ygfl s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre early second r ev rec kb watch D Sys(Yn _ _ _ _ _ _ Dispatch Handler)
U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target _).
refine(Ygcb s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))
Fr Gap Floor Before After start kb Layout h early second Mh _).
refine(Ygce s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor Ygd3 Ygd5).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start d YA M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yak _ _ Cs YA d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yak _ _ Cp YA d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb4;rewrite A,B;exact Scratch.
Qed.
End Loss.
End Qbdg.

Module Qbdh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qbb7 Qb6 QHg Qbaz Qbck Qbcz Qb8 QY QfN QbY QaO QbP Qbz QwY.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



 
Section Push.
Context(bs tx msg fence first ev rec:word 64)(tail:list(word 64*word 64)).
Definition Ygfn(x:S):Prop:=
forall t child next,YaK t child next((ev,rec)::tail) ->
YAt x t ev rec ->Yb6 x t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj x msg i) ->
holds(suspended_output ev next)(memory t) ->YoR bs tx msg fence first t.

Lemma Ygfo(s x:S):
Ygfn s ->YAt s x ev rec ->
Yb6 s x bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj x msg i=Yj s msg i) ->
Ygfn x.
Proof.
intros Save Up Pres Msg t child next Ct Up' Pres' Msg' Out.
exact(Save t child next Ct(Yge2 s x t ev rec Up Up')
(YeL s x t _ _ _ _ _ Pres Pres')
(fun i I=>eq_trans(Msg' i I)(Msg i I))Out).
Qed.

Lemma Ygfp s root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yyw s tail ->Ybg s ev msg ->Yct s ev rec ->
YjH s bs tx msg fence first ev ->
YB1 bs tx msg fence first s ->Ygfn s.
Proof.
intros C N Full Links Packet Log(Loc&_&Saved&_)t child next Ct Up Pres Msg Out.
pose proof Up as(Hi&Keep&_&Slots).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YgdR s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Up Pres Msg _ _ Saved).
- refine(conj _(conj Out(YgdQ s t ev rec bs tx msg fence first Up Fr Packet Pres Log))).
unfold Ybg,Yaa in Links|- *;unfold Yj in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm&addr&Ptr&Field&Key&Place).
exists pm,addr;refine(conj(eq_trans(Slots 112 ltac:(cbn;tauto))Ptr)(conj _(conj Key Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold Yj;rewrite Hi by lia;exact Field.
Qed.
End Push.
End Qbdh.

Module Qbdi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkP Qbd2 QbVw Qbb7 Qto Qsf Q5h QbdC Qok QbdV QbdA QbVz Q0S QbbS QbdB QQ6 Qbd9 QbY1 Q82 Qx2 QbVi Qbcz Qtz Qdg Qar QxQ QY QT Qb3 Qan QaJ QaX Qap QbY Qbr QaF Qf5 Qaj QwN QaC Qpd Qbq Qk3 QQ QbP Qab Qai QJ Qac Qaa QN QG Qaz Qad Qee Qav.
Import QdF QbdS Qbdc QbdW QbdM BBCopy QaN QbM.
Import QH6 Qbdg QJj Qbb8 QCx QgF Qd3 Qa6 QZ QFa Qb6 Qbdh Qbck.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.


Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Ygfq(s h pre:S)second:Prop:=
exists ev rec,YH ev/\w2n rec+104<=w2n ev/\
Yay s ev rec/\Yay pre ev rec/\
Yj pre ev 112=Yj s ev 112/\YeP s pre bs tx msg fence first/\
YCL s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\
YB1 bs tx msg fence first pre/\
(QbVw.current_key h pre ev bs/\Ybu pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\YoD pre ev rec/\
(exists tail root stack,YaK pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\
(exists hp,Yo pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\YjZ bs pl rows n bo arr tx log buf msg fence first pre/\
YAt s pre ev rec/\
(forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i) /\
Ygfn bs tx msg fence first ev rec tail s)) /\
Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre/\
(forall prior,evaluate(Qbc7.creation_cut true second,h)=(None,prior) ->
Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) /\
(forall post,Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->
record_words pre post rec ->
(forall i,i=168 \/i=176 ->Yj post ev i=Yj pre ev i) ->
YB1 bs tx msg fence first post) /\
(forall post z,Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->
record_words pre post rec ->
(forall i,i=168 \/i=176 ->Yj post ev i=Yj pre ev i) ->
Yay z ev rec ->
(forall q,w2n rec<=w2n q ->memory z q=memory post q) ->
Ym1 post z bs tx msg fence first ->
YB1 bs tx msg fence first z) /\
(forall t,Yge3 pre t bs tx msg fence first ->YB1 bs tx msg fence first t).

Definition creation_setup(s:S):Prop:=
forall d second h pre r,
reached YV s YA d ->Yl d=Yl s ->
reached YA d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
Yl h=Yl s ->evaluate(creation_prefix second,h)=(r,pre) ->
YaW r ->
Ygfq s h pre second.

Lemma Ygfr input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YV(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Y8 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YfA start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbR start x ->
YeM bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbY x tx ->YB1 bs tx msg fence first(dec_clock x) ->
log_ready x bs tx msg fence first ->
creation_setup(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs
d second h pre r LocalSite Frame LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YVe start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(Yjb start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfr input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qk3.YjM(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):
YjZ bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->Yex ev rec' watch ->
YeC ev rec' watch ->cellP(dec_clock x)ev rec' watch(memory(dec_clock x)watch) ->
Ye4(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre/\
QH6.record_words(dec_clock x)pre rec').
{ intros rec' watch Gap' Cls Hand Cell.
exact(Ygfm(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow
Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(Yj9(dec_clock x)ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre&Keep).
pose proof LivePre as(((Pres&Stack&_&Slot) & (Data&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_).
assert(Ok:YCL(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Y8j(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YVc(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YgYm(dec_clock x)pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_
(Y1O _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws&item&L&_&_&_&_&_&_&Rows).
destruct(Y3R pre bs pl rows n bo arr tx log buf address msg fence first lo L
(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exact(YgNm(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)). }
split;[exact(YRW _ _ _ _ Up(YOs _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y6s(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1.
refine(conj Hp1(conj _(conj _(conj Hi1(conj(conj IxPre(conj OrderPre Marks)) (conj Up(conj Handles _)))))));[lia|lia|].
exact(Ygfp bs tx msg fence first ev rec tail(dec_clock x)root stack
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (Ysy x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))Old). }
split;[exact LivePre|].
split.
{ intros prior Run.
exact(proj1(Ygfm(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h prior true second None ev rec kb(ev+n2w 112)%w D Sys Dispatch LocalHit U P Time Sponge Order H Run I
Before After Buf Arena Fr Gap(proj1 Xs)Cls Hand Cell LayoutTick Init Seed Target)). }
split.
{ intros post(((Reg&St&_&Field) & (_&ap&bp&Link) & (_&_&PostMarks) &MsgPost&HighPost) &_)RecPost Fields.
refine(YgYm(dec_clock x)post ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 St)_
(Y1O _ _ _ _ _ _ _ Reg)_ _ Field(fun _=>PostMarks)Old).
- intros q([(i&Small& ->)|Above] &Ne);[|exact(HighPost q Above)].
exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))).
- intros i J;destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YVc pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))). }
split.
{ intros post z(((Reg&St&_&Field) & (_&ap&bp&Link) & (_&_&PostMarks) &MsgPost&HighPost) &_)
RecPost Fields Sz HiZ(KeepZ&MsgZ&MarksZ).
refine(YgYm(dec_clock x)z ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Sz)_
(YeL _ _ _ _ _ _ _ _(Y1O _ _ _ _ _ _ _ Reg)KeepZ)
_ _ _(fun _=>MarksZ)Old).
- intros q([(i&Small& ->)|Above] &Ne).
+refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+exact(eq_trans(HiZ q ltac:(lia))(HighPost q Above)).
- intros i J;refine(eq_trans(MsgZ i J)_);destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YVc pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- refine(eq_trans(HiZ _ _)Field).
rewrite Yq by(pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;
change(dimword 64)with 18446744073709551616;lia);lia. }
intro t.
exact(Yge4(dec_clock x)pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (Ysy x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))
(proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbdi.

Module Qbdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCx QNC QbXs QbXy Qch QxQ QjP QT QU QaJ Qbr Qf5 QJd QD5 QbES QQ1 QaN QQ Qbm QaE QJ Qac Qag Qiu QN Qat QRT.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition Ygfs(f:decl 64) (h t:S)r(ev:word 64) (Fail:S->Prop):Prop:=
exists target pre u last,
prefix_target YbX[] (Yh f)=Some target/\
evaluate(before_mark YbX(Yh f),h)=(None,pre) /\
Yy pre=Yy u/\
caller_path YbX target u(Yh f)h/\ reached(Yh f)h target u/\evaluate(target,u)=(r,last) /\
Yl t=Yl last/\ (Fail pre \/ ~YrI pre t ev).

Lemma Ygft(h t:S)f r ev(Fail:S->Prop):
(f=guestFn_op_call \/f=guestFn_op_callcode) ->
(exists v,r=Some(panSem.Return v)) \/ (exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
evaluate(Yh f,h)=(r,t) ->
(forall pre,YrI pre t ev ->Fail pre) ->
(exists exn,evaluate(before_mark YbX(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t) \/
Ygfs f h t r ev Fail.
Proof.
intros Kind Shape Run Lost.
assert(C:exists target,prefix_target YbX[] (Yh f)=Some target).
{ destruct Kind as[->| ->];[exists YRq;exact(proj1 call_cut)|exists YRr;exact(proj1 cc_cut)]. }
destruct C as(target&Cut).
enough((exists exn,evaluate(before_mark YbX(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t)) \/
exists u last,caller_path YbX target u(Yh f)h/\reached(Yh f)h target u/\evaluate(target,u)=(r,last))as[(ex&Early)|(u&last&Path&Site&Bind)].
- left;exists ex;exact(conj Early(Lost t(YX9 t ev))).
- right;destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
exists target,pre,u,last;refine(conj Cut(conj Exec(conj Data(conj Path(conj Site(conj Bind(conj Exit _))))))).
destruct(classic(YrI pre t ev));[left;now apply Lost|now right].
- destruct Shape as[(v& ->)|(ex& ->)].
+destruct(YgF _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
+destruct(YDo _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.

Lemma Ygfu(s u y:S)op j ev(Fail:S->Prop):
(op=241 \/op=242) ->mapped s ->
eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->
source_work YI YA s=Some j ->Yl y=Yl u ->
(forall pre,YrI pre y ev ->Fail pre) ->
(forall pre t z v exn,YrI pre t ev ->mapped t ->Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(YvR,z)=(None,v) ->Yl y=Yl v ->Fail pre) ->
let f:=Yaz op in
exists h t r,reached YA s(Yh f)h/\Yl h=Yl s/\
evaluate(Yh f,h)=(r,t) /\
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t/\
FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(YvR,z)=(None,u))) /\
((exists exn,evaluate(before_mark YbX(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t) \/
Ygfs f h t r ev Fail).
Proof.
intros Op M Fetch Call W End Loss Caught f.
assert(Kind:f=guestFn_op_call \/f=guestFn_op_callcode)by(unfold f;destruct Op as[->| ->];[now left|now right]).
assert(Four:op=241 \/op=242 \/op=244 \/op=250)by tauto.
pose proof(YiO _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya0 s(n2w op))=Yi)by exact(proj1 M).
destruct(Yhj s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(YfZY _ s _ z op rv Four Cen Hop DL Run)as(h&t&value&AtH&En&HRun&HEnd).
assert(F:Yl y=Yl t)by(rewrite End;exact HEnd).
exists h,t,(Some(panSem.Return value));refine(conj AtH(conj En(conj HRun(conj(or_introl(ex_intro _ value(conj eq_refl F)))_)))).
refine(Ygft h t f _ ev Fail Kind(or_introl(ex_intro _ value eq_refl))HRun _).
intros pre Tail;apply Loss;intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
destruct(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as(C&Path).
exact(conj(watch_frame o t y _ _ _ _ _ _ _ _ F C)(refund_trans _ _ _ Path(YBI _ _ F))).
- destruct(YfZZ _ s _ z op exn Four Cen Hop DL Run)as(h&t&AtH&En&HRun&HEnd).
exists h,t,(Some(Exception(strlit "EvmErr")exn));refine(conj AtH(conj En(conj HRun(conj _ _)))).
+right;exists exn,(set_var(strlit "err")exn(set_locals(locals s)z));exact(conj eq_refl(conj HEnd(conj eq_refl Handler))).
+refine(Ygft h t f _ ev Fail Kind(or_intror(ex_intro _ exn eq_refl))HRun _).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
intros pre Rt;exact(Caught pre t(set_var(strlit "err")exn(set_locals(locals s)z))u exn Rt
(YQ _ _ _ _ HRun Mh)HEnd eq_refl Handler End).
Qed.
End Qbdj.

Module Qbdk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QbVy QCx QOu QNC QbXs Qe2 QT Qog QU Qap Qbh QDW Q0y QgF QCd QJd QD5 Qbq QbNF QQ QeF Qrj Qab QaD Qa0 QJ Qac Qag Qkw QN Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Definition clear_empty:prog 64:=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Definition Ygfv(p:prog 64):=Seq YfzA(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))(Seq clear_empty p)).
Example funds_reject_shape:
YyZ=Ygfv(Seq cr_s1 cr_s2) /\YBw=Ygfv(Seq cr_s1(Seq cr_s2 cr_if)).
Proof. split;reflexivity. Qed.


Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>Ykx h x bs tx msg fence first ev rec a/\refund_path initial x).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Away:forall i,List.In i Yjv ->a<>(ev+n2w i)%w).


Lemma Ygfw(x z:state 64 F):
mapped x ->W x ->evaluate(clear_empty,x)=(None,z) ->W z.
Proof.
intros Mx Q Run.
pose proof(proj1(proj2(proj1 Q)))as Sx.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:Qay.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbC _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y6L entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(YgSU h initial bs tx msg fence first ev rec a Fr Gap Away x(set_locals(locals x)u)G D B _ Q).
intros addr Free;apply Keep;intros i In;apply Free;cbn[Yjv List.In]in*;tauto.
Qed.

Lemma Ygfx p(s t:state 64 F)r:
Yef(effect_function YcH 1)p=true ->
mapped s ->W s ->evaluate(p,s)=(r,t) ->YaW r ->W t.
Proof.
intros C M(Q&Path)Run Flow.
split;[exact(watch_stack p h s t ev rec 1 r bs tx msg fence first a C M Fr Gap Clear Run Flow Q)|].
exact(refund_trans initial s t Path(refund_stack p s t ev rec 1 r C M Fr(proj1(proj1(proj2 Q)))Run Flow)).
Qed.

Lemma Ygfy(s t:state 64 F)p:
(p=YyZ \/p=YBw) ->mapped s ->W s ->evaluate(p,s)=(None,t) ->W t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=Ygfv(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|
exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold Ygfv in Run.
destruct(Ya4 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(Ygfx YfzA s m1 None Ck M Q Push Logic.I)as Q1.
pose proof(YQ _ _ _ _ Push M)as M1.
destruct(YdU _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya4 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(Ygfw d m2 M1(watch_move h initial bs tx msg fence first ev rec a m1 d eq_refl Q1)Rc)as Q2.
pose proof(YQ _ _ _ _ Rc M1)as M2.
destruct(Ya4 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YgSV h initial bs tx msg fence first ev rec a Fr Gap Away m2 m3 _ _ W1 Q2 St1)as Q3.
refine(watch_move h initial bs tx msg fence first ev rec a u(YcQ m1 u(strlit "empty"))eq_refl _).
destruct End as[->| ->].
- rewrite S2 in Rest2;exact(YgSV h initial bs tx msg fence first ev rec a Fr Gap Away m3 u _ _ W2 Q3 Rest2).
- destruct(Ya4 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S2 in St2.
pose proof(YgSV h initial bs tx msg fence first ev rec a Fr Gap Away m3 m4 _ _ W2 Q3 St2)as Q4.
exact(YgSW h initial bs tx msg fence first ev rec a Fr Gap Away m4 u
(YQ _ _ _ _ St2(YQ _ _ _ _ St1 M2))Q4 IfR).
Qed.

Lemma Ygfz(s t:state 64 F)p ex:
(p=YyZ \/p=YBw) ->mapped s ->W s ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->W t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq YfzA q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];
unfold Ygfv;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YAd _(Ym7 16)_ Safe m t ex(proj1(YQ _ _ _ _ Push M))Rest).
- exact(Ygfx YfzA s t _(proj1 cr_checks)M Q Push eq_refl).
Qed.
End Rejection.

Lemma funds_entry {F} p q target(h pre u:state 64 F)ev:
mapped h ->evaluate(p,h)=(None,pre) ->Yy pre=Yy u ->
reached q h target u ->YrI pre u ev.
Proof.
intros M Run Eq R o bs tx msg fence first rec a Fr Gap Cls Away(Regions&Cell).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Heap:Yle pre u).
2:{ exact(conj(conj(YUZ o pre u _ _ _ _ _ Heap Regions)
(cellP_data pre u ev rec a _(eq_sym Eq)Cell))(refund_memory pre u Heap)). }
split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory u);reflexivity.
Qed.

Lemma Ygg0 {F} (pre m last t:state 64 F)ev r:
mapped m ->YrI pre m ev ->Yl t=Yl last ->
(last=m \/evaluate(QDW.after_started,m)=(r,last)) ->YaW r ->
YrI pre t ev.
Proof.
intros M Tail Exit End Fl o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as W.
apply(watch_move o pre bs tx msg fence first ev rec a last t Exit).
destruct End as[->|Run];[exact W|].
exact(Ygfx o pre bs tx msg fence first ev rec a Fr Gap Cls _ m last r started_tail_checked M W Run Fl).
Qed.

Lemma Ygg1 {F} (pre u m:state 64 F)ev p r:
mapped u ->YrI pre u ev ->(p=YyZ \/p=YBw) ->
evaluate(p,u)=(r,m) ->(r=None \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
YrI pre m ev.
Proof.
intros M Tail Kind Run Exit o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as W.
destruct Exit as[->|(ex& ->)].
- exact(Ygfy o pre bs tx msg fence first ev rec a Fr Gap Cls Away u m p Kind M W Run).
- exact(Ygfz o pre bs tx msg fence first ev rec a Fr Gap Cls u m p ex Kind M W Run).
Qed.
End Qbdk.

Module Qbdl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaN Q7r Qbdj Qbdk QbXs QbXr QbXy QxQ QT Qk4 QU QbF Qap Qbr QaF QDW QCd QJd QD5 QQ1 Qbq QQ Qbm Qab QJ Qac Qag QN Qkl Qav QcK.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.
Section Funds.
Context(f:decl 64) (h pre u last t:S) (ev:word 64).
Local Abbreviation body:=(Yh f).
Hypotheses(M:mapped h) (Prefix:evaluate(before_mark YbX body,h)=(None,pre))
(Data:Yy pre=Yy u) (Exit:Yl t=Yl last)
(Bad:~YrI pre t ev).

Lemma Ygg2 en:
reached body h Ybn en ->Yy en=Yy u ->
YF en ev/\Ybh en.
Proof.
intros R En;apply NNPP;intro N;apply Bad.
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(funds_entry _ _ _ h pre en ev M Prefix(eq_trans Data(eq_sym En))R o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg&Sx&_) &_).
exfalso;apply N;pose proof(proj1 Sx)as(Ev&_&Empty&_);exact(conj Ev Empty).
Qed.

Definition Ygg3(r:option(result 64)):Prop:=
exists en mid value,r=Some(panSem.Return value) /\reached body h Ybn en/\
YF en ev/\Yy en=Yy u/\
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid/\YEh u en.

Lemma Ygg4 m r pay:
(pay=cc_pay \/pay=YuT) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(None,m) ->evaluate(QDW.after_started,m)=(r,last) ->
YaW r ->Ygg3 r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybn en/\Yy en=Yy u/\
evaluate(Ybn,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag/\YEh u en).
{ exact(Yg0K _ _ _ _ _ Pay(proj1 Mu)Site Run). }
destruct C as(en&flag&mid&Reach&En&Gen&Frame&Started&Addresses).
destruct(Ygg2 en Reach En)as(A&empty&Empty).
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y1Z _ _ _ Key Tail)as(value& ->).
pose proof(QDW.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj(eq_trans Exit Frame)Addresses)))))).
- exfalso;apply Bad.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(YgST en mid ev empty flag(proj1 Me)A Empty Gen Fail)as Depth.
refine(Ygg0 pre m last t ev r(YQ _ _ _ _ Run Mu)_ Exit(or_intror Tail)Flow).
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
exact(watch_move o pre bs tx msg fence first ev rec a mid m Frame
(YgSX o pre bs tx msg fence first ev rec a Fr Gap Cls Away en mid flag Me
(funds_entry _ _ _ h pre en ev M Prefix(eq_trans Data(eq_sym En))Reach o bs tx msg fence first rec a Fr Gap Cls Away Q)Depth)).
Qed.

Lemma Ygg5 pay ex:
(pay=cc_pay \/pay=YuT) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
(forall en,reached body h Ybn en ->Y8 en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybn en/\Yy en=Yy u/\
evaluate(Ybn,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yl last=Yl mid).
{ destruct Pay as[->| ->];[exact(YfZS _ _ _ _ ex(proj1 Mu)Site Run)|exact(YfZf _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en&mid&R&En&Gen&Frame).
destruct(Ygg2 en R En)as(A&Empty).
apply Bad;exact(YgSe h pre en mid t f _ ev ex M Prefix(eq_trans Data(eq_sym En))R A Empty(Arena en R)Gen(eq_trans Exit Frame)).
Qed.

Lemma Ygg6 reject pay r:
(reject=YyZ \/reject=YBw) ->(pay=cc_pay \/pay=YuT) ->
let test:=If Yzr reject pay in
falls_through test=true ->reached body h(Seq test QDW.after_started)u ->
evaluate(Seq test QDW.after_started,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached body h Ybn en ->Y8 en) ->Ygg3 r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(funds_entry _ _ _ h pre u ev M Prefix Data Site)as Head.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaW r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(Ygg0 pre m last t ev r(YQ _ _ _ _ Test Mu)
(Ygg1 pre u m ev reject None Mu Head Reject Test(or_introl eq_refl))Exit(or_intror Tail)Fl).
+exact(Ygg4 m r pay Pay Mu Reach Test Tail Fl).
- pose proof(Yio test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(Ygg0 pre last last t ev _(YQ _ _ _ _ Test Mu)
(Ygg1 pre u last ev reject _ Mu Head Reject Test(or_intror(ex_intro _ ex eq_refl)))Exit(or_introl eq_refl)Fl).
+exfalso;exact(Ygg5 pay ex Pay Mu Reach Test Arena).
Qed.
End Funds.


Lemma Ygg7 f(h pre u last t en:S)ev:
mapped h ->evaluate(before_mark YbX(Yh f),h)=(None,pre) ->
Yy pre=Yy u ->Yy en=Yy u ->
reached(Yh f)h Ybn en ->
Yl t=Yl last ->~YrI pre t ev ->
exists rec,YH ev/\w2n rec+104<=w2n ev/\child_arena en rec.
Proof.
intros M Run Data En R _ Bad;apply NNPP;intro N;apply Bad.
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(funds_entry _ _ _ h pre en ev M Run(eq_trans Data(eq_sym En))R o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg&Sx&_) &_).
exfalso;apply N;exists rec;split;[exact Fr|split;[exact Gap|]].
destruct Sx as((_&_&_&b&sp&c&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Ord&_) &
(b1&c1&t1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto.
Qed.

Theorem Ygg8(f:decl 64) (h t:S)r ev:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached(Yh f)h Ybn en ->Y8 en) ->
Ygfs f h t r ev(fun _=>False) ->
exists pre u,evaluate(before_mark YbX(Yh f),h)=(None,pre) /\
(exists target,caller_path YbX target u(Yh f)h) /\
Yy pre=Yy u/\Ygg3 f h u t ev r/\
(forall en,reached(Yh f)h Ybn en ->Yy en=Yy u ->
exists rec,YH ev/\w2n rec+104<=w2n ev/\child_arena en rec).
Proof.
intros Kind M Flow Ga(target&pre&u&last&Cut&Prefix&Data&Path&At&Run&Exit& [Bad|Bad]);[contradiction|].
exists pre,u;refine(conj Prefix(conj(ex_intro _ target Path)(conj Data(conj _ _)))).
2:{ intros en R E;exact(Ygg7 f h pre u last t en ev M Prefix Data E R Exit Bad). }
destruct Kind as[->| ->].
- destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Run.
exact(Ygg6 _ h pre u last t ev M Prefix Data Exit Bad YBw YuT r
(or_intror eq_refl)(or_intror eq_refl)Ft At Run Flow Ga).
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Run.
exact(Ygg6 _ h pre u last t ev M Prefix Data Exit Bad YyZ cc_pay r
(or_introl eq_refl)(or_introl eq_refl)Ft At Run Flow Ga).
Qed.
End Qbdl.

Module Qbdm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbdk QbbA QT Qog QU Qb3 Qap Q0y QCd QJd QD5 QbNF QQ QaD Qa0 Qkw QN Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).

Lemma Ygg9(x z:S):
mapped x ->Yay x ev rec ->evaluate(clear_empty,x)=(None,z) ->YvU ev rec x z.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:Qay.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbC _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y6L entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(YgYs ev rec Fr Gap x(set_locals(locals x)u)G D B _ Sx).
intros addr Free;apply Keep;intros i In;apply Free;cbn[Yjv List.In]in*;tauto.
Qed.

Lemma YggA(s t:S)p:
(p=YyZ \/p=YBw) ->mapped s ->Yay s ev rec ->
evaluate(p,s)=(None,t) ->YvU ev rec s t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=Ygfv(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|
exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold Ygfv in Run.
destruct(Ya4 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YgYr ev rec Fr Gap YfzA s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(YQ _ _ _ _ Push M)as M1.
destruct(YdU _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya4 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(Ygg9 d m2 M1(proj1(proj1 Q1))Rc)as Q2.
pose proof(YQ _ _ _ _ Rc M1)as M2.
destruct(Ya4 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YgYt ev rec Fr Gap m2 m3 _ _ W1(proj1(proj1 Q2))St1)as Q3.
assert(Final:YvU ev rec m3 u).
{ destruct End as[->| ->].
- exact(YgYt ev rec Fr Gap m3 u _ _ W2(proj1(proj1 Q3))Rest2).
- destruct(Ya4 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S2 in St2.
pose proof(YgYt ev rec Fr Gap m3 m4 _ _ W2(proj1(proj1 Q3))St2)as Q4.
exact(Ywv ev rec m3 m4 u Q4(YgYu ev rec Fr Gap m4 u
(YQ _ _ _ _ St2(YQ _ _ _ _ St1 M2))(proj1(proj1 Q4))IfR)). }
exact(Ywv ev rec s m1(YcQ m1 u(strlit "empty"))Q1(Ywv ev rec m1 m2 u Q2(Ywv ev rec m2 m3 u Q3 Final))).
Qed.

Lemma YggB(s t:S)p ex:
(p=YyZ \/p=YBw) ->mapped s ->Yay s ev rec ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->YvU ev rec s t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq YfzA q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];
unfold Ygfv;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YAd _(Ym7 16)_ Safe m t ex(proj1(YQ _ _ _ _ Push M))Rest).
- exact(YgYr ev rec Fr Gap YfzA s t 1 _(proj1 cr_checks)M Q Push eq_refl).
Qed.
End PaidReject.
End Qbdm.

Module Qbdn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Parameters.

Import SourceSemantics.

Import QbbB Qbb7 QbbA Qok Qbdm Qb3 QaJ Qap QaF QDW QJd QD5 QQ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section PaidExit.
Context(start y:S) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Post:YfA start bs pl rows n bo arr tx log buf address msg fence first lo y.
Local Abbreviation L:=(YB1 bs tx msg fence first).




Lemma YggC(u last z v:S)ev rec ex:
mapped last ->Yay u ev rec ->YvU ev rec u last ->
Yl z=Yl last ->FLOOKUP(locals z)(strlit "err")=Some ex ->
evaluate(YvR,z)=(None,v) ->Yl y=Yl v ->L u ->L y.
Proof.
intros M Live A Z Err Catch End.
destruct(YgYy start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo
M Z Err Catch End Post)as(e&r&E&R&B).
pose proof(proj1(proj1(proj1 A)))as(Ev&Cur&_).
unfold YF in E;rewrite Ev in E;injection E as<-.
rewrite Cur in R;injection R as<-.
exact(YgYz start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post(proj1(proj1 Live)) (proj1(proj2(proj1 Live))) (Ywv ev rec u last y A B)).
Qed.



End PaidExit.
End Qbdn.

Module Qbdo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF QbdW Qbd0 QbbA QbbF Q7r Qbdm QbXr QxQ QT QU Qb3 Qap Qbh QDW QCd QJd QD5 QQ1 Qbq QQ Qbm Qab QJ Qac Qag QN Qkl Qav QcK.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.

Definition YggD(f:decl 64) (h u t:S)ev(r:option(result 64)):Prop:=
exists en mid value,r=Some(panSem.Return value) /\reached(Yh f)h Ybn en/\
YF en ev/\Yy en=Yy u/\
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid/\
YEh u en/\(YgfP u ev ->Y94 en ev).

Section Paid.
Context(f:decl 64) (h u last:S) (ev rec:word 64).
Local Abbreviation body:=(Yh f).
Hypotheses(M:mapped h) (Fr:YH ev) (Gap:w2n rec+104<=w2n ev)
(Live:Yay u ev rec) (Bad:~YvU ev rec u last).

Lemma paid_seed en:
reached body h Ybn en ->Yy en=Yy u ->
be en=be u ->memaddrs en=memaddrs u ->YvU ev rec u en.
Proof.
intros R E B D.
refine(YgYs ev rec Fr Gap u en(f_equal snd E)D B _ Live).
intros a _;now rewrite(f_equal fst E:memory en=memory u).
Qed.

Lemma YggE m r pay:
(pay=cc_pay \/pay=YuT) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(None,m) ->evaluate(QDW.after_started,m)=(r,last) ->
YaW r ->YggD f h u last ev r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybn en/\Yy en=Yy u/\
evaluate(Ybn,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag/\YEh u en/\(YgfP u ev ->Y94 en ev)).
{ exact(YgfQ _ _ _ _ _ ev Pay(proj1 Mu)Site Run). }
destruct C as(en&flag&mid&Reach&En&Gen&Frame&Started&Addresses).
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(paid_seed en Reach En
(eq_trans(reached_byte_order _ _ _ _ Reach)(eq_sym(reached_byte_order _ _ _ _ Site)))
(eq_trans(proj2 Me)(eq_sym(proj2 Mu))))as Base.
pose proof(proj1(proj1 Base))as Stack.
pose proof(proj1 Stack)as(A&_& (empty&Empty) &_).
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y1Z _ _ _ Key Tail)as(value& ->).
pose proof(QDW.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj Frame Addresses)))))).
- exfalso;apply Bad.
pose proof(YgST en mid ev empty flag(proj1 Me)A Empty Gen Fail)as Depth.
pose proof(YgYv ev rec Fr Gap en mid flag Me Stack Depth)as W.
pose proof(YJw ev rec mid m Frame(proj1(proj1 W)))as Fm.
pose proof(YgYr ev rec Fr Gap _ m last 1 _ started_tail_checked
(YQ _ _ _ _ Run Mu)(proj1(proj1 Fm))Tail Flow)as Ft.
exact(Ywv ev rec u en last Base(Ywv ev rec en mid last W(Ywv ev rec mid m last Fm Ft))).
Qed.

Lemma YggF pay ex:
(pay=cc_pay \/pay=YuT) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
(forall en,reached body h Ybn en ->Y8 en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybn en/\Yy en=Yy u/\
evaluate(Ybn,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yl last=Yl mid).
{ destruct Pay as[->| ->];[exact(YfZS _ _ _ _ ex(proj1 Mu)Site Run)|exact(YfZf _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en&mid&R&En&Gen&Frame).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(paid_seed en R En
(eq_trans(reached_byte_order _ _ _ _ R)(eq_sym(reached_byte_order _ _ _ _ Site)))
(eq_trans(proj2 Me)(eq_sym(proj2 Mu))))as Base.
pose proof(YgZA ev rec Fr Gap en mid ex Me(Arena en R)(proj1(proj1 Base))Gen)as W.
apply Bad;exact(Ywv ev rec u en last Base(Ywv ev rec en mid last W
(YJw ev rec mid last Frame(proj1(proj1 W))))).
Qed.

Lemma YggG reject pay r:
(reject=YyZ \/reject=YBw) ->(pay=cc_pay \/pay=YuT) ->
let test:=If Yzr reject pay in
falls_through test=true ->reached body h(Seq test QDW.after_started)u ->
evaluate(Seq test QDW.after_started,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached body h Ybn en ->Y8 en) ->YggD f h u last ev r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaW r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad.
pose proof(YggA ev rec Fr Gap u m reject Reject Mu Live Test)as W.
exact(Ywv ev rec u m last W(YgYr ev rec Fr Gap _ m last 1 _ started_tail_checked
(YQ _ _ _ _ Test Mu)(proj1(proj1 W))Tail Fl)).
+exact(YggE m r pay Pay Mu Reach Test Tail Fl).
- pose proof(Yio test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(YggB ev rec Fr Gap u last reject ex Reject Mu Live Test).
+exfalso;exact(YggF pay ex Pay Mu Reach Test Arena).
Qed.
End Paid.
End Qbdo.

Module Qbdp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QbdO QbXv Qbb8 QbVz Q0S QbbS QQ6 Q7U QbcK Q6e Qbcp QNC QbXt QTC QSF Qx2 QbY7 Qar QY QT Qkd QYd QEs Qfb Qb3 Qan QZ Qap QbU QbM Qaj QaC Qbq QpW QdH Qk3 Qyr QQ Qa8 Qe8 Qfv Qab QbdM Qai Qao QJ Qac Qag Qk5 Qaa QN QbGM QG QAh Qam QEw QbRI Qav Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Lemma length_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
YH ev ->w2n rec+104<=w2n ev ->Yay x ev rec ->
Yet x bs pl rows n bo arr tx log builder msg fence first ->
YN site(strlit "ext_code_of")args ->reached(YdK(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YEO bs tx(set_locals ls(dec_clock x)) ->Yj z ev 32=Yj x ev 32.
Proof.
intros D start main Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgI Yg6 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcD x ev rec St)as Low.
unfold Yj;destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Bound:w2n rec<=w2n(ev+n2w 32)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Yfef input ctxt s0 k sys sys en z target v(ev+n2w 32)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YggH start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
evaluate(Ygeu(Yh f0),h)=(r,pre) ->YaW r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
YgTU s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Ygdd bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,
Yay x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->
YN site(strlit "ext_code_of")args ->reached(YdK(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YEO bs tx(set_locals ls(dec_clock x)) ->Yj z ev 32=Yj x ev 32) ->
Tables s ->Live ev rec(ev+n2w 112)%w pre/\Yj pre ev 32=Yj s ev 32.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive)Init Safe Price Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YGQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YGP x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Yo2 x z ev ->(Links ev x/\Tables x/\Yln s x ev msg) ->(Links ev z/\Tables z/\Yln s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yp8 s x z ev msg Saved(YPR x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxn _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyL x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
refine(length_step s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x/\Tables x/\Yln s x ev msg)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(YgI YqW _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)as(site0&Site0&Here0).
clear Visit Here site;rename site0 into site,Site0 into Visit,Here0 into Here.
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymc in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YN q(strlit "ext_code_of")args' ->reached(YdK(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\Yj z' ev 32=Yj y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YEO bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygdf s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YE1(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yh5 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgT6 opcode h x site args Op Mh Visit Here _).
destruct(wmark(YgJ opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y59 x ev ls Fr(proj2(proj2 I0))).
exact(YgSa opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YJB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y34 s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgTC x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|rewrite<-Rx;unfold Yj;apply High;destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yp8 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(YdK(Yh f0))h YiM en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y1A en z val(fun y=>Live ev rec a y/\Yj y ev 32=Yj s ev 32)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact Ru.
*intros u y Fresh(Lu&Ru);split.
-- exact(YgZz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
rewrite<-Ru;unfold Yj;apply Hi;destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiM en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly(eq_trans Kp Rx)).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz(eq_trans Kp Rx)).
- split.
2:{ unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxn _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBI s h H));split;auto|].
exact(YNR s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qbdp.

Module Qbdq.
Import Qac QjP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import QbdD Qadt QaB QaK Qak Qcg QbdE QbdG Qa53 QhL Qajb QaMh Qabv Qf5 QAh QaN Qbm Ql5.
Import QbdJ QU2 Qch Qbr QJ QQu Qa3 QbU Qbu ProtectedGlobal QjD Q0D Qaa Qab Qce Qah QcA Qa6.
Import QbdK QQH QjE QbdZ QbdL Qtb Qgu QadU Qh2 Qdt Qyl Qa7 QbdM QOr QMT Qk5.
Definition YggI:=[strlit "out_start";strlit "out_size"].
Definition YggJ key name tail:prog 64:=DecCall(strlit key)One(strlit "sat_word")[Var Local(strlit name)]tail.
Definition YggK op:=YggJ "os" "out_start"(YggJ "osz" "out_size"(Y38(Yot op))).
Definition YggL(p:prog 64):=match p with DecCall key _ _ _ _=>bool_decide(key=strlit "os")|_=>false end.
Example after_expansion_converts op:op=244 \/op=250 ->
prefix_target YggL YggI(Ygeq op)=Some(YggK op).
Proof. intros[->| ->];reflexivity. Qed.
Import Q0D QfI QbX QjE Qax Qaf QAN.
Definition YggM op:=before_mark YggL(Ygeq op).

Lemma YggN {F} op(s t:state 64 F)ev:
(op=244 \/op=250) ->code s=Yi ->YF s ev ->evaluate(YggM op,s)=(None,t) ->
YF t ev/\forall addr,addr<>(ev+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros Op C Ev Run.
assert(Writes:YbRE(Yvn[72])(fun _ _=>false)YHp(YggM op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Valid:Ypk(YggM op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(G:keeps_key(strlit "ev")YmA(YggM op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
split;[exact(eq_trans(Yap _ _(proj1 active_writer_table)(YggM op,s)C G _ _ Run)Ev)|].
intros addr Away;assert(Foot:YeW(YggM op)s addr).
{ apply(YbRF(Yvn[72])(fun _ _=>false)YHp _ _ _ Writes).
- intros p u f args b ls rt At Site Pure En.
pose proof(Yeq Y0x YHp setup_reads_only u f args b ls rt(YP _ _ C _ _ At)En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaT Y0x YHp setup_reads_only _(set_locals ls(dec_clock u))_ st(YP _ _ C _ _ At)Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V.
destruct(YAb _ _ _ _ _ _ _ Ok(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _ C G At))Ev)D V)as(i&w& [<-|[]] & -> & ->).
split;[exact Away|exact Logic.I].
- intros a e u dst At Bad;discriminate Bad. }
exact(YgR(YggM op)s addr C Foot(_,_) (reached_root _ _)Valid _ _ Run).
Qed.

Lemma YggO {F} root(start s t:state 64 F)key name tail a b c d rv:
code start=Yi ->reached root start(YggJ key name tail)s ->
FLOOKUP(locals s)(strlit name)=Some(Yi6 a b c d) ->
evaluate(YggJ key name tail,s)=(Some(panSem.Return rv),t) ->
exists u last,reached root start tail u/\Yy u=Yy s/\locals u=locals s|+ (strlit key,ValWord(Yhy a b c d)) /\evaluate(tail,u)=(Some(panSem.Return rv),last) /\Yl t=Yl last.
Proof.
intros C At V E;destruct(Yyr _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&w&z&last&Args&L&B&Call&K&Rest).
change(extra.OPT_MMAP(eval s)[Var Local(strlit name)]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yg9)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
pose proof L as LocalLook;unfold lookup_code in L;rewrite(Yll _ _ _ _ At),C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YdIr en z a b c d _ eq_refl Call)as ->;pose proof(@Yf5 F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_sat_word)ltac:(vm_compute;reflexivity)en z _(eq_trans(Yll _ _ _ _ At)C)Call)as Data end.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs' &pc' &ls' &rt' &w' &z' &last' &A' &L' &B' &R' &Back).
change(extra.OPT_MMAP(eval s)[Var Local(strlit name)]=Some vs')in A';cbn[extra.OPT_MMAP eval]in A';rewrite V in A';injection A' as<-.
rewrite LocalLook in L';injection L' as<- <- <-;rewrite Call in B';injection B' as<- <-;rewrite Rest in R';injection R' as<-.
eexists;exists last;split;[exact K|split;[exact Data|split;[reflexivity|split;[exact Rest|rewrite Back;reflexivity]]]].
Qed.
Theorem YggP {F} op(s t:state 64 F)a b c d i j k l rv:
(op=244 \/op=250) ->code s=Yi ->
FLOOKUP(locals s)(strlit "out_start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "out_size")=Some(Yi6 i j k l) ->
evaluate(Ygeq op,s)=(Some(panSem.Return rv),t) ->
exists site last,reached(Ygeq op)s(Y38(Yot op))site/\
Ya site(strlit "os")(Yhy a b c d) /\Ya site(strlit "osz")(Yhy i j k l) /\
evaluate(Y38(Yot op),site)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\
(forall ev,YF s ev ->YF site ev/\forall addr,addr<>(ev+n2w 72)%w ->memory site addr=memory s addr).
Proof.
intros Op C Off Size Run.
destruct(YgF _ _ _ _(after_expansion_converts op Op)_ _ _ _ _(reached_root _ s)Run)as(u&z&Path&At&Keys&E).
destruct(YjO _ _ _ _ _ Path _ _ E)as(endc&Outer&Ez);rewrite Run in Outer;injection Outer as<-.
destruct(YggO _ _ u z "os" "out_start" _ a b c d rv C At(eq_trans(Keys(strlit "out_start")ltac:(cbn;auto))Off)E)as(v&z' &Av&Dv&Lv&E' &Ez').
assert(V:FLOOKUP(locals v)(strlit "out_size")=Some(Yi6 i j k l))by(rewrite Lv,FLOOKUP_UPDATE;exact(eq_trans(Keys(strlit "out_size")ltac:(cbn;auto))Size)).
destruct(YggO _ _ v z' "osz" "out_size" _ i j k l rv C Av V E')as(site&last&Visit&Ds&Ls&End&Elast).
exists site,last;split;[exact Visit|];split;[unfold Ya;rewrite Ls,FLOOKUP_UPDATE,Lv,FLOOKUP_UPDATE;reflexivity|split;[unfold Ya;rewrite Ls,FLOOKUP_UPDATE;reflexivity|split;[exact End|split;[exact(eq_trans Ez(eq_trans Ez' Elast))|]]]].
intros ev Active;destruct(YfH _ _ _ _ _ Path)as(finish&Prefix&Df).
destruct(YggN op s finish ev Op C Active Prefix)as(Act&Keep).
pose proof(eq_trans Ds(eq_trans Dv(eq_sym Df)))as Data;split.
- unfold YF;rewrite(f_equal snd Data:globals site=globals finish);exact Act.
- intros addr H;rewrite(f_equal fst Data:memory site=memory finish);exact(Keep addr H).
Qed.
End Qbdq.

Module Qbdr.
Import QBp Qac.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import QbdD Qadt QaB QaK Qak Qcg QbdE QbdG Qa53 QhL Qajb QaMh Qabv Qf5 QAh QaN Qbm Ql5.
Import QbdJ QU2 Qch Qbr QJ QQu Qa3 QbU Qbu ProtectedGlobal QjD Q0D Qaa Qab Qce Qah QcA Qa6.
Import QbdK QQH QjE QbdZ QbdL Qtb Qgu QadU Qh2 Qdt Qyl Qa7 QbdM QOr QMT Qk5 Qbdq Qbz Qbda.
Lemma YggQ {F} op(s:state 64 F)vs pc ls rt off size:
(op=244 \/op=250) ->Ya s(strlit "os")off ->Ya s(strlit "osz")size ->
extra.OPT_MMAP(eval s)(fst(Ykw(Yot op)))=Some vs ->
lookup_code Yi(strlit "generic_call")vs=Some(pc,(ls,rt)) ->
pc=Yh guestFn_generic_call/\ FLOOKUP ls(strlit "out_start")=Some(ValWord off) /\FLOOKUP ls(strlit "out_size")=Some(ValWord size).
Proof.
intros Op O Z Args Look.
assert(A:List.nth_error vs 10=Some(ValWord off))by(eapply YdFR;[exact Args|destruct Op as[->| ->];reflexivity|exact O]).
assert(B:List.nth_error vs 11=Some(ValWord size))by(eapply YdFR;[exact Args|destruct Op as[->| ->];reflexivity|exact Z]).
unfold lookup_code in Look;rewrite generic_formals_lookup in Look;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdFQ in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
injection Look as<- <- <-;split;[reflexivity|exact(conj A B)].
Qed.
End Qbdr.

Module Qbds.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import words.
Import panProps.
Import Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qak QbD QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QeB QbE QQ Qav QbK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qak QbD QU QgN QaT Qfa Qc5 QaN QbE QaP Qbx Qax Qdi Qdn QaY Qbl.

Import QKd QC2 Qkl Qf5.
Definition YggR(p:prog 64):bool:=match p with
|Dec k _(Var Global g) (Seq(panLang.Call _ f _) (Dec m _ _ _)) =>
bool_decide(k=strlit "empty") &&bool_decide(g=strlit "evm_empty") &&bool_decide(f=strlit "set_retdata") &&bool_decide(m=strlit "msg")
|_=>false end.
Definition YggS f:=negb(existsb(fun g=>bool_decide(f=g))(sys_bad++map strlit
["generic_create";"op_create";"op_create2";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_dispatch";"op_staticcall";
"process_create_message";"process_message";"process_message_call";"process_transaction";"run_frames"])).
Fixpoint unique_generic(p:prog 64):bool:=negb(YggR p) &&
match p with
|Seq a b=>excludes_site YggR YggS a&&unique_generic b
|Dec _ _ _ b=>unique_generic b
|DecCall _ _ f _ b=>if bool_decide(f=strlit "generic_call")then excludes_site YggR YggS b
else YggS f&&unique_generic b
|_=>false end.
Example generic_checks:
forallb(YaG YggR YggS)(functions guestAst)=true/\
(match Ybn with Dec _ _ _ b=>excludes_site YggR YggS b|_=>false end)=true/\
unique_generic(Yh guestFn_op_staticcall)=true/\
unique_generic(Yh guestFn_op_delegatecall)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Lemma YggT {F} p(s t:state 64 F):
code s=Yi ->excludes_site YggR YggS p=true ->
reached p s Ybn t ->False.
Proof.
intros C X R;pose proof(YaT _ _(proj1 generic_checks)_ _ _ _ C X R)as Bad;discriminate Bad.
Qed.
Lemma YggU {F}(s t:state 64 F):code s=Yi ->reached Ybn s Ybn t ->s=t.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&E)|(p&u&Step&More)];[exact E|].
rewrite begin_generic_shape in Step;inversion Step;subst;exfalso.
exact(YggT _ _ _(Yfb _ _ _ _ C Step) (proj1(proj2 generic_checks))More).
Qed.
Local Opaque Ybn.
Lemma YggV {F} p(s t:state 64 F):
YggR p=false ->reached p s Ybn t ->
exists q u,child_run p s q u/\reached q u Ybn t.
Proof.
assert(M:YggR Ybn=true)by(rewrite begin_generic_shape;reflexivity).
intros B R;destruct(Ya2 _ _ _ _ R)as[(-> &_)|E];[congruence|exact E].
Qed.

Lemma YggW {F} k sh args b(s t:state 64 F):
code s=Yi ->excludes_site YggR YggS b=true ->
reached(DecCall k sh(strlit "generic_call")args b)s Ybn t ->
exists ls rt,QJ.entry_call s(strlit "generic_call")args Ybn ls rt/\t=set_locals ls(dec_clock s).
Proof.
intros C X R;destruct(YggV(DecCall k sh(strlit "generic_call")args b)_ _ eq_refl R)as(q&u&Step&More).
pose proof(Yfb _ _ _ _ C Step)as Cu.
inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ ?body _ _|- _=>
assert(Eq:body=Ybn)by(destruct E as(vs&_&L&_);rewrite C in L;exact(Yaod _ _ _ _ L));subst body end.
do 2 eexists;split;[eassumption|symmetry;exact(YggU _ _ Cu More)].
- exfalso;exact(YggT _ _ _ Cu X More).
Qed.

Lemma YggX {F} k sh f args b(s t:state 64 F):
code s=Yi ->YggS f=true ->
reached(DecCall k sh f args b)s Ybn t ->
exists body ls rt v z,QJ.entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
reached b(set_var k v(set_locals(locals s)z))Ybn t.
Proof.
intros C Fok R;destruct(YggV(DecCall k sh f args b)_ _ eq_refl R)as(q&u&Step&More).
pose proof(Yfb _ _ _ _ C Step)as Cu.
inversion Step;subst.
- exfalso;eapply YggT;[exact Cu| |exact More].
eapply Yeq;[exact(proj1 generic_checks)|exact C|eassumption|exact Fok].
- do 5 eexists;split;[eassumption|split;[eassumption|exact More]].
Qed.

Theorem YggY {F} p:forall(s a b:state 64 F),code s=Yi ->unique_generic p=true ->
reached p s Ybn a ->reached p s Ybn b ->a=b.
Proof.
induction p;intros s0 x y C Check R S;cbn[unique_generic]in Check;apply andb_true_iff in Check as[Off H];try discriminate H;
apply negb_true_iff in Off.
- destruct(YggV _ _ _ Off R)as(q&u&Step&More).
destruct(YggV _ _ _ Off S)as(q' &u' &Step' &More').
pose proof(Yfb _ _ _ _ C Step)as Cu.
inversion Step;subst;inversion Step';subst.
eapply IHp;[exact Cu|exact H|exact More|].
match goal with E:eval _ _=Some _,E':eval _ _=Some _|- _=>rewrite E in E';injection E' as<-;exact More' end.
- apply andb_true_iff in H as[X T].
assert(Next:forall z,reached(Seq p1 p2)s0 Ybn z ->exists u,evaluate(p1,s0)=(None,u) /\reached p2 u Ybn z).
{ intros z Z;destruct(YggV _ _ _ Off Z)as(q&u&Step&More);inversion Step;subst.
- exfalso;exact(YggT _ _ _ C X More).
- eexists;split;[eassumption|exact More]. }
destruct(Next _ R)as(u&E&M);destruct(Next _ S)as(w&E' &M').
rewrite E in E';injection E' as<-;exact(IHp2 u x y(eq_trans(evaluate_code_invariant _ _ _ _ E)C)T M M').
- match type of H with context[bool_decide(?fn=strlit "generic_call")]=>destruct(bool_decide(fn=strlit "generic_call"))eqn:B end.
+apply bool_decide_spec in B;subst.
destruct(YggW _ _ _ _ _ _ C H R)as(ls&rt&E& ->).
destruct(YggW _ _ _ _ _ _ C H S)as(ls' &rt' &E' & ->).
destruct(Yeex _ _ _ _ _ _ _ _ _ E E')as(_& <- &_);reflexivity.
+apply andb_true_iff in H as[X T].
destruct(YggX _ _ _ _ _ _ _ C X R)as(d&ls1&rt1&v1&z&E&A&M).
destruct(YggX _ _ _ _ _ _ _ C X S)as(d' &ls2&rt2&v2&z' &E' &A' &M').
destruct(Yeex _ _ _ _ _ _ _ _ _ E E')as(<- & <- &_).
rewrite A in A';injection A' as<- <-.
eapply IHp;[|exact T|exact M|exact M'];exact(eq_trans(evaluate_code_invariant _ _ _ _ A)C).
Qed.

Corollary YggZ {F} op(s x y:state 64 F):
op=244 \/op=250 ->code s=Yi ->
reached(Yh(Yaz op))s Ybn x ->
reached(Yh(Yaz op))s Ybn y ->x=y.
Proof.
intros O C;apply(YggY(Yh(Yaz op))s x y);[exact C|].
destruct generic_checks as(_&_&S&D);destruct O as[->| ->];[exact D|exact S].
Qed.
End Qbds.

Module Qbdt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import BBCopy QbdQ QbdO Qbd0 QnL QY QT Qah Qbdq Qh2 Qce Qap QaF Qf5 Qbdr QbM QaN QQ QjE Qab QbdM Qbda Qbds QJ Qbz Qk5 QbdL QbdZ Qa7 Qaa QoS QN Qkl Qav Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.

Lemma Ygga {F} op(s t entry:state 64 F)ev rv:
(op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->
Yad s ev ->Y8 s ->Yd8 s ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
reached(Yh(Yaz op))s Ybn entry ->
(forall z,evaluate(Ygeu(Yh(Yaz op)),s)=(None,z) ->
YF z ev/\Yj z ev 32=Yj s ev 32) ->
Y94 entry ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run R Watch.
destruct(YuG s ev Buf Arena(Range ev Ev))as(Len&Gas&Cap&Al&Roof).
set(cur:=Yaa(memory s)ev 32)in*.
set(gas:=Yaa(memory s)ev 64)in*.
destruct(YgfZ op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)
as(q&paid&endc&a&b&c&d&i&j&k&l&fee&delta&At&Off&Size&Pay&X&Body&OuterExit&Args&Ep&Lp&Fee&Limit&Capped&Fits).
destruct(Yges op paid endc rv fee delta Op(eq_trans(Yll _ _ _ _ Pay)(proj1 M))X Body)
as(site&en&closed&next&last&result&Site&Slots&Visit&Arg&Expand&After&Data&Loc&Tail&InnerExit&finish&Prefix&Snapshot).
pose proof(Yn _ _ _ _ _ _ Pay Visit)as Reach.
destruct(Ygf6 op s site paid finish en _ Op(proj1 M)Pay Site eq_refl Prefix Snapshot)as(z&Cut&View).
destruct(Watch z Cut)as(A&Cell).
destruct(Ygfa z en ev cur(eq_sym View)(conj A(eq_trans Cell Len)))as(Active&L).
assert(Length:Yj next ev 32=panSem.Word(cur+delta)%w).
{ unfold Yj;rewrite(f_equal fst Data:memory next=memory closed).
exact(Ygen en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active L Arg Expand). }
assert(Enext:YF next ev).
{ unfold YF;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yap _ _(proj1 active_writer_table)(Yc9,en) (eq_trans(Yll _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active). }
assert(O0:FLOOKUP(locals next)(strlit "out_start")=Some(Yi6 a b c d)).
{ rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off. }
assert(Z0:FLOOKUP(locals next)(strlit "out_size")=Some(Yi6 i j k l)).
{ rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size. }
pose proof(Yn _ _ _ _ _ _ Pay After)as Later.
clear Site Args Visit Body;rename site into oldsite.
destruct(YggP op next last a b c d i j k l rv Op(eq_trans(Yll _ _ _ _ Later)(proj1 M))O0 Z0 Tail)
as(site&fin&Visit&O&Z&E&Middle&Frame).
pose proof(Yn _ _ _ _ _ _ Later Visit)as Site.
assert(Actual:Y38(Yot op)=DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yot op)))(snd(Ykw(Yot op))))by(destruct Op as[->| ->];reflexivity).
rewrite Actual in Site,E.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&started&final&z1&Args&Look&Entry&Body&_&TailRun).
pose proof Look as LocalLook.
rewrite(Yll _ _ _ _ Site),(proj1 M)in Look.
destruct(YggQ op site vs pc ls rt _ _ Op O Z Args Look)as(-> &Foff&Fsize).
pose proof(YggZ op s _ entry Op(proj1 M)Entry R)as Back.
rewrite<-Back.
eexists _,_;refine(conj Foff(conj Fsize _)).
destruct(Frame ev Enext)as(Act&Keep).
assert(Same:Yj site ev 32=panSem.Word(cur+delta)%w).
{ unfold Yj;rewrite Keep;[exact Length|intro Eq;apply Qa6.Ydn in Eq;[discriminate|change(32<18446744073709551616);lia|change(72<18446744073709551616);lia]]. }

change(Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n(theWord(Yj site ev 32))).
rewrite Same;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End Qbdt.

Module Qbdu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkP QbcP Qbb8 Qok QbYB QbcR QbY1 QTC Qx2 QbVi Qdg Qar QY QT Qb3 Qan QaJ QaX Qap QaF Qf5 Qaj QwN QaC Qpd Qbq QQ QbP Qbm Qab Qai QJ Qac Qk5 Qaa QN QG Qaz Qav Qa6 Q4o Qk3 Qbcq Qbcp Q0S Qbb7 Q82 Qee Qtz QbY Qqx QfN Q5h Qbcz Qbck Qsf Qto.
Import QbdO Qbdp Qbdt Qbd0 Qbd2 Qbd3 Qkl QbM BBCopy Qad.
Import QQ6.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.


Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition Yggb(s:S):Prop:=
forall d op h pre r,
reached YV s YA d ->Yl d=Yl s ->
(op=244 \/op=250) ->reached YA d(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(YdK(Yh(Yaz op)),h)=(r,pre) ->
YaW r ->
exists ev rec,YH ev/\w2n rec+104<=w2n ev/\
Yay s ev rec/\Yay pre ev rec/\
Yj pre ev 112=Yj s ev 112/\YeP s pre bs tx msg fence first/\
YCL s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\
YB1 bs tx msg fence first pre/\
YoD pre ev rec/\
(exists tail root stack,YaK pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\
(exists hp,Yo pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\YjZ bs pl rows n bo arr tx log buf msg fence first pre) /\
(forall en t,reached(Yh(Yaz op))h Ybn en ->
YoD en ev rec ->YgeE en t ev rec tail root stack ->YgeH en t ev rec tail) /\
(forall en t rv,Yd8 h ->evaluate(Yh(Yaz op),h)=(Some(panSem.Return rv),t) ->
reached(Yh(Yaz op))h Ybn en ->Y94 en ev)) /\
(forall t,Yge3 pre t bs tx msg fence first ->YB1 bs tx msg fence first t).

Lemma Yggc input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YV(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Y8 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YfA start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbR start x ->
YeM bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbY x tx ->YB1 bs tx msg fence first(dec_clock x) ->
log_ready x bs tx msg fence first ->Yggb(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YVe start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(Yjb start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfr input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Ok:YCL(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgcS input ctxt s0 k sys(dec_clock x)d op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YgcP(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgTO(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgT8(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick
(ex_intro _ aa(ex_intro _ ak Linked))h(Yaz op)pre r _ eq_refl
(Yn _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YNF(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qk3.YjM(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Ygde(dec_clock x)bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h(Yaz op)ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr(proj1 Xs)Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>Yga2 input ctxt s0 k sys lower h(Yaz op)
site args st p ls rt v z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(Ygdg(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre(Yaz op)r ev rec kb Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec Flow
Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing Lookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))
as((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Y8j(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YVc(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YgYm(dec_clock x)pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_
(Y1O _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split;[exact(YRW _ _ _ _ Up(YOs _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y6s(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|split].
+destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia.
+split.
*intros en t R Log Entry.
exact(YgeI input ctxt s0 k en t ev rec tail root stack D
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))Fr Gap Log Entry).
*intros en t rv Range Body R.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
assert(Ah:YF h ev)by(change(YF(Yl h)ev);now rewrite H).
assert(Bh:Yad h ev)by(change(Yad(Yl h)ev);now rewrite H).
assert(Gh:Y8 h)by(change(Y8(Yl h));now rewrite H).
refine(Ygga op h t en ev rv Op(path_mapped _ _ _ _ M Origin)Fr Ah Bh Gh Range Body R _).
intros z Cut.
pose proof(fun site args st p ls rt v z0=>length_lookup input ctxt s0 k sys lower h(Yaz op)
site args st p ls rt v z0 ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Sys Hit U P Time Sponge Order Fr Gap)as LenLookup.
destruct(YggH(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h z(Yaz op)None ev rec kb Kind Origin H Cut Logic.I
Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing LenLookup
(conj Ix(conj TxOrder(proj1(proj2 Old)))))as(LiveZ&LenZ).
split;[exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveZ))))))|].
unfold Yj;rewrite(f_equal memory H:memory h=memory(dec_clock x));exact LenZ. }
intro t.
exact(Yge4(dec_clock x)pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (Ysy x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))
(proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbdu.

Module Qbdv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbd2 QT Qax Qcs QbN QQ Qft Qab QfO QaS Qcq Qad Qae.
Open Scope N_scope.
Local Opaque evaluate.


Example start_heap_checks:
YjS[] (Yh guestFn_frame_start)=true/\
YhI(Yh guestFn_frame_start)=true/\
excludes_site YlQ Yl2(Yh guestFn_frame_start)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yggd(s t:S)ev rec tail root stack hp stop:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yo t stop ->
YgeE s t ev rec tail root stack ->w2n hp<=w2n stop.
Proof.
intros M H High End(entry&last&child&cr&cm&out&At&Run&Back&_&_&
_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Keys&_).
assert(Start:YaJ(w2n hp)(globals entry)).
{ exists hp;split;[exact(eq_trans(Keys _(or_introl eq_refl))H)|lia]. }
destruct start_heap_checks as(A&B&C).
destruct(Yho _ entry last _ out(proj1(path_mapped _ _ _ _ M At))
A B C Start Run)as(top&Ptr&Bound).
unfold Yo in End;rewrite(f_equal snd Back:globals t=globals last),Ptr in End.
injection End as<-;lia.
Qed.
End Qbdv.

Module Qbdw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QFa QbWU Qb6 Qtz Qay4 QZ Qme QRG Qd5 Qfv Qaq QaQ Qad Qee QaW Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Ygge(s:S) (bs tx msg hp:word 64):
w2n bs+80<=w2n tx ->w2n tx+72<=w2n msg ->w2n msg+176<=w2n hp ->
YbY s tx ->
forall p,record_word s tx msg p ->w2n bs<=w2n p.
Proof.
intros BT TM Top Fields p[->|(spec&Kind& [->|(h&r&b&n&H&Slot&Row&Seg&Cell)])].
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Kind as[->| ->];cbn[record_offset];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(I:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn;tauto).
pose proof(Fields spec _ I Slot)as Low.
destruct Row as((_&_&_&_&_&_&_&_& (pos&next&live&slots&Lay&_)) &_).
pose proof(YePG _ _ _ _ _ _ _ _ _ b n Lay Seg)as(L&_).
unfold YB in Cell;lia.
Qed.

Lemma Yggf(s t:S)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yet s bs pl rows n bo arr tx log builder msg fence first ->
YbY s tx ->Yga s tx ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Ym1 s t bs tx msg fence first.
Proof.
intros Ix Fields Marks H P Al Span BG TG D B Keep.
destruct(YAI s bs pl rows n bo arr tx log builder msg fence first Ix)
as(h&old&fresh&warm&L&_).
pose proof L as(Ptr&_&_&BT&TF&FM&Top&FH&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split.
- refine(YZl s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L P Al Span BG TG D B _).
intros a A;exact(Keep a(YHS s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)
(Ys0 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
- split.
+intros i I;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+refine(proj2(YgOY s t tx msg hp stop H P(proj1 Span)D B _)Marks).
intros a W;exact(Keep a(Ygge s bs tx msg hp BT ltac:(lia)ltac:(lia)Fields a W)
(YgOX s tx msg hp H ltac:(lia)ltac:(lia)a W)).
Qed.
End Qbdw.

Module Qbdx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QFa Qbd2 Qbdv Qbdw Qtz QY QT Qap QaF QQ Qfv Qab Qaci Qj3 QJ Qag QN Qkl Qad Qee.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yggg(en t:S) (bs:word 64):Prop:=
exists entry last child cm cr out a hp,
reached Ybn en(Yh guestFn_frame_start)entry/\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),last) /\
Yy t=Yy last/\YF entry child/\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\
Yj entry child 112=panSem.Word cm/\Yiw entry cm/\
~YdA6 entry cm/\Yo entry hp/\w2n hp<=scratchStart/\
w2n bs<=w2n a/\w2n a+8<=w2n hp/\memory last a<>memory entry a/\
FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs).

Lemma Yggh(pre en t:S)bs pl rows n bo arr tx log builder msg fence first ev rec tail root stack:
mapped en ->Yy pre=Yy en ->memaddrs t=memaddrs pre ->be t=be pre ->
Yet pre bs pl rows n bo arr tx log builder msg fence first ->
YbY pre tx ->Yga pre tx ->
Yet t bs pl rows n bo arr tx log builder msg fence first ->
YgeE en t ev rec tail root stack ->~Ym1 pre t bs tx msg fence first ->
Yggg en t bs.
Proof.
intros M E D B Ix Fields Marks End Entry Bad.
pose proof(proj1(proj1 Ix))as(hp&_&_&_&H&_&Hi&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 End))as(stop&_&_&_&P&Al&Max&_&_&_&_&_&Bs' &Ts' &_).
assert(He:Yo en hp)by(unfold Yo;rewrite<-(f_equal snd E:globals pre=globals en);exact H).
pose proof(Yggd en t ev rec tail root stack hp stop M He Hi P Entry)as Le.
destruct Entry as(entry&last&child&cr&cm&out&At&Run&Back&Ev&Cur&
Fr&Lo&Gap&Above&Size&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low).
change(w2n hp<=scratchStart)in Hi.
assert(Change:exists a,w2n bs<=w2n a/\w2n a+8<=w2n hp/\memory last a<>memory entry a).
{ apply NNPP;intro No;apply Bad.
refine(Yggf pre t bs pl rows n bo arr tx log builder msg fence first hp stop
Ix Fields Marks H P Al(conj Le Max) (eq_trans Bs'(eq_sym Bs)) (eq_trans Ts'(eq_sym Ts))D B _).
intros a A Hole;rewrite(f_equal fst Back:memory t=memory last),(f_equal fst E:memory pre=memory en),<-(Low a ltac:(lia)).
apply NNPP;intro N;apply No;exists a;auto. }
destruct Change as(a&A&Hole&Diff).
exists entry,last,child,cm,cr,out,a,hp.
refine(conj At(conj Run(conj Back(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(conj Ptr(conj Q _)))))))))).
split.
- intros(_&addr&Slot&Miss);apply Diff.
pose proof(YdA7 entry last child cm addr out(path_mapped _ _ _ _ M At)
Ev Ptr Q Slot Miss Run)as Eq.
now rewrite(f_equal fst Eq:memory last=memory entry).
- refine(conj(eq_trans(Keys _(or_introl eq_refl))He)(conj Hi(conj A(conj Hole(conj Diff _))))).
rewrite(Keys _(or_intror(or_introl eq_refl))),<-(f_equal snd E:globals pre=globals en).
exact Bs.
Qed.
End Qbdx.

Module Qbdy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QFa Qbd2 Qbdv Qbdw Qtz QY QT Qap QaF QQ Qfv Qab Qaci Qj3 QJ Qag QN Qkl Qad Qee Qbdx QbGG QbFI QbI QcA QG Qaj Qaa Qbz Qf5 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yggi input ctxt s0 k op h en t bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0) (Yh(Yaz op))h ->
(op=244 \/op=250) ->
reached(Yh(Yaz op))h Ybn en ->
~Yggg en t bs.
Proof.
intros D Site Op Path(entry&last&child&cm&cr&out&a&hp&At&Run&_&
Active&Cur&Fr&Lo&Gap&Ptr&Q&_&Hp&Hi&Above&Below&Diff&Name).
pose proof(Yn _ _ _ _ _ _ Path At)as Reach.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YeE input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(YfeZ input ctxt s0 k(Yaz op)h entry child bs hp a
D Site Kind Reach Active Fr Name Hp Hi Above Below)as Keep.
apply Diff.
assert(Link:Yaa(memory entry)child 112=cm).
{ unfold Yaa;unfold Yj in Ptr;rewrite Ptr;reflexivity. }
refine(Yfbp entry last child cr out a(path_mapped _ _ _ _ M Root)
Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbdy.

Module Qbdz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbad QT QU QbEV QaJ QaX Qb4 Qak Qf5 QbES QQ Qbm QaE Qcu QJ Qac Qiu QN Qat Qbd2 QjZ QbY QY Qab Qbco Q5h Qb3 Qav Qaa Qbcz Qbdu QbbH Qbb7 QbbG Qk5 Qkl QoU QDW Qbq Qag QbbC QaF.
Import QFa Qbd3 Qga Qbd0 BBCopy QkG.
Import Qbdx QO5 Qfv Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




 
Definition switch_gap bs tx msg fence first(y:S)op(h t:S) (r:option(result 64)):Prop:=
let body:=Yh(Yaz op)in
YB1 bs tx msg fence first h/\~YB1 bs tx msg fence first t/\
((op=244 \/op=250) ->
exists value pre en mid,r=Some(panSem.Return value) /\
evaluate(YdK body,h)=(None,pre) /\Yy pre=Yy en/\
reached body h Ybn en/\Yl7 en/\
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl y=Yl mid/\YgZB bs tx msg fence first en/\
~YB1 bs tx msg fence first mid/\~Yge3 pre mid bs tx msg fence first/\
exists ev rec tail root stack pm,Yj en ev 112=panSem.Word pm/\YgZ1 en ev pm/\
Yay en ev rec/\YaK pre ev rec tail/\
YgeE en mid ev rec tail root stack/\
YgeH en mid ev rec tail/\Y94 en ev/\
~Ym1 pre mid bs tx msg fence first/\YnR mid/\Yggg en mid bs).

Lemma Yggj(origin s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->YlJ origin ->Yl s=Yl origin ->
Yet y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->(forall en,reached YV s Ybn en ->Y8 en) ->
Yggb bs pl rows n bo arr tx log buf address msg fence first lo s ->
YxZ s y(YgZI bs tx msg fence first y) ->
YxZ s y(switch_gap bs tx msg fence first y).
Proof.
intros M Meter Tick Post Arenas Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Old&Bad&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Old(conj Bad _));intro Op.
assert(Ready:forall pre result,evaluate(YdK(Yh(Yaz(w2n b))),h)=(result,pre) ->
YaW result ->YgZB bs tx msg fence first pre).
{ intros pre result Body Flow.
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Body Flow)
as(ev&rec&Fr&Sep&_&Stack&_&_&_&New&_).
exact(conj New(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Sep Stack))))). }
destruct(Gap Op)as[(v&Ret&pre&en&mid&flag&Pre&Data&R&Call&Recipient&Args&Loss)|
(exn&_& [(Early&Fail)|(pre&en&mid&Pre&_&_&_&_&_&Fail)])].
- destruct Loss as[Fail|(-> &Eq&Good&Lost)];[exact(False_rect _(Fail(Ready _ _ Pre Logic.I)))|].
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Pre Logic.I)
as(ev&rec&Fr&Sep&Stack0&Stack&Slot&_&_&Prior&Log& (tail&root&stack&Chain&Nest& (hp&Hp&Tx&Msg&Hi&IxPre&OrderPre&Marks) &Start&Room) &Recover).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path R))as Here.
pose proof(Yer pre en ev rec(eq_sym Data)Stack)as St.
assert(L:YoD en ev rec).
{ unfold YoD,Yj;rewrite<-(f_equal fst Data:memory pre=memory en);exact Log. }
pose proof(Ygdc en mid ev rec(proj1(path_mapped _ _ _ _ M Here)) (Arenas en Here)
Fr Sep St L Args Call)as Push.
assert(C:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yip pre en ev rec _(eq_sym(f_equal fst Data)) (proj2(proj2 Chain))))). }
pose proof(YgeF en mid ev rec tail root stack C Nest(path_mapped _ _ _ _ M Here)
(Arenas en Here)Fr Sep St L Push)as Entry.
exists v,pre,en,mid;refine(conj Ret(conj Pre(conj Data(conj R(conj Args(conj Call(conj Eq(conj Good(conj Lost(conj(fun Sw=>Lost(Recover mid Sw))_)))))))))).
assert(Ev:YF h ev).
{ change(YF(Yl h)ev);rewrite E;exact(proj1(proj1 Stack0)). }
destruct(Recipient ev Fr Ev)as(pm&Ptr&To).
assert(Pm:Yj en ev 112=panSem.Word pm).
{ unfold Yj in Slot,Ptr|- *;rewrite<-(f_equal fst Data:memory pre=memory en),Slot.
rewrite(f_equal memory E:memory h=memory s)in Ptr;exact Ptr. }
pose proof(Start en mid R L Entry)as Active.
pose proof(Room en t v(proj1(YqA origin h Meter(eq_trans E Tick))) (eq_trans Run(f_equal(fun a=>(a,t))Ret))R)as Fits.
exists ev,rec,tail,root,stack,pm.
refine(conj Pm(conj To(conj St(conj Chain(conj Entry(conj Active(conj Fits _))))))).
assert(BadHeap:~Ym1 pre mid bs tx msg fence first).
{ intro Heap;apply Lost;apply Recover.
exact(YgeK pre en mid ev rec tail pm bs tx msg fence first Data Chain Fr Sep
(proj1(proj1 Good)ev(proj1(proj1 St)))Pm To Active Fits Heap). }
split;[exact BadHeap|].
destruct(evaluate_invariants _ _ _ _ Pre)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Call)as(D1&_&B1&_).
assert(D:memaddrs mid=memaddrs pre).
{ rewrite D1,D0,(proj2(path_mapped _ _ _ _ M Here));symmetry;exact(proj2(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))). }
assert(B:be mid=be pre).
{ rewrite B1,B0;exact(Qbh.reached_byte_order _ _ _ _ R). }
split.
+exact(YgeL pre en mid ev rec tail root stack bs tx msg fence first hp
(path_mapped _ _ _ _ M Here)Data D B Hp Tx Msg Hi Marks Entry BadHeap).
+exact(Yggh pre en mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
ev rec tail root stack(path_mapped _ _ _ _ M Here)Data D B IxPre OrderPre Marks
(YKG y mid _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Post)Entry BadHeap).
- exfalso;exact(Fail(Ready _ _ Early eq_refl)).
- exfalso;exact(Fail(Ready _ _ Pre Logic.I)).
Qed.

Import Qbdy QG.

Definition remaining_launch bs tx msg fence first y op h t r:=
(op=240 \/op=245 \/op=241 \/op=242) /\YgZI bs tx msg fence first y op h t r.

Lemma Yggk input ctxt s0 k(s y:S)bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)YV s ->
YxZ s y(switch_gap bs tx msg fence first y) ->
YxZ s y(remaining_launch bs tx msg fence first y).
Proof.
intros D Iter(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Old&Bad&Gap) &End).
assert(NotQuiet:~(w2n b=244 \/w2n b=250)).
{ intro Q.
destruct(Gap Q)as(v&pre&en&mid&_&_&_&R&_&_&_&_&_&_&
ev&rec&tail&root&stack&pm&_&_&_&_&_&_&_&_&_&Change).
exact(Yggi input ctxt s0 k(w2n b)h en mid bs D
(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Site Path))Q R Change). }
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
split;[clear - Kind NotQuiet;lia|].
refine(conj Old(conj Bad _));intro Q;exact(False_rect _(NotQuiet Q)).
Qed.
End Qbdz.

Module Qbe0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbdj Qbdl QbbB Qbb7 QbbA Qok Qbdn Qbdo QbbG QxQ QT QaJ Qbh Qbr QJd QD5 QQ1 QaN QQ Qbm Qab QJ Qac Qag QN Qkl Qav.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.


Section Gap.
Context(bs tx msg fence first:word 64).
Local Abbreviation L:=(YB1 bs tx msg fence first).
Local Abbreviation Ready:=(YgZB bs tx msg fence first).

Definition Yggl(f:decl 64) (h t:S) (r:option(result 64)):Prop:=
let body:=Yh f in let prefix:=before_mark YbX body in
(exists ex,evaluate(prefix,h)=(Some(Exception(strlit "EvmErr")ex),t) /\~L t) \/
(exists pre,evaluate(prefix,h)=(None,pre) /\
(~Ready pre \/exists u target ev,caller_path YbX target u body h/\
Yy pre=Yy u/\Ready u/\YggD f h u t ev r)).

Lemma Yggm(start h t y:S)f r pl rows n bo arr log buf address lo:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->
evaluate(Yh f,h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\Yl z=Yl t/\
FLOOKUP(locals z)(strlit "err")=Some ex/\evaluate(YvR,z)=(None,v) /\Yl y=Yl v)) ->
YfA start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached(Yh f)h Ybn en ->Y8 en) ->
~L t ->~L y ->Yggl f h t r.
Proof.
intros Kind M Run End Post Arena Lost Bad.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
destruct(Ygft h t f r bs(fun _=>True)Kind Flow Run(fun _ _=>Logic.I))
as[(ex&Early&_)|(target&pre&u&last&Cut&Exec&Data&Path&At&Bind&Exit&_)].
{ left;exists ex;auto. }
right;exists pre;split;[exact Exec|].
destruct(classic(Ready pre))as[Ok|No];[right|now left].
pose proof(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(YgZC bs tx msg fence first pre u Data
(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B))Ok)as New.
destruct New as(Old&ev&rec&Fr&Gap&Stack).
exists u,target,ev;refine(conj Path(conj Data(conj(conj Old(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap Stack)))))_))).
assert(No:~YvU ev rec u last).
{ intro W;apply Bad.
destruct End as[(v&_&Eq)|(ex&z&v&_&Z&Err&Catch&Fin)].
- exact(YgYz start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post(proj1(proj1 Stack))(proj1(proj2(proj1 Stack)))
(Ywv ev rec u last y W(YJw ev rec last y(eq_trans Eq Exit)(proj1(proj1 W))))Old).
- exact(YggC start y bs pl rows n bo arr tx log buf address msg fence first lo Post
u last z v ev rec ex(YQ _ _ _ _ Bind Mu)Stack W(eq_trans Z Exit)Err Catch Fin Old). }
enough(YggD f h u last ev r)as(en&mid&val&Eq&Reach&A&G&Gen&E&Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj(eq_trans Exit E)Addr)))))). }
destruct Kind as[->| ->].
- destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Bind.
exact(YggG _ h u last ev rec M Fr Gap Stack No YBw YuT r
(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(YggG _ h u last ev rec M Fr Gap Stack No YyZ cc_pay r
(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.
End Gap.

Import Qbdz QbbH Qf5 QaX Qaa.

Definition Yggn bs tx msg fence first y op h t r:=
remaining_launch bs tx msg fence first y op h t r/\
((op=241 \/op=242) ->Yggl bs tx msg fence first(Yaz op)h t r).

Lemma Yggo(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->YfA start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached YV s Ybn en ->Y8 en) ->
~YB1 bs tx msg fence first y ->
YxZ s y(remaining_launch bs tx msg fence first y) ->
YxZ s y(Yggn bs tx msg fence first y).
Proof.
intros M Post Arena Bad(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run&Gap&End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Gap _)End))))))))).
intro Op.
pose proof(Yn _ _ _ _ _ _ Site Path)as At.
refine(Yggm bs tx msg fence first start h t y(Yaz(w2n b))r pl rows n bo arr log buf address lo
_(path_mapped _ _ _ _ M At)Run End Post(fun en R=>Arena en(Yn _ _ _ _ _ _ At R))
(proj1(proj2(proj2 Gap)))Bad).
destruct Op as[->| ->];[now left|now right].
Qed.
End Qbe0.

Module Qbe1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkP Qbd2 QbVw Qbb7 Qto Qsf Q5h QbdC Qok QbdV QbdA QbVz Q0S QbbS QbdB QQ6 Qbd9 QbY1 Q82 Qx2 QbVi Qbcz Qtz Qdg Qar QxQ QY QT Qb3 Qan QaJ QaX Qap QbY Qbr QaF Qf5 Qaj QwN QaC Qpd Qbq Qk3 QQ QbP Qab Qai QJ Qac Qaa QN QG Qaz Qad Qee Qav.
Import QdF QbdS Qbdc QbdW QbdM BBCopy QaN QbM.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.


Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yggp(s:S):Prop:=
forall d op h pre r,
reached YV s YA d ->Yl d=Yl s ->
(op=241 \/op=242) ->reached YA d(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(before_mark YbX(Yh(Yaz op)),h)=(r,pre) ->
YaW r ->
exists ev rec,YH ev/\w2n rec+104<=w2n ev/\
Yay s ev rec/\Yay pre ev rec/\
Yj pre ev 112=Yj s ev 112/\YeP s pre bs tx msg fence first/\
YCL s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\
YB1 bs tx msg fence first pre/\
(YgNb h pre ev/\Ybu pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\YoD pre ev rec/\
(exists tail root stack,YaK pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\
(exists hp,Yo pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\YjZ bs pl rows n bo arr tx log buf msg fence first pre)) /\
(forall target u t rv,caller_path YbX target u(Yh(Yaz op))h ->
evaluate(Yh(Yaz op),h)=(Some(panSem.Return rv),t) ->
YgfP u ev) /\
(forall t,Yge3 pre t bs tx msg fence first ->YB1 bs tx msg fence first t).

Lemma Yggq input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YV(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Y8 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YfA start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbR start x ->
YeM bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbY x tx ->YB1 bs tx msg fence first(dec_clock x) ->
log_ready x bs tx msg fence first ->
(forall h,Yl h=Yl x ->Yd8 h) ->Yggp(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs Range
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YVe start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(Yjb start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfr input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YNF(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qk3.YjM(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):
YjZ bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YCL(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgeZ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgeY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op Mh Eh H Arena Init Seed Target).
apply(YgeW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgeU(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(Yga1(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YgTW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct(YgfL(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow
Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)
as(((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep) &Sender&Watch).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Y8j(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YVc(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YgYm(dec_clock x)pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_
(Y1O _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws&item&L&_&_&_&_&_&_&Rows).
destruct(Y3R pre bs pl rows n bo arr tx log buf address msg fence first lo L
(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first.
exact(conj Tables(conj Journal(YgNm(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)))). }
split;[exact(YRW _ _ _ _ Up(YOs _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y6s(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia. }
split.
{ intros target u t rv Path Run.
refine(Ygfg op h t u ev rv target Op Mh Fr Eh _ _(Range h H)Run Watch Path _).
- change(Yad(Yl h)ev);rewrite H;exact Buf.
- change(Y8(Yl h));rewrite H;exact Arena.
- intros next;exact(YgfI op h next u ev rec target Op(proj1 Mh)Fr Gap Sender). }
intro t.
exact(Yge4(dec_clock x)pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (Ysy x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))
(proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbe1.

Module Qbe2.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qbd2 Qbco QbVu Q5h QPG QY QT Qb3 Qap QbY QaF QQ QbP QjZ Qai Qj4 QdG QJ QaV Qac Qag Qaa QN QdF QG Qkl Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma Yggr(pre en mid:S)ev rec tail root stack:
mapped en ->Y8 en ->Yy en=Yy pre ->
YH ev ->w2n rec+104<=w2n ev ->Yay pre ev rec ->
YaK pre ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YoD pre ev rec ->YgNV en ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
YgeC false en mid ev rec tail root stack.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(Yer pre en ev rec Data Stack)as St.
assert(L:YoD en ev rec).
{ unfold YoD,Yj;rewrite(f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yip pre en ev rec _(f_equal fst Data) (proj2(proj2 Chain))))). }
exact(YgeD false en mid ev rec tail root stack C Nest M Arena Fr Sep St L
(Ygdb false en mid ev rec(proj1 M)Arena Fr Sep St L Logic.I Gen)Rows).
Qed.

Lemma Yggs input ctxt s0 k lower(entry en:S)cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
lower<=clock(snd(evaluate(Yh guestFn_frame_start,entry))) ->
YF entry child ->YH child ->Yj entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->YgeB false entry child cr msg ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
forall a,w2n cr<=w2n a ->Ywz en a.
Proof.
intros D start U P At Time Ev Fr Ptr Lo(Rows&Order&_)R F a High.
destruct(evaluate(prologue,en))as[r last]eqn:Body.
pose proof(YaO _ _ _ _ R)as End;rewrite Body in End;cbn[snd]in End.
refine(Yg0Q input ctxt s0 k lower en r last child msg D U P
(Yn _ _ _ _ _ _ At R)Body ltac:(lia)_ Fr _ _ a ltac:(lia)_).
- change(YF(Yl en)child);now rewrite F.
- change(Yj(Yl en)child 112=panSem.Word msg);now rewrite F.
- destruct Rows as(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&
Tables&Journal&From&To&A&B).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split.
+exact(Yel entry en _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)F)
(f_equal memaddrs F)(f_equal be F)Tables).
+unfold Yj;rewrite(f_equal globals F:globals en=globals entry),(f_equal memory F:memory en=memory entry);auto.
- rewrite(f_equal globals F:globals en=globals entry).
destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
End Qbe2.

Module Qbe3.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAO QbAT Qjt Qj4 QdG QG Qaf QJ Qa2 QGR QaT QkT Qah Qaa Qm6 QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import QbAr QbAR QX7 QaF QZ QcR Qvq QdW QpQ Qsx QjU Qe8 Qah.
Import lemmas.

Theorem Yggt input ctxt s0 k p q x args b ls rt ev floor addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=Yi ->reached QG.entry_call start prologue p ->YF p ev ->
YH ev ->scratchStart<=w2n floor ->scratchStart<=w2n addr ->(w2n addr<=w2n floor \/w2n ev<=w2n addr) ->
(forall site caller actual,reached prologue p site caller ->YN site(strlit "emit_transfer_log")actual ->
YgM caller ev floor) ->
reached prologue p q x ->YN q(strlit "emit_transfer_log")args ->
entry_call x(strlit "emit_transfer_log")args b ls rt ->Yn6 addr x b ls.
Proof.
intros D start C Root Ev Fr Low Scratch Above Live At Here Enter.
pose proof(YP _ _ C _ _ Root)as Cp.
refine(YfDE input ctxt s0 k prologue p q x args b ls rt addr D Root At Here(YP _ _ Cp _ _ At)Enter Scratch _).
intros site u xs bd als art Visit Called Cu Entry r t Run Flow.
destruct(YcF u t _ _ _ _ _ r Cu ProofBatch0084.QpQ.append_quiet Entry Run Flow)as(value& ->).
destruct(YfCm p u site xs Cp Visit Called)as(pr&caller&actual&locs&sh&Before&_&Call&E&Inner).
set(en:=set_locals locs(dec_clock caller))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ Before Call E)as To.
assert(Fresh:YgM en ev floor)by exact(Live pr caller actual Before Call).
destruct(YfFe input ctxt s0 k en u site xs ev floor D C(Yn _ _ _ _ _ _ Root To)Fr Fresh Low Inner Called)
as(l&data&Old&Gap&Span&Field&Data&Count&Cap).
destruct(ProofBatch0084.QpQ.YfTD p u site xs Cp Visit Called)as[expr ->].
pose proof(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)Visit))as Key.
destruct(Ydh u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry ProofBatch0082.QbAr.decl eq_refl eq_refl)as(w& -> &Read&Owner).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as<-.
destruct(Ydh u _ _ _ _ _ _ _ _ 1%nat _ _ Cu Entry ProofBatch0082.QbAr.decl eq_refl eq_refl)as(log&_&_&Log).
apply(YcMl(set_locals als(dec_clock u))t ev log l data(n2w 0)(n2w 4)value Cu Owner Log Field Data Count Cap ltac:(vm_compute;reflexivity)Run addr).
- intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(w2n_lt ev);lia);lia.
- rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst addr;lia.
Qed.

Import Qac QbT QaU Qjt Qa2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6b Q1g QX7 QwJ QdG QjU Qap QZ QG Qaf QJ Qao Qaa Qj4 QaF QN QT QQ Qbw.

 
Theorem paid_prologue_band input ctxt s0 k p z outcome child floor a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YF p child ->YH child ->YgM p child floor ->
scratchStart<=w2n floor ->w2n floor<w2n child ->scratchStart<=w2n a ->
(w2n a<=w2n floor \/w2n child<=w2n a) ->
evaluate(prologue,p) = (outcome,z) ->Yaf outcome ->lower<=clock z ->
(forall site x args b ls rt r y,reached prologue p site x ->
YN site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yaf r ->lower<=clock y ->
forall w, (w=a \/w2n floor<w2n w) ->memory y w=memory x w) ->
(forall site x args b ls rt r y,reached prologue p site x ->
YN site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yaf r ->lower<=clock y ->
memory y a=memory x a) ->
memory z a=memory p a.
Proof.
intros D start Root Active Record Fresh Low Before Scr High Run Flow Clock Move Precompile.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(AtEmitter:forall site x args,reached prologue p site x ->
YN site(strlit "emit_transfer_log")args ->YgM x child floor).
{ intros site x args At Call.
apply(Ytv p x child floor Record Fresh).
intros w Later.
refine(YWB input ctxt s0 k p x site w lower D Root _ _ At
(ex_intro _ args Call)).
- rewrite Run;exact Clock.
- intros. eapply Move;try eassumption;now right. }
apply(YfG6 p z a lower outcome(YP _ _ Code _ _ Root)Run Flow Clock).
intros site f args x b ls rt r y Writer Call At Entry Eval Good Time.
unfold YGb,YbMj in Writer.
cbn[existsb]in Writer.
repeat rewrite orb_true_iff in Writer.
destruct Writer as[W| [W| [W|W]]];try discriminate W;
apply bool_decide_spec in W;subst f.
- exact(Move site x args b ls rt r y At Call Entry Eval Good Time a(or_introl eq_refl)).
- exact(Yggt input ctxt s0 k p site x args b ls rt child floor a D Code Root
Active Record Low Scr High AtEmitter At Call Entry r y Eval Good).
- exact(Precompile site x args b ls rt r y At Call Entry Eval Good Time).
Qed.
End Qbe3.

Module Qbe4.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qbd2 QPp Q5h Qbd0 QbVq Qbck Qbcz QY QT Qd9 Qqx Qh7 QZ Qap QbY QaF Qaj QaO QbI QbEO QQ Qab Qj3 QJ Qac Qaa QN QG QbFC QlL Qi8 Qkl QIg Qa6 Qbe2 Qbe3 Qjt QbX QbF Qai QdG Qj4 QbBD Qat QkT QU Qah Qce Qci QgI QbBK Qns Qaf Qao QaU QbT Qbd3 Qbw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Yggu input ctxt s0 k lower(s t:S)child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YD QG.entry_call(set_clock k s0)lower ->
YC QG.entry_call(set_clock k s0)lower ->
lower<=clock t ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->
YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj s child 112=panSem.Word msg ->YgeB false s child cr msg ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
(forall a,YNB child cr a ->memory t a=memory s a) /\
(forall i,i=72 \/i=80 ->Yj t cr i=Yj s cr i) /\
Yj t child 112=Yj s child 112.
Proof.
intros D U P Time R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(YeE input ctxt s0 k _ _ s(strlit "evm_empty")D R(or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Protect:forall a,w2n cr<=w2n a ->(w2n a<=w2n cr+103 \/w2n child<=w2n a) ->
YfI1 child a ->
forall en z r,reached(Yh guestFn_frame_start)s prologue en ->
Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->
memory z a=memory en a).
{ intros a Low Band Obs en z r Rp Frame Body Flow.
pose proof(Ya6 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=Yn _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yi)by exact(YP _ _(proj1 M)_ _ Rp).
assert(Even:YF en child)by(change(YF(Yl en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yq by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z r child(cr+n2w 103)%w a lower D
Site Even Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)Body Flow ltac:(lia)_ _).
- change(YgM(Yl en)child(cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(Yggs input ctxt s0 k lower s en cr child msg D U P R
ltac:(rewrite Run;exact Time)Ev Fr Ptr Lo Q Rp Frame w
ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YP _ _ Ce _ _ AtY).
assert(Target:b=Yg8)by(rewrite(Qci.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YfIH input ctxt s0 k site y args ls rt child a o v D
(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y1m a Above)Eval Good). }
assert(Watch:forall a,YNB child cr a ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
assert(B:w2n cr<=w2n a/\ (w2n a<=w2n cr+103 \/w2n child<=w2n a)).
{ destruct(proj1 A)as[(i&I& ->)|Hi];[rewrite Yq by lia|];lia. }
refine(Y0e s t child cr a out M Em Ev Cur Fr Gap _
(Protect a(proj1 B)(proj2 B)(or_introl(or_introl(Y9V child cr a Gap(proj1 A)))))Run).
split;[|exact(proj2 A)];intros i I.
apply YTL;[exact(Y9V child cr a Gap(proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(Yfbe s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(Y0e s t child cr(cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply(f_equal(@w2n 64))in Eq;cbn in I;rewrite !Yq in Eq by lia;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+apply Protect;[rewrite Yq by lia;lia|rewrite Yq by lia;lia|].
left;left;left;rewrite Yq by lia;lia.
- refine(proj2(Y0e s t child cr(child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+apply Protect;[rewrite Yq by lia;lia|rewrite Yq by lia;lia|].
right;exists 112;auto. }
refine(proj1(Watch(cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
Qed.

Theorem Yggv input ctxt s0 k lower(s t:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YD QG.entry_call(set_clock k s0)lower ->
YC QG.entry_call(set_clock k s0)lower ->
lower<=clock t ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
reached QG.entry_call(set_clock k s0)Ybn s ->
YH ev ->w2n rec+104<=w2n ev ->YoD s ev rec ->
YgeC false s t ev rec tail root stack ->YgeH s t ev rec tail.
Proof.
intros D U P Time Gen R Fr0 Sep Log(entry&final&child&cr&msg&out&At&Run&End&Ev&Cur&
Fr&Lo&Gap&Above&Size&Ptr&Q&Args&_&_&_&_&Tag&Chain&Nest&Up&Output&_).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Gen Run)as Tf.
destruct(Yggu input ctxt s0 k lower entry final child cr msg out D U P ltac:(lia)
(Yn _ _ _ _ _ _ R At)Ev Cur Fr Lo Gap Ptr Q Run)as(E&C&Keep&Extra&Msg).
pose proof(f_equal fst End:memory t=memory final)as Mem.
pose proof(f_equal snd End:globals t=globals final)as G.
assert(Same:forall a,YNB child cr a ->memory t a=memory entry a)by(intros a A;rewrite Mem;exact(Keep a A)).
assert(High:forall a,w2n child+280<=w2n a ->memory t a=memory entry a).
{ intros a H;apply Same;split;[now right|].
intro Eq;subst a;rewrite Yq in H by(pose proof(w2n_lt child);lia);lia. }
exists child,cr,msg.
split.
- split;[now rewrite G|split;[now rewrite G|]].
exact(Ypy entry t child cr _ _(proj2(proj2 Chain)) (proj1(YpO _ _ _ _ _ Nest))Same).
- split.
+refine(eq_trans(Same(cr+n2w 16)%w _)Tag).
split;[left;exists 16;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+split.
*refine(Yge2 s entry t ev rec Up _).
apply(YgdT entry t ev rec rec Fr0 Sep(N.le_refl _) (YRW _ _ _ _ Up Log)).
intros a H _;apply High;lia.
*split;[unfold Yj;rewrite Mem;exact(eq_trans Msg Ptr)|].
split.
2:{ refine(conj Above(conj Size _));intro Fits.
refine(holds_local _ _ _ _(Output Fits)).
intros a[(i&I& ->)|(i&I& ->)].
- apply High;pose proof(w2n_lt ev);destruct Fr0 as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- destruct I as[<-|I].
+apply Same;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+rewrite Mem;apply Extra;cbn in I;lia. }
intros a b A B;unfold Yj;rewrite !High by(rewrite Yq by(pose proof(w2n_lt rec);lia);lia).
exact(Args a b A B).
Qed.
End Qbe4.

Module Qbe5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbVu QbVw QbVv QbbH Qbb7 Q7r Qbe0 Qbe1 QbbG Qbdz Qbcz QxQ QT Qbr QaF Qf5 QaN QQ Qbm Qab QJ Qac Qag Qaa QN Qkl Q5h Qbe4 Qbe2 Qbd3 Qbd2 Qai Qav QaX QG QaV QbY QY Qb3 QbdW Qbd0.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Definition Yggw bs tx msg fence first y op(h t:S)r:Prop:=
let body:=Yh(Yaz op)in
remaining_launch bs tx msg fence first y op h t r/\
((op=241 \/op=242) ->
exists pre u target ev en mid value,
evaluate(before_mark YbX body,h)=(None,pre) /\
caller_path YbX target u body h/\Yy pre=Yy u/\
YgZB bs tx msg fence first u/\r=Some(panSem.Return value) /\
reached body h Ybn en/\YF en ev/\Yy en=Yy u/\
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl t=Yl mid/\Yl y=Yl mid/\
YEh u en/\(YgfP u ev ->Y94 en ev) /\YgNV en/\
(exists rec tail root stack,YaK pre ev rec tail/\
YgeC false en mid ev rec tail root stack/\YgeH en mid ev rec tail) /\
~Yge3 pre mid bs tx msg fence first).

Lemma Yggx input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YV s ->
lower<=clock(snd(evaluate(YV,s))) ->
(forall en,reached YV s Ybn en ->Y8 en) ->
mapped s ->Yggp bs pl rows n bo arr tx log buf address msg fence first lo s ->
YxZ s y(Yggn bs tx msg fence first y) ->
YxZ s y(Yggw bs tx msg fence first y).
Proof.
intros D start U P Iter Time Arenas M Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Rest&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Rest _)End))))))))).
intro Op.
destruct(Gap Op)as[(ex&Early&Bad)|(pre&Exec&Cases)].
{ destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Early eq_refl)
as(ev&rec&_&_&_&_&_&_&_&Now&_);exact(False_rect _(Bad Now)). }
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)
as(ev&rec&Fr&Sep&Old&Stack&_&_&_&Now& (Input&_) &Log& (tail&root&stack&Chain&Nest&_) &_&Recover).
destruct Cases as[NotReady|(u&target&e&Origin&Data&Ready&en&mid&value&
Ret&Reach&Act&Eq&Gen&Out&Addresses&Output)].
{ exfalso;apply NotReady;split;[exact Now|exists ev,rec;auto]. }
assert(Y:Yl y=Yl mid).
{ destruct End as[(v&_&F)|(ex&z&v&Err&_)];[exact(eq_trans F Out)|congruence]. }
exists pre,u,target,e,en,mid,value.
refine(conj Exec(conj Origin(conj Data(conj Ready(conj Ret(conj Reach(conj Act(conj Eq
(conj Gen(conj Out(conj Y(conj Addresses(conj Output _))))))))))))).
assert(Rows:YgNV en).
{ refine(YgNa _ _ _ _ _ _ Exec Reach Data(eq_trans Eq(eq_sym Data))Addresses _).
refine(YgNd h pre u ev(Yaz(w2n b))target _(path_mapped _ _ _ _ M
(Yn _ _ _ _ _ _ Site Path))Fr _ Origin Input).
+destruct Op as[->| ->];[now left|now right].
+change(YF(Yl h)ev);rewrite E;exact(proj1(proj1 Old)). }
split;[exact Rows|split].
- assert(Same:Yy en=Yy pre)by exact(eq_trans Eq(eq_sym Data)).
assert(A:YF en ev).
{ unfold YF;rewrite(f_equal snd Same:globals en=globals pre);exact(proj1(proj1 Stack)). }
unfold YF in Act,A;rewrite A in Act;injection Act as<-.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Reach))as R.
pose proof(Yggr pre en mid ev rec tail root stack(path_mapped _ _ _ _ M R) (Arenas en R)
Same Fr Sep Stack Chain Nest Log Rows Gen)as Opened.
exists rec,tail,root,stack;refine(conj Chain(conj Opened _)).
pose proof(YaO _ _ _ _ R)as Bound;rewrite Gen in Bound;cbn[snd]in Bound.
refine(Yggv input ctxt s0 k lower en mid ev rec tail root stack D U P ltac:(lia)
Gen(Yn _ _ _ _ _ _ Iter R)Fr Sep _ Opened).
unfold YoD,Yj;rewrite(f_equal fst Same:memory en=memory pre);exact Log.
- intro Sw;apply(proj1(proj2(proj2 Rest))).
exact(YgYk bs tx msg fence first mid t Out(Recover mid Sw)).
Qed.
End Qbe5.

Module Qbe6.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qmw Qbd3 Qbd2 Qbb7 Qbd0 QbVz QbbC Qbd4 QH6 Qb6 Qbck Qbcz Qtz QY Qxk QZ Qap QbY QQ Qab Qag QoA QmS QN QkG Qad QFa QbVu QQ6 QaF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Yggy(pre en t:S)ev rec tail bs pl rows n bo arr tx log buf msg fence first:
Yy pre=Yy en ->YaK pre ev rec tail ->
YjZ bs pl rows n bo arr tx log buf msg fence first pre ->YgNV en ->
YgeH en t ev rec tail ->Y94 en ev ->
Ym1 pre t bs tx msg fence first ->Yge3 pre t bs tx msg fence first.
Proof.
intros Data Chain Tables
(bs' &pl' &rows' &n' &bo' &arr' &tx' &log' &builder&anchor&fence' &first' &
sender&recipient&Index&Journal&From&To&_&Key)
(child&cr&cm&Now&Tag&Up&Slot&Args&Low&High&Out)
Fits(Pres&Msg&Marks).
destruct(proj1(proj1(proj1 Tables)))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
destruct(proj1 Index)as(hp' &old' &fresh' &warm' &_&_&_&_&_&_&_&_&Other&_).
rewrite(f_equal snd Data:globals pre=globals en),Other in Bs;injection Bs as ->.
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj(Out Fits)(conj _ _)))))))).
- unfold YAt,Ypg,record_words,Yj.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,recipient;refine(conj Slot(conj(proj2(Args sender recipient From To))(conj Key(or_intror _)))).
rewrite Yq by(pose proof(w2n_lt rec);lia);lia.
- rewrite Tag;discriminate.
Qed.
End Qbe6.

Module Qbe7.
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
Import alignment.
Import SourceSemantics Parameters.
Import QFa QbVu QPp QeE QY QT Qah QZ Qu4 Qa9 Qm5 QQ QJ Qag QoA QmS QN QdF Qkl Qad Qbp QaW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



 
Lemma Yggz(pre en entry:S)cm bs pl rows n bo arr tx log builder msg fence first:
mapped en ->Yy en=Yy pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached Ybn en(Yh guestFn_frame_start)entry ->
(forall key,List.In key Yx5 ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->YgNV en ->
Ybu pre bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
Ym1 pre entry bs tx msg fence first/\
Ybu entry bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\
exists sender recipient,Yj entry cm 16=panSem.Word sender/\Yj entry cm 32=panSem.Word recipient/\
YcL bs sender/\YcL bs recipient.
Proof.
intros M E D B Reach Keys Low Args
(bs' &pl' &rows' &n' &bo' &arr' &tx' &log' &builder' &anchor&fence' &first' &
sender&recipient&Index&_&From&To&A&C)
(R&Ix&Fld&Links)J.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_&_&_&Size&High&Bs&_).
destruct(proj1 Index)as(hp' &old' &fresh' &warm' &_&_&_&_&_&_&_&_&Other&_).
rewrite<-(f_equal snd E:globals en=globals pre),Other in Bs;injection Bs as ->.
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yx5 ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I;rewrite(Keys _ I);now rewrite(f_equal snd E:globals en=globals pre). }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a).
{ intros a H;rewrite(Low a ltac:(lia));now rewrite(f_equal fst E:memory en=memory pre). }
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold Yo;rewrite(K _(or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(Yr0 pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(YiS pre entry _ _ _ _ _ _ Rt D B K L)|split].
+intros i I;apply L;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Tables as(_&_&_&Post);split;apply Post;cbn[QaW.tx_rows List.In];tauto.
- split;[exact Tables|split].
+assert(Q:keeps_key(strlit "journal")Ydj Ybn=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 M)Q Reach)),
(f_equal snd E:globals en=globals pre);exact J.
+destruct(Args sender recipient From To)as(Snd&Rec).
exists sender,recipient;auto.
Qed.
End Qbe7.

Module Qbe8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QEh QeC QFa QbYe QbYT QPG QKq QgZ QeE QY QT Qah Qau QcR QZ Qap Qbh QaT QaF Qaj Qa9 Qm5 QaC QxE Qca Qbk QaU QQ QbT Qa8 Qab Qai Qbn Qc8 QdW QdG QzM Qaf Qao Qs5 QJ Qaa QN Qaq QdF QG Qaz Qby QaW.
Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.

 
Theorem Ygh0 input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
YcL bs sender ->YcL bs recipient ->
forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Ybu t bs pl rows n bo arr tx log builder anchor fence first/\
Ym1 en t bs tx anchor fence first.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good QeC.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCd input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YHN input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAH start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlF;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yak _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite(proj2(Yak _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPG.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y7U en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Ycf en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcF s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
destruct(YgUW input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(Tables&Cov).
split;[exact Tables|].
split.
- intros owns R.
pose proof(YuP en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
exact(proj1(proj2(YDp en m t block tx anchor fence first Pre Cov)owns R)).
- split.
+intros i I.
assert(Cell:YB anchor 176(anchor+n2w i)%w).
{ unfold YB;rewrite Yq by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia. }
unfold Yj;rewrite<-(f_equal fst Same:memory m=memory en).
exact(proj2(YgU9 input ctxt s0 k m t v lower _ block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)Cell)).
+destruct Tables as(_&_&_&Fields).
split;apply Fields;cbn[QaW.tx_rows List.In];tauto.
Qed.
End Qbe8.

Module QI0.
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
Import alignment.
Import SourceSemantics Parameters.
Import QFa QbVu QPp QeE QY QT Qah QZ Qu4 Qa9 Qm5 QQ QJ Qag QoA QmS QN QdF Qkl Qad Qbp QaW Qab Qaj Qar Qbe7 Qbe8 Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbh QaF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).

Definition Yxm(x:S):Prop:=Tables x/\Heap x.

Lemma YOD(x y:S):
Yl y=Yl x ->Yxm x ->Yxm y.
Proof.
intros E(Tx&R&K&Links).
pose proof(Yel x y _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)E)(f_equal memaddrs E)(f_equal be E)Tx)as Ty.
split;[exact Ty|split].
- intros owns Init;exact(Ya1 x y _ _ _ _ _ E owns(R owns Init)).
- split.
+intros i I;unfold Yj;rewrite(f_equal memory E:memory y=memory x);exact(K i I).
+destruct Ty as(_&_&_&Fields);split;apply Fields;cbn[QaW.tx_rows List.In];tauto.
Qed.

Lemma Ygh1 input ctxt s0 k lower(en entry p:S)child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn en ->
Yy en=Yy pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached Ybn en(Yh guestFn_frame_start)entry ->
(forall key,List.In key Yx5 ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->YgNV en ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YF entry child ->YH child ->Yj entry child 112=panSem.Word cm ->
reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
Yxm p/\
forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Yxm t.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Yggz pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)
as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YOD entry p E(conj Te H))as Seed.
split;[exact Seed|].
destruct Seed as(Tp&R&K&Links).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
destruct(Ygh0 input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)A C site s args body ls rt
Reach Here Enter outcome t Run Good)as(Tt&Rt&Kt&Lt).
split;[exact Tt|split;[intros owns Init;exact(Rt owns(R owns Init))|]].
split;[intros i I;exact(eq_trans(Kt i I)(K i I))|exact Lt].
Qed.
End Prologue.
End QI0.

Module Qbe9.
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
Import alignment.
Import SourceSemantics Parameters.
Import QFa QbVu QPp QeE QY QT Qah Qu4 Qa9 Qm5 QQ QJ Qag QoA QmS QN QdF Qkl Qad QaW Qab Qaj Qar Qbe7 Qbe8 Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbh QaF QI0 QbWR QbWT Qjt Qa3 QwZ Qy0 Qbp QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).

Lemma Ygh2(x y:S)hp stop:
Ready x ->table_heap_frame x y hp stop ->Ready y.
Proof.
intros((R&Ix&Fld&Links) &Own&K&_)Frame.
pose proof(Yr0 x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop R Ix Fld Links Frame)as Ty.
split;[exact Ty|split].
- intros owns Init;exact(Yti x y _ _ _ _ _ _ _ _(Own owns Init)Frame).
- split.
+intros i I;rewrite<-(K i I).
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&Size&High&_).
destruct Frame as[H _ _ _ _ _ _ _ W].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
apply W;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Ty as(_&_&_&Fields);split;apply Fields;cbn[QaW.tx_rows List.In];tauto.
Qed.

Lemma Ygh3 input ctxt s0 k(x y:S)child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YH child ->YF x child ->scratchStart<=w2n floor ->YgM x child floor ->
Ready x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOV x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Ygh2 x y hp top Init _).
constructor;first[assumption|idtac].
- exact(YbG _ _(Ybx(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbG _ _(Ybx(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a Low.
refine(YYS input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
End Prologue.
End Qbe9.

Module QbeA.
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
Import alignment.
Import SourceSemantics Parameters.
Import QFa QbVu QPp QeE QY QT Qah Qu4 Qa9 Qm5 QQ QJ Qag QoA QmS QN QdF Qkl Qad QaW Qab Qaj Qar Qbe7 Qbe8 Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbh QaF QI0 QbWR QbWT Qjt Qa3 QwZ Qy0 Qbp QZ Qd3 Qf4 QlL Qgy QbAB Qxi Qbe9 QbI QeZ Qce QcZ Q1l QIs Qaf QbF Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).


Lemma Ygh4(x y:S)ev rec:
Ready x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YdA8 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,YeC ev rec a ->memory y a=memory x a) ->Ready y.
Proof.
intros R Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
refine(Ygh2 pre bs pl rows n bo arr tx log builder msg fence first x y hp hp R _).
constructor;first[assumption|idtac].
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Lim).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yz)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Ygh5(s t:S)ev rec ret:
mapped s ->Ybh s ->YF s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Ready z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ready t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YS2 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Ready before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YOD pre bs pl rows n bo arr tx log builder msg fence first z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yhs handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhL z(strlit "evm_empty")).
refine(Ytf _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKF st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(YOD pre bs pl rows n bo arr tx log builder msg fence first u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(Ygh4 st u ev rec(YOD pre bs pl rows n bo arr tx log builder msg fence first z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(YOD pre bs pl rows n bo arr tx log builder msg fence first last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJD _ _ _ _ R Tail)as(G&W).
refine(Ygh4 before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End QbeA.

Module QbeB.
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
Import alignment.
Import SourceSemantics Parameters.
Import QFa QbVu QPp QeE QY QT Qah Qu4 Qa9 Qm5 QQ QJ Qag QoA QmS QN QdF Qkl Qad QaW Qab Qaj Qar Qbe7 Qbe8 Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbh QaF QI0 QbWR QbWT Qjt Qa3 QwZ Qy0 Qbp QZ Qbe9 Qe2 QwJ Q48 Qj4 QX7 QkT QjU Qaf QcR QdW Qe8 Qci Qbw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Lemma Ygh6:Yef YGb prologue=true.
Proof. vm_compute;reflexivity. Qed.

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).


Lemma Ygh7(x y:S):
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Ready x ->Ready y.
Proof.
intros E D B Init.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
assert(G:globals y=globals x)by exact(f_equal snd E).
refine(Ygh2 pre bs pl rows n bo arr tx log builder msg fence first x y hp hp Init _).
constructor;first[assumption|unfold Yo;rewrite G;exact Ptr|exact(conj(N.le_refl _)Lim)|now rewrite G|intros;now rewrite(f_equal fst E:memory y=memory x)].
Qed.

Lemma Ygh8 input ctxt s0 k(p z:S)child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YF p child ->YH child ->scratchStart<=w2n floor ->YgM p child floor ->
(forall w,w2n floor<w2n w ->Ywz p w) ->
Ready p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Ready t) ->
(forall site args,YN site(strlit "run_precompile")args ->
YcE prologue p Ready site(strlit "run_precompile")args) ->
Ready z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygh6 as Check.
refine(Yup prologue p Ready Ygh7 YGb _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y3g f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgM x child floor).
{ apply(Ytv p x child floor Fr Fresh).
intros w Later.
refine(YWB input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcF x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(Ygh3 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F
(YOD pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl Prev)Body).
Qed.
End Prologue.
End QbeB.

Module QbeC.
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
Import alignment.
Import SourceSemantics Parameters.
Import QFa QbVu QPp QeE QY QT Qah Qu4 Qa9 Qm5 QQ QJ Qag QoA QmS QN QdF Qkl Qad QaW Qab Qaj Qar Qbe7 Qbe8 Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbh QaF QI0 QbWR QbWT Qjt Qa3 QwZ Qy0 Qbp QZ Qae Qbd QakJ Qd5 Qme QaQ QlF Qee Qbt Qaq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).


Lemma Ygh9(x y:S)hp stop:
Ready x ->Yo x hp ->Yo y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->
FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") ->
memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->Ready y.
Proof.
intros(((h&old&fresh&warm&L) &Ix&Fld&Links) &Own&K&_)
H P Al Span BG TG D B Keep.
pose proof L as(Ptr&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(C:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory y a=memory x a).
{ intros a A;exact(Keep a(YHS x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)
(Ys0 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)). }
assert(Cold:forall a,Yh9 bs tx msg(old++fresh)a ->memory y a=memory x a).
{ intros a A;apply C;exact(YdgF bs tx msg old fresh warm a A). }
pose proof(YdgD x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm)as Field.
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
assert(Post:forall spec,List.In spec tx_rows ->YfW y tx spec).
{ intros spec I.
destruct(Links spec I)as(q&row&Q&Slot&Row).
unfold Yo in Q;rewrite H in Q;injection Q as<-.
destruct(Ybl x tx _ _ spec Tx I)as(_&item&_&_& ((Dom&_) &_)).
destruct(Field false spec row L I(Fit spec I)(conj Dom Slot)Row(proj1 Span)D B Cold)as((_&Slt) &R).
exists stop,row;auto. }
split.
- split.
+exists stop,old,fresh,warm;exact(YqN x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B C).
+split.
*destruct Ix as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Field false(Build_record_table 8 20 24 32)a L(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra(proj1 Span)D B Cold)as(As&Ar).
destruct(Field true _ b L Bin ltac:(change(72+8<=80);lia)Sb Rb(proj1 Span)D B Cold)as(Bs&Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))].
*split;[|exact Post].
apply(YhD x y tx Fld);intros spec I;pose proof(Fit spec I).
apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split.
+intros owns R;exact(YZl x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B C owns(Own owns R)).
+split;[|split;apply Post;cbn[tx_rows List.In];tauto].
intros i I;rewrite<-(K i I);apply Keep;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.
End Prologue.
End QbeC.

Module QbeD.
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
Import alignment.
Import SourceSemantics Parameters.
Import QT QN Qk4 Qbn Qkl Qav QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdH Qb8 QFS QcA Qbz QZ Qac QoU QkG Qaa Qag Qab QQ Qaj QbFI Qcg QdX QaI Qj3.

Import QbFJ Q8m QaO QgI Qos Qvq QaU Qao QgC QIy QaS Qaf Qad Qci.


Import QbFN Qan QiA QIo QbFR QJr.
Local Opaque evaluate.
Import QqO Qah QbFS.

Import QbFW Qbk Qa9 Qnd QaT QbFX QbFb QYD QbX QbFe QbFf Qbu QzL QzV QbFk QbFl QbFm QbFr QbFu QbFs Qrs QbFv QbFy QI6 QbG5 QbG4 QbB4 QbGC QFd QbGE QbGD QbFY QbG8 QbGF.

Import QbGG QeC QdG Qs5.

 
Theorem YghA input ctxt s0 k s head child bs hp a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start prologue s ->
reached prologue s Yg8 head ->
YF head child ->YH child ->
FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) ->
Yo head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->
evaluate(Yg8,head)=(r,t) ->Yaf r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Name Ptr High Above Bound Run Flow.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbFX.quiet_after_init as(_&_&_&_&K).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Init).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init QeC.prologue_requires_initialization Site)as(q&st&Q&InitAt&Path).
pose proof(Yc5 Yd3 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YfcL input ctxt s0 k st D InitAt)as(base&Bs&Front&Rooms).
pose proof(YP _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs
(proj2 block_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as<-.
assert(HeadRooms:YGJ head(w2n a)).
{ refine(Yfc8 _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YP _ _ C _ _ Root)as Code.
refine(YfGB head t r(YiB a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(Yfbq head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qci.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qci.bodyof name=QgC.bodyof name)by(unfold Qci.bodyof,QgC.bodyof;reflexivity).
rewrite Alias in Enter|- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,
reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->
exists hp',Yo z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(YeQn handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YGJ handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(Yn _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YLI p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeQk input ctxt s0 k p head D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:QgC.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfbv head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yg8)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(YeTk input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(Yfc9 head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YDO head h x pad)by exact RG.
assert(B:QgC.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfc6 head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:YeW(QgC.bodyof b2R)handler a).
{ refine(Yfch head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgR _ handler _ Code Full(QgC.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfco name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
destruct(YeQv input ctxt s0 k st _ head D InitAt ToHead)as(ws&digitBase&Ws&Bs' &Fit).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs
(proj2 block_pointer_after_init)ToHead))in Bs'.
rewrite Bs in Bs';injection Bs' as<-.
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,
reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->
exists ptr,Yo z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0085.QbGG.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(Yfd1 Yfd5 kzg_in head actual als art child a(proj1 kzg_check)Yfd6 M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfdP head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YgR _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfdb head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeQp input ctxt s0 k p head D Caller Mark)as(_&Layout).
exact(Yfdn head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(Yfe5 head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfH0 input ctxt s0 k p head D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head)
(call_child p head _ actual _ als art Called Enter))VisitZ).
- destruct(YfeW input ctxt s0 k st D InitAt)as(headerBase&Bs' &hdr&Header&Limit).
rewrite Bs in Bs';injection Bs' as<-.
assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yak _ _(YGn _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YfeQ head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YkG;lia. }
assert(Full:YeW(QgC.bodyof name)handler a).
{ refine(Yfcm head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgR _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End QbeD.

Module QbeE.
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
Import alignment.
Import SourceSemantics Parameters.
Import QFa QbVu QPp QeE QY QT Qah Qu4 Qa9 Qm5 QQ QJ Qag QoA QmS QN QdF Qkl Qad QaW Qab Qaj Qar Qbe7 Qbe8 Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbh QaF QI0 QbWR QbWT Qjt Qa3 QwZ Qy0 Qbp QZ Qbe9 Qe2 QwJ Q48 Qj4 QX7 QkT QjU Qaf QcR QdW Qe8 Qci Qbw QbeC QbeD QRx QgI Qcv Qcs Qau QfQ Qc8 Qvp Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).



Lemma YghB input ctxt s0 k(p:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->
sourceBase<=w2n bs ->
forall site args,YN site(strlit "run_precompile")args ->
YcE prologue p Ready site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yg8)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(YXT x y(strlit "run_precompile")args Yg8 ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:Ygd en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yae _ _ _ D)as Base.
assert(Pure:YhI Yg8=true)by(vm_compute;reflexivity).
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)
(Yg8,en)Hit Pure _ _ Run(YY1 r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Ygh9 pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init Ptr End Align Span _ _ Dom Byte _).
- exact(Yap _ _(proj1 block_pointer_after_init)(Yg8,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yap _ _(proj1 message_transaction_pointer)(Yg8,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Above Below.
exact(YghA input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim Above Below Run Flow).
Qed.
End Prologue.
End QbeE.

Module QbeF.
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
Import alignment.
Import SourceSemantics Parameters.
Import QFa QbVu QPp QeE QY QT Qah Qu4 Qa9 Qm5 QQ QJ Qag QoA QmS QN QdF Qkl Qad QaW Qab Qaj Qar Qbe7 Qbe8 Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbh QaF QI0 QbWR QbWT Qjt Qa3 QwZ Qy0 Qbp QZ Qd3 Qf4 QlL Qgy QbAB Qxi Qbe9 QbI QeZ Qce QcZ Q1l QIs Qaf QbF Qae QbeA QbeB QbeE Qbd2 Qbe2 QaV QjU Qbw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).


Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).



Lemma YghC input ctxt s0 k lower(en t:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn en ->
Yy en=Yy pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybn,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YgNV en ->YgeC false en t ev rec tail root stack ->
memaddrs t=memaddrs en ->be t=be en ->Ready t.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&
_&_&Ptr&Mode&Args&_&_&_&_&_&_&_&_&_&Keys&Older)Dt Bt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
apply(Ygh7 pre bs pl rows n bo arr tx log builder msg fence first final t End
(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(Ygh5 pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(Ygh1 pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(Ygh8 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move
(YghB pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(YgM(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Yggs input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End Prologue.
End QbeF.

Module QbeG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbVu QbVw QbVv QbbH Qbb7 Q7r Qbe0 Qbe1 QbbG Qbdz Qbcz QxQ QT Qbr QaF Qf5 QaN QQ Qbm Qab QJ Qac Qag Qaa QN Qkl Q5h Qbe4 Qbe2 Qbd3 Qbd2 Qai Qav QaX QG QaV QbY QY Qb3 Qbe5 Qbe6 QFa Qbd0 QQ6 Qad QbdW QbeF Qar Qaj Qao Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Definition YghD bs tx msg fence first y op(h t:S)r:Prop:=
(op=240 \/op=245) /\YgZI bs tx msg fence first y op h t r.

Lemma YghE input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YV s ->
lower<=clock(snd(evaluate(YV,s))) ->
Yggp bs pl rows n bo arr tx log buf address msg fence first lo s ->
YxZ s y(Yggw bs tx msg fence first y) ->
YxZ s y(YghD bs tx msg fence first y).
Proof.
intros D start U P Iter Time Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Rest&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj _(proj2 Rest))End))))))))).
destruct(proj1 Rest)as[Create|[Create|Op]];[now left|now right|exfalso].
destruct(Gap Op)as(pre&u&target&ev&en&mid&value&Exec&Origin&Data&Ready&
Ret&Reach&Act&Eq&Gen&Out&Y&Addresses&Output&Rows&Switch&Bad).
destruct Switch as(rec&tail&root&stack&Chain&Entry&Active).
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)
as(e&c&_&_&_&Stack&_&_&_&_& (_&Indexed&Journal&Low) &_&
(l&a&j&_&_&hp&_&_&_&_&Tables) &Bound&_).
assert(Same:e=ev).
{ assert(A:YF pre e)by exact(proj1(proj1 Stack)).
unfold YF in A;rewrite(proj1 Chain)in A;now injection A. }
subst e;rewrite Ret in Run.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Reach))as R.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre).
{ rewrite Dp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Site Path)))as Mh.
now rewrite(proj2(path_mapped _ _ _ _ Mh Reach)),(proj2 Mh). }
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(proj2(YghC pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
input ctxt s0 k lower en mid ev rec tail root stack D U P(Yn _ _ _ _ _ _ Iter R)
(eq_trans Eq(eq_sym Data))De Be(N.le_trans _ _ _ Time(YaO _ _ _ _ R))Low Indexed Journal
Rows Entry Dt Bt))as Heap.
apply Bad.
exact(Yggy pre en mid ev rec tail bs pl rows n bo arr tx log buf msg fence first
(eq_trans Data(eq_sym Eq))Chain Tables Rows Active(Output(Bound target u t value Origin Run))Heap).
Qed.
End QbeG.

Module QbeH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbVu QbVw QbVv QbbH Qbb7 Q7r Qbe0 Qbe1 QbbG Qbdz Qbcz QxQ QT Qbr QaF Qf5 QaN QQ Qbm Qab QJ Qac Qag Qaa QN Qkl Q5h Qbe4 Qbe2 Qbd3 Qbd2 Qai Qav QaX QG QaV QbY QY Qb3 Qbe5 Qbe6 QFa Qbd0 QQ6 Qad QbdW QbeF Qar Qaj Qao Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.




Import QbeG QZ1.

Definition YghF bs tx msg fence first op(h t:S)r:Prop:=
YB1 bs tx msg fence first h/\~YB1 bs tx msg fence first t/\
((op=240/\creation_trace h t false r) \/ (op=245/\creation_trace h t true r)).

Lemma YghG(s y:S)bs tx msg fence first:
mapped s ->YxZ s y(YghD bs tx msg fence first y) ->
YxZ s y(YghF bs tx msg fence first).
Proof.
intros M(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Op&Good&Bad&_) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
refine(conj Good(conj Bad _)).
destruct Op as[Op|Op];rewrite Op in Run.
- left;exact(conj Op(YQb h t false r Mh Flow Run)).
- right;exact(conj Op(YQb h t true r Mh Flow Run)).
Qed.
End QbeH.

Module QbeI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbVu QbVw QbVv QbbH Qbb7 Q7r Qbe0 Qbe1 QbbG Qbdz Qbcz QxQ QT Qbr QaF Qf5 QaN QQ Qbm Qab QJ Qac Qag Qaa QN Qkl Q5h Qbe4 Qbe2 Qbd3 Qbd2 Qai Qav QaX QG QaV QbY QY Qb3 Qbe5 Qbe6 QFa Qbd0 QQ6 Qad QbdW QbeF Qar Qaj Qao Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.




Import QbeG QZ1.

Import Qbdi QbeH QJj QXU Qb4 Qke QbEW QaN QaJ QaX.

Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Definition YghH(s h t:S)second r:Prop:=
exists pre u ls rt mid,
evaluate(creation_prefix second,h)=(None,pre) /\Yy pre=Yy u/\
caller_path Yjh(YCs second)u(creation_body second)h/\
QJ.entry_call u(strlit "generic_create")(creation_args second)YbB ls rt/\
reached(creation_body second)h YbB(set_locals ls(dec_clock u)) /\
Y0L u(set_locals ls(dec_clock u))mid t r/\
Ygfq bs pl rows n bo arr tx log buf address msg fence first lo s h pre second.

Definition YghI(s:S)op(h t:S)r:Prop:=
YB1 bs tx msg fence first h/\~YB1 bs tx msg fence first t/\
((op=240/\YghH s h t false r) \/ (op=245/\YghH s h t true r)).

Lemma YghJ(s y:S):
creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
YxZ s y(YghF bs tx msg fence first) ->
YxZ s y(YghI s).
Proof.
intros Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
assert(Step:forall second,reached YA(Ybm(Ya5 s)pc)(creation_body second)h ->
creation_trace h t second r ->YghH s h t second r).
{ intros second Hit[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Origin&Enter&Root&Outcome)].
- destruct(Setup _ second _ _ _ Site eq_refl Hit E Early eq_refl)as(ev&rec&_&_&_&_&_&_&_&Ok&_).
contradiction.
- exists pre,u,ls,rt,mid.
exact(conj Exec(conj Data(conj Origin(conj Enter(conj Root(conj Outcome
(Setup _ second _ _ _ Site eq_refl Hit E Exec Logic.I))))))). }
destruct Cases as[(Op&Trace)|(Op&Trace)];rewrite Op in Path.
- left;exact(conj Op(Step false Path Trace)).
- right;exact(conj Op(Step true Path Trace)).
Qed.
End Loss.
End QbeI.

Module QbeJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYG QbbM QJj QZ1 Qbdi QbeI QbbH Qbb7 QVs Qke QbF QaF QXU QaN QQ Qbm Qab QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).





Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Ready:=(Ygfq bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YB1 bs tx msg fence first).

Definition YghK(s h t:S)second r:Prop:=
exists pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en/\
caller_path Yjh(YCs second)u(creation_body second)h/\
QJ.entry_call u(strlit "generic_create")(creation_args second)YbB ls rt/\
reached(creation_body second)h YbB en/\Y0L u en mid t r/\
Ready s h pre second/\evaluate(YbB,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ev,YF pre ev ->YgZk en mid ev bs o).

Lemma YghL(s h t:S)second r:
mapped h ->~Launch t ->
YghH bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->
YghK s h t second r.
Proof.
intros M Bad(pre&u&ls&rt&mid&Exec&_&Path&Entry&Site&Out&Setup).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAx _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_&
(tail&root&stack&_&_&hp&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YgYk bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybh en)by(unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbB,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))
as(o&Body&Flow&Throw).
{ destruct(YgZf en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- exfalso;apply Bad;exact(YgYk _ _ _ _ _ en t(eq_trans(Throw ex Fail)Back)Le).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YgZl en mid ev msg bs o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.

Definition YghM(s:S)op(h t:S)r:Prop:=
Launch h/\~Launch t/\
((op=240/\YghK s h t false r) \/ (op=245/\YghK s h t true r)).

Lemma YghN(s y:S):
mapped s ->YxZ s y(YghI bs pl rows n bo arr tx log buf address msg fence first lo s) ->
YxZ s y(YghM s).
Proof.
intros M(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
destruct Cases as[(Op&Trace)|(Op&Trace)].
- left;exact(conj Op(YghL s h t false r Mh Bad Trace)).
- right;exact(conj Op(YghL s h t true r Mh Bad Trace)).
Qed.
End Loss.
End QbeJ.

Module QbeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ QYG QT QU Qke Qax QbU QaP QaN Qbm QJ QN QfX QbRI.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.


Fixpoint preserves_to(mark:prog 64->bool)k p:bool:=
if mark p then true else match p with
|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(k=name)) &&preserves_to mark k q
|Seq a b=>framed k a&&preserves_to mark k b
|_=>false end.
Lemma path_local mark target(t:S)p s k:
caller_path mark target t p s ->preserves_to mark k p=true ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Path;induction Path as[Hit|name sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|name sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];[reflexivity|..];
cbn[preserves_to];rewrite Off;intros Test;apply Bool.andb_true_iff in Test as(First&Rest);rewrite(IH Rest).
- exact(unshadowed[k]name st st v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
- exact(Ybk k a First st mid None Step Logic.I).
- exact(unshadowed[k]name st mid v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
Qed.
Definition YghO:=Eval vm_compute in grow_bad gc_m2[]20.
Definition YghP f:=negb(Ydr YghO f).
Lemma YghQ:
forallb(YaG gc_m2 YghP)(functions guestAst)=true/\
checked_spine gc_m2 YghP after_sender=true/\gc_m2 gc_t2=true/\
preserves_to gc_m2(strlit "sender_address")after_sender=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YghR(x z t:S)ls rt val addr:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
code post=Yi ->reached after_sender post gc_t2 t ->
Ya t(strlit "sender_address")addr.
Proof.
intros C(vs&Args&Look&_)Key post Cp To.
destruct YghQ as(Closed&Spine&Mark&Prefix).
pose proof(YTQ _ _ Closed _ Spine post t _ Cp To Mark)as Path.
pose proof(path_local _ _ _ _ _ _ Path Prefix)as Keep.
unfold Ya;rewrite Keep;unfold post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(m& -> &L&_).
unfold Ya in Key;cbn[set_locals locals]in Key;rewrite L in Key;injection Key as ->.
cbn[sender_args extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "sender_address"))eqn:W in Args;[injection Args as ->;exact W|discriminate Args].
Qed.
End QbeK.

Module QBY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QME QYG QN7 QT QU Qke QaF QCd QQ Qe8 Qbm QJ Qac Qbo QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Definition YZw:prog 64:=panLang.Call(Some(None,None))(strlit "increment_nonce")sender_args.
Definition nonce_tail(hit:bool):=if hit then match gc_col with Seq _ q=>q|_=>panLang.Skip end else
match YcR with Dec _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YMv(hit:bool):=Seq YZw(nonce_tail hit).
Lemma YghS(s t:S):evaluate(gc_col,s)<>(None,t).
Proof.
intro E.
change(evaluate(YMv true,s)=(None,t))in E.
do 4(lazymatch type of E with evaluate(?p,?u)=_=>let a:=fresh in let b:=fresh in
destruct(seq_split _ _ _ _ _ E)as[(a&_&b)|(Bad&_)];[clear E;rename b into E|contradiction]end).
lazymatch type of E with evaluate(_,?u)=_=>change(evaluate(panLang.Return(panLang.Const(n2w 0)),u)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
Qed.

Lemma YghT(s t:S)r:
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(gc_t2,s)=(r,t) ->
(reached gc_t2 s(YMv true)s/\evaluate(YMv true,s)=(r,t)) \/
(reached gc_t2 s YcR s/\evaluate(YcR,s)=(r,t)).
Proof.
intros F E;rewrite(proj2 gc_cut2)in E|-*.
destruct(seq_split _ _ _ _ _ E)as[(m&Guard&Tail)|(_&Guard)].
- pose proof(reached_child _ _ _ _ _ _(reached_root(Seq(If gc_c2 gc_col panLang.Skip)YcR)s)(seq_right_run _ _ _ _ Guard))as R.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s gc_c2)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;[exact(False_rect _(YghS s m Guard))|].
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-.
right;exact(conj R Tail).
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s gc_c2)as[[[w]| |]|]eqn:C in Guard;try solve[destruct F as[(v& ->)|(v& ->)];discriminate Guard].
destruct(negb _)eqn:B in Guard;[|rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;destruct F as[(v& ->)|(v& ->)];discriminate Guard].
left;split;[|exact Guard].
pose proof(branch_run gc_c2 gc_col panLang.Skip s w C)as Step;rewrite B in Step.
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq(If gc_c2 gc_col panLang.Skip)YcR)s)(seq_left_run _ _ _))Step).
Qed.

Lemma nonce_route(s t:S)ev r:
mapped s ->YF s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(gc_t2,s)=(r,t) ->
exists hit u last,reached gc_t2 s(YMv hit)u/\gas_step s u ev/\YY8 s u/\
evaluate(YMv hit,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M A F E.
destruct(YghT _ _ _ F E)as[(Site&Done)|(Site&Run)].
{ exists true,s,t;refine(conj Site(conj _(conj _(conj Done eq_refl))));repeat split;intros;reflexivity. }
set(slot:=match YcR with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcR with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YMv false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YMv false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached gc_t2 s(Seq store(YMv false))x).
{ eapply reached_child;[exact Site|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:Ygab ev store)by(apply Ygae;vm_compute;reflexivity).
assert(L:YY8 s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u&Write&Tail)|(Bad&Write)].
- destruct(G x u None M A(or_introl eq_refl)Write)as(Step&Loc).
exists false,u,last;refine(conj(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(conj Tail eq_refl)))).
intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try(destruct F as[(v0& ->)|(v0& ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0& ->)|(v0& ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.

Lemma YghU(u last:S)hit addr o:
mapped u ->Ya u(strlit "sender_address")addr ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(YMv hit,u)=(o,last) ->
exists en fin rv after,reached(YMv hit)u(Yh guestFn_increment_nonce)en/\
Yl en=Yl u/\Ya en(strlit "addr")addr/\
evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin/\locals after=locals u/\
reached(YMv hit)u(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,last).
Proof.
intros Mu Key Flow Run;unfold YMv in Run.
destruct(seq_split _ _ _ _ _ Run)as[(after&Call&Tail)|(_&Bad)].
2:{ exfalso;pose proof Bad as B.
unfold YZw in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(Yjw(YZw,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yc1 u after None _ _ Call)as(pc&l&sh&rv&fin& (vs&Args&Lookup&Tick) &Body&Out&Loc).
assert(Enter:QJ.entry_call u(strlit "increment_nonce")sender_args pc l sh)by(exists vs;auto).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mu),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin,rv,after end.
refine(conj _(conj eq_refl(conj eq_refl(conj Body(conj Out(conj Loc(conj _ Tail))))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Enter].
- eapply reached_child;[apply reached_root|apply seq_right_run;exact Call].
Qed.
End QBY.

Module QbeL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbeK Qbc5 Qbbj QME QYG QBY Q0S QH6 Qar QY QT QU Qap Qm5 QaC QQ Qab QJ Qac Qaa QaR QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition YghV(post last:S)ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post(Yh guestFn_increment_nonce)en/\
Ya en(strlit "addr")addr/\YcL bs addr/\
Live ev rec(ev+n2w 112)%w en/\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\
(exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\
evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\
Ya after(strlit "sender_address")addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem YghW(x z last:S)ls rt val addr ev rec ca o:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->YcL bs addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YH ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YgbX s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
YghV post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p&v&final&At&CA&Val&L&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(YghR x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YghU u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)
as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgaX s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YQk p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj Key(conj Le(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End QbeL.

Module QbeM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFa QbYd QbYR Q0S Qx2 Qtz Qar QT QCB QU QaJ QZ QEe Qm5 QaC QQ Qa8 QJ QN Qaq QdF QG QaW.
Import Qap Qb3 QkE QFs Qa3 ProtectedGlobal.
Open Scope N_scope.


Import SourceSemantics Parameters.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).





Local Example commit_keys:forallb(fun key=>call_global_check key(preserves_key key 14)
(Yh guestFn_modify_state_commit))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem nonce_commit input ctxt s0 k d kb ev rec(u t:S)v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->
reached YA d(Yh guestFn_modify_state_commit)u ->
Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->YcL bs addr ->
Live ev rec(ev+n2w 112)%w u ->
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first/\
Yay t ev rec/\
Ym1 u t bs tx msg fence first/\
(forall q,scratchStart<=w2n q ->memory t q=memory u q).
Proof.
intros D start Site Path Order Before After(ws&item&L&_&_&_&_&_&_&Seed)
Fr Gap M Arg Key(((_&Stack&_) & ((Rows&_) &_) & ((Ix&_) &Fields&Links) &_) &_)Run.
pose proof(Rows L Seed)as At.
destruct(Y3R u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM&Index&Floor&All) &J).
destruct At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Ylp input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Range:Yow tx addr).
{ destruct Key as[Low|Hi];[left;lia|now right]. }
destruct(YgU6 u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Range Run)
as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgUU u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Range Run)as Cov.
refine(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) (conj _(conj _ High))).
{ refine(YJf u t ev rec Fr Gap _ _ Stack).
- intros key I;pose proof commit_keys as Check;rewrite forallb_forall in Check.
exact(YbG key _(Ybx key 14)_(Check key I)u t _(proj1 M)Run).
- destruct(YeV u ev rec Stack)as(sp&_&Low&Cap').
intros q BoundQ;apply High;lia. }
split.
- intros owns R;exact(proj1(proj2 Cov owns R)).
- split.
+intros i I;apply Message;unfold YB;rewrite Yq by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia.
+split;apply NewLinks;cbn[QaW.tx_rows List.In];tauto.
Qed.
End Loss.
End QbeM.

Module QbeN.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QZ QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qbp Qam Qay QbX Qae QN Qaip.
Import Parameters.
Import QRD QaP.
Open Scope N_scope.


Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example Y7E:
nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.

Local Example nonce_callee_bindings:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:
Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YAX _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YB3 a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:
Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s/\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YAX _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Ne].
apply(YB3 a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.


Local Opaque evaluate Yi.
Theorem YghX {F}(s t:state 64 F)ret addr:
mapped s ->Ya s(strlit "addr")addr ->
(forall en loaded value,reached nonce_body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->
exists en loaded value u last v hp next,
reached nonce_body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
reached nonce_body s commit u/\Ya u(strlit "addr")addr/\fresh_output loaded u hp next/\table_heap_frame loaded u hp next/\
evaluate(commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros Map Addr Position Run.
rewrite Y7E in Run.
destruct(YQ1 _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-Y7E;apply reached_root)Run)
as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(QbJ.Yd1 _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
destruct(Position _ _ _ ReadAt eq_refl(Arg addr Addr)ReadRun)as(hp&Heap&Align&Cap).
destruct(YaD nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)
as(copied&Copy&Suffix).
destruct(Ydcw before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)
Heap Align Cap Copy)as(Ptr&Fit&NamesCopy&Frame&HighCopy).
destruct(YaD nonce_store nonce_finish copied finish ret eq_refl Suffix)
as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaD nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)
as(saved&CommitRun&End).
apply Ypb in End;subst finish.
destruct(Yc1 updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)
as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yai updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->
Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybk _ nonce_store eq_refl _ _ _ Store Logic.I),
(Ybk(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybk _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_&Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n Yz=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_&Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).

exists(set_locals ls(dec_clock s)),loaded,value,(set_locals ls'(dec_clock updated)),last,v,hp,(Yab hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj(Arg addr Addr)(conj ReadRun(conj AtCommit
(conj(CommitArg addr Addr)(conj _(conj _(conj Body _))))))))).
- constructor;cbn[set_locals dec_clock globals memory].
+exact OldPtr.
+change(Yo updated(Yab hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+exact Al.
+exact Span.
+intros key Ne;change(FLOOKUP(globals updated)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+exact(eq_trans D Domain).
+exact(eq_trans B Byte).
+intros a _ Below;change(memory updated a=memory before a);rewrite Stable by exact Below;exact(Older a Below).
+exact High.
- change(table_heap_frame loaded(set_locals ls'(dec_clock updated))hp(Yab hp(n2w 56))).
constructor.
+exact OldPtr.
+change(Yo updated(Yab hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+exact Al.
+exact Span.
+change(FLOOKUP(globals updated)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+change(FLOOKUP(globals updated)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+exact(eq_trans D Domain).
+exact(eq_trans B Byte).
+intros a Below;change(memory updated a=memory before a);rewrite Stable by exact Below;exact(Older a Below).
- change(Yl saved=Yl last);exact Exit.
Qed.

Theorem YghY {F}(s t:state 64 F)ret addr:
mapped s ->Ya s(strlit "addr")addr ->
(forall en loaded value,reached nonce_body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->
exists en loaded value u last v hp next,
reached nonce_body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
reached nonce_body s commit u/\Ya u(strlit "addr")addr/\fresh_output loaded u hp next/\
evaluate(commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros M A R Run.
destruct(YghX s t ret addr M A R Run)as(en&loaded&value&u&last&v&hp&next&
Path&E&Arg&Read&Visit&Key&Fresh&_&Body&End).
exists en,loaded,value,u,last,v,hp,next.
exact(conj Path(conj E(conj Arg(conj Read(conj Visit(conj Key(conj Fresh(conj Body End)))))))).
Qed.
End QbeN.

Module QbeO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QkP QCx QRD Qbbn Qbb8 QbeN QHK Q0S QbbS Qx2 Qar QT QU Qb3 Qan Qap Qm5 QaC QgL QQ Qa8 QR1 Qai QJ QaV Qac Qag Qaa QaR QN QkE QG Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).




Theorem nonce_read input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
mapped x ->Ya x(strlit "addr")addr ->YcL bs addr ->
Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\
Live ev rec a u/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L(owns&R&Own)Run.
destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }

assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->
Yl g=Yl x ->Ya g(strlit "addr")addr ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z/\YeP g z bs tx msg fence first/\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
assert(KeyArg:Yd5 g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoN g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgTX input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaO _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(YfZ g bs tx addr Reads KeyArg)as(Kp&Kb).

exact(Y6y input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(YghY x t rv addr M Arg _ Run)as Case.
2:destruct Case
as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(Ygau s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(Yg7 x g bs tx msg fence first owns E R))as(more&Rz&Ext).
exists u,last,v.
refine(conj At(conj Key(conj Finish(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))).
destruct(YeV s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End QbeO.

Module QbeP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaB QbbA QBY QH6 QqM Qb3 QZ Qap QaK QaG QbU Qak QbDI QqH QQ Qe8 Qhz Qrj QN QbDM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Example collision_shape:nonce_tail true=
Seq(Yux 184 "create_gas")(Seq Ypu YIG).
Proof. reflexivity. Qed.

Local Example credit_safe:evm_free YeH Ypu=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YghZ(s t:S)ev rec:
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(Yux 184 "create_gas",s)=(None,t) ->YvU ev rec s t.
Proof.
intros Fr Gap Q Run.
pose proof(proj1(proj1 Q))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj2(Ybj _ _ _ _ Run))as Gl.
pose proof Run as E;unfold Yux in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s(Op asm.Add[Yba(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAb[184] (Yfn(strlit "ev")184)
(Op asm.Add[Yba(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr v eq_refl Ev A V)
as(i&scalar& [<-|[]] & -> & ->).
pose proof(proj2(proj2(YbH _ _ _ _ _ _ A V Run)))as Keep.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ro:forall i,i<=96 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yq;pose proof(w2n_lt ev);lia).
assert(R:record_words s t rec).
{ intros i I;apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Ro,Off in Eq by lia;lia. }
refine(conj(conj _ _) (conj _(conj _(conj D(conj B(conj _ _)))))).
- refine(YfYM s t ev rec Fr Gap _ _ _ Q).
+intros;rewrite Gl;reflexivity.
+intros i I;apply Keep;intro Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Off in Eq by lia;lia.
+intros i I;exact(R i ltac:(lia)).
- intros a([(i&I& ->)|Hi] &_);[exact(R i ltac:(lia))|].
apply Keep;intro Eq;subst a;rewrite Off in Hi by lia;lia.
- apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- intros i I;exact(R i ltac:(lia)).
- now rewrite Gl.
- intros a H;apply Keep;apply Yp5;[exact Fr|lia|lia].
Qed.

Theorem Ygha(s t:S)ev rec r:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->YvU ev rec s t.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(Yux 184 "create_gas",s)=(None,u) /\
evaluate(Ypu,u)=(None,v) /\evaluate(YIG,v)=(r,t)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YaD(Yux 184 "create_gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD Ypu _ _ _ _ eq_refl Rest)as(w&B&C);exists u,w;auto.
- destruct(YFx(Yux 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFx _ _ u t ex(proj1(YQ _ _ _ _ A M))credit_safe Rest)as(w&B&C);exists u,w;auto. }
destruct Split as(u&v&A&B&C).
pose proof(YQ _ _ _ _ A M)as Mu.
pose proof(YghZ s u ev rec Fr Gap St A)as X.
pose proof(YgYu ev rec Fr Gap u v Mu(proj1(proj1 X))B)as Y.
refine(Ywv ev rec s u t X(Ywv ev rec u v t Y _)).
refine(YgYr ev rec Fr Gap YIG v t 2 r reject_push_effect
(YQ _ _ _ _ B Mu) (proj1(proj1 Y))C _).
destruct Flow as[(val& ->)|(ex& ->)];[exact I|reflexivity].
Qed.
End QbeP.

Module QbeQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QIF QFa QYG QBY QbeM QbeL QbeO Q0S QH6 Qb6 Qx2 Qar QY QT QU Qb3 Qan QaJ QZ Qap Qm5 QaC QQ Qa8 Qab Qai QJ Qac Qag Qaa QaR QN QkE QdF QG Qbb7 QbbA QbeP.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).


Definition Yghb(post last:S)ev rec ca o(hit:bool):Prop:=
exists u after stop addr,
Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\
Ybu after bs pl rows n bo arr tx log builder msg fence first/\
Yay after ev rec/\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
Ym1 u after bs tx msg fence first/\
Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\
YcL bs addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem Yghc input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->
reached YA d after_sender post ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
YghV s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
exists hit,Yghb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack
(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)
as(u&t&v&At&A&Lu& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A Key Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yy _)E:Yy after=Yy t)as Data.
pose proof(YeL u t after bs tx msg fence first Keep
(Ya1 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yel t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yer t after ev rec Data St)|].
split.
*destruct(YeV s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(Ygy t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj Key(conj Next(conj Tail End))))).
Qed.

Lemma noncollision(post last:S)ev rec ca o:
mapped post ->YH ev ->w2n rec+104<=w2n ev ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(forall u z,Live ev rec(ev+n2w 112)%w u ->record_words post u rec ->
(forall i,i=168 \/i=176 ->Yj u ev i=Yj post ev i) ->
Yay z ev rec ->
(forall q,w2n rec<=w2n q ->memory z q=memory u q) ->
Ym1 u z bs tx msg fence first ->YB1 bs tx msg fence first z) ->
(forall z,Yay z ev rec ->YB1 bs tx msg fence first z ->YvU ev rec z last ->False) ->
(exists hit,Yghb post last ev rec ca o hit) ->Yghb post last ev rec ca o false.
Proof.
intros M Fr Gap Flow Resume Bad([] &Case);[|exact Case].
destruct Case as(u&after&stop&addr&Lu&Rec&Handles&_&_&St&Hi&Heap&_&_&_&Next&Run&End).
exfalso;apply(Bad after St(Resume u after Lu ltac:(intros i I;apply Rec;rewrite Yq by(pose proof(w2n_lt ev);lia);lia) (fun i I=>Handles i(or_introl I))St Hi Heap)).
pose proof(Ygha after stop ev rec o(path_mapped _ _ _ _ M Next)Fr Gap St Flow Run)as R.
exact(Ywv ev rec after stop last R(YJw ev rec stop last End(proj1(proj1 R)))).
Qed.
End Loss.
End QbeQ.

Module QbeR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3s QCx QbcD QbcI QHK QbVz Q0S QbbS QQ6 QH6 QbbK QPx QTC Qx2 Qar QxQ QT QU Qkd Qan QZ Qap Qbr QaF Qf5 Qaj Qm5 QaC QgL QgF Qk3 QQ Qa8 Qab Qai Qao QJ Qac Qaa QN QG Qam Qav Qae QY Qbd5 QJj QXU Qbd6 QbbP QYG Qbb8 Qb3 Qa6 Qke Q0T Qbd8 QbeJ QbbM QbbL QZ1 QbbH Qbb7 Qbdi QbVi QaX QaJ Qb4 QaN Qbc9 Qbc7 QrX Qad.
Import alignment.
Import QbcA QbbQ Qbdn QbbA Qok QbbB Qbq Qbch QbEJ Qcb Qau Qadj Qbz QUv Qbbi Qbbj Qbbr Qbc5 Qbcf QbeL QbeQ Qbcj QbF.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation Ready:=(Ygfq bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YB1 bs tx msg fence first).

Definition Yghd(h t:S)second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en/\
caller_path Yjh(YCs second)u(creation_body second)h/\
QJ.entry_call u(strlit "generic_create")(creation_args second)YbB ls rt/\
reached(creation_body second)h YbB en/\Y0L u en mid t r/\
Ready s h pre second/\evaluate(YbB,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
YF pre ev/\YH ev/\w2n rec+104<=w2n ev/\Yay pre ev rec/\
caller_path account_mark QbbM.sender_site x YbB en/\
reached YbB en(Yh guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(Yh guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached YbB en after_sender post/\evaluate(after_sender,post)=(o,last) /\Yl mid=Yl last/\
(Live ev rec(ev+n2w 112)%w post/\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post/\YgZs post last o/\
(forall i,(i=168 \/i=176) \/i=88 ->Yj post ev i=Yj pre ev i) /\Yj post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec(ev+n2w 112)%w prior/\Yo prior ca/\aligned 3 ca/\
w2n ca+24<=w2n(Yab ca(n2w 24)) /\w2n(Yab ca(n2w 24))<=w2n Yz/\
Ya post(strlit "contract_address")ca/\YIk en x ev/\
Yo pre(Yab ca(n2w 24)) /\YwZ post(Yaa(memory post)ev 168)ca/\
Yghb s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o false).

Definition Yghe op(h t:S)r:Prop:=
Launch h/\~Launch t/\
((op=240/\Yghd h t false r) \/ (op=245/\Yghd h t true r)).

Definition Yghf:Prop:=forall y base,
YfA base bs pl rows n bo arr tx log buf address msg fence first lo y ->~Launch y ->
YxZ s y(YghM bs pl rows n bo arr tx log buf address msg fence first lo s) ->
YxZ s y Yghe.

Theorem Yghg input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YV s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yghf.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout y base Head Lost
(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Iter Site)Path)as Hit.
assert(Step:forall second,reached YA(Ybm(Ya5 s)pc)(creation_body second)h ->
reached main sys(creation_body second)h ->
YghK bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->Yghd h t second r).
{ intros second Via Handler(pre&u&ls&rt&mid&o&Exec&Eq&Origin&Entry&At&Out&Setup&Body&Flow&Get).
pose proof Setup as(ev&rec&Fr&Gap&Stack&PreStack&_&_&_&_&_&_&_&LivePre&Early&Resume&Commit&_).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Read&Post&Tail&Exit).
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
destruct(YgeS s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L&Record&Fields&Zero&Preserve&Transfer).
assert(Rpre:forall i,i<=96 ->Yj(set_var(strlit "sender")val(set_locals(locals x)z))rec i=Yj pre rec i).
{ intros i I;apply Record;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre(fun i I=>Fields i(or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(NoRefund:forall a,Yay a ev rec ->Launch a ->YvU ev rec a last ->False).
{ intros a StA GoA Reject.
exfalso;apply Lost.
assert(Fl:YaW r)by(destruct End as[(v& -> &_)|(ex&w&q& -> &_)];[exact I|reflexivity]).
pose proof(Ygbm _ _ _ _ _ _ ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
destruct End as[(v&_&Fin)|(ex&w&q&_&Frame&Err&Catch&Fin)].
- exact(YgYz base _ y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Head(proj1(proj1 StA)) (proj1(proj2(proj1 StA)))
(Ywv ev rec _ t y Back(YJw ev rec t y Fin(proj1(proj1 Back))))GoA).
- exact(YggC base y bs pl rows n bo arr tx log buf address msg fence first lo Head
_ t w q ev rec ex(YQ _ _ _ _ Run Mh)StA Back Frame Err Catch Fin GoA). }
destruct(Ygbl _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ St Go Reject). }
assert(Cap:Yj x ev 216=panSem.Word(n2w 0)).
{ refine(YgdP _ _ _(proj1 Me)_ _ Caller).
- unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact Act.
- unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj(conj L(conj Record(conj Go(conj Warm(conj Fields(eq_trans Zero Cap))))))_).
destruct(Ygbk h u x z second ls rt val Mh Origin Entry Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yc0 prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj(Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start _ YA M0 Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb4 h Yc8 Yc7 YG).
{ unfold Yb4;rewrite(f_equal globals E:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(YgdJ h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgdN h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
refine(conj Allocated(conj(Transfer ca Safe)_)).
pose proof(YgaV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow
(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack
Before After LocalKey(Transfer ca Safe)L Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Warm))as Alive.
destruct(Ygal s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Before After Flow Alive)as[(v&Lv&Rec&Handles&Reject)|Done].
2:{ refine(noncollision s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Flow _ NoRefund _).
{ intros a endstate La Ra Ha;refine(Commit a endstate La _ _).
- intros i I;exact(eq_trans(Ra i I)(Rpre i I)).
- intros i I;exact(eq_trans(Ha i I)(Fields i(or_introl I))). }
refine(Yghc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o
D Sys(Yn _ _ _ _ _ _ Iter Site)
(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At Post))
U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(YghW s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A Key Mp Fr Gap Before After Flow _).
refine(YgbY s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Before After
Layout Mp Fr Gap Stack Align _).
exact(Ygb0 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v(proj1(proj2(proj1(proj1 Lv)))) (Resume v Lv _ _)Reject).
- intros i I;refine(eq_trans _(Rpre i I));apply Rec;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- intros i I;exact(eq_trans(Handles i(or_introl I))(Fields i(or_introl I))). }
destruct Cases as[(Op&Trace)|(Op&Trace)];rewrite Op in Hit,Path.
- left;exact(conj Op(Step false Path Hit Trace)).
- right;exact(conj Op(Step true Path Hit Trace)).
Qed.
End Loss.
End QbeR.

Module QBd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBY QU QVy QyR QQ Qe8 Qbm Qab QJ Qac Qaa QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Definition YqE(r:option(result 64)):Prop:=
(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex).

Lemma Yghh(x y:S)k sh f args q r:
code x=Yi ->YeH f=true ->YqE r ->
evaluate(DecCall k sh f args q,x)=(r,y) ->
exists b ls rt z val last,QJ.entry_call x f args b ls rt/\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
shape_of val=sh/\shape_of val=rt/\
evaluate(q,set_var k val(set_locals(locals x)z))=(r,last) /\
Yl y=Yl last.
Proof.
intros C Free[(v& ->)|(ex& ->)]Bind.
- exact(QVy.dcall_ret _ _ _ _ _ _ _ _ Bind).
- destruct(QVy.YfZp _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;exact(Yjw(b,set_locals ls(dec_clock x))C(YrU x _ args b ls rt C Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.

Definition Yghi:list(exp 64):=[
Var Local(strlit "sender_address");panLang.Const(n2w 0);Var Local(strlit "contract_address");
Var Local(strlit "create_gas");Var Local(strlit "reservoir");Var Local(strlit "endowment");
Var Local(strlit "empty");panLang.Const(n2w 0);panLang.Const(n2w 0);Var Local(strlit "call_data");
Var Local(strlit "msize");panLang.Const(n2w 1);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition YUp:=Seq YhO(panLang.Return(panLang.Const(n2w 1))).
Definition Y4T:=DecCall(strlit "cm")One(strlit "child_message")Yghi YUp.
Definition Yghj:=DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]Y4T.
Example creation_tail_shape:nonce_tail false=DecCall(strlit "child_mark")One(strlit "scratch_mark")[]Yghj.
Proof. reflexivity. Qed.

Lemma Yghk(s t:S)k f g q r:
code s=Yi ->YeH f=true ->
FLOOKUP Yi f=Some([],(panLang.Return(Var Global g),One)) ->
YqE r ->evaluate(DecCall k One f[]q,s)=(r,t) ->
exists v u last,reached(DecCall k One f[]q)s q u/\
FLOOKUP(globals s)g=Some v/\u=set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros C Free Fn Flow Bind.
destruct(Yghh s t _ _ _ _ _ _ C Free Flow Bind)as(b&ls&rt&z&v&last&Entry&Run&Shape&Ty&Tail&End).
exists v,(set_var k v(set_locals(locals s)z)),last;split.
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run];split;[exact E|auto].
Qed.

Theorem Yghl(s t:S)sp fp ca sender r:
mapped s ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
Ya s(strlit "contract_address")ca ->Ya s(strlit "sender_address")sender ->
YqE r ->evaluate(nonce_tail false,s)=(r,t) ->
exists x z,reached(nonce_tail false)s Y4T x/\Yl x=Yl s/\
Ya x(strlit "contract_address")ca/\Ya x(strlit "sender_address")sender/\
Ya x(strlit "child_mark")sp/\Ya x(strlit "child_mem_mark")fp/\
evaluate(Y4T,x)=(r,z) /\Yl t=Yl z.
Proof.
intros M Sp Fp Ca Sender Flow Run.
rewrite creation_tail_shape in Run|-*.
destruct(Yghk s t(strlit "child_mark") (strlit "scratch_mark") (strlit "scratch_ptr")_ _(proj1 M)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Run)
as(a&u&last&At&Read& -> &Body&End).
rewrite Sp in Read;injection Read as<-.
destruct(Yghk _ last(strlit "child_mem_mark") (strlit "frame_mem_mark") (strlit "frame_mem_ptr")_ _(proj1(path_mapped _ _ _ _ M At))
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Body)
as(b&x&z&Next&Get& -> &Tail&Exit).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some b)in Get;rewrite Fp in Get;injection Get as<-.
eexists;exists z;split;[exact(Yn _ _ _ _ _ _ At Next)|].
split;[reflexivity|];split;[|split;[|split;[|split;[|exact(conj Tail(eq_trans End Exit))]]]].
all:unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End QBd.

Module QbeS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBd QkY QT QU Qjs QJ Qac QN QEC QbDM Qay QcK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yghm:=match Yge with If _ p _=>p|_=>panLang.Skip end.
Definition YSN:=match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.

Lemma Yghn(s t:S)m r:
code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->
YqE r ->evaluate(Yh guestFn_start_child,s)=(r,t) ->
let u:=set_var(strlit "csnap")(ValWord(n2w 0))s in
exists z last,reached(Yh guestFn_start_child)s Yghm u/\
Ya u(strlit "cm")m/\evaluate(Yghm,u)=(None,z) /\
reached(Yh guestFn_start_child)s YSN z/\
evaluate(YSN,z)=(r,last) /\Yl t=Yl last.
Proof.
intros C Cm Kind Flow Run u.
assert(Body:exists last,evaluate(Seq Yge YSN,u)=(r,last) /\Yl t=Yl last).
{ rewrite start_child_exn_shape in Run.
destruct Flow as[(v& ->)|(v& ->)].
- destruct(Yd7x false _ _ _ _ _ _ v Run)as(x&last& [= <-] &B& ->);exists last;split;[exact B|reflexivity].
- destruct(Yd7x true _ _ _ _ _ _ v Run)as(x&last& [= <-] &B& ->);exists last;split;[exact B|reflexivity]. }
destruct Body as(last&B&End).
assert(Both:exists z,evaluate(Yge,u)=(None,z) /\evaluate(YSN,z)=(r,last)).
{ destruct Flow as[(v& ->)|(v& ->)].
- exact(Ydq Yge _ u last v(fun a b x Bad=>Yio Yge eq_refl a b _ Bad)B).
- exact(YFx Yge _ u last v C ltac:(vm_compute;reflexivity)B). }
destruct Both as(z&Prefix&Rest).
assert(Site:reached(Yh guestFn_start_child)s(Seq Yge YSN)u).
{ rewrite start_child_exn_shape;eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
assert(K:Ya u(strlit "kind")(n2w 2)).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
exists z,last;split.
- eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
unfold Yge;cbn[Yh guestFn_start_child body].
lazymatch goal with|-child_run(If ?g ?a ?b)_ _ _=>
exact(branch_run g a b u(n2w 1)ltac:(cbn[eval];rewrite K;reflexivity))end.
- split;[unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm|].
split.
+rewrite evaluate_eqn in Prefix;cbn[Yge Yh guestFn_start_child body evaluate_body eval]in Prefix.
rewrite K in Prefix;exact Prefix.
+exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Prefix))(conj Rest End)).
Qed.
End QbeS.

Module QbeT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeS QkY Qgu QT QU QaP Qpr QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Definition Y6Q {F}(s z:state 64 F):Prop:=
(exists w,Ya z(strlit "csnap")w) /\
forall key,key=strlit "cm" \/key=strlit "kind" \/List.In key YfD ->
FLOOKUP(locals z)key=FLOOKUP(locals s)key.

Lemma Ygho {F}(s z:state 64 F):
Ya s(strlit "kind")(n2w 2) ->
evaluate(Yghm,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,z) ->
Y6Q s z.
Proof.
intros K E.
set(s0:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
assert(K0:Ya s0(strlit "kind")(n2w 2)).
{ unfold Ya,s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K. }
assert(Prefix:evaluate(Yge,s0)=(None,z)).
{ rewrite evaluate_eqn;cbn[Yge Yh guestFn_start_child body evaluate_body eval].
rewrite K0;exact E. }
split.
{ pose proof(YbFQ(strlit "csnap")Yge eq_refl s0 z None Prefix Logic.I)as Shape.
unfold YIQ,s0 in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals z)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals z)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W. }
intros key J.
destruct J as[->|[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
match goal with|-context[FLOOKUP(locals z)?key]=>rewrite(Ybk key Yge eq_refl _ _ _ Prefix Logic.I)end;
unfold s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbeT.

Module QbeU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeT QBd QbeS QkY QY Qgu QU Qwg Qak Qe8 QIm QAe QJ Qac QN QEC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Lemma Yghp {F} g eid x(u t:state 64 F)r:
evaluate(If g(Raise eid x)panLang.Skip,u)=(r,t) ->Yl t=Yl u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with|-context[match ?y with _=>_ end]=>destruct y end;
try(rewrite evaluate_eqn;cbn[evaluate_body]);repeat match goal with|-context[match ?y with _=>_ end]=>destruct y end;
intros E;injection E as _<-;reflexivity.
Qed.

Lemma Yghq {F}(en z last:state 64 F)m o:
code z=Yi ->Y6Q en z ->Ya en(strlit "cm")m ->
YqE o ->evaluate(YSN,z)=(o,last) ->
(exists x,o=Some(Exception(strlit "EvmErr")x) /\Yl last=Yl z) \/
(exists v depth,o=Some(panSem.Return v) /\Yj z m 128=panSem.Word depth/\w2n depth<=1024/\
reached YSN z YfE z/\evaluate(YfE,z)=(o,last)).
Proof.
intros C(_&Keep)Cm Flow Run.
assert(Shape:YSN=Seq(If YdJn(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq YdJo YmC)))by reflexivity.
rewrite Shape in Run|-*.
destruct Flow as[(v& ->)|(x& ->)].
- right.
assert(M:Ya z(strlit "cm")m)by(unfold Ya;rewrite Keep by auto;exact Cm).
pose proof(YcQp(If YdJn(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)_ _ _ _ eq_refl Run)as Pass.
destruct(YLZ _ _ _ _ _ _ _ Run)as(G&Tail).
destruct(Yade _ _ _ M G)as(depth&Cell&Low).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists v,depth;refine(conj eq_refl(conj Cell(conj Low(conj _ Tail)))).
eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pass)]|].
apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity.
- left;exists x;split;[reflexivity|].
destruct(QEC.YJA _ _ _ _ _ Run)as[(r&_&G)|(u&G&Tail)].
+exact(Yghp _ _ _ _ _ _ G).
+exfalso.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ G);exact C).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
destruct(QEC.YJA _ _ _ _ _ Tail)as[(r&Eq&Open)|(w&Op&Af)].
*injection Eq as<-.
exact(Yjw(YdJo,u)Cu ltac:(vm_compute;reflexivity)_ _ Open x eq_refl).
*assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu).
exact(YdBn w last x Cw Af).
Qed.
End QbeU.

Module QQQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qa3 QFs QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Definition YYK {F}(x y:state 64 F):Prop:=
forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k.

Lemma Yghr {F}(x y:state 64 F)f v:
code x=Yi ->
(f=guestFn_destroy_storage \/f=guestFn_mark_account_created \/f=guestFn_modify_state_commit) ->
evaluate(Yh f,x)=(Some(panSem.Return v),y) ->
YYK x y.
Proof.
intros C Kind Run key In.
assert(A:forallb(fun k=>call_global_check k(preserves_key k 14)(Yh f))frame_keys=true).
{ destruct Kind as[->|[->| ->]];vm_compute;reflexivity. }
rewrite forallb_forall in A.
exact(YbG key _(Ybx key 14)_(A key In)x y _ C Run).
Qed.
End QQQ.

Module QbeV.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QaA QY QjI QT QU QZ QaH QQ QgD QeI QVm Qoh Qbj QaI QbLZ Qb32 QN Qaq QdF Qas QaQ Qad Qee QlF QaW QeP Qcp Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem Yghs {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YII hp r key ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t/\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/YfW s tx peer) ->YfW t tx peer) /\
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(Yf2k s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(stop&target&Stop&Span&_&Address&Size&New&Tables&Keep).
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap&other&Heap&Other&Row)];[contradiction|].
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(Yqr t hp stop other(proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(Yep s t hp other Row Domain Byte).
assert(Apart:Yav(YZ other)r).
{ exact(YeoY s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base&Width&Wide&Contents).
destruct(YcA s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Ykj s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run
b len a Low Len Top((proj1(Yfg _ _))Apart b len Seg)Cell).
Qed.

Theorem Yght {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
Yj s(owner_record owner bs tx msg)(record_offset spec)=Word(Yx selected) ->
YaP s hp selected ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YII hp selected key ->
YbW s bs tx ->
(forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->
Yan s base off(Yx row) ->YaP s hp row ->
Yav owns row ->Yav(YZ row)selected) ->
mapped s ->Ya s(strlit "t")(Yx selected) ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\YbW t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(Yf2k s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)
as(stop&target&Next&Span&_&Addr&Width&Done&Tables&Keep).
split;[exact Tables|].
pose proof R as(h&past&fresh&warm&Ptr&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(Ydbo s t bs pl rows n bo arr tx log builder msg fence first hp stop
R Indexes Heap Next(proj1 Span)Domain Byte _ _ _).
- unfold Yj;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B&W&Wide&Contents).
destruct(YcA s hp _ _ _ _ Contents B Wide b len Seg)
as(Low&Len&Top).
exact(Ykj s t hp selected key value ret(proj1 Selected)Heap Limit Map Tab K V Run
b len cell Low Len Top
((proj1(Yfg _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.

Theorem Yghu {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec row key value ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->record_offset spec<>8 ->
Yj s tx(record_offset spec)=Word(Yx row) ->
YaP s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YII hp row key ->mapped s ->Ya s(strlit "t")(Yx row) ->
Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t/\forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->memory t a=memory s a.
Proof.
intros R(Tables&Indexes&Floor&Links)Member Other Slot Row Ptr Align Limit Safe Map T K V Run.
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->
Yan s base off(Yx q) ->YaP s hp q ->
Yav(YS bs pl rows n bo arr tx log builder fence first)q ->
Yav(YZ q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(YfuL s bs pl rows n bo arr tx log builder msg fence first
hp spec row Tables Ptr Member Other Slot(proj1 Row)base off q Which ReadSlot ReadRow). }
destruct(Yght s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec row hp key value ret Tables Member Slot Row Ptr Align Limit Safe Indexes Keep Map T K V Run)
as(Ready&Reads).
destruct(Yghs s t bs pl rows n bo arr tx log builder msg fence first
hp spec row key value ret Tables Member Slot Row Ptr Align Limit Safe Map T K V Run)
as(_&Fields&Linked&Frame).
split;[|exact Frame].
split;[exact Ready|split;[exact Reads|split]].
- apply(YhD s t tx Floor);intros peer In;exact(Fields _(transaction_field_fits peer In)).
- intros peer In;exact(Linked peer In(or_intror(Links peer In))).
Qed.
End QbeV.

Module QbeW.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import QaA Qhh QYh Qb6 QbeV QVS QY QT QFr QEP QU QaC QaH QQ QgD QQq Qab Qbs QJ QeI Qgr Qac Qag Qb9 QiD QiX Q0j QaI QTr QbLZ Qaq Qas QaQ Qad Qee QlF QaW Qcp.
Open Scope N_scope.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem Yghv {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached commit en jset s ->
Ya en(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec) /\
Yb6 s t bs tx msg fence first/\
forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyE en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDf jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)
as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&
Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbW z bs tx).
{ apply(Yfua s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTo s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyS z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(Yx1 en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Yb6 s z bs tx msg fence first).
{ intros X RX;refine(proj1(YgUL s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YgVj z bs tx msg fence first ca account_row stop row
(Yb9 s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya7 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->
Yan z base off(Yx q) ->YaP z stop q ->
Yav(YS bs pl rows n bo arr tx log builder fence first)q ->
Yav(YZ q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(YfuL z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(Yght z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast&ReadsLast).
destruct(Yghs z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_&CellsLast&LinkedLast&Message).
split;[exact(Ycl last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(YdM last t bs tx End ReadsLast)|split;[|split;[|split]]].
- apply(YhD s t tx Floor);intros spec MemberSpec.
change(Yj(Yl t)tx(record_offset spec)=Yj s tx(record_offset spec)).
rewrite End;change(Yj last tx(record_offset spec)=Yj s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(YA6 last t tx spec(f_equal(@Yy F)End)
(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid z bs tx msg fence first base X(proj1 Layout) (Pass X RX))as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2m z(Yx row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf2p z last bs tx msg fence first account_row(Yx row)ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&_).
exact(Ya1 last t _ _ _ _ _ End X
(Yd0 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- intros a Cell.
assert(OwnMsg:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Within:YB fence(w2n first-w2n fence)a)by(unfold YB in*;lia).
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold YB in Cell;apply Write;[left;lia|lia].
Qed.
End QbeW.

Module QbeX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QbYa Qhh QbeW Qb6 QKq QT QbKq QU QaC QQ Qa8 Qab QGU QeI Qac Qag Qeu QbLk QbLj QaI QN Qaq Qaz Qby QaQ Qee QlF QaW QB9.
Open Scope N_scope.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.


Theorem Yghw {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya en(strlit "addr")ca ->Ycb en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec) /\
Yb6 en t bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbW st bs tx/\YbY st tx/\
(forall spec,List.In spec tx_rows ->YfW st tx spec) /\
Yb6 en st bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,YB msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Pass&Scratch&Message);split.
- exact(YzE u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEj u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhD u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YA6 u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(YuP u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:Yxc commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Pass&Scratch&Message).
pose proof(Ym3 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Yghv en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr(Yb9 en u _ _ _ _ _ _ Pass CK)Eval)
as(New&NewIndexes&NewOrder&NewLinks&Own&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
split.
{ intros a High.
rewrite(YfsG en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y3O u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YgUR u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(YZV en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))).
Qed.
End QbeX.

Module QbeY.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.

Import Qeb QaA QbeV Qbd QY QjI QT QU Qno QZ Qg6 QbLo QaH QQ QgD Qgr Qac Qag Qb9 QVm Qoh Qbj QaI Qaq QdF Qas QaQ Qad Qee Qbt QlF QWF QaW QeP Qcp.
Open Scope N_scope.
Local Opaque evaluate.

Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem Yghx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
(forall hp row,Yo s hp ->Yan s tx 8(Yx row) ->YaP s hp row ->
Yau row=20 ->YII hp row addr) ->
evaluate(YdX 8 "addr",s)=(None,t) ->R t/\
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables& (Read&Block) &Floor&Links).
destruct Read as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&_&_&_&_&_&_&Ts&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(Yk9 s t 8 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Run)
as(en&fin&ret&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yel s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)
as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yj en tx(record_offset account_reads)=Word(Yx row)).
{ change(Yj(Yl en)tx 8=Word(Yx row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(KeyRange hp row Ptr Slot Linked Width)as Safe.
destruct(Yghs en fin bs pl rows n bo arr tx log builder msg fence first
hp account_reads row addr(n2w 1)ret TablesE read_row Field(Yh3 s en hp row Entry Linked)
PtrE Align Hi Safe Me T K V Body)as(New&Cells&Kept&Regions).
assert(Layout:Yam t bs pl rows n bo arr tx log builder msg fence first)
by(exact(Ycl fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->YfW t tx spec).
{ intros spec Member;exact(YA6 fin t tx spec(f_equal(@Yy F)Exit)
(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+exact(Yfv3 t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+exact(Y6q s t bs pl rows n bo arr tx log builder msg fence first
account_reads "addr" addr Tables Block read_row Map Addr Run).
+apply(YhD en t tx OrderE);intros spec Member.
change(Yj(Yl t)tx(record_offset spec)=Yj en tx(record_offset spec)).
rewrite Exit;exact(Cells _(field_fit spec Member)).
+exact LinksT.
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.

Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp item spec peer:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yj s bs 72=Word(Yx item) ->Ybe s hp item ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx peer) ->
Ybe s hp peer ->Yav(YZ peer)item.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&Tx&_&Group&Unique&_)
Hp Fld BlockItem Member Slot TxItem.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(MemberBlock:List.In YaF(block_rows++[YaF]))
by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block MemberBlock)
as(pre&selected&post&Old& ((_&Cell) &_)).
destruct(Ybl s tx _ fresh spec Tx Member)
as(earlier&kept&later&Fresh& ((_&Other) &_)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(Yj s bs 72=Word(Yx selected))in Cell.
assert(First:selected=item).
{ apply(Ya7 s hp hp selected item(proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(Ya7 s hp hp kept peer(proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj(map Yx old)(map Yx fresh)Unique(Yx item)
(in_map Yx old item Selected)ltac:(rewrite Equal;exact(in_map Yx fresh peer Kept))).
Qed.

Theorem Yghy {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
(forall hp row,Yo s hp ->Yan s bs 72(Yx row) ->YaP s hp row ->
Yau row=20 ->YII hp row addr) ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables& (_&Block) &Floor&Links).
destruct Block as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(YoQ s t bs(Yx row)ret(proj1 Map)Bs Slot Run)
as(en&fin&value&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yel s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)
as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yj en bs 72=Word(Yx row)).
{ change(Yj(Yl en)bs 72=Word(Yx row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(RowE:YaP en hp row)by(exact(Yh3 s en hp row Entry Linked)).
assert(MemberBlock:List.In YaF(block_rows++[YaF]))
by(apply in_or_app;right;left;reflexivity).
pose proof(Supported hp row Ptr Slot Linked Width)as Safe.
destruct(Yf2k en fin bs pl rows n bo arr tx log builder msg fence first
block_fields YaF row hp addr(n2w 1)value TablesE MemberBlock Field RowE
PtrE Align Hi Safe Me T K V Body)
as(stop&target&Next&Span&_&Address&Size&New&TablesF&Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain&_&Byte&_).
assert(Cells:forall off,off+8<=72 ->Yj fin tx off=Yj en tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->YfW fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h&peer&H&Peer&Row).
unfold Yo in PtrE,H;rewrite PtrE in H;injection H as<-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(Yqr fin hp stop peer(proj1 Span)).
apply(Yep en fin hp peer Row Domain Byte).
assert(Apart:Yav(YZ peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first
hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base&W&Wide&Contents).
destruct(YcA en hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Ykj en fin hp row addr(n2w 1)value(proj1 RowE)PtrE Hi Me T K V Body
b len a Low Len Top((proj1(Yfg _ _))Apart b len Seg)Cell). }
assert(BlockF:YcG fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold Yj;rewrite(Keep bs 80).
+exact Field.
+left;left;left;split;reflexivity.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(Yel fin t bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(conj TablesF(conj(conj(Yfv3 fin bs pl rows n bo arr tx log builder msg fence first
TablesF(LinksF(Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF)
(conj(YhD en fin tx OrderE(fun spec Member=>Cells _(field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End QbeY.

Module QbeZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import QaA QbbV QbeY QT QU Qan Qaj QOd QaH QQ QbT Qab Qai QJ Qag Qb9 QVm Qnx Qaa QMy Qaq QdF Qas QG Qad Qcp.
Open Scope N_scope.

Local Abbreviation optional:= (Yh guestFn_get_account_optional).


Lemma Yghz {F}(s:state 64 F)base off bytes key hp row:
Ye2 s base off bytes key ->Yo s hp ->Yan s base off(Yx row) ->
YaP s hp row ->Yau row=bytes ->YII hp row key.
Proof.
intros(h&other&H&A&T&_&Q)P B R _.
unfold Yo in H,P;rewrite P in H;injection H as<-.
assert(Same:row=other)by(apply(Ya7 s hp hp row other(proj1 R)(proj1 T));pose proof(proj2 A);pose proof(proj2 B);congruence).
now subst row.
Qed.

Theorem Ygi0 input ctxt initial k s t ret lower
bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start optional s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock t ->
R s ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->
Ye2 s tx 8 20 addr ->Ye2 s bs 72 20 addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
R t/\forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
set(P:=fun x=>R x/\forall a,YB msg 176 a ->memory x a=memory s a).
assert(Step:forall x y,P x ->R y ->
(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->memory y a=memory x a) ->P y).
{ intros x y(Ready&Old)New Keep;split;[exact New|].
intros a Cell;rewrite<-Old by exact Cell.
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&_).
apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YB in*;lia]. }
refine(proj2(Y77 bs pl rows n bo arr tx log builder msg fence first optional s Ms P
_ _ _ _ s t addr ret(reached_root _ _)(proj1 Live)TxKey BlockKey Key Run(conj Live(fun _ _=>eq_refl)))).
- intros x y _ Eq(L&Start);split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Eq)(f_equal memaddrs Eq)(f_equal be Eq)L).
+intros a In;rewrite(f_equal memory Eq:memory y=memory x);now apply Start.
- intros x y key _ _ M Q A Mark I.
destruct(Yghx x y bs pl rows n bo arr tx log builder msg fence first key
M(proj1 I)A(fun hp row=>Yghz x tx 8 20 key hp row Q)Mark)as(New&Frame).
exact(Step x y I New Frame).
- intros x y key val _ _ M Q A Mark I.
destruct(Yghy x y bs pl rows n bo arr tx log builder msg fence first key val
M(proj1 I)A(fun hp row=>Yghz x bs 72 20 key hp row Q)Mark)as(New&Frame).
exact(Step x y I New Frame).
- intros u v value Witness _ Read(Ready&Old).
pose proof(Yn _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other&nib&B&Nib&Before).
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&First&Block&_).
rewrite Block in B;injection B as<-.
destruct(YddL input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first
nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read)as(New&Keep).
split;[exact(proj1 New)|split;[exact New|intros a In;rewrite Keep by exact In;now apply Old]].
Qed.
End QbeZ.

Module QXq.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qjl Qhh QbeZ QCe Qb6 QYi QT QU Qan Qu4 QbT Qai QJ Qag Qaa QN Qaq QdF QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YYJ input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
Tables s ->Ya s(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->
w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t/\Yb6 s t bs tx msg fence first/\
forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\Yb6 s u bs tx msg fence first/\
forall a,YB msg 176 a ->memory u a=memory s a).
refine(YLL input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I(conj(fun _ V=>V)(fun _ _=>eq_refl)))_ _ _ _ Call).
- intros u w Frame(L&Own&Msg).
split;[exact(Yel u w bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
split;[intros X H;exact(Ya1 u w _ _ _ _ _ Frame X(Own X H))|].
intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Own&Msg)F.
split;[exact(Yr0 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].
split;[intros X H;exact(proj1(Yxt u w bs tx msg fence first hp next F X(Own X H)))|].
intros a In;rewrite<-Msg by exact In.
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Fits&Top&_).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold Yo in Ptr,Before;rewrite Before in Ptr;injection Ptr as<-.
apply Keep;unfold YB in In;lia.
- intros en last rv At Fr Ad(L&Own&Msg)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
destruct(Yk3 en bs tx msg fence first ca(Yb9 s en _ _ _ _ _ _ Own Key)
(proj1(proj2 L)))as(Tx&Bl).
destruct(Ygi0 input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia)L Floor(Ad ca Addr)Tx Bl Opt)as(New&Words).
split;[exact New|split].
+intros X H;exact(YgaM input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L)X(Own X H)).
+intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End QXq.

Module Qbea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qjl QbJ QbbZ QT QU QbT Qc5 Qai Qaf QOh QJ Qgr QgB Qnx Qaa QaI QN Qqd QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Ygi1 input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
forall key,Ye2 s tx 8 20 key ->Ya s(strlit "addr")key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Cs.
destruct(Yd9N input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YvS in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If Yqn Ygf panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YvS;exact(reached_root _ _)).
destruct(YJS _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yd1 _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(YnC s en tx 8 20 key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qaa.Yn _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(YgaJ input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
End Qbea.

Module Qbeb.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qhh QXq QCe Qb6 QT QU Qan Qu4 QQ QbT QbE9 Qai QJ Qac Qag Qaa QN Qaq QdF QG Qad Qbea QRD QbeN QSs Qab QFs Qbp QrX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem Ygi2 input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot nonce s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->
w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last v,reached nonce s commit u/\Ya u(strlit "addr")ca/\
Tables u/\Ycb u bs tx msg fence first ca/\Yb6 s u bs tx msg fence first/\
(forall a,YB msg 176 a ->memory u a=memory s a) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory u a=memory s a) /\
evaluate(commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D boot Tables Site U P M I Addr Key Floor Call Time.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z/\Yb6 s z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory s a) /\
forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory s a).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya1 s g bs tx msg fence first E)as Pass.
pose proof(Yb9 s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Root.
destruct(YYJ input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P L Arg K Floor Get ltac:(lia))as(New&Keep&Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|split]].
- intros a In;rewrite Words by exact In;now rewrite(f_equal memory E:memory g=memory s).
- intros sp Sp.
assert(G:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp))by(now rewrite(f_equal globals E:globals g=globals s)).
pose proof(path_mapped _ _ _ _ M At)as Mg.
split.
+intros key In;rewrite<-(f_equal globals E:globals g=globals s).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply(YsV g z _(proj1 Mg)Get);auto].
rewrite G;exact(YKC g z sp val Mg G Get).
+intros a H Fit;rewrite<-(f_equal memory E:memory g=memory s).
exact(Ygi1 input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root(proj1 L)ca(proj1(Yk3 g bs tx msg fence first ca K(proj1(proj2 L))))
Arg G Fit H U P Get ltac:(lia)). }
unshelve epose proof(YghX s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own&Msg&Scratch).
pose proof(Yr0 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Yb6 s u bs tx msg fence first)by
(intros X H;exact(proj1(Yxt z u bs tx msg fence first hp top Frame X(Own X H)))).
exists u,last,v.
refine(conj At(conj A(conj New(conj(Yb9 s u _ _ _ _ _ _ Pass Key)
(conj Pass(conj _(conj _(conj Body End)))))))).
- intros a In;rewrite<-Msg by exact In.
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Fits&Top&_).
pose proof(Yc0 z hp h(fresh_old _ _ _ _ Fresh)Ptr)as Eq;subst h.
apply(table_older_words _ _ _ _ Frame);unfold YB in In;lia.
- intros sp Sp;destruct(Scratch sp Sp)as(Names&High);split.
+intros key In;rewrite<-Names by exact In;apply(fresh_globals _ _ _ _ Fresh).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+intros a H Fit;rewrite(fresh_high _ _ _ _ Fresh a H);exact(High a H Fit).
Qed.
End Qbeb.

Module Qya.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYa Qhh Qx2 QKq QeE Qar QT Qah QaJ QaT Qmz QEe QaC Qbk QQ Qa8 Qaf QJ Qac QbLj Qaa QN Qaq QdF QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import SourceSemantics Parameters.

Lemma dispatch_journal input ctxt s0 k d p u key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->
reached YA d p u ->Y46 key ->
FLOOKUP(globals u)key=FLOOKUP(globals d)key.
Proof.
intros D start Site Later(Stable&Checks).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yak _ _ Checks _ _ _ _ Cs Stable Full)).
symmetry;exact(proj2(Yak _ _ Checks _ _ _ _ Cs Stable From)).
Qed.

Theorem Ygi3 input ctxt s0 k d s en t bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA d ->
reached YA d(Yh guestFn_destroy_storage)en ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Ycb en bs tx msg fence first ca ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
evaluate(Yh guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first/\
Ycb t bs tx msg fence first ca/\YK9 en t bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros D start builder Site Path Eq(ws&item&L&_&_&_&_&_&_&Seed)
M(R&Ix&Order&Links)Key SK Before After Run.
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(h&old&fresh&warm&_&_&_&_&_&_&_&_&B&_).
destruct(Ylp input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
pose proof(YgUR en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(Y3O en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as(T&I&F&A&High&Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(Yb9 en t bs tx msg fence first ca(fun owns H=>proj1(proj2 Step owns H))Key).
Qed.
End Qya.

Module Qbec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBd Qgu QT QU Qbm QxI QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.



Import QZ1 QDW Qke.

Definition Ygi4(t:S)r(stop:S) (o:option(result 64)):Prop:=
forall(fin:S) (child:option(result 64)),Yl stop=Yl fin ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists v,child=Some(panSem.Return v)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\child=o) ->
Yl t=Yl fin/\
((exists v w,child=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,child=Some(Exception(strlit "EvmErr")ex) /\r=child).

Lemma Ygi5(s t:S)r:
Ya s(strlit "started")(n2w 1) ->evaluate(QDW.after_started,s)=(r,t) ->
Yl t=Yl s/\exists v,r=Some(panSem.Return v).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[QDW.after_started evaluate_body]in E.
rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya in H;rewrite H in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as<- <-;split;[reflexivity|eexists;reflexivity].
Qed.

Lemma Ygi6(t u en mid stop:S)r o:
Y0L u en mid t r ->evaluate(YbB,en)=(o,mid) ->
Yl mid=Yl stop ->Ygi4 t r stop o.
Proof.
intros Outcome Run Eq fin child End Flow.
destruct Outcome as[(ex&R&G&F)|(v&w&G&Tail&F)];rewrite Run in G;injection G as E.
- rewrite R in E;subst o;split;[exact(eq_trans F(eq_trans Eq End))|].
destruct Flow as[(Bad&_)|(x&X&C)];[discriminate|right;exists x;now rewrite C,R].
- subst o;destruct Flow as[(A&x&X)|(ex&Bad&_)];[|discriminate].
injection A as ->.
destruct(Ygi5(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)mid))_ _ ltac:(unfold Ya,set_var;cbn;try rewrite FLOOKUP_UPDATE;reflexivity)Tail)
as(H&y&Y).
split;[refine(eq_trans F(eq_trans H _));exact(eq_trans Eq End)|left;exists x,y;auto].
Qed.
End Qbec.

Module Qbed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QFa Q5h Q0S Qb6 Q82 Qbdh Qbck QY QZ Qap QN.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.


Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma Ygi7(s pre u a:S)ev rec tail:
YH ev ->w2n rec+104<=w2n ev ->YoD pre ev rec ->
YAt s pre ev rec ->
(forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i) ->
Ygfn bs tx msg fence first ev rec tail s ->
Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->
Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w u ->
(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory pre q) ->
(forall i,i=168 \/i=176 \/i=88 ->Yj u ev i=Yj pre ev i) ->
(forall q,w2n rec<=w2n q ->memory a q=memory u q) ->
Ym1 u a bs tx msg fence first ->
Ygfn bs tx msg fence first ev rec tail a.
Proof.
intros Fr Gap Between Up Handles Save
((_& (_&ap&bp&Lp) &_&_&_) &_)
(((Reg&_&_&Field) & (_&au&bu&Lu) &_&Msg&High) &_)
Band Slots After(Keep&Words&_).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Ev:forall i,i<=176 ->Yj a ev i=Yj u ev i).
{ intros i I;apply After;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Ygfo bs tx msg fence first ev rec tail s a Save _
(YeL _ _ _ _ _ _ _ _(Y1O _ _ _ _ _ _ _ Reg)Keep)_).
- destruct Up as(_&Records&Logs&Old).
split;[intros q B;exact(eq_trans(After q ltac:(lia))(High q B))|].
assert(Inside:forall q,w2n rec<=w2n q<w2n ev ->memory a q=memory pre q).
{ intros q I;exact(eq_trans(After q(proj1 I))(Band q I)). }
split.
+intros i I;refine(eq_trans _(Records i I));apply Inside.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+split.
*intros l L i I;refine(eq_trans _(Logs l L i I)).
destruct(Between l(eq_trans(Old 88(or_introl eq_refl))L))as(B&T).
apply Inside;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
*intros i I;rewrite Ev by(cbn in I;lia).
destruct I as[<-|[<-|I]].
-- rewrite Slots by lia;apply Old;now left.
-- exact Field.
-- rewrite Slots by(cbn in I;lia);apply Old;right;right;exact I.
- intros i I;refine(eq_trans(Words i I)_).
destruct I as[<-|I];[exact Msg|].
refine(eq_trans(YVc pre u ev msg(proj2(proj2 Lp)) (proj2(proj2 Lu))
(fun j J=>Slots j ltac:(lia))i ltac:(cbn in I;lia)) (Handles i(or_intror I))).
Qed.
End Setup.
End Qbed.

Module Qbee.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeR QZ1 Qhh QBY Q0S Qar QU Qb3 Qap Qm5 QJ Qnx Qaa QN QdF Qbec Qbb7 Q5h QY Qh7 QZ QbY QaF QbP Qi8 QFa Qb6 Qbdh Qbed.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).



Definition Ygi8(a:S)ev rec:Prop:=
(forall y,Yay y ev rec ->
(forall q,w2n rec<=w2n q ->memory y q=memory a q) ->
Ym1 a y bs tx msg fence first ->YB1 bs tx msg fence first y) /\
YB1 bs tx msg fence first a/\YoD a ev rec/\
Yj a ev 216=panSem.Word(n2w 0) /\
exists tail root stack,YaK a ev rec tail/\nested_frames root stack((ev,rec)::tail) /\
Ygfn bs tx msg fence first ev rec tail a.

 
Theorem Ygi9 h t second r:
Yghd s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after stop o ev rec ca sender,Ygi4 t r stop o/\
reached(creation_body second)h(nonce_tail false)after/\
evaluate(nonce_tail false,after)=(o,stop) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
YH ev/\w2n rec+104<=w2n ev/\Yay after ev rec/\
Ybu after bs pl rows n bo arr tx log builder msg fence first/\
Ya after(strlit "sender_address")sender/\YcL bs sender/\
Ya after(strlit "contract_address")ca/\Ycb after bs tx msg fence first ca/\
~YcL bs ca/\
(Ye2 after tx 8 20 ca/\Ye2 after bs 72 20 ca) /\
Ygi8 after ev rec.
Proof.
intros(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&
_&_&_&_&At&Out&Setup&Generic&Flow&_&Fr&Gap&Pre&_&_&_&Post&_&Back& (LivePost&Rec&_&_&Log&Zero) &
prior&ca&_&LiveP&Hp&Al&_&_&_&_&_&_&
entry&after&stop&sender&LiveU&Record&Fields&R&Tables&Stack&High&Heap&CA&Sender&Key&Next&Run&Final).
pose proof LiveP as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgVh prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(Ygi6 _ _ _ _ _ _ _ Out Generic(eq_trans Back Final))|].
split;[exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
split;[exact(YgVi after bs tx msg fence first ca Owner)|].
split;[exact(Yk3 after bs tx msg fence first ca Owner(proj1(proj2 Tables)))|].
destruct Setup as(p&c&_&_&_&Old&_&_&_&_&_&Between&
(tail&root&stack& (_&_&Chain) &Nest&hp&_&_&_&_&_&Up&Handles&Save) &LivePre&_&_&Commit&_).
pose proof(proj1 Pre)as(E&C&_);pose proof(proj1 Old)as(E' &C' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite C in C';injection C' as<-.
assert(Band:forall q,w2n rec<=w2n q<w2n ev ->memory entry q=memory pre q).
{ intros i I;exact(eq_trans(Record i I)(Rec i I)). }
assert(Keep:forall i,i<=96 ->Yj entry rec i=Yj pre rec i).
{ intros i I;apply Band;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
assert(Resume:=Commit entry).
assert(Fixed:forall i,i=168 \/i=176 ->Yj entry ev i=Yj pre ev i).
{ intros i I;exact(eq_trans(Fields i(or_introl I))(Log i(or_introl I))). }
split.
{ intros y Sy Hy(Ky&My&Links).
destruct Heap as(Ka&Ma&_).
refine(Resume y LiveU Keep Fixed Sy(fun q B=>eq_trans(Hy q B)(High q B))_).
exact(conj(YeL _ _ _ _ _ _ _ _ Ka Ky)
(conj(fun i I=>eq_trans(My i I)(Ma i I))Links)). }
split.
- exact(Resume after LiveU Keep Fixed Stack High Heap).
- assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+intros l L;rewrite Hi,Fields,(Log 88(or_intror eq_refl))in L by lia;exact(Between l L).
+split;[rewrite Hi,Fields by lia;exact Zero|].
exists tail,root,stack;split.
2:{ split;[exact Nest|].
refine(Ygi7 bs pl rows n bo arr tx log buf address msg fence first lo
s pre entry after ev rec tail Fr Gap Between Up Handles Save LivePre LiveU Band _ High Heap).
intros i I;exact(eq_trans(Fields i ltac:(lia))(Log i ltac:(lia))). }
pose proof(proj1 Stack)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(Ypy pre after ev rec _ _ Chain(proj1(YpO _ _ _ _ _ Nest))_).
intros q([(i&Small& ->)|Above] &_).
*rewrite High;[apply Keep;lia|rewrite Yq by(pose proof(w2n_lt ev);lia);lia].
*rewrite High by lia.
destruct LivePre as((_&_&_&_&Hpre) &_).
destruct LiveU as((_&_&_&_&Hu) &_).
exact(eq_trans(Hu q Above)(eq_sym(Hpre q Above))).
Qed.
End Loss.
End Qbee.

Module QRy.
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
Import Q2q QBd Qup QkQ Qqa QY QT QU QQ Qaw Qbm QJ Qac QN QnE.
Open Scope N_scope.


Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Lemma YgiA(x:S)vs ls rt sender ca:
extra.OPT_MMAP(eval x)Yghi=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya x(strlit "sender_address")sender ->Ya x(strlit "contract_address")ca ->
Ya(set_locals ls(dec_clock x))(strlit "caller")sender/\
Ya(set_locals ls(dec_clock x))(strlit "current_target")ca.
Proof.
intros Args Look Caller To.
cbn[Yghi extra.OPT_MMAP eval]in Args.
rewrite Caller,To in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
split;reflexivity.
Qed.

Theorem YgiB(x z:S)ev sp fp ca sender r:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->
Ya x(strlit "contract_address")ca ->Ya x(strlit "sender_address")sender ->
Ya x(strlit "child_mark")sp ->Ya x(strlit "child_mem_mark")fp ->
YqE r ->evaluate(Y4T,x)=(r,z) ->
exists m site last,reached Y4T x YUp site/\
Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\
Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\
memaddrs x m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\
globals site=globals x|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender/\Yj site m 32=panSem.Word ca/\
Yj site m 152=Yj x ev 168/\Yj site m 160=Yj x ev 176/\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory x a) /\
evaluate(YUp,site)=(r,last) /\Yl z=Yl last.
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark Flow Run.
destruct(Yghh x z _ _(strlit "child_message")Yghi YUp r(proj1 M)
ltac:(vm_compute;reflexivity)Flow Run)as(b&ls&rt&t&val&last&Entry&Body&Shape&Ty&Tail&End).
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YJa(dec_clock x)vs b ls rt Fn)as(-> &gas&bank&Typed).
destruct(YgiA x vs ls rt sender ca Args Fn Sender Ca)as(Caller&To).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yd58 en t ev fp sp gas bank val(proj1 M)E Sp Fp Ord Parent Roof Typed Body)
as(m& -> &Valid&Low&High&A&B).
destruct(YgNL en t fp sp gas bank sender ca(ValWord m)
(proj1 M)Sp Fp Ord Typed Caller To Body)as(m' & [= <-] &From&Dest).
destruct(YP7 en t fp sp(ValWord m) (proj1 M)Sp Fp Ord Body)as(m' & [= <-] &_&_&Globals).
destruct(YVK en t fp sp gas bank(ValWord m)
(proj1 M)Sp Fp Ord Typed Body)as(region&Above&Limit&Outside).
exists m,(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)),last.
split;[exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Body Shape Ty))|].
split;[|split;[|split;[|split]]].
1-4:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B(conj _(conj Tail End)))))))))).
intros a H;apply Outside;unfold Yxa;lia.
Qed.
End QRy.

Module Qbef.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeR QZ1 Qhh QBY Q0S Qar QU Qb3 Qap Qm5 QJ Qnx Qaa QN QdF Qbi Qbee QBd QRy Qb6 QmS QoA Qbh QQ Qac QY QZ QT Qab Qbec.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).




Theorem YgiC h t second r:
mapped h ->Yghd s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m site last o,Ygi4 t r last o/\
reached(creation_body second)h(nonce_tail false)after/\
reached(nonce_tail false)after YUp site/\
YqE o/\evaluate(YUp,site)=(o,last) /\
Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\
Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\
scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\
globals site=globals after|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender/\Yj site m 32=panSem.Word ca/\
Yj site m 152=Yj after ev 168/\Yj site m 160=Yj after ev 176/\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\
YH ev/\w2n rec+104<=w2n ev/\Yay after ev rec/\
Ybu after bs pl rows n bo arr tx log builder msg fence first/\
YcL bs sender/\Ycb site bs tx msg fence first ca/\
~YcL bs ca/\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
Ygi8 bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(Ygi9 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Loss)
as(a&stop&o&ev&rec&ca&sender&Return&Path&Run&Flow&Fr&Gap&Stack&Tables&Sender&Key&Ca&New&NotLow&_&Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(Yghl a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)
as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YgiB x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj NotLow(conj Sp(conj Fp Family)))))))))).
refine(Yb9 a site bs tx msg fence first ca _ New).
intros owns R.
refine(YiS a site bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Loss.
End Qbef.

Module Qbeg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBd Qgu QT QU Qbm QxI QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Definition create_args:list(exp 64):=[
Var Local(strlit "cm");panLang.Const(n2w 2);Var Local(strlit "child_mark");
Var Local(strlit "child_mem_mark");Var Local(strlit "new_account_charged");panLang.Const(n2w 0);
panLang.Const(n2w 0);Var Local(strlit "contract_address")].
Local Example create_call:YUp=
Seq(panLang.Call(Some(None,None))(strlit "start_child")create_args)(panLang.Return(panLang.Const(n2w 1))).
Proof. reflexivity. Qed.

Theorem YgiD(s t:S)m sp fp ca r:
code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "child_mark")sp ->
Ya s(strlit "child_mem_mark")fp ->Ya s(strlit "contract_address")ca ->
YqE r ->evaluate(YUp,s)=(r,t) ->
exists en fin o,reached YUp s(Yh guestFn_start_child)en/\
Yl en=Yl s/\Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\
Ya en(strlit "child_mark")sp/\Ya en(strlit "child_mem_mark")fp/\
Ya en(strlit "out_start")(n2w 0) /\Ya en(strlit "out_size")(n2w 0) /\
Ya en(strlit "contract_address")ca/\YiP en YfD/\
evaluate(Yh guestFn_start_child,en)=(o,fin) /\Yl t=Yl fin/\
((r=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,o=Some(panSem.Return rv)) \/
exists ex,r=Some(Exception(strlit "EvmErr")ex) /\o=r).
Proof.
intros C Cm Sp Fp Ca Flow E.
rewrite create_call in E|-*.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in E.
cbn[evaluate_body]in E.
assert(Good:forall e,r=Some e ->(exists v,e=panSem.Return v) \/exists ex,e=Exception(strlit "EvmErr")ex).
{ intros e Eq;destruct Flow as[(v&H)|(ex&H)];rewrite Eq in H;injection H as ->;eauto. }
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as H _;destruct(Good _(eq_sym H))as[[? Bad]|[? Bad]];discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|injection E as H _;destruct(Good _(eq_sym H))as[[? Bad]|[? Bad]];discriminate].
destruct(clock s=?0)eqn:Tick;[injection E as H _;destruct(Good _(eq_sym H))as[[? Bad]|[? Bad]];discriminate|].
apply N.eqb_neq in Tick.
assert(Entry:QJ.entry_call s(strlit "start_child")create_args p ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[o z]eqn:Body.
pose proof(Yb6H s vs p ls rt C L)as Keys.
cbn[create_args extra.OPT_MMAP eval]in A;rewrite Cm,Sp,Fp,Ca in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))eqn:Charged in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C,Yb6G in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
eexists;exists z,o;split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)]. }
do 8(split;[reflexivity|]).
split;[exact Keys|split;[exact Body|]].
destruct Flow as[(value& ->)|(ex& ->)].
- destruct o as[res|];[destruct res|];try discriminate E.
destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as<- <-;split;[reflexivity|left;split;[reflexivity|eauto]].
- destruct o as[res|];[destruct res|];try discriminate E.
+destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;discriminate E.
+injection E as -> -> <-;split;[reflexivity|right;exists ex;auto].
Qed.
End Qbeg.

Module Qbeh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeR QZ1 Qhh QBY Q0S Qar QU Qb3 Qap Qm5 QJ Qnx Qaa QN QdF Qbi Qbee QBd QRy Qb6 QmS QoA Qbh QQ Qac QY QZ QT Qab Qbef Qbeg QxI Qgu QAe Qbec.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).





Theorem YgiE h t second r:
mapped h ->Yghd s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m en fin o,
Yl t=Yl fin/\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h(nonce_tail false)after/\
reached(nonce_tail false)after(Yh guestFn_start_child)en/\
YqE o/\evaluate(Yh guestFn_start_child,en)=(o,fin) /\
Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\
Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\
Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\
Ya en(strlit "out_size")(n2w 0) /\YiP en YfD/\
scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\
globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\
Yj en m 16=panSem.Word sender/\Yj en m 32=panSem.Word ca/\
Yj en m 152=Yj after ev 168/\Yj en m 160=Yj after ev 176/\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
YH ev/\w2n rec+104<=w2n ev/\Yay after ev rec/\
Ybu after bs pl rows n bo arr tx log builder msg fence first/\
YcL bs sender/\Ycb en bs tx msg fence first ca/\
~YcL bs ca/\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
Ygi8 bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(YgiC s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)
as(a&ev&rec&ca&sender&sp&fp&m&site&last&v&Return&Path&Next&Flow&Tail&
Cm&Ca&Ms&Fs&Low&Bound&Room&Parent&G&From&To&A&B&Outside&Fr&Gap&
Stack&Tables&Key&New&Bad&Ptr).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Msite.
destruct(YgiD site last m sp fp ca v(proj1 Msite)Cm Ms Fs Ca Flow Tail)
as(en&fin&o&At&Eq&Msg&Kind&Mark&Mem&Start&Size&Contract&Scalar&Run&End&Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back&Exit).
split;[exact Back|split;[exact Exit|]].
split;[exact Path|split;[exact(Yn _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_&V)|(ex& -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal(@memory 64 _)Eq:memory en=memory site)as W.
unfold Yj;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj Bad Ptr))))))).
exact(Yb9 site en bs tx msg fence first ca(Ya1 site en _ _ _ _ _ Eq)New).
Qed.
End Loss.
End Qbeh.

Module QPc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA Qbd QakG Qbh QQq QJ Qbj QN QdF QdB QaQ Qad Qee Qbi QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import Parameters.
Import ListNotations.

Lemma YgiF {F}(x t:state 64 F)root site bs pl rows n bo arr tx log builder msg fence first(m fp sp:word 64):
reached root x site t ->
Ybu x bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals x|+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory t a=memory x a) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Path(R&Ix&Order&Links)Gl Low Outside.
pose proof(YbD _ _ _ _ Path)as Dom.
pose proof(Qbh.reached_byte_order _ _ _ _ Path)as Byte.
assert(Keys:forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k K;rewrite Gl,FLOOKUP_UPDATE;destruct K as[<-|[<-|[<-|[]]]];reflexivity. }
pose proof R as(hp&_&_&_&H&Al&Hi&BT&_).
assert(P:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory x a).
{ intros;apply Outside;left;change(w2n hp<=scratchStart)in Hi;lia. }
split.
- apply(YVb x t bs pl rows n bo arr tx log builder msg fence first hp hp R H P Al(conj(N.le_refl _)Hi));try assumption;apply Keys;cbn;auto.
- split.
+destruct Ix as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ydg6 x t bs pl rows n bo arr tx log builder msg fence first hp hp false(Build_record_table 8 20 24 32)a R H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra(N.le_refl _)Dom Byte(fun a L _=>Keep a L))as(As&Ar).
destruct(Ydg6 x t bs pl rows n bo arr tx log builder msg fence first hp hp true _ b R H Bin ltac:(change(72+8<=80);lia)Sb Rb(N.le_refl _)Dom Byte(fun a L _=>Keep a L))as(Bs&Br).
split;[exists hp,a;exact(conj P(conj As(conj Ar Wa)))|exists hp,b;exact(conj P(conj Bs(conj Br Wb)))].
+assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(YTo x t bs pl rows n bo arr tx log builder msg fence first
hp hp bs 80 R H P(N.le_refl _)Own BT Dom Byte(fun a Lo _=>Keep a Lo))as(Cells&Transfer).
split.
*apply(YhD x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
*intros spec Member;exact(Transfer spec Member(Links spec Member)).
Qed.
End QPc.

Module Qbei.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.


Import QOe QSR Qa2 QC0 Qel QDz QdZ Qpt QjB Qrj Qxx Qm0 QyU QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 Qac Qag Qdv Qah Qay QlW Qqg QcD QbK QQ5 Q29 QwB.

Import QbQW Qrw QrI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YgiG {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YH parent ->Ygq e parent ->
Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e Yd4 ds ->memory ds=memory e ->
evaluate(YhR,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e Yd4 ds ->memory ds=memory e ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e Yd4 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
YF u parent/\Yj u parent 16=Yj e parent 16/\Yj u parent 232=Yj e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(Yftk e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Ygq ds parent)
by(apply(Yftl e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yj ds parent 144=panSem.Word rd)by(unfold Yj;rewrite Mem;exact R144).
assert(R216d:Yj ds parent 216=panSem.Word cp)by(unfold Yj;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfTp ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
split;[exact(YHP _ _ _ K Evds)|split;unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJa;auto 20)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfTq ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
split;[exact(YHP _ _ _ K Evds)|split;unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJa;auto 20)),Mem;reflexivity]].
Qed.

Theorem YgiH {F}(e u:state 64 F)q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Ycr sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16/\Yj mid parent 232=Yj e parent 232) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e Yd4 ds ->
evaluate(YhR,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e Yd4 ds ->
evaluate(Ydd,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e Yd4 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
YF u parent/\Yj u parent 16=Yj e parent 16/\Yj u parent 232=Yj e parent 232.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg7q e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room& (hp&Hp&Hpl) &Hmid&Hcap).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Ygq x parent)
by(apply(Yftl mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:YqZ x parent prev)by exact(YfTz mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg7x sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yo x hp)by(unfold Yo;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfTv x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
split;[exact(YHP _ _ _ K Evx)|split;unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJa;auto 20)),Memx;exact Hcap]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydd _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YQ _ _ _ _ Ea Mx)as Ma.
destruct(Yg7u a y parent ew(proj1 Ma)(YHP _ _ _ Ka Evx)Fr(YfTo _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg7t y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfTS x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfTY _ _ _ _(YfTW _ _ _ Pa)Wy a0 H0). }
assert(K:YTd x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfTn _ _ _ Ka Ky k I). }
split;[exact(YHP _ _ _ K Evx)|split;unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJa;auto 20)),Memx;exact Hcap]].
Qed.

Theorem YgiI {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YH parent ->Ygq e parent ->
Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e Yd4 ds ->memory ds=memory e ->
evaluate(YhR,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e Yd4 ds ->memory ds=memory e ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Ycr sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16/\Yj mid parent 232=Yj e parent 232) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e Yd4 ds ->
evaluate(YhR,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e Yd4 ds ->
evaluate(Ydd,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
YF u parent/\Yj u parent 16=Yj e parent 16/\Yj u parent 232=Yj e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(YgiG e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;
exact(YgiH e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Qbei.

Module QL6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbJ QaF QJ Qaf QN QT QP1 QoA Qap QZ QbU QQ ProtectedGlobal Qah Qe8 QdW QcR Qbg Qag QeA Qeu QfF QiA QvN Qnf QRb Qdv Qce Qa2 Qao Qaa Qbw QbX QlW QaU QY Qxp.
Import panSem.
Import QiA Qoa QcH Qe2 QOQ Q75 QdP QG QhT QpP Qbh.
Import Qxw QRM QQz QGX QMu QPh QEz Qbw Qbq QaU QaF QbF QU QN QT Qaf Qab QQ Qoy QdB QaC QkU QY QaJ ProtectedGlobal QP1 QoA Qao QaA Qar QbU Qhz Qnf QlW QbI Qbg Qad Qae QaH Qac Qap.
Import QP6 Qb5C Q94 QOX QaO QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz Qak QcX QaN Qag QbDB Qe8 Qax Qah Qdv Qci QhB QcR Q0K QJ Qa2 Q6n Qaa Q8R Qpt QjB QaP Q5R QzP.
Import lemmas.
Import QT QN QU Qbm QdQ Qi3 Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW.
Import extra.
Import QbAX Q78 Q9e Qnf Qh7 QMu QhT QRb Qqx Qox Qd9.

Import QbQS QQF Qzj QPh Qxp QAA.


Import QOe QSR Qa2 QC0 Qel QDz QdZ Qpt QjB Qrj Qxx Qm0 QyU QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 Qac Qag Qdv Qah Qay QlW Qrw Qqg QcD QbK QQ5 Q29 QwB QrI QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QjV QlH.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ QtB Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QdL QbU Qbm QdQ Qi3 Qjq.


Import QaG Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QyU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qkw Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL QdZ Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD Qbz QcA Qc0 Qxx ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT QBF Qbi Qde Qcn QrV Qau.



Import Q8g QRn Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk Qda QaV QbQl QbQn Q29 QAY QuU Qnm Qab Qae QaJ QZ Qdn QbC QbB Qcm Qa4 Qaj QpG Qqc Qah Qce QkB Qaa QaL QbP QbY QQa QyA Qba QaJs Qjv QaF Qbn Qai QlQ QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU Qap QxI Qam QxO Qgu Qag QQ QEW QOa QbF.

Import Qpt QcZ Qbu QbX Qrg QDk Qkn QSx QjB QCI QadJ QaU Qji QbI QaX Qbe Qay QY Qdh Qac Qak Qcx QaD QbL QeZ Qd1 QnV Qjo Qc4 QiN Qep QJ QN QG Qps Qy8 Qb4 Qat QaE QT Qaf QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe.
Import ffi.
Import QT QN Qaa QJ QY6 QlH QqE Qwe Qkw QBF Qaf QaMd Qxx QbQo QN5 QWN QQ Qap QbY Qbi Qba QaP Qak QaG QqA QY QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 Qj6 QcO Qcm QiN QAY QbQW Qrw QrI QwT Qbei Q0m.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma YgiJ(fin:state 64 HostMemory.HostMemory)child rec parent prev:
YEK fin child rec parent prev ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Ycr sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232) ->
Yg9l fin.
Proof.
intros(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Cr.
exact(Yg9s fin parent sp cap H1 H7 H19 H20 H21 H22
(fun q u args L C=>YgiI fin u q args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L C)).
Qed.
End QL6.

Module Qbej.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.


Import QOe QSR Qa2 QC0 Qel QDz QdZ Qpt QjB Qrj Qxx Qm0 QyU QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 Qac Qag Qdv Qah Qay QlW Qqg QcD QbK QQ5 Q29 QwB.

Import QbQW Qrw QrI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YgiK {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YH parent ->Ygq e parent ->
Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e Yd4 ds ->memory ds=memory e ->
evaluate(YhR,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e Yd4 ds ->memory ds=memory e ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e Yd4 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
YF u parent/\Yj u parent 16=Yj e parent 16/\Yj u parent 232=Yj e parent 232/\Yj u parent 8=Yj e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(Yftk e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Ygq ds parent)
by(apply(Yftl e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yj ds parent 144=panSem.Word rd)by(unfold Yj;rewrite Mem;exact R144).
assert(R216d:Yj ds parent 216=panSem.Word cp)by(unfold Yj;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfTp ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
split;[exact(YHP _ _ _ K Evds)|split;[|split];unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJa;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdJa;left;reflexivity)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfTq ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
split;[exact(YHP _ _ _ K Evds)|split;[|split];unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJa;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdJa;left;reflexivity)),Mem;reflexivity]].
Qed.

Theorem YgiL {F}(e u:state 64 F)q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Ycr sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16/\Yj mid parent 232=Yj e parent 232/\Yj mid parent 8=Yj e parent 8) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e Yd4 ds ->
evaluate(YhR,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e Yd4 ds ->
evaluate(Ydd,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e Yd4 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
YF u parent/\Yj u parent 16=Yj e parent 16/\Yj u parent 232=Yj e parent 232/\Yj u parent 8=Yj e parent 8.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg7q e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room& (hp&Hp&Hpl) &Hmid&Hcap&Hbase).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Ygq x parent)
by(apply(Yftl mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:YqZ x parent prev)by exact(YfTz mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg7x sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yo x hp)by(unfold Yo;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfTv x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
split;[exact(YHP _ _ _ K Evx)|split;[|split];unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJa;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdJa;left;reflexivity)),Memx;exact Hbase]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydd _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YQ _ _ _ _ Ea Mx)as Ma.
destruct(Yg7u a y parent ew(proj1 Ma)(YHP _ _ _ Ka Evx)Fr(YfTo _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg7t y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfTS x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfTY _ _ _ _(YfTW _ _ _ Pa)Wy a0 H0). }
assert(K:YTd x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfTn _ _ _ Ka Ky k I). }
split;[exact(YHP _ _ _ K Evx)|split;[|split];unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJa;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdJa;left;reflexivity)),Memx;exact Hbase]].
Qed.

Theorem YgiM {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->
YH parent ->Ygq e parent ->
Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yh guestFn_finish_child)e Yd4 ds ->memory ds=memory e ->
evaluate(YhR,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)e Yd4 ds ->memory ds=memory e ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)e Ycr sn ->Yl sn=Yl e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16/\Yj mid parent 232=Yj e parent 232/\Yj mid parent 8=Yj e parent 8) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e Yd4 ds ->
evaluate(YhR,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)e Yd4 ds ->
evaluate(Ydd,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
YF u parent/\Yj u parent 16=Yj e parent 16/\Yj u parent 232=Yj e parent 232/\Yj u parent 8=Yj e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(YgiK e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;
exact(YgiL e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Qbej.

Module EndsPush.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Import lemmas.
Import finite_map.
Import SourceSemantics.
Import asm.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu QI8 QVu Qk4 QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QbD QjV QlH.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qby QJI QBM QFG QKp QFg QBn QhE QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QbG Qcl Qbs Qbj Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw Q7x QSD.

Import QtB QGi QBl Q5G QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa QOQ Q75 QdP QhT QpP Qxw QRM QQz QGX QEz Qoy QaC QkU Qar QaH QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP Qi3 Qjq.
Import QcW ProtectedGlobal.
Import QdB Qf4 Qkr QkD QdL Qe2 Qa8 QeZ Qlu Qj7 Qd4.
Import Qui Qgl QjR QkW QkF Qa3 Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU Qc0 QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QqL Qbu QdZ Qsc.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW QbAX Q78 Q9e Qh7 QMu QhT QRb Qqx Qd9.

Import QbQS QQF QPh Qxp Qkr Qgl QGX.



Import QSR QDz QBj Qd4 Qeo QbF Qd8 Qqg QcD QbK QQ5 QdL QbU Qbm QdQ Qi3 Qjq Qep QaL QaJ QaX Qac.


Import QaG Qay Qa0 Qat QaE Qgv Qll Qa3 QaP QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f Qpe QeX Qx0 QakU Qy8 QyU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qkw Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 Qpt QvX QU QpO QaF QZ Qap Qbn QY Qa2 QbQD QJ QQ QT QN Qaa Qab Qbz QcA Qc0 Qxx ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi QlQ Qde Qcn QrV Qaj Qau Qai.


Import QbI Qak Qae Q8g QRn Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk Qda QaV QbQl QbQn QkB Q29 Qcx QAY.
Import ffi.
Import QT QN Qaa QJ QY6 QlH QqE Qwe Qkw QBF Qaf QaMd Qxx QbQo QN5 QWN QQ Qap QiN QbY Qbi Qba QaP Qak QaG QqA QY QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 Qah Qa2 Qa0 Q0m QaD.
Open Scope N_scope.

 
Fixpoint ends_push(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "stack_push")
|Seq _ b=>ends_push b
|If _ a b=>ends_push a&&ends_push b
|Dec _ _ _ a=>ends_push a
|DecCall _ _ _ _ a=>ends_push a
|_=>false end.

Section EndsPush.
Context {F:Type}(root:prog 64)(fin:state 64 F)(parent sp:word 64).
Hypothesis Site:forall u args z,lreach root fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->Yj z parent 16=panSem.Word(sp+n2w 1)%w.

Theorem YgiN(x:prog 64*state 64 F):lreach root fin(fst x)(snd x) ->ends_push(fst x)=true ->
forall w,evaluate x=(None,w) ->Yj w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros R Q w E.
assert(Go:forall q u,lchild p s q u ->ends_push q=true ->forall w',evaluate(q,u)=(None,w') ->Yj w' parent 16=panSem.Word(sp+n2w 1)%w).
{ intros q u C Qq w' Eq;exact(IH(q,u)(YL9 _ _ _ _(Yvb _ _ _ _ C))(lrs _ _ _ _ _ _ R C)Qq w' Eq). }
clear IH;destruct p;cbn[ends_push]in Q;try discriminate Q.
all:lazymatch type of E with
|evaluate(Dec ?x ?sh ?e ?a,_)=_=>
pose proof E as E0;destruct(YdU _ _ _ _ _ _ E)as(val&u&V&Ea& ->);
rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite ?fix_clock_evaluate in E0;rewrite V in E0;
destruct(bool_decide _)eqn:S in E0;[apply bool_decide_spec in S|discriminate E0];
exact(Go a(set_var x val s)(l_dec x sh e a s val V ltac:(first[exact S|exact(eq_sym S)]))Q u Ea)
|evaluate(Seq ?a ?b,_)=_=>
destruct(Ya4 _ _ _ _ E)as(m&Ea&Eb);exact(Go b m(l_seqr a b s m Ea)Q w Eb)
|evaluate(If ?g ?a ?b,_)=_=>
apply Bool.andb_true_iff in Q as[Qa Qb];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;
destruct(eval s g)as[[[wd]| | ]|]eqn:G;try discriminate E;
pose proof(l_branch g a b s wd G)as C;
destruct(negb _)in C,E;[exact(Go a s C Qa w E)|exact(Go b s C Qb w E)]
|evaluate(DecCall ?k ?sh ?f ?args ?a,_)=_=>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E;
destruct(_&&_)%bool eqn:Sh;[|discriminate E];
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2;
destruct(evaluate(a,_))as[r' last]eqn:Body in E;injection E as -> <-;
exact(Go a _(l_cont k sh f args a s b ls rt val z(ex_intro _ vs(conj A(conj L Ck)))Run
ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)]))Q last Body)
|evaluate(panLang.Call ?o ?f ?args,_)=_=>
destruct o as[[d h]|];[|discriminate Q];destruct d;[discriminate Q|];destruct h;[discriminate Q|];
apply bool_decide_spec in Q;subst f;exact(Site s args w R E)
end.
Qed.
End EndsPush.
End EndsPush.

Module Qbek.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu QI8 QVu Qk4 QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QbD QjV QlH.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qby QJI QBM QFG QKp QFg QBn QhE QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QbG Qcl Qbs Qbj Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw Q7x QSD.

Import QtB QGi QBl Q5G QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa QOQ Q75 QdP QhT QpP Qxw QRM QQz QGX QEz Qoy QaC QkU Qar QaH QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP Qi3 Qjq.
Import QcW ProtectedGlobal.
Import QdB Qf4 Qkr QkD QdL Qe2 Qa8 QeZ Qlu Qj7 Qd4.
Import Qui Qgl QjR QkW QkF Qa3 Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU Qc0 QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QqL Qbu QdZ Qsc.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW QbAX Q78 Q9e QlW QbX Qnf Qh7 QbF QMu QhT Qa2 QRb Qdv Qqx Qox Qd9 Qao QbQS QQF QPh Qxp QAA QbQT Qzj Qkr Qgl Qeo QdL QGX QbQV.
Open Scope N_scope.

 
Theorem YgiO {F} (s t:state 64 F)ev base capacity sp ret:
mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n capacity<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\Yj t ev 8=panSem.Word base/\Yj t ev 232=panSem.Word capacity/\Yj t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Gap Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycf _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUM _ _ _ s t sp _(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUM _ _ _ x u capacity _(YeI x ev 232 capacity Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord capacity)x)in Body.
assert(S:Ya y(strlit "sp")sp/\Ya y(strlit "cap")capacity)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as(S&C).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
rewrite S,C in Body;cbn[ValWord word_cmp]in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true)by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn[negb]in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body;rewrite S in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(sp=n2w 1024))eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity)in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(YbUS y v ev base sp capacity ret M Fr Ev Base Cap S Gap Room Wid Body)as(Gl&Slot&C' &H).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
split;[exact(eq_trans Globals Gl)|unfold Yj in*;rewrite Mem;auto].
Qed.

 
Lemma YgiP {F}(x z:state 64 F)args body ls rt rv ev base sp cap:
mapped x ->YH ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
Yj x ev 8=panSem.Word base ->Yj x ev 16=panSem.Word sp ->Yj x ev 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n ev ->
QJ.entry_call x(strlit "stack_push")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->
globals z=globals x/\Yj z ev 8=panSem.Word base/\Yj z ev 232=panSem.Word cap/\Yj z ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev B S C Room Lim Gap Enter Run.
destruct(YCU x args body ls rt(proj1 M)Enter)as(-> &Width).
exact(YgiO(set_locals ls(dec_clock x))z ev base cap sp rv M Fr Ev B S C Room Lim Gap Width Run).
Qed.
End Qbek.

Module Qbel.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbJ QaF QJ Qaf QN QT QP1 QoA Qap QZ QbU QQ ProtectedGlobal Qah Qe8 QdW QcR Qbg Qag QeA Qeu QfF QiA QvN Qnf QRb Qdv Qce Qa2 Qao Qaa Qbw QbX QlW QaU QY Qxp.
Import panSem.
Import QiA Qoa QcH Qe2 QOQ Q75 QdP QG QhT QpP Qbh.
Import Qxw QRM QQz QGX QMu QPh QEz Qbw Qbq QaU QaF QbF QU QN QT Qaf Qab QQ Qoy QdB QaC QkU QY QaJ ProtectedGlobal QP1 QoA Qao QaA Qar QbU Qhz Qnf QlW QbI Qbg Qad Qae QaH Qac Qap.
Import QP6 Qb5C Q94 QOX QaO QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz Qak QcX QaN Qag QbDB Qe8 Qax Qah Qdv Qci QhB QcR Q0K QJ Qa2 Q6n Qaa Q8R Qpt QjB QaP Q5R QzP.
Import lemmas.
Import QT QN QU Qbm QdQ Qi3 Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW.
Import extra.
Import QbAX Q78 Q9e Qnf Qh7 QMu QhT QRb Qqx Qox Qd9.

Import QbQS QQF Qzj QPh Qxp QAA.


Import QOe QSR Qa2 QC0 Qel QDz QdZ Qpt QjB Qrj Qxx Qm0 QyU QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 Qac Qag Qdv Qah Qay QlW Qrw Qqg QcD QbK QQ5 Q29 QwB QrI QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QjV QlH.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ QtB Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QdL QbU Qbm QdQ Qi3 Qjq.


Import QaG Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QyU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qkw Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL QdZ Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD Qbz QcA Qc0 Qxx ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT QBF Qbi Qde Qcn QrV Qau.



Import Q8g QRn Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk Qda QaV QbQl QbQn Q29 QAY QuU Qnm Qab Qae QaJ QZ Qdn QbC QbB Qcm Qa4 Qaj QpG Qqc Qah Qce QkB Qaa QaL QbP QbY QQa QyA Qba QaJs Qjv QaF Qbn Qai QlQ QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU Qap QxI Qam QxO Qgu Qag QQ QEW QOa QbF.

Import Qpt QcZ Qbu QbX Qrg QDk Qkn QSx QjB QCI QadJ QaU Qji QbI QaX Qbe Qay QY Qdh Qac Qak Qcx QaD QbL QeZ Qd1 QnV Qjo Qc4 QiN Qep QJ QN QG Qps Qy8 Qb4 Qat QaE QT Qaf QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe.
Import ffi.
Import Qaa QY6 QlH QqE Qwe Qkw QBF QaMd Qxx QbQo QN5 QWN Qbi QqA QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 Qj6 QcO Qcm QiN QAY QbQW Qrw QrI Qbei.
Import QJ QbX Qaf Qbu ProtectedGlobal.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt QcK QY Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu QI8 QVu Qk4 QbQV Qah Qa2 Qa0 Q0m QaD.
Import QL6 Qbej EndsPush Qbek QwT.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma YgiQ {F}(s z:state 64 F)f args:
evaluate(panLang.Call(Some(None,None))f args,s)=(None,z) ->
exists vs b ls rt v u,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\clock s<>0/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\z=set_locals(locals s)u.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]u]eqn:Run;[destruct r0 as[| | | |v|tag exn|evt]|];
try solve[discriminate E];
try solve[repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E].
destruct(bool_decide(shape_of v=rt))eqn:Sv in E;cbn[negb]in E;[|discriminate E].
injection E as<-;exists vs,b,ls,rt,v,u;auto.
Qed.

 
Theorem YgiR(fin:state 64 HostMemory.HostMemory)child rec parent prev:
YEK fin child rec parent prev ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Ycr sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232/\Yj mid parent 8=Yj fin parent 8) ->
exists sp cap,Yj fin parent 16=panSem.Word sp/\Yj fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\
forall u args z,lreach(Yh guestFn_finish_child)fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->Yj z parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Cr.
exists sp,cap;split;[exact H19|split;[exact H20|split;[exact H21|]]].
intros u args z L E.
destruct(YgiM fin u _ args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L ltac:(split;reflexivity))
as(Act&K16&K232&K8).
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ L))as Mu.
destruct(YgiQ u z _ args E)as(vs&b&ls&rt&v&u' &A&Lk&Ck&Run& ->).
destruct(YgiP u u' args b ls rt v parent base sp cap Mu H7 Act
ltac:(rewrite K8;exact H18)ltac:(rewrite K16;exact H19)ltac:(rewrite K232;exact H20)H21 H22 H23
(ex_intro _ vs(conj A(conj Lk Ck)))Run)as(_&_&_&Hh).
exact Hh.
Qed.
End Qbel.

Module Qbem.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeS QY QAH QU QaD Qa0 Qbel QJ Qac QqY QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgiS:prog 64:=panLang.Call(Some(Some(Local,strlit "csnap"),None))(strlit "state_snapshot")[].
Definition YgiT f:prog 64:=panLang.Call(Some(None,None))f[Var Local(strlit "target")].
Definition YgiU:=Seq(YgiT(strlit "destroy_storage"))
(Seq(YgiT(strlit "mark_account_created"))(YgiT(strlit "increment_nonce"))).

Lemma YgiV(s u:S)m:
code s=Yi ->Ya s(strlit "cm")m ->
evaluate(YgiS,s)=(None,u) ->Yl u=Yl s/\Ya u(strlit "cm")m.
Proof.
intros C Cm Call.
assert(D:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
assert(Fn:lookup_code Yi(strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with|-context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite T;reflexivity end. }

rewrite evaluate_eqn in Call;cbn[YgiS evaluate_body OPT_MMAP]in Call;rewrite C,Fn in Call.
destruct(clock s=?0);[discriminate Call|];rewrite fix_clock_evaluate in Call.
destruct(evaluate(panLang.Return _,_))as[[r|]z]eqn:Run;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as<-|discriminate Call].
rewrite(return_state _ _ _ _ Run);split;[reflexivity|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm.
Qed.

Lemma YgiW(s z:S)m ca:
code s=Yi ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->
evaluate(Yghm,s)=(None,z) ->
exists x last,reached Yghm s YgiU x/\Yl x=Yl s/\
Ya x(strlit "target")ca/\evaluate(YgiU,x)=(None,last) /\Yl z=Yl last.
Proof.
intros C Cm Cell Run.
change(Yghm)with(Seq YgiS(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))YgiU))in*.
destruct(Ya4 _ _ _ _ Run)as(u&Snap&Rest).
destruct(YgiV _ _ _ C Cm Snap)as(Eq&M).
destruct(YdU _ _ _ _ _ _ Rest)as(v&last&Arg&Body& ->).
destruct(YXB _ _ _ _(Ybd _ _ _(n2w 32)M)Arg)as(w& -> &Mem).
rewrite(f_equal memory Eq:memory u=memory s)in Mem.
unfold Yj in Cell;rewrite Cell in Mem;injection Mem as<-.
exists(set_var(strlit "target")(ValWord ca)u),last;split.
- eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Snap)]|].
exact(dec_run _ _ _ _ _ _ Arg eq_refl).
- split;[exact Eq|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Body eq_refl)]].
Qed.

Lemma YgiX(s t:S)f key body ca:
code s=Yi ->FLOOKUP Yi f=Some([(key,One)],(body,One)) ->
Ya s(strlit "target")ca ->evaluate(YgiT f,s)=(None,t) ->
exists en last ret,reached(YgiT f)s body en/\Yl en=Yl s/\
Ya en key ca/\evaluate(body,en)=(Some(panSem.Return ret),last) /\
Yl t=Yl last/\Ya t(strlit "target")ca.
Proof.
intros C Fn H Call.
destruct(YgiQ _ _ _ _ Call)as(vs&b&ls&rt&v&u&Args&Lookup&Clock&Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite H in Args;injection Args as<-.
assert(Entry:QJ.entry_call s f[Var Local(strlit "target")]b ls rt).
{ exists[ValWord ca];split;[cbn[OPT_MMAP eval];rewrite H;reflexivity|auto]. }
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
lazymatch type of Lookup with context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite T in Lookup end.
injection Lookup as<- <- <-.
eexists _,u,v;split;[eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]|].
split;[reflexivity|split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];change(FLOOKUP(FEMPTY|+ (key,ValWord ca))key=Some(ValWord ca));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Run(conj eq_refl H))]].
Qed.
End Qbem.

Module Qben.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBd QbeS Qbem QY QT QU Qa0 Qaf QJ Qac Qaa QN QbeT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YgiY(s:S)ca body(u v:S):Prop:=
reached(Yh guestFn_start_child)s body u/\Ya u(strlit "addr")ca/\
exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).

Definition creation_trace(s:S)ca z:Prop:=
exists a b c d e f,
Yl a=Yl s/\YgiY s ca(Yh guestFn_destroy_storage)a b/\
Yl c=Yl b/\YgiY s ca(Yh guestFn_mark_account_created)c d/\
Yl e=Yl d/\YgiY s ca(Yh guestFn_increment_nonce)e f/\
Yl z=Yl f.

Theorem YgiZ(s t:S)m ca r:
code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->
Yj s m 32=panSem.Word ca ->YqE r ->evaluate(Yh guestFn_start_child,s)=(r,t) ->
exists z last,Y6Q s z/\creation_trace s ca z/\reached(Yh guestFn_start_child)s YSN z/\
evaluate(YSN,z)=(r,last) /\Yl t=Yl last.
Proof.
intros C Cm Kind Cell Flow Run.
destruct(Yghn s t m r C Cm Kind Flow Run)as(z&last&Site&M&Init&Guard&Rest&End).
exists z,last;split;[exact(Ygho _ _ Kind Init)|split;[|auto]].
destruct(YgiW(set_var(strlit "csnap")(ValWord(n2w 0))s)z m ca C M Cell Init)as(x&fin&At&Eq&Target&Writes&Out).
pose proof(Yn _ _ _ _ _ _ Site At)as W.
destruct(Ya4 _ _ _ _ Writes)as(y&Delete&More).
destruct(Ya4 _ _ _ _ More)as(w&Mark&Nonce).
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y(seq_right_run _ _ _ _ Mark))as N.
destruct(YgiX x y(strlit "destroy_storage")(strlit "addr")(Yh guestFn_destroy_storage)ca
(YP _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a&b&v&P&A&Addr&Del&B&Ty).
destruct(YgiX y w(strlit "mark_account_created")(strlit "addr")(Yh guestFn_mark_account_created)ca
(YP _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c&d&v' &Q&D&Adr&Mk&E&Tw).
destruct(YgiX w fin(strlit "increment_nonce")(strlit "addr")(Yh guestFn_increment_nonce)ca
(YP _ _ C _ _ N)ltac:(vm_compute;reflexivity)Tw Nonce)as(e&f&v'' &R&F&Arg&Inc&G&_).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply Yn;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply Yn;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(Yn _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End Qben.

Module Qbeo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeR QZ1 Qhh Qya Qbeh QBd QbeS QPc Qben Qb6 Qx2 QKq Qar QT QaJ QaC QQ Qa8 Qab QJ Qac Qag Qaa QN Qaq QdF QG Qb3 Qap Qm5 QBY Qgu QY QU QQQ QFs QbeT Qbee Qbb7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).

Lemma Ygia(x y:S)ca:
Yl y=Yl x ->Tables x ->Key x ca ->Tables y/\Key y ca.
Proof.
intros Eq Tbl K;split.
- exact(Yel x y bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(Yb9 x y bs tx msg fence first ca(Ya1 x y _ _ _ _ _ Eq)K).
Qed.

Definition Ygib(h:S)second(en:S)ca o(last t:S) (r:option(result 64)):Prop:=
exists after ev rec sender sp fp m fin,Yl fin=Yl last/\
Yl t=Yl fin/\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h(nonce_tail false)after/\
reached(nonce_tail false)after(Yh guestFn_start_child)en/\
YqE o/\evaluate(Yh guestFn_start_child,en)=(o,fin) /\
Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\
Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\
Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\
Ya en(strlit "out_size")(n2w 0) /\YiP en YfD/\
scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\
globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\
Yj en m 16=panSem.Word sender/\Yj en m 32=panSem.Word ca/\
Yj en m 152=Yj after ev 168/\Yj en m 160=Yj after ev 176/\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
YH ev/\w2n rec+104<=w2n ev/\Yay after ev rec/\
Ybu after bs pl rows n bo arr tx log builder msg fence first/\
YcL bs sender/\Ycb en bs tx msg fence first ca/\
~YcL bs ca/\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
Ygi8 bs tx msg fence first after ev rec.

Theorem Ygic input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(creation_body second)h ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped h ->Yghd s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca c endmark e f z last o,
Ygib h second en ca o last t r/\Y6Q en z/\YYK en c/\reached(creation_body second)h(Yh guestFn_start_child)en/\
reached YA d(Yh guestFn_mark_account_created)c/\
mapped c/\Tables c/\Key c ca/\YK9 en c bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory c a=memory en a) /\
(forall a,YB msg 176 a ->memory c a=memory en a) /\
YgiY en ca(Yh guestFn_mark_account_created)c endmark/\
Yl e=Yl endmark/\YgiY en ca(Yh guestFn_increment_nonce)e f/\
Yl z=Yl f/\reached(Yh guestFn_start_child)en YSN z/\
YqE o/\evaluate(YSN,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(YgiE s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)
as(x&ev&rec&ca&sender&sp&fp&m&en&fin&o&Facts).
pose proof Facts as(_&_&At&Next&Flow&Run&Cm&Kind&
_&_&_&_&_&_&Low&_&_&_&Gl&_&Cell&_&_&Outside&_&_&_&T&_&K&_).
pose proof(YgiF x en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At Next)as Reach.
pose proof(Yn _ _ _ _ _ _ Path Reach)as Dispatch.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(YgiZ en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)
as(z&last&Loc& (a&b&c&v&e&f&A& (Del&_&ret&Done) &B&Mark&E&Inc&F) &Guard&Rest&Exit).
destruct(Ygia en a ca A Te K)as(Ta&Ka).
destruct(Ygi3 input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Site(Yn _ _ _ _ _ _ Dispatch Del)Eq Layout(path_mapped _ _ _ _ Me Del)Ta Ka SK Before After Done)
as(Tb&Kb&Step&High&Msg).
destruct(Ygia b c ca B Tb Kb)as(Tc&Kc).
exists en,ca,c,v,e,f,z,last,o.
split;[exists x,ev,rec,sender,sp,fp,m,fin;exact(conj Exit Facts)|].
split;[exact Loc|].
split.
{ intros k0 Mem;rewrite(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals en).
exact(Yghr a b guestFn_destroy_storage ret(proj1(path_mapped _ _ _ _ Me Del)) (or_introl eq_refl)Done k0 Mem). }
refine(conj Reach(conj(Yn _ _ _ _ _ _ Dispatch(proj1 Mark))(conj(path_mapped _ _ _ _ Me(proj1 Mark))
(conj Tc(conj Kc(conj _(conj _(conj _(conj Mark(conj E(conj Inc(conj F(conj Guard(conj Flow Rest)))))))))))))).
- refine(YDp en a c _ _ _ _ _ _(YDp a b c _ _ _ _ _ Step _)).
+exact(YuP en a _ _ _ _ _(f_equal Yy A)(f_equal memaddrs A)(f_equal be A)).
+exact(YuP b c _ _ _ _ _(f_equal Yy B)(f_equal memaddrs B)(f_equal be B)).
- intros q H;rewrite(f_equal memory B:memory c=memory b),High by exact H;now rewrite(f_equal memory A:memory a=memory en).
- intros q H;rewrite(f_equal memory B:memory c=memory b),Msg by exact H;now rewrite(f_equal memory A:memory a=memory en).
Qed.
End Entry.
End Qbeo.

Module Qbep.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qeb QaA QaB Qhh Qb6 QbeV QVS QY QT QU QQ Qac Qag QiD QzR Qaq QdF Qas QaQ Qad Qbt QaW Qcp Qay Qae.
Open Scope N_scope.

Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdX 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem YSf {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
Ycb s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
R t/\Yb6 s t bs tx msg fence first/\
(forall a,w2n Yz<=w2n a ->memory t a=memory s a) /\forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaD created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Ypb in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&
Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybl s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yx stored=Yx row)
by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yx stored))in Stored;
change(Yj s tx 56=Word(Yx row))in Cell;congruence).
rewrite Val in Slot.
destruct(Yk9 s mid 56 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Mark)
as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yx row))
by(change(Yj(Yl en)tx 56=Word(Yx row));rewrite Entry;exact Cell).
pose proof(Yel s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(YhG s en hp row(f_equal(@memory 64 F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(YgVj en bs tx msg fence first addr created_row hp row
(Yb9 s en bs tx msg fence first addr(Ya1 s en _ _ _ _ _ Entry)Safe)
Member eq_refl Ce Pe(proj1 RowE))as Query.
destruct(Yghu en fin bs pl rows n bo arr tx log builder msg fence first
hp created_row row addr(n2w 1)value LiveE Member ltac:(discriminate)Ce RowE Pe Align Hi
Query Me T K V Body)as(Last&Frame).
split.
- exact(Yel fin(empty_locals mid)bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)Last).
- split.
+intros X RX.
pose proof(Ya1 s en bs tx msg fence first Entry X RX)as RE.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid en bs tx msg fence first base X(proj1 LiveE)RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2m en(Yx row)addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(Yf2p en fin bs tx msg fence first created_row(Yx row)addr(n2w 1)value
O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(Post&_).
exact(Ya1 fin(empty_locals mid)bs tx msg fence first Exit X
(Yd0 fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
+split.
{ intros a High;change(memory(Yl mid)a=memory(Yl s)a).
rewrite Exit,<-Entry;exact(YK2 en fin hp row addr(n2w 1)value(proj1 RowE)Pe Hi Me T K V Body a High). }
intros a Own.
assert(CellIn:YB fence(w2n first-w2n fence)a)by(unfold YB in*;lia).
change(memory(Yl mid)a=memory(Yl s)a).
rewrite Exit,<-Entry.
exact(Frame fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))CellIn).
Qed.
End Qbep.

Module Qbeq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeR QZ1 Qhh Qya Qbeh QBd QbeS QPc Qben Qb6 Qx2 QKq Qar QT QaJ QaC QQ Qa8 Qab QJ Qac Qag Qaa QN Qaq QdF QG Qbep Qbeo QU QQQ QFs QbeT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).

Theorem Ygid input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(creation_body second)h ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped h ->Yghd s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca e f z last o,
Ygib bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\Y6Q en z/\YYK en e/\
reached(creation_body second)h(Yh guestFn_start_child)en/\
reached YA d(Yh guestFn_increment_nonce)e/\
mapped e/\Tables e/\Key e ca/\Yb6 en e bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory e a=memory en a) /\
(forall a,YB msg 176 a ->memory e a=memory en a) /\
Ya e(strlit "addr")ca/\(exists ret,evaluate(Yh guestFn_increment_nonce,e)=(Some(panSem.Return ret),f)) /\
Yl z=Yl f/\reached(Yh guestFn_start_child)en YSN z/\
YqE o/\evaluate(YSN,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(Ygic s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r
D Site Path Eq Layout SK Before After M Loss)
as(en&ca&c&v&e&f&z&last&o&Init&Loc&Keys&Reach&_&Mc&Tc&Kc&Step&High&Msg&
(_&Addr&ret&Mark) &E& (Visit&Arg&Run) &F&Guard&Flow&Tail).
destruct(YSf c v bs pl rows n bo arr tx log builder msg fence first ca ret Mc Tc Addr Kc Mark)
as(Tv&Keep&Hi&Words).
pose proof(Yb9 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ygia bs pl rows n bo arr tx log buf msg fence first v e ca E Tv Kv)as(Te&Ke).
pose proof(Yn _ _ _ _ _ _ Reach Visit)as ToNonce.
exists en,ca,e,f,z,last,o.
split;[exact Init|split;[exact Loc|]].
split.
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals v),<-(Keys k0 Mem).
exact(Yghr c v guestFn_mark_account_created ret(proj1 Mc) (or_intror(or_introl eq_refl))Mark k0 Mem). }
refine(conj Reach(conj(Yn _ _ _ _ _ _ Path ToNonce)(conj(path_mapped _ _ _ _ M ToNonce)
(conj Te(conj Ke(conj _(conj _(conj _(conj Arg(conj Run(conj F(conj Guard(conj Flow Tail))))))))))))).
- intros X R;exact(Ya1 v e _ _ _ _ _ E X(Keep X(proj1(proj2 Step X R)))).
- intros q H;rewrite(f_equal memory E:memory e=memory v),Hi,High;[reflexivity|exact H|exact H].
- intros q H;rewrite(f_equal memory E:memory e=memory v),Words,Msg;assumption||reflexivity.
Qed.
End Entry.
End Qbeq.

Module Qber.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeR QZ1 Qhh QbeX Qbeb Qya Qbeo QBd Qbeq QbeS Qb6 Qx2 QeE Qar QT Qan QaJ QEe QaC QQ Qa8 Qab Qai QJ QaV Qac Qaa QN Qaq QdF QG QQQ QFs QbeT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).


Theorem Ygie input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(creation_body second)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,d))) ->w2n YG<=w2n bs ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped h ->Yghd s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o,
Ygib bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\Y6Q en z/\YYK en z/\
(forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory en a) /\
reached(creation_body second)h(Yh guestFn_start_child)en/\
Tables z/\Key z ca/\Yb6 en z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory en a) /\
reached(Yh guestFn_start_child)en YSN z/\
YqE o/\evaluate(YSN,z)=(o,last).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(Ygid s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r
D Site Route Eq Layout SK Before After M Loss)
as(entry&ca&e&f&z&last&o&Init&Loc&Keys&Reach&At&Me&Te&Ke&Pass&High&Msg&Arg& (ret&Run) &F&Guard&Flow&Tail).
pose proof(YaO _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(Ygi2 input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D(Yn _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))
as(en&fin&v&Visit&Addr& (R&Ix&Order&Links) &Kc&Own&Message&Scratch&Body&End).
pose proof(Yn _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(heap&old&fresh&warm&_&_&_&_&_&_&_&_&B&_).
destruct(Ylp input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
destruct(Yghw en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)
as(New&Idx&Fields&All&Keep&Hi&Words).
pose proof(eq_trans F End)as Final.
destruct(Ygia bs pl rows n bo arr tx log buf msg fence first fin z ca Final
(conj New(conj Idx(conj Fields All))) (Yb9 en fin _ _ _ _ _ _ Keep Kc))as(Tz&Kz).
exists entry,ca,z,last,o.
split;[exact Init|split;[exact Loc|]].
assert(Sp:forall sp,FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp)).
{ intros sp H;rewrite Keys;[exact H|cbn[frame_keys List.map List.In];auto 8]. }
split.
{ destruct Init as(x&ev&rec&sender&sp&fp&m&fin0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Gl&_).
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(apply Sp;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(Yghr en fin guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl))Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros sp H q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch sp(Sp sp H))q Low Above);exact(High q Low). }
refine(conj Reach(conj Tz(conj Kz(conj _(conj _(conj Guard(conj Flow Tail))))))).
- intros X H;exact(Ya1 fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros a In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption||reflexivity.
Qed.
End Entry.
End Qber.

Module Qbes.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeR QZ1 Qhh QbeU QQQ Qber QbeT Qbeo QbeS Qb6 Qx2 Qar QY Qgu QU Qan QaJ QZ QFs QaC QQ Qa8 Qab Qai QAe QJ Qac Qaa QN Qaq QdF QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).


Theorem Ygif input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(creation_body second)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,d))) ->w2n YG<=w2n bs ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped h ->Yghd s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o m,
Ygib bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\
Y6Q en z/\YYK en z/\Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
Ya z(strlit "contract_address")ca/\YiP z(strlit "csnap"::YfD) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m/\w2n m+176<=dimword 64/\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\Yj z m 32=panSem.Word ca/\
reached YA d YSN z/\
Tables z/\Key z ca/\Yb6 en z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory en a) /\
Yl t=Yl last/\
((exists x,r=o/\o=Some(Exception(strlit "EvmErr")x) /\Yl last=Yl z) \/
(exists v depth w,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\Yj z m 128=panSem.Word depth/\w2n depth<=1024/\
reached YA d YfE z/\evaluate(YfE,z)=(o,last))).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(Ygie s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en&ca&z&last&o&Init&Loc&Keys&Hi&At&T&K&Keep&Words&Guard&Flow&Run).
pose proof Init as(x&ev&rec&sender&sp&fp&m&fin&Back&Out&Result&_&_&_&_&Cm&Kind&Ca&
_&_&_&_&Scalars&Low&Start&Room&_&Gl&_&Target&_).
assert(Ptr:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(High:forall a,w2n m<=w2n a ->memory z a=memory en a)by(intros;apply(Hi m Ptr);lia).
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Route At)Guard)as G.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Guard)as Mz.
pose proof Loc as(Snap&Names).
exists en,ca,z,last,o,m.
split;[exact Init|split;[exact Loc|split;[exact Keys|]]].
split;[unfold Ya;rewrite Names by auto;exact Cm|].
split;[unfold Ya;rewrite Names by auto;exact Kind|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfD List.map List.In];auto 8);exact Ca|].
split.
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w&H);exists w;unfold Ya;rewrite Names by auto;exact H. }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
pose proof(w2n_lt sp)as Bound.
split;[lia|split;[lia|split;[exact High|]]].
split.
{ unfold Yj;rewrite High;[exact Target|rewrite Yq by lia;lia]. }
refine(conj G(conj T(conj K(conj Keep(conj Words _))))).
split;[exact(eq_trans Out Back)|].
destruct(Yghq en z last m o(proj1 Mz)Loc Cm Flow Run)as[Bad|(v&dep&Ret&Cell&Depth&Next&Tail)].
- destruct Bad as(x0&Err&Same).
destruct Result as[(v&w&V&_)|(ex&_&R)];[rewrite Err in V;discriminate|].
left;exists x0;auto.
- destruct Result as[(rv&w&_&R)|(ex&X&_)];[|rewrite Ret in X;discriminate].
right;exists v,dep,w;split;[exact R|];exact(conj Ret(conj Cell(conj Depth(conj(Yn _ _ _ _ _ _ G Next)Tail)))).
Qed.
End Entry.
End Qbes.

Module Qbet.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qdt QkY Qyl Qgu QT QU Qa1 QAe QJ Qac QN.
Open Scope N_scope.


Local Opaque evaluate Yi guestAst.

Theorem Ygig {F} root(start caller endcall:state 64 F)m rv:
code caller=Yi ->Ya caller(strlit "cm")m ->Ya caller(strlit "kind")(n2w 2) ->
reached root start YfE caller ->
evaluate(YfE,caller)=(Some(panSem.Return rv),endcall) ->
exists en opened frame ready,reached root start(Yh guestFn_frame_open)en/\
Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\Yl en=Yl caller/\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start YmC ready/\Yl ready=Yl opened/\locals ready=locals caller/\
evaluate(YmC,ready)=(Some(panSem.Return rv),endcall).
Proof.
intros Cc Cm K At Run.
change(evaluate(Seq(discard "frame_open" Y3j)YmC,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y3j)YmC)caller)in At.
destruct(Yql _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&opened&Args&Look&Call&Rest).
pose proof(YdAd _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y3j p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y3j extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Cc,Yadf in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in*end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in*end.
exists entry,opened,value,ready.
exact(conj Reach0(conj eq_refl(conj eq_refl(conj eq_refl(conj Call
(conj(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))(conj eq_refl(conj eq_refl Rest)))))))).
Qed.
End Qbet.

Module Qbeu.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QY Qgu QT QU QQ QJ Qag Qmi QN.
Open Scope N_scope.

 
Theorem creation_resume_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:YdBW R fs_ok)(s t:state 64 F)rec ret:
R YmC s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiP s(strlit "csnap"::YfD) ->
evaluate(YmC,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,R(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "out_start")m ->Yj entry rec 72=panSem.Word m) /\
(forall m,Ya s(strlit "out_size")m ->Yj entry rec 80=panSem.Word m) /\
(forall m,Ya s(strlit "contract_address")m ->Yj entry rec 88=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 \/k=40 ->Yj entry rec k=Yj s rec k) /\(forall a,~YIK rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold YmC in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold Yawv in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YIJ,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YIJ ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YIJ List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfD List.map List.In];intuition))as(x&X);exists x end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume YIJ)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+reflexivity.
+reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl YIJ u last rec ret Here Map Rec Ks Tail)
as(entry&final&out&At&Me&Ge&Fields&Upper&Body&End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|split;[|split;[|exact(conj Upper(conj Body End))]]]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 72 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 80 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 88 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->|[->| ->]]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))|exact(Fields 40 ltac:(lia))].
Qed.
Theorem Ygih {F} root(start s t:state 64 F)rec ret:
reached root start YmC s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiP s(strlit "csnap"::YfD) ->
evaluate(YmC,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "out_start")m ->Yj entry rec 72=panSem.Word m) /\
(forall m,Ya s(strlit "out_size")m ->Yj entry rec 80=panSem.Word m) /\
(forall m,Ya s(strlit "contract_address")m ->Yj entry rec 88=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 \/k=40 ->Yj entry rec k=Yj s rec k) /\(forall a,~YIK rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof. exact(creation_resume_marks_R(reached root start)(YdBX root start fs_ok)s t rec ret). Qed.
End Qbeu.

Module Qbev.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qbet Qbeu QY Qgu QT Qa3 QU QcZ QQ Qmp QAe QJ Qac Qag Qmi QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ygii {F} root(start z t:state 64 F)m ca ev rec sp ret:
mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->
YiP z(strlit "csnap"::YfD) ->
Ya z(strlit "child_mark")sp ->Ya z(strlit "out_start")(n2w 0) ->
Ya z(strlit "out_size")(n2w 0) ->Ya z(strlit "contract_address")ca ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
reached root start YfE z ->evaluate(YfE,z)=(Some(panSem.Return ret),t) ->
exists en opened child cr entry final out,
reached root start(Yh guestFn_frame_open)en/\Yl en=Yl z/\
Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals opened/\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child/\YiQ entry cr ev rec(n2w 2)m/\
Yj entry cr 48=panSem.Word sp/\Yj entry cr 72=panSem.Word(n2w 0) /\
Yj entry cr 80=panSem.Word(n2w 0) /\Yj entry cr 88=panSem.Word ca/\
(forall a,~YIK cr a ->memory entry a=memory opened a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final.
Proof.
intros M Cm Kind Sc Mark Off Sz Ca Ev Cur Reach Run.
destruct(Ygig root start z t m ret(proj1 M)Cm Kind Reach Run)
as(en&opened&frame&ready&Path&Msg&Tag&E&Open&After&B&L&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y2U en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)
as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbPf en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)
as(c&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite B;exact(YQ _ _ _ _ Open Me)).
assert(Sr:YiP ready(strlit "csnap"::YfD))by(unfold YiP,Ya;rewrite L;exact Sc).
destruct(Ygih root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)
as(entry&final&out&Site&Mp&Ge&Sp&O&S&A&Links&Other&Call&End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold YiQ.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->Yj entry cr j=Yj opened cr j).
{ intros j J;rewrite(Links j J);unfold Yj;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold Yj in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj(Sp sp _)(conj(O _ _)(conj(S _ _)(conj(A ca _)(conj _(conj Call End)))))).
- unfold Ya;now rewrite L.
- unfold Ya;now rewrite L.
- unfold Ya;now rewrite L.
- unfold Ya;now rewrite L.
- intros a H;rewrite(Other a H);now rewrite W.
Qed.
End Qbev.

Module QOM.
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
Import alignment.
Import SourceSemantics Parameters.
Import QFa Qhh QQP QT Qah Qa3 QZ Qu4 QQ QoA QmS QN QdF Qad Qbp QaW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).





Lemma YUq(pre opened entry:S)child bs pl rows n bo arr tx log builder msg fence first ca:
mapped pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
evaluate(Yh guestFn_frame_open,pre)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->
(forall a,w2n a<scratchStart ->memory entry a=memory pre a) ->
Ybu pre bs pl rows n bo arr tx log builder msg fence first ->
Ycb pre bs tx msg fence first ca ->
Ym1 pre entry bs tx msg fence first/\
Ybu entry bs pl rows n bo arr tx log builder msg fence first/\
Ycb entry bs tx msg fence first ca/\
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals pre)(strlit "journal").
Proof.
intros M D B Open G Low(R&Ix&Fld&Links)Key.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_&_&_&Size&High&Bs&_).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yx5 ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C Check].
rewrite G,(Yap key _ C(Yh guestFn_frame_open,pre) (proj1 M)Check _ _ Open);reflexivity. }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a)by(intros;apply Low;lia).
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold Yo;rewrite(K _(or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(Yr0 pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(YiS pre entry _ _ _ _ _ _ Rt D B K L)|split].
+intros i I;apply L;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Tables as(_&_&_&Post);split;apply Post;cbn[QaW.tx_rows List.In];tauto.
- split;[exact Tables|split].
+refine(Yb9 pre entry _ _ _ _ _ _ _ Key).
intros owns Rt;exact(YiS pre entry _ _ _ _ _ _ Rt D B K L).
+assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite G,(YbG _ _(Ybx _ 10)_ Check pre opened _(proj1 M)Open);reflexivity.
Qed.
End QOM.

Module Qbew.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qaj QGC Qai Qcz QAe QJ QaV Qaa QN QG Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.


Lemma YXb input ctxt s0 k lower root d z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start root d ->reached root d YfE z ->
lower<=clock(snd(evaluate(root,d))) ->Y8 z.
Proof.
intros D start U P R Site Time.
pose proof(YaO _ _ _ _ Site)as End.
destruct(evaluate(YfE,z))as[o last]eqn:Run;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct open_tables as(T1&T2&T3&_).
refine(YkR YdNp start z YfE lower T1 T2 eq_refl eq_refl T3
_ _ _(Yae guestAst _ s0 D)U P eq_refl(Yn _ _ _ _ _ _ R Site)_).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
- lia.
Qed.
End Qbew.

Module QON.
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
Import alignment.
Import SourceSemantics Parameters.
Import QY QT QU QcA QcZ QZ QbF Qap QQ QiU Qgp QoQ Qmi QiT Qkg QN Qad Qav Qda Qxm QjU Qjt QxW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Lemma YUr(s opened entry:S)m ca ev rec child cr:
mapped s ->Y8 s ->Ybh s ->YH ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Yj s m 32=panSem.Word ca ->
Ya s(strlit "msg")m ->Ya s(strlit "kind")(n2w 2) ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~YIK cr a ->memory entry a=memory opened a) ->
YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\
Yj entry child 112=panSem.Word m/\Yj entry m 32=panSem.Word ca/\
(forall a,w2n m<=w2n a ->memory entry a=memory s a) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a) /\
(forall hp,Yo s hp ->Yo entry hp) /\
Yd7(w2n cr)(globals entry) /\YgM entry child(cr+n2w 103)%w.
Proof.
intros M(hp&fp&sp& (Hp&Fp&Sp) &Ord)Em Fr Ev Prev Ptr Room Before Target Msg Kind Open G C Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&Floor&Low&_).
assert(P:YaL s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:Yqb s)by(exists rec;exact Prev).
pose proof(YGi s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybp s m 120)Open)as CodeRoom.
destruct(Y5c s opened ev fp m _(proj1 M)Ev Fp Ptr Floor Low Before Fr Open)as(c& [= <-] &Child&_).
pose proof(YGM s opened _ M(ex_intro _ hp(ex_intro _ fp(ex_intro _ m(conj P Ord))))Open Logic.I)as Post.
destruct(YTp s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybp s m 120)CodeRoom Open Post)
as(cc&rc& [= <-] &_&Cur&Bottom&Gap&_).
rewrite G,Cur in C;injection C as<-.
destruct(YS1 s opened ev(n2w 2)m fp m _ _ _ _ M Ev Cont Kind Msg Fp Ptr Low
(or_intror(N.le_refl _))Room(Ybp s m 120)CodeRoom(Ybp s m 40)(Ybp s m 48)Open)
as(ch&Preserve& [= <-] &_&Cut&Cell&_).
destruct(YUN s opened ev(n2w 2)m hp fp m _ M Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ev Cont Kind Msg Open)as(Ho&Heap&_).
assert(Above:forall a,w2n child<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i&I& ->);rewrite Yq in A by lia;lia. }
assert(High:forall a,w2n m<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite Above by lia;exact(Preserve Em a A). }
refine(conj Child(conj Bottom(conj Gap(conj Cut(conj _(conj _(conj High(conj _ _)))))))).
- unfold Yj;rewrite Above;[exact Cell|rewrite Yq by lia;lia].
- unfold Yj;rewrite High;[exact Target|rewrite Yq by lia;lia].
- intros a A;rewrite Keep;[exact(Heap a A)|intros(i&I& ->);rewrite Yq in A by lia;lia].
- split.
2:{ split.
- destruct(YbV2 s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low
(or_intror(N.le_refl _))Room(Ybp s m 120)CodeRoom Open)
as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite G;exists fp0,sp0;auto.
- destruct(YfTK s opened ev(n2w 2)m fp m(ValWord child)M Ev Cont Kind Msg Fp Ptr
Floor Low ltac:(destruct Ord as(_&_&_&_&Ceiling&_);exact Ceiling)Open)
as(ch&cr0& [= <-] &_&C0&_&_&Fresh).
rewrite Cur in C0;injection C0 as<-.
apply(Ytv opened entry child _ Child Fresh).
intros cell Later;apply Keep;intros(i&I& ->);rewrite !Yq in Later by lia;lia. }
intros q H;unfold Yo in*;rewrite Hp in H;injection H as<-;rewrite G;exact Ho.
Qed.
End QON.

Module Qbex.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qjl QbYS QbYZ Qb6 QT QU Qan Qu4 Qm5 QbT Qai QJ Qag Qaa QN Qaq QdF QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YZ6 input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
Tables s ->Ya s(strlit "addr")ca ->YcL bs ca ->
w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t/\Yb6 s t bs tx msg fence first/\
forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
pose proof(YgUQ input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first ca
D Site U P Call Time Floor Addr Key I)as Rel.
enough(Tables t/\forall a,YB msg 176 a ->memory t a=memory s a)as(H&W).
{ exact(conj H(conj(fun X V=>proj1(Rel X V))W)). }
set(R:=fun u:S=>Tables u/\
forall a,YB msg 176 a ->memory u a=memory s a).
refine(YLL input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I(fun _ _=>eq_refl))_ _ _ _ Call).
- intros u w Frame(L&Msg).
split;[exact(Yel u w bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].

intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Msg)F.
split;[exact(Yr0 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].

intros a In;rewrite<-Msg by exact In.
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Fits&Top&_).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold Yo in Ptr,Before;rewrite Before in Ptr;injection Ptr as<-.
apply Keep;unfold YB in In;lia.
- intros en last rv At Fr Ad(L&Msg)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YgU8 input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia)L Floor(Ad ca Addr)Key Opt)as(New&Words).
split;[exact New|].
intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End Qbex.

Module Qbey.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QbYd Qhh QbeX QbYR Qb6 QT QCB QU QaC QQ Qa8 Qab QJ Qaq QdF Qaz Qby QB9 QbLm.
Open Scope N_scope.

Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).

Import Parameters.

Theorem Ygij {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(Yow tx sender \/Ycb z bs tx msg fence first sender) ->
(Yow tx recipient \/Ycb z bs tx msg fence first recipient) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\ Yb6 z t bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory t a=memory z a) /\ forall a,YB msg 176 a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym3 en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\
(Yow tx key \/Ycb z bs tx msg fence first key)).
{ destruct(YMQ en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgU6 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)
as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgUU z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
split;[intros owns Rt;exact(proj1(proj2 Step owns Rt))|exact(conj High Message)].
- destruct(Yghw z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)
as(New&NewIndexes&NewFloor&NewLinks&Keep&High&Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep(conj High Message))).
Qed.
End Qbey.

Module Qbez.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qeb QaB QT QU QQ QnT QMe Qab QJ Qgr Qac Qbo Qnx Qaa QaI QN Qnw QaQ QaiZ Qaj3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Local Definition optional_tail_h:=YmO(Yh guestFn_get_account_optional).
Theorem Ygik {F} root(start en result:state 64 F)target rv addr bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start(Yh guestFn_get_account_optional)en ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->Ye2 en tx 8 20 target ->
Ya en(strlit "addr")target ->scratchStart<=w2n addr ->YSj root start addr ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->
memory result addr=memory en addr.
Proof.
intros Ms Visit R Phase Key Floor Witness Run.
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdX 8 "addr")optional_tail_h en result rv eq_refl Run)as(after&Mark&Tail).
destruct(Yg9J en after bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M R Phase Key Mark)as(Ra&Next).
pose proof(Ydbu en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(Yddh en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")YwR)by(unfold YwR;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 en after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yh guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(Yx3 _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycl after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yg9J m z bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M2 Rm
(YnC after m tx 8 20 target Fm Next)K2 Write)as(Rz&_).
pose proof(Ydbu m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(Yddh m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Yf5V root start z last target v addr bs pl rows n bo arr tx log builder msg fence first
Ms(Qaa.Yn _ _ _ _ _ _ Visit Where)Rz K3 Floor Witness Read)as Hb.
rewrite<-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qbez.

Module Qbf0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qjl QbJ Qhh Qbez QT QU QbLv Qm5 QQ QbT QnT Qc5 Qaf QOh QJ QgB Qnx QN QdF Qqd QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Ygil input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
forall key,YcL bs key \/Ycb s bs tx msg fence first key ->
Ya s(strlit "addr")key ->scratchStart<=w2n addr ->
YSj(Yh guestFn_get_account)s addr ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros D start Root M Tbl key Range Ka Floor Witness Run.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Cs.
destruct(Yd9N input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YvS in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If Yqn Ygf panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YvS;exact(reached_root _ _)).
destruct(YJS _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yd1 _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
pose proof(Yel s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tbl)as Ren.
rewrite(HighK addr Floor).
destruct Range as[Sep|Own].
- exact(Yf5W _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first
M Visit(proj1 Ren) (YfvV en _ _ _ _ _ _ _ _ _ _ _ _ key Ren Sep)Key Floor Witness Get).
- destruct(Yk3 s bs tx msg fence first key Own(proj1(proj2 Tbl)))as(Tx&_).
exact(Ygik _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first
M Visit(proj1 Ren) (YnC s en tx 8 20 key eq_refl Tx)Key Floor Witness Get).
Qed.
End Qbf0.

Module Qbf1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qhh QXq Qbex Qbey QCe Qb6 QT QCB QU QcR QrX Qan Qaj Qu4 Qm5 QaC QQ QbT Qa8 Qe8 QbLw Qab Qai QdW Qaf QJ Qaa QN Qaq QdF QG Qaz Qby Qbp Qam Q1R Qbf0 QnT.
Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Theorem Ygim input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Ycb en bs tx msg fence first sender) ->
(YcL bs recipient \/Ycb en bs tx msg fence first recipient) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
R fin/\Yb6 en fin bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->YSj move en a ->memory fin a=memory en a) /\
forall a,YB msg 176 a ->memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\Yb6 en x bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->YSj move en a ->memory x a=memory en a) /\
forall a,YB msg 176 a ->memory x a=memory en a).
assert(Range:forall addr,YcL bs addr ->Yow tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YfvX en fin P value M(conj Live(conj(fun _ V=>V)(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Own&Hi&Word);split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+split;[intros X V;exact(proj1(YgRK x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
split;[intros a H W;rewrite(f_equal fst Same:memory y=memory x);exact(Hi a H W)|].
intros a Cell;rewrite(f_equal fst Same:memory y=memory x);exact(Word a Cell).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Own&Hi&Word)Frame Upper _ _;split.
+exact(Yr0 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+split;[intros X V;exact(proj1(Yxt x y bs tx msg fence first hp top Frame X(Own X V)))|].
split;[intros a H W;rewrite(Upper a H);exact(Hi a H W)|].
intros a Cell;destruct Tables as(h&_&_&_&Ptr&_&_&_&_&_&End&Limit&_).
pose proof(Yc0 x hp h(table_heap_before _ _ _ _ Frame)Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame a);[exact(Word a Cell)|unfold YB in Cell;lia].
- intros site args Here x body ls rt r y At(Tables&Own&Hi&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcF x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb6 en z bs tx msg fence first).
{ intros X V;exact(Ya1 x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/Ycb z bs tx msg fence first key)).
{ destruct(YQ9 en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yb9 en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yb9 en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Yb6 z y bs tx msg fence first/\
forall a,YB msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(YZ6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(YYJ input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New&Keep&Words).
split;[exact New|split;[exact(YeL en z y _ _ _ _ _ Oz Keep)|]].
split.
{ intros a H W.
assert(Wz:YSj account z a).
{ intros w u val Path Read;exact(W w u val(Yn _ _ _ _ _ _ Seen Path)Read). }
refine(eq_trans _(Hi a H W)).
change(memory y a=memory z a).
pose proof(Ygil input ctxt initial k z y v a bs pl rows n bo arr tx log builder msg fence first
D Visit(path_mapped _ _ _ _ M Seen)Tz)as Watched.
exact(Watched key Safe Addr H Wz Run). }
intros a Cell;exact(eq_trans(Words a Cell)(Word a Cell)).
- intros u last rv Seen(Ready&Own&Hi&Word)Run.
assert(Lift:forall key,YcL bs key \/Ycb en bs tx msg fence first key ->
Yow tx key \/Ycb u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yb9 en u _ _ _ _ _ _ Own K)]. }
destruct(Ygij en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New&Keep&Upper&Words).
split;[exact New|split;[exact(YeL en u last _ _ _ _ _ Own Keep)|]].
split;[intros a H W;exact(eq_trans(Upper a H)(Hi a H W))|].
intros a Cell;exact(eq_trans(Words a Cell)(Word a Cell)).
Qed.
End Qbf1.

Module QPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QEh QeC QFa Qhh Qbf1 QPG Qb6 QKq QgZ QeE QY QT Qah Qau QcR QZ Qap Qbh QaT QaF Qaj Qa9 Qm5 QaC QxE Qca Qbk QaU QQ QbT Qa8 Qab Qai Qbn Qc8 QdW QdG QzM Qaf Qao Qs5 QJ Qaa QN Qaq QdF QG Qaz Qby QaW QnT.
Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.

 
Theorem Ygin input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Ycb en bs tx anchor fence first sender) ->
(YcL bs recipient \/Ycb en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Ybu t bs pl rows n bo arr tx log builder anchor fence first/\
Ym1 en t bs tx anchor fence first/\
(forall a,scratchStart<=w2n a ->YSj move(set_locals ls(dec_clock s))a ->memory t a=memory s a).
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good QeC.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCd input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YHN input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAH start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlF;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yak _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite(proj2(Yak _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPG.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y7U en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Ycf en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcF s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuP en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb6 en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcL block key \/Ycb en block tx anchor fence first key ->
YcL block key \/Ycb m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yb9 en m _ _ _ _ _ _ Preserve K)]. }
destruct(Ygim input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient(Lift _ SR)
(Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(Tables&Keep&High&Words).
split;[exact Tables|split;[|exact High]].
split;[exact(YeL en m t _ _ _ _ _ Preserve Keep)|].
split.
- intros i I.
assert(Cell:YB anchor 176(anchor+n2w i)%w).
{ unfold YB;rewrite Yq by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia. }
unfold Yj;rewrite<-(f_equal fst Same:memory m=memory en).
exact(Words _ Cell).
- destruct Tables as(_&_&_&Fields).
split;apply Fields;cbn[QaW.tx_rows List.In];tauto.
Qed.
End QPq.
