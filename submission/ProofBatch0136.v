From Candidate Require Import ProofBatch0021 ProofBatch0006 ProofBatch0000 ProofBatch0073 ProofBatch0002 ProofBatch0054 ProofBatch0134 ProofBatch0055 ProofBatch0072 ProofBatch0019 ProofBatch0012 ProofBatch0007 ProofBatch0128 ProofBatch0046 ProofBatch0011 ProofBatch0003 ProofBatch0057 ProofBatch0080 ProofBatch0040 ProofBatch0070 ProofBatch0078 ProofBatch0076 ProofBatch0051 ProofBatch0074 ProofBatch0105 ProofBatch0018 ProofBatch0047 ProofBatch0044 ProofBatch0068 ProofBatch0056 ProofBatch0071 ProofBatch0089 ProofBatch0075 ProofBatch0135 ProofBatch0077 ProofBatch0130 ProofBatch0058 ProofBatch0013 ProofBatch0029 ProofBatch0063 ProofBatch0125 ProofBatch0067 ProofBatch0024 ProofBatch0117 ProofBatch0001 ProofBatch0035 ProofBatch0065 ProofBatch0034 ProofBatch0023 ProofBatch0025 ProofBatch0032 ProofBatch0087 ProofBatch0084 ProofBatch0028 ProofBatch0064 ProofBatch0039 ProofBatch0053 ProofBatch0119 ProofBatch0085 ProofBatch0090 ProofBatch0088 ProofBatch0082 ProofBatch0079 ProofBatch0086 ProofBatch0101 ProofBatch0045 ProofBatch0043 ProofBatch0069 ProofBatch0093 ProofBatch0095 ProofBatch0052 ProofBatch0118 ProofBatch0059 ProofBatch0020 ProofBatch0036 ProofBatch0116 ProofBatch0062 ProofBatch0037 ProofBatch0132 ProofBatch0081 ProofBatch0041 ProofBatch0026 ProofBatch0014 ProofBatch0010 ProofBatch0092 ProofBatch0004 ProofBatch0131 ProofBatch0061 ProofBatch0022 ProofBatch0124 ProofBatch0129 ProofBatch0122 ProofBatch0104 ProofBatch0091 ProofBatch0123 ProofBatch0120 ProofBatch0126 ProofBatch0127 ProofBatch0114 ProofBatch0133 ProofBatch0083 ProofBatch0103 ProofBatch0005 ProofBatch0121 ProofBatch0094 ProofBatch0100 ProofBatch0066 ProofBatch0102 ProofBatch0060 ProofBatch0049 ProofBatch0097 ProofBatch0099 ProofBatch0098 ProofBatch0009 ProofBatch0042 ProofBatch0115 ProofBatch0038.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From InitE Require Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
Module QckJ.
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
Import QaB QZ QT QU QS1 Qaa QaE QchI QiN Qay6 QnT Qab0 QaL QQ QJ Qab QOU QchJ QlH QN Qdi Qae QaA Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Theorem YiuC {F}(s t:state 64 F)hp tx log tab key val ret field:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->aligned 3 hp ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n hp ->List.In field[16;48;64] ->Yan s tx field tab ->YAU s tx log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists en fin rv next n,reached(Yh guestFn_jset)s(Yh guestFn_htab_set)en/\ evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\ aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\w2n n<YbQ/\ globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\ memaddrs en=memaddrs s/\be en=be s/\Yy8 s en hp log/\ YAU en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Field Slot(Hist&num&Count&CapN&Targets)Run.
set(root:=Yh guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(Yd3N root start s t hp log tab ret M H Fit Bound J Cap T At Run)as(z&last&next&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(Yipg root start s t hp log n tab ret M H Fit ltac:(lia)J Cap Count T Al0 At Run)as(top&other&_&Reach&_&_&_&_&_&Ph&Retained&Older&_).
pose proof(Yiph s z other(proj1 M)Site Reach)as<-.
unfold Yn in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(YeKi root start s t hp log n tab ret(fun tb _=>exists off,List.In off[16;48;64] /\Yan s tx off tb)M H Fit ltac:(lia)J Cap Count T(ex_intro _ field(conj Field Slot))Targets At Run)as(_&zz&_&Reach2&_&_&_&_&_&_&NewTargets).
pose proof(Yiph s z zz(proj1 M)Site Reach2)as<-.
pose proof Count as N.
destruct(YaG journal_increment(Seq Yd3O(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yd3O u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaG Yd3O _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached(Yh guestFn_jset)s(Yh guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(YbQ)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(YeY6 s z en tx log hp next n Hist Count H Older D B ltac:(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size)Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+change(FLOOKUP(globals z|+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+rewrite Yq by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb&ky&val0&Cell&K0&V0&off&I&Dom&Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
*assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
*change(Yl z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold Yl;rewrite Older;[exact Sl| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QckJ.
Module QckK.
Import QaJ QaR QchA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QcH Qbm Qas QZ QT QU Qaa Qb5M QaE Qx2 QnT Qb3f QQ Qbi Qbqp ProtectedGlobal QcF QOU QaJ Qau Qat QaT Qae QbE Qa0 QcU Qcp QhX.
Import QlN Qa9 QNc QLU Qfu.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Section RuntimeMarks.
Context {F:Type}(bs tx log msg fence first:word 64).
Variable extra:word 64->N->Prop.
Lemma YiuD(s t:state 64 F) (in_block:bool)row tab key value ret:Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->extra log YP ->Yav s -> (in_block=true ->row=YaL) ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,extra b len/\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YAU s tx log ->YAU t tx log.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxBound&FloorM&MEnd&Top&Bs&Ts&Block&Tx&_&All&ND&Range)BlockOwn TxOwn Log Links BlockOnly Member Slot M T K V Fit Query Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map Yo(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:Ydn s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
set(specs:=if in_block then block_rows++[YaL]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaU s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yo item))by(congruence).
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
assert(Live:YaT s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Yba s hp hp item br Ready(proj1 Rb));pose proof(proj2 Sb);change(Yl s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
assert(E:item=r)by(apply(Yba s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(Yemx s t hp extra pre item post key value ret M Arg K V Unique Range ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop&a&P&Align&Span&Origin&New&Kept&Keep).
assert(W:forall b len x,extra b len ->YD b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyX s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yys;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yys;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
intros(Hist&num&Count&Room&Targets).
assert(Check:globals_check journal_key(routine_keeps_global journal_key 16) (Yh guestFn_htab_set)=true)by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _(@Yuj F journal_key 16)_ Check s t _(proj1 M)Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off FitO;unfold Yl;apply(proj2 Tframe);unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Range _ _ Log)as(_&_&LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->Yl t(YhU log i)off=Yl s(YhU log i)off).
{ intros i off Lt FitO.
destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply(W _ _ _ Log);unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold Yn in H0,P;rewrite P in H0;injection H0 as<-.
rewrite Ct in C0;injection C0 as<-.
destruct(Hist hp num H Count off I)as(r&S&Tr&Away&Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->Yl t(YhU log i)o=Yl s(YhU log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(Yo item=Yo r))eqn:Match.
+apply bool_decide_spec in Match.
assert(E:r=item)by(exact(Yba s hp hp r item(proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(Yd7 item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
*intros b len b' len' [-> ->]Seg;apply(proj2(proj1 Kept(Yd7 item a)ltac:(apply in_elt))_ _ _ _ Log Seg).
*refine(YOf s t log(w2n num)(w2n num)hp stop item(Yd7 item a) (N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(YeJi hp item ky stop Region(proj1 Span)).
-- exact(YipO t hp item ky stop a Fresh Region New(proj1 Span)).
+assert(Ne:Yo item<>Yo r)by(intro E;assert(Bb:bool_decide(Yo item=Yo r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(YOf s t log(w2n num)(w2n num)hp stop r r(N.le_refl _)eq_refl KeyFrame(fun k R=>YeJi hp r k stop R(proj1 Span))Saved))].
apply(YrR t hp stop r(proj1 Span));apply(Yfc s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec&Mem&Eq).
destruct(Ybv s tx _ fresh spec Tx Mem)as(xs&q&ys&E& ((_&Gq) &_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(Yl s tx(record_offset spec)=Word(Yo q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(Yba s hp hp r q(proj1 Tr) (proj1(proj1 Group q InQ)));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb&ky&val&Cell&K0&V0&off&I&D&Sl).
exists tb,ky,val;rewrite !Record by(clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End RuntimeMarks.
End QckK.
Module QckL.
Import QckK Qek Qa0 QT.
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
Import QZ Qaa QaE QN Qau Qat QaT Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QOt Qby QaR.
Import QSR Q5T.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcbA Qcjl QQ QU QaQ.
Import Qb9P Qcjm Qa9.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns log YP ->List.In row tx_rows ->record_offset row<>32 ->Yl s tx(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Ycg(record_key_size row)owns key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeV tx log s ->YqH s tx fence ->YeV tx log t/\YqH t tx fence.
Proof.
intros Group Bs Tx Log Member Diff Slot M T K V Q Run(Links&J)St.
split.
- split.
+exact(Yf2W s t bs tx msg fence first owns false row dst key value ret Group Bs Tx Links ltac:(discriminate)Member Slot M T K V(or_intror Q)Run).
+exact(YiuD bs tx log msg fence first owns s t false row dst key value ret Group Bs Tx Log Links ltac:(discriminate)Member Slot M T K V(proj1 Q) (proj2 Q)Run J).
- refine(Yitu s t bs tx msg fence first owns(Some false)row dst key value ret Group Member Diff Slot M T K V Run St _).
pose proof(proj1(Yihl s t bs tx msg fence first owns(Some false)row dst key value ret Group Member Slot M T K V Run))as Keep.
pose proof Group as(hp&_&_&_&_&_&_&_&Bound&_).
unfold Yl;apply(Keep tx 72 _ Tx).
unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End QckL.
Module QckM.
Import Qb3h QckJ QckL QOt QSR Q5T QchB QbE QaR.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL Qb5 Qas QZ QT QU Qdv Qaa QaE QQ Qac Qek QJ Qab QAq QcG QaT Qae Qa0 Qcp.
Open Scope N_scope.
Import alignment.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:mapped s ->owns bs 80 ->owns tx 72 ->owns log YP ->YbC s log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst ->List.In(record_offset spec)[16;48;64] ->Ycg(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->YeV tx log s ->YqH s tx fence ->YeV tx log t/\YqH t tx fence.
Proof.
intros Ms OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybv s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(YiuC s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YZm s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yav en).
{ refine(YN7 s en bs tx msg fence first h top owns log YP 0 R Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Se:YqH en tx fence).
{ refine(Yitt s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnB OwnT Jown Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je)Se)as((Lf&Jf) &Sf).
split;[exact(conj(Ycc fin t End Lf)(YDj fin t tx log End Jf))|].
change(YqH(Yj t)tx fence);rewrite End.
exact Sf.
Qed.
End QckM.
Module QckN.
Import Qb5 Qck5 QcE0 Q9N QcE2 Qck4 Qat QQ Qad QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QJ Qae Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qck7 QGS Qcb1 QAm QJm QcHe QQZ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QbNL QKD QVk Qaa QkY Q7D QZ QZM Qlq Qa9.
Theorem reserved_sponge_frame(start head entry t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp top:mapped entry ->Yn entry hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top ->w2n top<=w2n Yy -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals entry)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws") ->memaddrs t=memaddrs entry ->be t=be entry -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a) -> (forall a,w2n Yy<=w2n a ->memory t a=memory entry a) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in live entry ->live t/\(Ydl entry tx ->Ydl t tx).
Proof.
intros Me H Ht At Sp1 Sp2 Names World Dm Bm Low High Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live Old.
pose proof Old as((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst).
pose proof Tb as(hq&a0&b0&Hq&Al&Cap&Grp).
pose proof(Yne entry hq hp Hq H)as ->.
pose proof(Yv7 entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
destruct(Yhig entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>Y0k entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split.
2:{ intros R;exact(Yhii entry t bs tx msg fence first owns hp top RT Pre R H Ht Sp1 ltac:(lia)Dm Bm(fun a Bound Hi=>Band a ltac:(lia)Hi)). }
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Ywj entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|lia]. }
destruct(Y60 child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_& (digits&Hp&Early) &_).
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YXJ entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhpb t tx hp top Rows Sp1))))|].
split.
*unfold Yl in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(Same:forall j,j<=168 ->Yl t msg j=Yl entry msg j).
{ intros j Hj;unfold Yl;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End QckN.
Module QckO.
Import Qck9 Q5l QY1 QckI Qaz Qcjy QU Qb5 Qck5 Q9N Qck4 Qat QQ Qad QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag QQ QG QJ Qac Qae Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qo3 Qav Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QaR QVk QkY Q7D Qau QZM Qa9.
Import QckN QJl QbjT Qek QcH Qo3 Qag Qav Qmv Q2c QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")YmX root=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reserved_code_hash(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in live owns s ->exists en fin,reached root s YiK en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ evaluate(YiK,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ live larger en/\Ycg 32 larger hp/\(Ydl s tx ->Ydl en tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_& (Sc&_) & (hq&a0&b0&Hq&Al&Cap&_) &_) &_).
pose proof(Yne _ hq hp Hq H)as ->.
destruct(YiuA s t hp clen _ _ _ ret Ms H Cap Clen(Y6j start s M Base Root)Run)as(en&fin&Visit&Hh&Hc&Loc&Top&Span&AllNames&Dm&Bm&Keep&Eu&Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(YmB hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))ltac:(intros a Up;apply Keep;[change(w2n YG)with 2701132496;change(w2n Yy)with 2952790016 in Up;lia|right;lia])Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid&Rows).
assert(Group:Y7 en bs tx msg fence first larger).
{ refine(YgqF s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YE bs) (w2n pl)ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
split;[exact Fit|].
intros x(j&Jj& ->);exists hp,32;split;[right;auto|unfold YD].
rewrite(YoW hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End QckO.
Module QckP.
Import QckI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf QY QQ Qap QbMH QJl Qc0 Qtb QbC QU QaA QB3.
Import asm.
Import extra.
Import Q5C QbMJ Qby Qab QZ Qtb QU Qac Qad Qae.
Import Parameters.
Import QbMK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qo3 Qag Qav.
  Local Example updates_ws:keeps_key(strlit "ws")YmX YfrW=true.
Proof. vm_compute;reflexivity. Qed.
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=YiK.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yj y=Yj x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") -> (forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem YiuE t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If YWS YFy panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]YfrW).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(YdO g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root YiK s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(YrC _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YFy s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run YWS YFy panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(YfrZ s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YI _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(reached_trans _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm ltac:(apply G;discriminate)ltac:(intros k[<-|[<-|[<-|[]]]];apply G;discriminate)(fun a0 A0=>Hi a0 ltac:(lia))Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)by(intros key K;unfold Ya;rewrite(Yl4(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Yl4(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&p&ls&sh&val&z&last&A&Look&Site&Ev&Body&E& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as<-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp&Ptr&Al&Max).
destruct(YiuB c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back&Hi).
eapply(Same fin);[exact(YI _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit) (fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1(path_mapped _ _ _ _ M Body))updates_ws Visit))Keys Hi Pc)Exec).
Qed.
End UpdatesHigh.
End QckP.
Module QckQ.
Import Qck9 Q5l QY1 Qaz Qcjy QU Qb5 Qck5 Q9N Qck4 Qat QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ QY Qac Qae Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QVk QkY Q7D QZ Qa9.
Import QckN QJl Qek Qmv QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QckO QckP QkM Qby.
Theorem reserved_set_code(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->let Q:=fun x=>live larger x/\Ydl x tx in(forall en x y v dst desc,reached root s YiK en ->reached YiK en(Yh guestFn_jset)x ->Ycg 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->Yl x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) -> (forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->live owns s ->Ydl s tx ->(live owns t/\Ydl t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&Words&Rows&TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback bs tx log fence).
set(Q:=fun y=>Q0 y/\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yj y=Yj x ->Q x ->Q y).
{ intros x y My E((Jx&Rx) &TrackX).
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own) (f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(Ydl(Yj y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y/\(Track x ->Track y)) ->Q y)by(intros x y(_&Tx) (Ly&Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(YiuE en Q tx ptr clen hp Men Same _ _(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E)) (fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(reached_trans _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx&Rx) &J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm) (proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm) (fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy&Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own) (table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm)) (table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm) (table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm) (fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L(Nm _(or_intror(or_intror(or_introl eq_refl))))Fee St). }
destruct(Same fin t(YI _ _ _ _ Run Ms)Back End)as((Lt&Rt) &Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(Yen t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End QckQ.
Module QckR.
Import Q9N QcEe Qb4a QckA QcHe.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qp9 Qau QfS Qae QaT Qa9 QQ QN QT QJ QZ QaQ QaR QaE QiN QdO Qb3h QcG Qab Qb4a QJX QJs Qaa Qad.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM QbZ QcD Qml QnY Qhe Qx9 QAm Qe5 Qdv QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QGS Qcb7 QJm QfO Qht Qap.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA u msg).
Theorem loop_journal_data(s t:S)hp top cnt:mapped s ->Yn s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->globals t=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord cnt) ->memaddrs t=memaddrs s ->be t=be s ->YUo s t hp top log ->YH ev ->owns log YP ->YbW bs tx log bo arr floor ->P s ->Scan t ->P t/\(Ydl s tx ->Ydl t tx).
Proof.
intros M Ptr Al Span Gl Dom Byte Write Fr Owned(BL&LB&BA&AT&AF) ((Sc&_) &Cache& (Storage&cap&Hcap&Account) &Link& (src&From&Src) &dst&To&Dst)St.
pose proof(proj1 Sc)as Tables.
pose proof Tables as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Fp&_).
pose proof(eq_trans(eq_sym H0)Ptr)as Eq0;injection Eq0 as ->.
pose proof(eq_trans(eq_sym Hcap)Ptr)as Ec;injection Ec as ->.
assert(After:Yn t top)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Old:Yy8 s t hp log)by(intros a Ha;exact(Write a(or_introl Ha))).
split.
2:{ intros R;refine(Yhjl s t bs tx msg fence first owns log YP hp top Tables Owned ltac:(lia)ltac:(lia)R Ptr After(proj1 Span)Dom Byte _).
intros a Ha Hole;apply Old;lia. }
split;[exact St|split].
2:{ destruct(Yeq5 s t bs tx msg fence first owns hp log hp Tables Ptr Owned ltac:(lia) (N.le_refl _)Storage Account Ts Dom Byte Old)as(Empty&Ready).
split;[exact(conj Empty(ex_intro _ top(conj After(Yhpb t tx hp top Ready(proj1 Span)))))|].
split.
- unfold Yl;rewrite Write;[exact Link| |];destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n hp<=w2n top<=scratchStart)in Span;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Same:forall j,j<=168 ->Yl t msg j=Yl s msg j).
{ intros j Hj;unfold Yl;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));split;[exists src|exists dst];auto. }
destruct Cache as((w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=YnU w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yi6 s bs tx msg fence first owns _ Tables(Yi6 s bs tx msg fence first X other Group Extra)). }
pose proof Live0 as(h&H&A&Max&Base&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Size&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a/\exists b len,R b len/\YD b len a/\ ~(w2n log<=w2n a<w2n log+YP)).
pose proof(eq_trans(eq_sym H)Ptr)as Eh;injection Eh as ->.
assert(New:Y7 t bs tx msg fence first R).
{ refine(YZm s t bs tx msg fence first hp top R log Full Ptr After Al Span BL ltac:(lia)(or_introl Owned)_ Ts Dom Byte Old).
rewrite Gl,!FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall a,watch a ->memory t a=memory s a).
{ intros a(_&b&len&O& (Low&High) &Away);apply Old;[|exact Away].
destruct Full as(h1&_&_&_&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H1)Ptr)as Eq1;injection Eq1 as ->.
destruct(Bounds b len O);lia. }
pose proof(proj1 Span)as Grow;pose proof(proj2 Span)as Limit.
assert(Stable:Ycm t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t w bs lo hi(Yo item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply Ylb|].
unfold YD;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
assert(Cache:Yay t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(Yjd s t hp top w item Ready Grow ltac:(rewrite Gl,!FLOOKUP_UPDATE;reflexivity)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low&_);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(YuG s hp item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YD in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split.
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(Yen t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(Yen t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End QckR.
Module QckS.
Import Q9N QcEm QKD QcEl Q8w QcEL Qck4 Qw2 Qck5.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 Qau QfS Qae QaJ QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QiN QdO QcG Qab Q8w QJX QJs Qek Qb3 Qaa Qad.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QbZ Qx9 QAm QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QfO Qht QaD Qau Qae QfA Qb3 Qas Qaa QZ QcG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU Qae.
Import QGS QJm Qcb9 Qa9 Qad QUS Qa0 Qck7 QVk QkY Q7D Qap Qaa Qnc Qek QcbB QfA QbZ QfO Qht.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Definition commit_layout(s:S):=Lay s/\Scan s owns/\Yjf s written second/\ forall a,(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a ->memory s a=memory head a.
Theorem YiuF(s t:S)row dst key value ret:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->List.In row tx_rows ->~List.In(record_offset row)[8;24;40;56] ->record_offset row<=64 ->YenK s row dst ->Yl s tx(record_offset row)=Word dst ->Ycg(record_key_size row)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->commit_layout s ->commit_layout t/\ ((record_offset row=16 \/record_offset row=48) ->Ydl s tx ->Ydl t tx).
Proof.
intros M Fr Sub Pl Bo Link Member Off Size Linked Slot(Fit&Cover)T K V Run(L& (Sc&Ix) &Tb&Wt).
pose proof(Yi6 s bs tx msg fence first owns owns(proj1 Sc) (proj1 Sc))as Full.
destruct(Yhju s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns owns row dst key value ret M L Ix Full Sub Member Off Size Linked Slot Fit Cover T K V Run)as(Lt&St&New&Stable&High&Warm0&_&Exp).
split.
2:{ intros Offs Rows.
refine(Yhjw s t bs tx msg fence first owns row dst key value ret(proj1 Sc)Member Offs Slot M T K V Run Rows _ Exp).
intros i OffI;unfold Yl;apply(Stable tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto))).
destruct(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&Fp&_).
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Keep:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O;exact(Stable b len a(or_introl O))).
assert(Warm:forall h r,Yn s h ->Ybl s h r ->Yl s msg 152=Word(Yo r) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a)by(intros h r H Rr;exact(Warm0 h r 152 H Rr(or_introl eq_refl))).
split;[exact Lt|split;[exact St|split;[exact(YhjA t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YD;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Ylb|].
unfold YD;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
- destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
- apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
- apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mw;lia.
- inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_&Sl) &_);change(Yl s msg 152=Word(Yo r))in Sl.
assert(E:tab=Yo r).
{ unfold Yl in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:YV r(Yo r)88)by(left;auto).
pose proof(YSc s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold YD;rewrite Yq by lia;lia.
- apply Mw;lia.
- apply Mw;lia.
Qed.
End Storage.
End QckS.
Module QckT.
Import QckS QcEp QcEo QcE7 Qlq QcDi QiN QKD Qck4 Qck5.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QQ QN QT QJ QaQ Qb5 QaE QiN QdO QcG Qab QJX QJs Qb3 Qaa Qad.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC Qx9 QAm QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QQ QJ Qr5 QaH QfF QkY QcK QfO Qht QaD Qae Qb3 Qas Qaa QcG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT Qae.
Import QGS QJm Qcb9 Qa9 Qad QUS Qck7 QVk QkY Q7D Qap Qaa QcbB QfO Qht.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Theorem YiuG(s t:S) (next cnt:word 64):mapped s ->YH ev ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->owns log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord cnt) ->memaddrs t=memaddrs s ->be t=be s ->aligned 3 next=true -> (forall hp,Yn s hp ->w2n hp<=w2n next/\w2n next<=w2n Yy/\YUo s t hp next log) ->L s ->L t.
Proof.
intros Ms Fr Pre Ord OwnLog JLo JB BA AT ArrF PB MT TW G Dm Bm Al Grow(Lay& (Sc&Ix) &Tb&Wt).
assert(JHi:w2n log+YP<=w2n tx)by lia.
pose proof Tb as(hp&a0&b0&H&Alh&Cap&Grp).
destruct(Grow hp H)as(Lo1&Hi1&Write).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YwQ _ h1 hp H1 H)as E1;subst h1.
assert(Ht:Yn t next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+YP<=w2n a) ->memory t a=memory s a).
{ intros a Hi Hole;apply Write;[left;exact Hi|lia]. }
assert(Span:w2n hp<=w2n next<=w2n Yy)by lia.
destruct(Yhk2 s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp next log YP Lay Ix Ms H Ht Al Span(fun old fresh warm _ _ _ G0 a C=>Yhk3 s bs tx msg fence first hp log YP owns old fresh warm RT OwnLog JLo JHi H G0 a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split;[exact Lt|split;[exact(conj(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns _ RCt)Ixt)|split]].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n log+YP<=w2n a)by(intros ax Wax;lia).
exact(Ywj s t written second hp next Tb H Ht Al Span Dm Bm(fun a Wa Ha=>Band a Ha(or_intror(Ab a Wa)))Ord).
- intros a Hit;rewrite<-(Wt a Hit).
pose proof(Yv7 s written second hp Tb H).
destruct(auth_band_cases start bs pl bo ev msg tab a Hit)as[W|(EndA&_)];[|apply Band;lia].
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Inside;apply Band;lia.
+subst a;destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n next<=scratchStart)in Hi1.
apply Write;[right|];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Storage.
End QckT.
Module QckU.
Import QckR QcbB Q9N QcEm QkM QckT Qdv QbM2 QckS QcE7 QcDi QiN QcEl Qck4 Qw2 Qck5.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 QfS Qae QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QaE QiN QdO QcG Qac Qab QJX QJs QlH Qek Qb3 Qaa Qad.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM QbZ Qx9 QAm Qdv QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QaR QfO Qht QaD Qae Qb3 Qas Qaa QZ Qac QcG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT QU Qae.
Import QGS QJm Qcb9 Qa9 Qad QUS Qa0 Qck7 QVk QkY Q7D Qap Qaa Qek QcbB QbZ QfO Qht.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation row48:=(Build_record_table 48 32 32 8).
Local Abbreviation Qst:=(fun x=>live x/\Ydl x tx).
Lemma code_48_set(s t:S)dst key val ret:mapped s ->(forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Ycg 32 owns key ->Yl s tx 48=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Qst s ->Qst t.
Proof.
intros M Sub Fr PB BT Link Q Slot T K V Run((Ls&Data) &Rs).
pose proof Ls as(LayS& (Sc&Ix) &_).
assert(Tin:List.In row48 tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
assert(Off:~List.In(record_offset row48)[8;24;40;56])by(vm_compute;intuition discriminate).
pose proof(Yhjv s tx row48 dst Rs(or_intror eq_refl)Slot)as Strong.
pose proof(YiuF start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex s t row48 dst key val ret M Fr Sub PB BT Link Tin Off ltac:(cbn;lia)Strong Slot Q T K V Run Ls)as(Lt&NextRows).
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Y7 s bs tx msg fence first R ->Y7 t bs tx msg fence first R).
{ intros R Inc RT.
pose proof(Yi6 s bs tx msg fence first owns R(proj1 Sc)RT)as Full.
assert(QR:Ycg 32 R key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&O&Fit);exists b,len;exact(conj(Inc _ _ O)Fit)]. }
destruct(Yhju s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns R row48 dst key val ret M LayS Ix Full Sub Tin Off ltac:(cbn;lia)Strong Slot(proj1 Q) (proj2 QR)T K V Run)as(_&_&New&_).
exact(Yen t bs tx msg fence first _ R(fun b len O=>or_intror O)New). }
split;[split;[exact Lt|]|exact(NextRows(or_intror eq_refl)Rs)].
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some false)row48 dst key val ret M Fr Sub Tin _ Slot T K V Run _ Data).
- split;discriminate.
- intros R Inc((RT&_) &_);destruct Lt as(_& ((_&Cat) &Sep) &_).
exact(conj(conj(Post R Inc RT)Cat)Sep).
Qed.
Theorem loop_code_publish(root:prog 64)(entry s t:S)dst key val rv:mapped entry ->reached root entry jset s -> (forall b len,base b len ->owns b len) ->YH ev ->YbW bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written+88<=w2n second ->Yl head msg 152=Word tab ->YbC s log ->Ycg 32 owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Yl s tx 48=Word dst ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Qst s ->Qst t.
Proof.
intros M At Base Fr Geo PB MT TW Ord Link(J&Cap)Q Tab K0 Value Slot Run((Init&Data) &Rows).
pose proof Geo as(Before&JB&BA&AT&FloorLo).
pose proof Init as(_& (R&_) &_).
pose proof(proj1 R)as(h&os&fs&ws0&H&_&Max&BL&TL&MF&Ff&Fh&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YEM root entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Field:Yl en tx 48=Word dst).
{ unfold Yl;rewrite Write;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,Yn s q ->w2n q<=w2n top/\w2n top<=w2n Yy/\YUo s en q top log).
{ intros q Hq;rewrite(YwQ _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(YiuG start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr ltac:(apply Base;left;apply Ylb)ltac:(lia)Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
destruct(loop_journal_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s en h top _ Ms H Al Span Names Dom Byte Write Fr Jown Geo Data(proj1(proj2 Mid)))as(MidData&Rnext).
destruct(code_48_set en fin dst key val v Me Base Fr PB ltac:(lia)Link Q Field T K V Exec(conj(conj Mid MidData)(Rnext Rows)))as(Last&Rd).
split;[|change(Ydl(Yj t)tx);rewrite End;exact Rd].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second _ ev addresses Ex ltac:(apply Base;left;right;auto)Ord Fr fin t(YI _ _ _ _ Exec Me) (f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End)Last).
Qed.
End Storage.
End QckU.
Module QckV.
Import QaT Qck9 Q5l QY1 Qio Qcjy QckM Qa0.
Import QbK1 SiteTracker QaV Qb3.
Import QckQ QckU QbF9 QyN QcDo QpI QdF QaU Qdv QaD Qas QJ QU Qck5 Q9N Qck4 Qw2 Qat QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq QY Qac QaV Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QVk QkY Q7D QZ Qa9.
Import QckN QJl Qek Qmv QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QckO QckP Qby.
Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL call ->reached YcL call Yjr hs ->Ya hs(strlit "authority")key ->Ycg 20 owns key ->lreach Yjr hs q u ->YJ q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yah o ->lower<=clock t ->YH child ->(forall a len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->YbW bs tx log bo arr floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yl head msg 152=Word tab -> (forall x,reached YcL call(Yh guestFn_jset)x ->YbC x log) ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcL call p x ->Ya x(strlit "addr")key ->Ycg 20 R key ->evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->live R x ->Ydl x tx ->(live R y/\Ydl y tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->live owns s ->Ydl s tx ->(live owns t/\Ydl t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(Y8 _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YfVo call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(YhiV hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcD u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_&_& (hp&a0&b0&H&_) &_) &_).
pose proof Geo as(BL&LB&BA&AT&AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret M Base(reached_trans _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Ylb)ltac:(apply Sub;left;left;apply active_key_region)ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp/\len=32))row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (reached_trans _ _ _ _ _ _ Visit Rj))_ _ _(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex YiK en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X&RX)EvalX.
pose proof(YaP _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp/\len=32))p x y v(fun _ _ O=>or_introl O)Kind(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a&len&O&Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End QckV.
Module QckW.
Import Q9N QcEe QtS QckT Qdv QbM2 QckS QcE7 QcDi QiN QKD Qck4 Qw2 Qck5.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 QfS Qae QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ Qb5 QaE QiN QdO QcG Q2G Qac Qab Q8w Qb4a QJX QJs QlH Qek Qb3 Qaa Qad.
Import panLang.
Import Q7P QFq Qaj Qby Qaa.
Import QPC Qx9 QAm Qdv QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QfO Qht QaD Qae Qb3 Qas Qaa QZ Qac QcG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT QU Qae.
Import QGS QJm Qcb9 Q2G Qa9 Qad QUS Qa0 Qck7 QVk QkY Q7D Qap Qaa Qek QcbB QfO Qht.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yh guestFn_jset).
Lemma YiuH s t:owns fence(w2n first-w2n fence) ->w2n written<=w2n second ->mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros owned Ord M E D B A.
- destruct A as(Layout&Gr&Pair&Words).
pose proof Pair as(h&a&b&Ptr&Al&Max&_).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:Yn t h)by(unfold Yn;rewrite Gl;exact Ptr).
split;[|split;[exact(Yz2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+refine(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s t h h Ex Layout(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+exact(Ywj s t written second h h Pair Ptr Top Al ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
+intros;rewrite Mem;auto.
Qed.
Theorem YiuI(entry s t:S)key rv:mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->YH ev ->YbW bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written<=w2n second ->Yl head msg 152=Word tab ->YbC s log ->commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->L s ->L t/\(Ydl s tx ->Ydl t tx).
Proof.
intros M At Addr Q Base Fr(Before&JB&BA&AT&FloorLo)PB MT TW Ord Link(J&Cap) (Storage&hp&H&Account)Run Init.
pose proof Init as(_& (R&_) &_).
assert(After:w2n log+YP<=w2n tx)by lia.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
destruct(Yzr entry s tx(proj1 M)At Ts)as(dst&arg&val&_&Slot&Tab&Key&Value).
pose proof(Yzb entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YEM commit entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
destruct(Yeq5 s en bs tx msg fence first owns h log h(proj1 R)H Jown After(N.le_refl _)Storage Account(Nm _(or_intror(or_introl eq_refl)))Dom Byte(fun a Hi=>Write a(or_introl Hi)))as(Empty&Ready).
assert(TxWord:forall i,i<=64 ->Yl en tx i=Yl s tx i).
{ intros i Bound;unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yl en tx 16=Word dst)by(now rewrite TxWord by lia).
assert(Strong:YenK en Yxp dst).
{ apply(YenO en tx h dst Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as<-;lia. }
assert(Member:List.In Yxp tx_rows)by(unfold Yxp,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,Yn s q ->w2n q<=w2n top/\w2n top<=w2n Yy/\YUo s en q top log).
{ intros q Hq;rewrite(YwQ _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(YiuG start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr ltac:(apply Base;left;apply Ylb)Ord Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
pose proof(YiuF start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en fin Yxp dst key val v Me Fr Base PB ltac:(lia)Link Member ltac:(vm_compute;intuition discriminate)ltac:(unfold Yxp;cbn;lia)Strong Field Q T K V Exec Mid)as(Last&NextRows).
split.
2:{ intros Rs;change(Ydl(Yj t)tx);rewrite End.
apply(NextRows(or_introl eq_refl)).
refine(Yhjl s en bs tx msg fence first owns log YP h top(proj1 R)Jown After ltac:(lia)Rs H Top(proj1 Span)Dom Byte _).
intros a Hi Hole;apply Write;lia. }
exact(YiuH fin t ltac:(apply Base;left;right;auto)Ord(YI _ _ _ _ Exec Me) (f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End)Last).
Qed.
End Storage.
End QckW.
Module QckX.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaE QiN QdO QcG Qab QJX QJs Qek Qb3 Qaa.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC Qx9 QAm Qdv QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QGS Qcb7 QJm QfO Qht Qap.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA u msg).
Theorem loop_commit_data input ctxt s0 k lower(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start commit s ->lower<=clock t ->YbC s log ->mapped s ->Ya s(strlit "addr")key ->Ycg 20 owns key -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->YH ev ->YbW bs tx log bo arr floor ->evaluate(commit,s)=(Some(panSem.Return ret),t) ->P s ->Scan t ->P t.
Proof.
intros D Init U Pair Root Time Names M Addr Q Sub Room Fr Bounds Run((Sc&Ix) &Cache&Rows&Link& (src&From&Src) &dst&To&Dst)End.
assert(Reg:YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
destruct(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower commit s t key ret D Init U Pair Root Time(or_introl(conj eq_refl Names))M Addr Q Owned Room Bounds Rows Run(conj Reg Cache))as(Next&_&CT).
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_).
pose proof(w2n_lt h)as HL.
destruct Bounds as(BL&LB&BA&AT&AF).
destruct Names as(J&Cap).
set(watch:=fun a:word 64=>a=(ev+n2w 112)%w \/a=(msg+n2w 16)%w \/a=(msg+n2w 32)%w).
assert(Cover:forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len/\YD b len a).
{ intros a[->|Cases].
- left;destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|].
unfold YD;destruct Cases as[->| ->];rewrite Yq by lia;lia. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros a Hit;destruct(Cover a Hit)as[H|_].
- change(2952790016<=w2n a)in H;change(w2n h<=2952790016)in Max;lia.
- destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n h<=2952790016)in Max.
destruct Hit as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yfr6 s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret M Addr Q Sub Room Cover Away BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap Reg Rows Run)as(_&_&Keep).
split;[exact End|split;[exact CT|]].
split;[exact Next|split;[unfold Yl;rewrite Keep by(now left);exact Link|]].
split;[exists src|exists dst];split;try assumption;unfold Yl;rewrite Keep by(right;auto);assumption.
Qed.
End Transfer.
End QckX.
Module QckY.
Import Qck9 QckM Qcjy QJs QJX Q9N QckW QckX QPC Q2G Q7P QFq Q3u QckT Qdv QbM2 QckS QcDi QiN Qck4 Qck5.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QiN QdO QbE QcG QGI Q2G Qac Qab Qb4Z QJX QJs QxM Qek Qb3.
Import panLang.
Import Q7P QFq Q3u Qaj Qby.
Import QPC QkM Qx9 QAm Qdv QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QfO Qht QaD Qae QfA Qb3 Qas QZ Qac QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT QU Qae QxM QbE.
Import QGS QJm Qcb9 Q2G Qa9 QUS QcbA Qb4Y Qck7 QVk QkY Q7D Qap Qek QcbB QfA QfO Qht.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start commit en ->lower<=clock t ->YbC en log ->mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YH ev ->YbW bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written<=w2n second ->Yl head msg 152=Word tab ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->live en ->live t/\(Ydl en tx ->Ydl t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout&Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence/\L x/\(Ydl en tx ->Ydl x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St&hp&H&A) &Ls&Ready&TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0&B0&L0&Fee&St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(YiuH start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq&Hq&Rq).
exists hq;split;[unfold Yn;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0&Sl&Ry).
exists r0;split;[unfold Yl;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YFx s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YYF s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(Y3J en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C&Lu&ReadyU&Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YSH u v value Mu(YenI u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm&_&Bm&_);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(Ym2 en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:YbC u log).
{ destruct Names as(J&Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(YiuI start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv&KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A&B&L0&Fee&St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzr en u tx(proj1 Map)Visit Ts)as(dst&arg&val&_&Slot&Tab&Arg&Value).
pose proof(Yzb en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns Yxp dst key val value Mu _ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL&LB&BA&AT&AF).
refine(proj1(YeqM en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_& (Sc&_) &_).
destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
pose proof(proj2(Final(YI _ _ _ _ Run Map)))as(Lt&Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.
End QckY.
Module QckZ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QaM QaWh QQ Qac QeL Qab Qaf QJ Qbj Qae Qby Qak QaA QcI Qad QN QajP.
Import Parameters.
Open Scope N_scope.
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example YbF2:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.
Local Example nonce_callee_bindings:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YB5 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YEB a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YB5 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Ne].
apply(YEB a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.
Import Qa4 Qbt QaN.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)nonce_copy) [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiuJ {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u v,Yj v=Yj u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->Yj en=Yj s ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) -> (forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite YbF2 in Run.
destruct(YTq _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-YbF2;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(Qbt.Yed _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl(Read _ _ _ ReadAt eq_refl Arg(Same s(set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp&Heap&Align&Cap).
destruct(YaG nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbW before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&_&Frame&HighCopy).
destruct(YaG nonce_store nonce_finish copied finish ret eq_refl Suffix)as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaG nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)as(saved&CommitRun&End).
apply Yqg in End;subst finish.
destruct(Ydh updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yal updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybg _ nonce_store eq_refl _ _ _ Store Logic.I), (Ybg(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybg _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_&Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_&Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
assert(Updated:table_heap_frame before updated hp(Yac hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold Yn;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(YbU key _(YbM key 5)nonce_copy(Check key In)before copied None(YN _ _(proj1 Map)_ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(Yj saved=Yj last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg(Same updated(set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys High))Body).
Qed.
Theorem YiuK {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u v,Yj v=Yj u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) -> (forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
exact(YiuJ s t ret R Post Map Initial Same ReturnFrame(fun en last v At _=>Read en last v At)Position Transfer Edit Run).
Qed.
End QckZ.
Module Qcka.
Import Qck9 QY1 Qcjy Qck8 Q9N QcDy QZM Qby QckZ Qck5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QJ QQ Qdx QkY QtS QfO Qht Qad Qaa QU Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaj Qab ProtectedGlobal Qb12.
Import Qc7 QhA.
Import QGS Qcb9 Qcb3 Qap Qaa QcK.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck7 QKD QVk.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Ydl u tx).
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_nonce(s t:S)ret:mapped s ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YH ev ->owns fence(w2n first-w2n fence) ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->P s -> (forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last/\(Track en ->Track last)) ->P t/\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0&Rows0);split;[|exact(YDt ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }
set(R:=fun u:S=>mapped u ->P u/\(Track s ->Track u)).
assert(Lift:forall u v,Yj v=Yj u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu&Ju);split.
2:{ intros First;destruct(Ju First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YiuK s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YI _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_&_& (h&a0&b0&H&Al&Cap&_) &_) &_) &_).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0) &J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA y msg).
{ exact(YIH sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm0&Mf&End&_).
pose proof(Yne sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YHz sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Ywj sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yv7 sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+split.
*refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo&Up&_);change(w2n ev+280<=2965299200)in Up.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End Qcka.
Module Qckb.
Import QcSS Qcdh QcF.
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
Import QZ QRw Qaa QaE Qx2 QnT QR8 QN Qat QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QOt Qby QaR QZM.
Import Qb90 QaL QbE QSR Q5T.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma fee_links_lookup(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->YikW e site bs tx msg owns ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeV tx log e ->YqH e tx fence ->YeV tx log site/\YqH site tx fence.
Proof.
intros Group H Last Grow Bs Ts D B Low Read Below Key(Links&OldJournal)St.
pose proof Group as(h&old&fresh&warm&Layout).
pose proof Layout as(Ptr&_&_&BT&TF&FM&MF&FH&B0&T0&Block&Tr&Warm&Gr&_).
pose proof(Yne e h hp Ptr H)as Eq;subst h.
pose proof(Read hp old fresh warm H Block Tr Warm Gr)as Rows.
split.
2:{ refine(Yitt e site tx fence St _ D(eq_trans Ts _)).
- destruct St as((addr&_& (_&Field) &_&Floor&Bound) &_).
intros tab Slot;rewrite Field in Slot;injection Slot as<-.
split;[rewrite<-Field|split];unfold Yl;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_&Name&_) &_);exact Name. }
split.
- refine(YiMz e site bs tx msg fence first hp top old fresh warm owns Layout _ Last Grow(eq_trans Bs B0) (eq_trans Ts T0)D B Links).
intros a A;apply Rows.
destruct A as[X|[X|[X|(r&b&len&I&Seg&Cell)]]];[now left|now right;left|now right;right;left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|now split].
- destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yl site tx off=Yl e tx off).
{ intros off Fit;unfold Yl;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl site(YhU log i)off=Yl e(YhU log i)off).
{ intros i off Lt Fit.
destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeY4 e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
*intros off r I S T b len x Seg In.
destruct(YCN e hp r b len T Seg)as(L&_&Upper).
destruct(YY2 off ltac:(cbn in I|-*;tauto))as(spec&Tin&_&Off).
destruct(Ybv e tx _ _ spec Tr Tin)as(xs&q&ys&Eq& (Dom&Field) &_).
assert(Slot:Yan e tx(record_offset spec)(Yo r))by(split;[exact Dom|now rewrite Off]).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Yba e hp hp q r Rq(proj1 T)).
rewrite(proj2 Slot)in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg In)).
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qckb.
Module Qckc.
Import Qckb Qck9 Qa4 QnT Qag Qck8 Q9N QU QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaV QcK.
Local Opaque evaluate Yi guestAst.
Import QyN QXd.
Import SourceSemantics Parameters.
Import QKD Qmv Qaa Qae Qad.
Import QpI SiteTracker QVk.
Import QGS Qcb9 Qcb3 Qap.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck5.
Import Qck2 Qcdh QcDx QsA Qy4 Qag Qhr Qca QkM.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q args body rt o initial key0(watch:word 64->Prop)child addresses:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg9 head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach Yg9 head q u ->YJ q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(body,entry)=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written -> (forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->YH child ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0/\len=24)in live entry/\Ydl entry tx ->cache_below entry written -> (live t/\Ydl t tx) /\cache_below t written/\ (loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Fields) &Rows0)Below.
pose proof(Yhie head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Yhic head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Y8 _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcOd _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YqA _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
pose proof(Yv7 entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_&_&_&_&_&_&_&Bs&Tx&_).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt&Ct&Pt).
split.
2:{ split;[exact Bt|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbU journal_key _(YbM journal_key 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YikY entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yl;apply Kept;right.
destruct Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qckc.
Module Qckd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q9K QcG Qas QhA QaT QJ Qaf QU QN QT QcK Qb41 QDI Qav Qb4X Qdx.
Open Scope N_scope.
Import QcDa Qasf Ql1 Qr8 Qca Qck9 QcDJ.
Local Opaque evaluate Yi guestAst.
Local Definition YiuL:=match Yh guestFn_validate_authorization_checks with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Definition code_family:=Eval vm_compute in grow_preparation 14[strlit "get_code";strlit "is_valid_delegation"].
Local Definition code_member f:=existsb(fun k=>bool_decide(k=f))code_family.
Local Example tail_only_code:forallb(YaD Ye5j code_member)(functions guestAst)=true/\ excludes_site Ye5j code_member YiuL=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YiuM {F} root(s u:state 64 F)field key:Yhi7 root ->code s=Yi ->Ya s(strlit "addr")key ->reached root s(YlP field)u ->Ya u(strlit "addr")key.
Proof.
intros Source C Addr Visit.
pose proof(YaR _ _(proj1 deploy_reads_only)root s _ _ C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
refine(YeoW root s key C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact deploy_read_path|vm_compute;reflexivity])Addr _ u Visit _).
destruct field;first[reflexivity|discriminate Allowed].
Qed.
Local Lemma reached_first_step {F} root(start:state 64 F)q u:reached root start q u -> (q=root/\u=start) \/exists p1 s1,child_run root start p1 s1/\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|eapply reached_child;eassumption].
Qed.
Lemma YiuN {F}(s u:state 64 F)field key:code s=Yi ->Ya s(strlit "authority")key ->field<>transaction_code ->reached(Yh guestFn_validate_authorization_checks)s(YlP field)u ->Ya u(strlit "addr")key.
Proof.
intros C Auth Ne Visit.
change(reached(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]YiuL)s(YlP field)u)in Visit.
destruct(reached_first_step _ _ _ _ Visit)as[[Bad _]|(p&x&Step&Rest)];[discriminate Bad|].
pose proof(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))as Cx.
inversion Step;subst;clear Step.
- assert(Lk:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
match goal with H:QJ.entry_call s _ _ _ _ _|-_=>destruct(YdG s _ _ _ _ _ _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C H Lk eq_refl eq_refl)as(a& -> &V&K)end.
cbn[eval lookup_kvar]in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
exact(YiuM _ _ _ field key(or_intror(or_introl eq_refl))Cx K Rest).
- pose proof(YaR _ _(proj1 tail_only_code)_ _ _ _ Cx(proj2 tail_only_code)Rest)as E.
destruct field;first[discriminate E|contradiction].
Qed.
Definition YiuO f:=if decide(f=strlit "validate_authorization_checks")then strlit "authority" else strlit "addr".
Theorem YiuP {F}(s u:state 64 F)f field:YLN f=true ->List.In f loop_readers ->code s=Yi ->reached(bodyof f)s(YlP field)u ->field<>transaction_code ->f<>strlit "get_code" /\forall key,Ya s(YiuO f)key ->Ya u(strlit "addr")key.
Proof.
intros W Read C Visit Ne.
unfold loop_readers in Read;cbn[map List.In]in Read.
destruct Read as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- discriminate W.
- split;[discriminate|intros key A;exact(YiuN s u field key C A Ne Visit)].
- split;[discriminate|intros key A;exact(YiuM(Yh guestFn_account_exists)s u field key(or_intror(or_intror(or_intror eq_refl)))C A Visit)].
- split;[discriminate|intros key A;exact(YiuM(Yh guestFn_get_pre_state_account)s u field key(or_intror(or_intror(or_introl eq_refl)))C A Visit)].
- pose proof(YaR _ _(proj1 code_set_sites_checked)_ _ _ _ C(proj2 code_set_sites_checked)Visit)as E.
destruct field;first[discriminate E|contradiction].
Qed.
End Qckd.
Module Qcke.
Import QXd SiteTracker QpI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q9K QcG Qas QhA QaT QJ QN QT QcK Qdx.
Open Scope N_scope.
Import Qck9.
Local Opaque evaluate Yi guestAst.
Import QeS.
Local Example loop_authority_arguments:allcalls(strlit "account_exists")Yg9=[[Var Local(strlit "authority")]] /\ allcalls(strlit "get_pre_state_account")Yg9=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
End Qcke.
Module Qckf.
Import Qck8 Q9N QcE2 Qck4 Qat Qah QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QQ QG Qaf QJ Qaq Qac QaV Qan Q9z QyN Qca.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgn Qck7 QGS Qcb1 QAm QJm QcHe QQZ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QbNR QbNS QbNL QbJe QXv QKD QVk Qaa QkY Q7D QZ QZM Qlq Qa9.
Theorem cache_recovery_step input ctxt s0 k(head x t:S)site(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(o,t) ->Yah o ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Yis start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child in live entry/\Ydl entry tx ->live t/\Ydl t tx.
Proof.
intros D start G Here Enter entry Run Fin Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Ybz _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Yiu6 input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ylz)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YR6 _ _ _ _ Re)(Yaa _ _ _ D)).
pose proof(Yv7 entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yo(auth_row written a0))with written in L;lia. }
destruct(Yfjr entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y3f o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfv6 entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(Yfv9 entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>Y0k entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(Yhii entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Ywj entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|exact DigA|lia]. }
destruct(Y60 child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_& (digits&Hp&Early) &_).
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia| |exact Hi].
intros d Hd;pose proof(Yne _ digits d Hp Hd)as ->;lia. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YXJ entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhpb t tx hp top Rows Sp1))))|].
split.
*unfold Yl in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(Same:forall j,j<=168 ->Yl t msg j=Yl entry msg j).
{ intros j Hj;unfold Yl;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End Qckf.
Module Qckg.
Import Qck8 Q9N Qck5 QcE0 Qck4 Qckf QbjS QbJf QbFK Q9z Qek QaR Qat Qah QQ Qad QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QQ QG Qaf QJ Qaq Qac Qae Qan Q9z QyN Qca.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgn Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QbNR QbNL QbJe QXv QaR QKD QVk QkY Q7D Qau QZM QbV Qa9.
Theorem cache_authority_seed input ctxt s0 k(head x t:S)site(child:word 64)args b ls rt rv(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(Some(panSem.Return rv),t) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Yis start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child in live entry/\Ydl entry tx ->exists key,Yn entry key/\rv=ValWord key/\reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child owns(fun p len=>p=key/\len=24)t/\ Ydl t tx/\Y7 t bs tx msg fence first(Yk7 owns key) /\ Ycg 20(Yk7 owns key)key.
Proof.
intros D start G Here Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Seed.
pose proof(cache_recovery_step input ctxt s0 k head x t site child args b ls rt _ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run I Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw Seed)as(Final&RowsT).
destruct Seed as[Seed Rows0].
pose proof Seed as((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Ybz _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&oldb&H&Al&Cap&Grp).
destruct(Yiu6 input ctxt s0 k x t site args b ls rt _ hp D G Here Enter Run I H Cap)as(Low&High&World).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ylz)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YR6 _ _ _ _ Re)(Yaa _ _ _ D)).
pose proof(Yv7 entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yo(auth_row written a0))with written in L;lia. }
destruct(Yfjr entry t hp(Some(panSem.Return rv))(proj1 Me)BaseE H SrcHp Al Cap Run(Y3f(Some(panSem.Return rv))I))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfv6 entry t _(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(YfWk entry t hp rv Me H Al Cap Run Nz)as(Erv&Hz&B1&B2).
pose proof(Yne _ top(Yac hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(YfWf start entry t rv M(Yaa _ _ _ D)Re Run Nz)as(gate&key2&_&Ek&_&_&_&_&_&Words).
rewrite Erv in Ek;injection Ek as<-.
assert(Ex:YfpK written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp).
{ apply(YfpO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp Lay).
intros h row Ph Ready _ b0 len Seg.
rewrite(Yne entry h hp Ph H)in Ready.
destruct(Ydw entry hp row b0 len Ready Seg)as(_&Le);unfold YU;right;exact Le. }
destruct(Yhig entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Ex Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>Y0k entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&_).
exists hp;split;[exact H|split;[exact Erv|split;[exact(conj(conj Lt(proj2(proj1 Final)))(proj2 Final))|split;[exact RowsT|split]]]].
- exact(YgqE entry t bs tx msg fence first hp _ owns RT Pre H Hz At B1 B2(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi)).
- split;[pose proof(w2n_lt top);lia|].
intros a A;exists hp,24;split;[right;auto|exact(Words a A)].
Qed.
End Qckg.
Module Qckh.
Import Qck9 QckB Qcjn Qcjy Qio QaT Qck8 Q9N Qck4 Qck5 Qb3 QU Qaq Qckf QbJf Qek QaR Qat Qah QQ QcK Qap QN Qaj QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq Qac QaV Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgn Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QaR QVk QkY Q7D QZ Qa9.
Import Q9s Qckg QWs QbNM QaB QRD Qr8 QckE QaD Qas QDI Qdt QhA.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yng x ->QJ.entry_call x(strlit "recover_authority")[Yt4]b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Yis start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child in(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n written+88<=w2n second ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head child 168=Word tab ->let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yah o ->live x/\Ydl x tx ->exists key,rv=ValWord key/\ reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(Yk7 owns key)written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child owns(fun p len=>p=key/\len=24)t/\Ydl t tx/\Ycg 20(Yk7 owns key)key/\ (loop_rollback bs tx log fence x ->loop_rollback bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old&Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YJ Yng(strlit "recover_authority")[Yt4])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yx y=Yx s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z Yng child[Yt4]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))as(key&Ptr&Erv&Recovered&RowsZ&RT&Q).
set(watch:=(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key/\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YI _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YI _ _ _ _ Run Mx).
destruct(YdG u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)as(arg& -> &A&K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as<-.
destruct(Yfuy call t o(proj1 Mc)Eval Fin)as(ret& ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaG _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid&SetRun&EndRun).
destruct(YT3 warm_addresses call mid None(proj1 Mc)SetRun I)as(pb&ll&rr&v&fin&Callee&Body& ->).
destruct(YCt call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(SlotHead:Yl call child 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yl call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:Y7 sub bs tx msg fence first(Yk7 owns key)).
{ pose proof RT as(hz&_&_&_&Hz&Az&Lz&_).
destruct(YBr z bs tx msg fence first hz _ RT Hz)as(os&fs&wm&_&_&_&_&Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=Yk7 owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final&RowsF).
pose proof(YI _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm&_&Bm&_).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex(Inc _ _ Own)Order Fr fin t Mf(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YDt fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback bs tx log fence entry).
{ destruct Track as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z Yng[Yt4]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs&Ss).
assert(MsgSlot:Yl sub msg 152=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v Full ltac:(now left)I MsgSlot Mc Dst Key Val Body ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)Fs Ss)as(Ff&Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.
End Qckh.
Module Qcki.
Import Q5l QY1 QOt QSR QaE QnT QhW Qck8 Q9N QcE2 QcE0 Qck4 Qck5 QQZ Q7D Qa4 Qah QfF Qaj.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QZ Qan.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaT Qa9 QY QQ QN QT Qaf QJ QZ QaQ QaE QiN QdO QcG Qac Qab QJX QJs Qaa.
Import panLang.
Import Q7P QFq Qaj Qby Qaa.
Import QPC Qhr Qx9 QAm Qcw Qag QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K Qah QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qae Qas.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qc7 Qai QdZ Qan QhW Qh9 QY Qbo.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import Qby.
Import panLang.
Import Qdx Q7P Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHE Q7P QbM2 QcHF.
Import QGS QJm Qcb1 QbJ0 QaEz Qgk Qdg Qap QcHe QdZ QckA QbNL Qaa QkY Q7D QZ QZM Qlq Qa9.
Import Qck7 Q7q QRj QKD QVk Qck9.
Local Example tail_names_checked:List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after child ->reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth after_block_read entry ->evaluate(after_block_read,entry)=(r,t) ->YaX r ->lower<=clock t ->owns(n2w 88)(w2n bs+80-88) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in live entry/\Ydl entry tx ->(live t/\Ydl t tx) /\ (owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YeV tx log entry ->YqH entry tx fence ->YeV tx log t/\YqH t tx fence).
Proof.
intros D start U Pa Origin Root(Fr&_&rec0&Cur&Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y6O entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(Yv7 entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&NibEarly).
assert(Order:Ybe start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry pl D Origin(reached_trans _ _ _ _ _ _ At Rel)Npl)as(nib1&Name1&GapPl).
rewrite Bound in Name1;injection Name1 as<-.
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&a&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y9i input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Ht&Atop&Sp2&_).
destruct(Yie after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next&Hn&Grow).
unfold Yn in Ht;rewrite Ht in Hn;injection Hn as<-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbU key _(YbM key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yao _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YkW entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qag.entry_ok journal_key Yr6)(functions guestAst)=true/\ keeps_key journal_key Yr6 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(Yao _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);apply Names;cbn;tauto. }
destruct(YHk _ depth(proj1 M)To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y7s depth entry _(YN _ _(proj1 M)_ _ To)Order0 Rel)as(fp&sp&Fp&Spp&Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(Ydyt input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(Yhig entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht Atop(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>Y0k entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(Yhii entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Ywj entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry a D Origin(reached_trans _ _ _ _ _ _ At Rel)NibA)as(na&Na&GapA).
rewrite Bound in Na;injection Na as<-;apply Keep;lia. }
destruct(Y60 child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YXJ entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhpb t tx hp top Rows Sp1))))|].
split.
*unfold Yl in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(SameJ:forall j,j<=168 ->Yl t msg j=Yl entry msg j).
{ intros j Hj;unfold Yl;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End Qcki.
Module Qckj.
Import QSR QY1 Qcjy Qaz Q5l Qck8 Q9N QcEe QcER Qck4 Qw2 Qck5 Qag Qaq.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QQ QN QT QJ QaQ Qb5 QiN QdO QcG QGI Qac Qab Qb4Z QJX QJs Qb3 Qaa.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM Qx9 QAm Qag QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qr5 Qa6 Qbz Qaq Qio QaH QfF QkY QcK QkM QfK Qeu Qak QdF QaD Qae QfA Qb3 Qas Qaa Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT Qae.
Import QGS QJm Qcb9 Qa9 Qap QUS Q2H QDI Qaq Qbo Qc7 QcbF Qck7 Qck9 QcDV QKD QVk QZM Q7D QyN.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex u/\Ydl u tx).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem authorization_key_write(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay& (Sc&Ix) &Tb&Wt) &Seed) &Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YE bs))by(apply Yk3;lia).
assert(Hi:w2n(YE bs)+64<=w2n tx)by lia.
assert(Ht:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
destruct(YhjQ s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YE bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap) (fun old fresh warm _ _ _ G a C=>Yhi0 s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt&Ixt).
split;[|exact(Yhjl s t bs tx msg fence first owns(YE bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(Ywj s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(Yv7 s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a;right;destruct Fr as(Low&High&_);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall tab xs u p loc sh o t,reached body call(YlP tab)u ->YJ(YlP tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Theorem loop_key_sites lower(origin:S)body call:mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YE bs)) ->reached YcL origin body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->loop_set_sites lower body call ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &dst& ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key YdE YcL=true) (reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjU en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BsKey KeyLog _ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ylb.
- intros;apply W;lia.
Qed.
End Storage.
End Qckj.
Module Qckk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QtS QfO Qht QcG QbKo QkY Qas QfA Qgk Qby Qae Qaa QaM Qab QJ QG QQ QT QaH QfF ProtectedGlobal.
Import QhA QaG QS7 QRj Qw3 Q7D QZJ Qap QyN Qmv QbLJ QKD QHK QbI QVk.
Open Scope N_scope.
  Lemma YiuQ frame msg tab pl bo a i:YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->Yjq pl bo a \/Yi4 frame msg tab a ->List.In i[64;72;184;192] ->a<>(frame+n2w i)%w.
Proof.
intros(Lo&Hi&Al)Pl Bo Msg Tab At I EQ;apply(f_equal w2n)in EQ.
change(w2n frame+280<=2965299200)in Hi.
assert(Small:i<=192/\i<>168)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];split;lia).
rewrite(Yq frame i)in EQ by(change(dimword 64)with 18446744073709551616;lia).
destruct At as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
1:destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in EQ by(unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia);lia.
1:destruct Inside;lia.
all:subst a;rewrite Yq in EQ by(unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YiuR {F}{Ex:word 64->N->Prop}(x head t:state 64 F)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab:let bytes:=w2n packet_end-w2n packet in let layout:=fun s=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex in let call:=set_locals ls(dec_clock x)in let live:=fun u=> (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,Yjq pl bo a \/Yi4 frame msg tab a ->memory u a=memory head a in mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->YqE f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->layout call/\live call ->layout t/\live t.
Proof.
intros bytes layout call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(Layout&Gr&Pair&Words).
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_).
pose proof(Yeod x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(Yh0 body call a(proj1 M)(YUW x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- refine(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns call t hp hp _ Layout(proj2 Gr)M Ptr Top A(conj(N.le_refl _)Cap)_ D B Low).
intros k InK;exact(G k(or_intror InK)).
- exact(Yene call t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own Ptr Top A(conj(N.le_refl _)Cap) (fun k InK=>G k(or_intror InK))D B(fun a Bound _=>Low a Bound)).
- split;[exact(Ywj call t written second hp hp Pair Ptr Top A(conj(N.le_refl _)Cap)D B(fun a _ H=>Low a H)Order)|].
intros a At;rewrite<- (Words a At);apply Word;intros i;exact(YiuQ _ _ _ _ _ _ _ Fr Pl Bo Msg Tab At).
Qed.
End Qckk.
Module Qckl.
Import Q5l QY1 QOt QSR QaE Qck8 Q9N QcDy Qckk Qck4 Qck5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QcG QbKo QkY Qas QfA Qgk Qby Qae Qaa QaG QaM Qab QJ QG QQ QN QT QaH QfF ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QhA QaG QS7 QRj Qak Qw3 Q7D QZJ Qap QyN Qmv.
Import QHK QbI.
Import Qck7 QGS Qcb3 Qcb9 QbRb Qbf Ql3.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@YqE f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Ql3.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YqE in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):let call:=set_locals ls(dec_clock x)in let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 frame msg tab a)frame addresses Ex in mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->YqE f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->live call/\Ydl call tx ->(live t/\Ydl t tx) /\ (w2n log+YP<=w2n tx ->YeV tx log call ->YqH call tx fence ->YeV tx log t/\YqH t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv&Gr& (Cold&Cache) &Fields) &Rows0).
destruct Inv as(Lay&Scan&Tabs&Watch).
assert(Old:forall a,Yjq pl bo a \/Yi4 frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(YiuR x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.
pose proof Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_&Tx&Fm&Mf&End&_).
pose proof(Yeod x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(Yh0 body call a(proj1 M)(YUW x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _ Fee0 St);now rewrite Globals. }
split;[|exact(YHz call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0&S0&T0&K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA&_)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0&_&_&_&H0&_&_&B0&B1&B2&B3&B4&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+now rewrite Globals.
+intros;now rewrite Globals.
+intros;now apply Low.
- refine(YwO call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+now rewrite Globals.
+intros;now apply Low.
+apply Word;exact(Y1L frame Fr).
Qed.
End Qckl.
Module Qckm.
Import Qcju Qcjw QQZ QXd QQs QbJ6 Q4I QyN Qcq Qmv Qbo Qc9 Qab QkY QS7 Q7D Qm6 QbL0 QcbK QEs QYy QLH QZy QhA QcbE QcbF Qas QUS Q0q Qgk QcK QXH Qak QGS QJ Ql4 QVV QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qm6 QU QaG QQ QaH Qdg Qgk QAi Qac Qbr Ql4 QJ Qab Qaj QQt QcG QkY QfF QY QN QG Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition cache_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcL call ->Yx call=Yx after -> (exists depth,reached YaA after Ya4 depth/\Yx depth=Yx after/\reached Ya4 depth YcL call) ->YF call frame ->YAt after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YCT head YnM written 20 24 second ->Yzs head second upper 20 24 ->Data frame head ->YU7 call head written ->reached YcL call Yg9 head ->evaluate(Yg9,head)=(r,last) ->YaX r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\forall a,Yi4 frame msg tab a ->memory last a=memory head a.
Theorem dispatch_from_cache_loop(after:S)frame:mapped start ->reached QG.entry_call start YaA after ->YH frame ->Ytl after msg bs ->YQp after msg stop ->YdH after frame msg ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->cache_authorization_loop after frame ->initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)Region Pack Pl Bo Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active Live.
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(YfoV depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcL,One)))by(vm_compute;reflexivity).
pose proof(Ybz Ya4 depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Yfhy=Some(ValWord msg)).
{ apply(Yfl call frame 112 msg Active(Ycr call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:Ytl call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yl in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=YdZ raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yah]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yfjk call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Nonempty:~exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)).
{ unfold Yl in Non;rewrite(f_equal fst Eq:memory depth=memory after)in Non;exact Non. }
destruct(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Nonempty H Base Order St New DataHead Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(Final&Words).
split.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns last y Rec Region(YI _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
- intros other _ Ot _ _ a Hit.
pose proof(proj1 Ot)as T;rewrite Handle in T;injection T as<-.
destruct Fg as(_&_&_&_&Before).
destruct(proj1(proj1(proj1 Live)))as(hp&os&fs&wm&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds _ _ Pack)as Bound.
rewrite(f_equal(@memory _ _)End:memory y=memory last),(Words a Hit).
apply Before;exact(Y60 frame msg tab written pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_intror Hit)).
Qed.
End Tail.
End Qckm.
Module Qckn.
Import QcT Qaq Qckf Qat QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qaq QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QVk QkY Qa9.
Import Q9s Qckg QckE Qas QhA.
Import QcDL QbK6 SiteTracker QaW Qjy.
Local Definition YiuS(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "validate_authorization_checks") |panLang.Call _ f _=>bool_decide(f=strlit "validate_authorization_checks") |_=>false end.
Local Example check_parent:collect_sites(YjT YiuS)Yng=[Seq YTm Y9B].
Proof. vm_compute;reflexivity. Qed.
Theorem YiuT {F}(sc u:state 64 F)q args:lreach Yng sc q u ->YJ q(strlit "validate_authorization_checks")args ->args=[Yt4;Var Local(strlit "rec")] /\ exists p ls rt rv z b loc sh v t,QJ.entry_call sc(strlit "recover_authority")[Yt4]p ls rt/\ evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) /\rv<>ValWord(n2w 0) /\ let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in lreach Yng sc YTm w/\ QJ.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh/\ evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) /\u=set_locals(locals w)t.
Proof.
intros Path Here.
assert(Mark:YiuS q=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(ProofBatch0087.QbK6.Yfla YiuS Yng sc q u _ eq_refl check_parent Path Mark)as(w&Prefix&Edge).
inversion Edge;subst;clear Edge;[discriminate Mark|].
destruct Here as[_<-];split;[reflexivity|].
assert(At:lreach Yng sc YTm w)by(eapply lrs;[exact Prefix|apply l_seql]).
destruct(Yhhj sc w YTm[Var Local(strlit "rec")]At(conj eq_refl eq_refl))as(ls&p&rt&rv&z&E&Run&W&_&Nz).
match goal with H:evaluate(YTm,_)=(None,_)|-_=>destruct(call_none _ _ _ _ H)as(b&loc&sh&v&t&En&Eval&EndRun)end.
subst w.
exists p,ls,rt,rv,z,b,loc,sh,v,t;exact(conj E(conj Run(conj Nz(conj At(conj En(conj Eval EndRun)))))).
Qed.
End Qckn.
Module Qcko.
Import panProps.
Import Qbf Qdb.
Import QXd SiteTracker QpI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q9K QcG Qek Qas Qac QQ QhA QaT QJ Qaq QU QN QT Qaj QcK Qdx Qf5.
Open Scope N_scope.
Import Qr8 Qck9.
Local Opaque evaluate Yi guestAst.
Import Qckd Qr8 QeS QcDn QkM.
Local Example loop_authority_arguments:allcalls(strlit "account_exists")Yg9=[[Var Local(strlit "authority")]] /\ allcalls(strlit "get_pre_state_account")Yg9=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
Lemma YiuU {F}(head u:state 64 F)q f xs b ls rt key: (f=strlit "account_exists" \/f=strlit "get_pre_state_account") ->mapped u ->lreach Yg9 head q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->Ya u(strlit "authority")key ->Ya(set_locals ls(dec_clock u))(YiuO f)key.
Proof.
intros Which Mu Path Here Enter Auth.
pose proof(Ygi f _ _ _ _ xs Path Here)as InA.
destruct loop_authority_arguments as(A1&A2);destruct getter_lookups as(L1&L2).
unfold Ya in Auth.
destruct Which as[->| ->].
+rewrite A1 in InA;destruct InA as[<-|[]].
destruct(YdG u(strlit "account_exists")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L1 eq_refl eq_refl)as(w&_&V&K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as<-;exact K.
+rewrite A2 in InA;destruct InA as[<-|[]].
destruct(YdG u(strlit "get_pre_state_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L2 eq_refl eq_refl)as(w&_&V&K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as<-;exact K.
Qed.
Import QcDM QcDL QbLs Q9s Qckn QbJf Qaj Qbo QaV QaU QpI Qr8.
Theorem YiuV {F}(head s t:state 64 F)o lower(P:state 64 F->Prop):mapped s ->lreach Yg9 head Yng s ->evaluate(Yng,s)=(o,t) ->YaX o ->lower<=clock t -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall q f xs u b ls rt o t,(f=strlit "recover_authority" \/f=strlit "validate_authorization_checks") ->lreach Yg9 head q u ->lreach Yng s q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->P call ->P t) -> (forall ls1 body1 rt1 rv z b ls rt o' t',QJ.entry_call s(strlit "recover_authority")[Yt4]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals s)z)in(exists q,lreach Yng s q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yah o' ->P s ->P(set_locals ls(dec_clock u)) ->P t') ->P s ->P t.
Proof.
intros M Lc Run Flow Time Same Writer WarmStep Ps.
refine(YEx Yng s P YmL Yfqe M Same _ _ capture_selector_quote o t Ps Run Flow).
- intros q Pure x o0 z Path Live E Good;pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Path))as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z Mx(YdJ no_reads Yh3 q Pure x z o0(proj1 Mx)E)D B Live).
- intros q f xs Write Here x body ls rt o0 z Path Live En E Good.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Path))as Mx.
assert(Pc:P(set_locals ls(dec_clock x)))by exact(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Live).
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Path)Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite Run,E in Later;cbn[snd]in Later.
pose proof(Yqu _ _ _ _ _ _ Lc Path)as Lq.
destruct(Yhhk f Write)as[-> |[-> | ->]].
+exact(Writer q(strlit "recover_authority")xs x body ls rt o0 z(or_introl eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
+destruct(Yhhj s x q xs Path Here)as(ls1&body1&rt1&rv&z1&Enr&Er& -> & -> &Nz).
exact(WarmStep ls1 body1 rt1 rv z1 body ls rt o0 z Enr Er Nz(ex_intro _ q Path)En E Good Ps Pc).
+exact(Writer q(strlit "validate_authorization_checks")xs x body ls rt o0 z(or_intror eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
Qed.
Theorem YiuW {F}(sc u:state 64 F)q args fn ll shape(owns:word 64->N->Prop) (P:word 64->state 64 F->Prop):mapped u ->lreach Yng sc q u ->YJ q(strlit "validate_authorization_checks")args ->QJ.entry_call u(strlit "validate_authorization_checks")args fn ll shape -> (forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P key x ->P key y) -> (forall p ls rt rv z b loc sh v t,QJ.entry_call sc(strlit "recover_authority")[Yt4]p ls rt ->evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in lreach Yng sc YTm w ->QJ.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh ->evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) ->exists key,rv=ValWord key/\P key t/\ Ycg 20(Yk7 owns key)key) ->let entry:=set_locals ll(dec_clock u)in exists key,Ya u(strlit "rec")key/\Ya entry(strlit "authority")key/\ P key entry/\Ycg 20(Yk7 owns key)key.
Proof.
intros Mu Path Here Enter Same Warm entry.
destruct(YiuT sc u q args Path Here)as(-> &p&ls&rt&rv&z&b&loc&sh&v&t&Enr&Er&Nz&At&En&Run&EndRun).
destruct(Warm p ls rt rv z b loc sh v t Enr Er Nz At En Run)as(key&Erv&Pt&Q).
assert(Fv:FLOOKUP Yi(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(Yh guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
destruct(YdG u _ _ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mu)Enter Fv eq_refl eq_refl)as(arg&_&A&K).
assert(Rec:Ya u(strlit "rec")key).
{ unfold Ya;rewrite EndRun;cbn[set_locals set_var locals];now rewrite FLOOKUP_UPDATE,Erv. }
cbn[eval lookup_kvar]in A;unfold Ya in Rec;rewrite Rec in A;injection A as<-.
subst u;exists key;exact(conj Rec(conj K(conj(Same key t entry Mu eq_refl eq_refl eq_refl Pt)Q))).
Qed.
End Qcko.
Module Qckp.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QsI Qc0 Qe0 SiteTracker QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QaM QpI.
Import QbK1 QaC QaZ Qmv QWF Quu QT QQ Qac QN Qab Q9z.
Import SourceSemantics Parameters.
Import Q9s Qaj.
Open Scope N_scope.
  Theorem YiuX {F}(s t:state 64 F)key0:mapped s ->Ya s(strlit "authority")(n2w 0) ->evaluate(YFl,s)=(None,t) ->Ya t(strlit "authority")key0 ->key0<>n2w 0 ->lreach YFl s Yng s/\ exists check fn ll shape ok y,lreach Yng s Y9B check/\ QJ.entry_call check(strlit "validate_authorization_checks")[Yt4;Var Local(strlit "rec")]fn ll shape/\ Ya check(strlit "rec")key0/\ evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) /\ Yx t=Yx y/\memaddrs t=memaddrs y/\be t=be y/\clock t<=clock y.
Proof.
intros Ms Zero Run Chosen Nz.
destruct selection_ast as(A&B&C&Dd&E&G).
assert(Diff:s<>t)by(intros<-;unfold Ya in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
pose proof Run as Run0.
rewrite A in Run;destruct(YflK _ _ _ _ Run Diff)as(Edge1&Next).
rewrite B in Next;destruct(YflK _ _ _ _ Next Diff)as(Edge2&Capture).
assert(Path:lreach YFl s Yng s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(YHU _ _ _ _ _ s t Capture)as Tick.
pose proof Capture as Capture0.
destruct(Yhn _ _ _ _ _ _ _ Capture)as(vs&body&ls&rt&val&z&endst&Args&Look&Recover&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Ylz,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as E1 _ E3;subst body rt|discriminate].
assert(Enr:QJ.entry_call s(strlit "recover_authority")[Yt4]Ylz ls One)by(exists vs;auto).
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in*.
pose proof Tail as Tail0.
unfold Ya in Chosen;rewrite Yejn in Chosen by discriminate.
assert(MidZero:Ya mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros<-;unfold Ya in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite Dd in Tail;destruct(YflK _ _ _ _ Tail Diff2)as(Edge3&Sequence).
destruct(YNv _ _ _ _ Sequence)as(check&Warm&Checked).
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(YeO kk(YTm,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
pose proof Checked as Checked0.
rewrite E in Checked;pose proof(YHU _ _ _ _ _ check _ Checked)as Tick2.
destruct(Yhn _ _ _ _ _ _ _ Checked)as(vv&fn&ll&shape&ok&y&fin&Args2&Look2&RunV&Accept& ->).
rewrite Yejn in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in*.
assert(ZeroLast:Ya last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros<-;unfold Ya in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(YflK _ _ _ _ Accept Diff3)as(_&Assign).
pose proof Assign as Assign0.
destruct(Ya3u _ _ _ _ Assign)as(w&Read&Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as<-;injection Chosen as ->.
split;[exact Path|].
exists check,fn,ll,shape,ok,y.
assert(At:lreach Yng s YflI mid).
{ eapply lrs;[apply lr0|rewrite C;exact(l_cont _ _ _ _ _ s _ _ _ _ _ Enr Recover eq_refl eq_refl)]. }
split.
- rewrite Dd in At;eapply lrs;[eapply lrs;[exact At|exact Edge3]|apply l_seqr;exact Warm].
- split;[exists vv;auto|].
split;[unfold Ya;rewrite Keep;exact Rec|].
split;[exact RunV|].
pose proof(path_mapped _ _ _ _ Ms(Y8 _ _ _ _ At))as Mm.
pose proof(YI _ _ _ _ Warm Mm)as Mc.
assert(My:mapped y)by exact(YI _ _ _ _ RunV Mc).
assert(Ml:mapped last)by exact My.
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Assign Local(strlit "authority")(Var Local(strlit "rec")))eq_refl last fin _(proj1 Ml)Assign0)as Df.
destruct(evaluate_invariants _ _ _ _ Assign0)as(Dfm&_&Bfm&_).
pose proof(evaluate_clock _ _ _ _ Assign0)as Time.
exact(conj Df(conj Dfm(conj Bfm Time))).
Qed.
End Qckp.
Module Qckq.
Import Qckp QbJf.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QsI Qe0 SiteTracker QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QXd QaM QpI.
Import QbK1 Qmv QT QQ Qac Qab.
Import SourceSemantics Parameters.
Import Q9s Qaj.
Open Scope N_scope.
Import QcDh QcDf QcDg Qbo QJ1 QkM Qek.
Lemma YiuY {F} g body(s t:state 64 F)o:evaluate(If g body Skip,s)=(o,t) ->s=t \/lchild(If g body Skip)s body s/\evaluate(body,s)=(o,t).
Proof.
intros Run;destruct(YeQh _ _ _ _ _ _ Run)as[(w&V&E)|(_& ->)];[|now left].
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- right;exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as _ Eq;exact(or_introl Eq).
Qed.
  Theorem YiuZ {F}(head last:state 64 F)r(P:state 64 F->Prop)lower(owns:word 64->N->Prop)(Ext:word 64->state 64 F->Prop):mapped head ->evaluate(Yg9,head)=(r,last) ->YaX r ->lower<=clock last -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall s o t,lreach Yg9 head Yng s ->evaluate(Yng,s)=(o,t) ->YaX o ->lower<=clock t ->P s ->P t) -> (forall s check fn ll shape ok y key,lreach Yg9 head Yng s ->P s ->lreach Yng s Y9B check ->QJ.entry_call check(strlit "validate_authorization_checks")[Yt4;Var Local(strlit "rec")]fn ll shape ->Ya check(strlit "rec")key ->key<>n2w 0 ->evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) ->lower<=clock y ->Ext key y/\Ycg 20(Yk7 owns key)key) -> (forall key s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->mapped s ->Ext key s ->Ext key t) -> (forall m key o y,lreach Yg9 head Yjr m ->Ya m(strlit "authority")key ->key<>n2w 0 ->Ext key m ->Ycg 20(Yk7 owns key)key ->evaluate(Yjr,m)=(o,y) ->YaX o ->lower<=clock y ->P m ->P y) ->P head ->P last.
Proof.
intros Mh Run Flow Cut Same Capture Post Carry Body Init.
refine(YhiG head last r P lower Mh Run Flow Cut Same _ Init).
intros s o t Lex Site Out Time Ps.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lex))as Ms.
destruct selection_shapes as(_&_&_&_&Shape&_).
pose proof Lex as L;rewrite Shape in L.
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Test.
assert(Keep:forall m z,evaluate(YFl,s)=(z,m) ->YaX z ->lower<=clock m ->P m).
{ intros m z E Fin T;destruct selection_ast as(A&B&_).
rewrite A in E,Test;destruct(YiuY _ _ _ _ _ E)as[<-|(Edge&E1)];[exact Ps|].
pose proof(lrs _ _ _ _ _ _ Test Edge)as Next.
rewrite B in E1,Next;destruct(YiuY _ _ _ _ _ E1)as[<-|(Edge2&E2)];[exact Ps|].
exact(Capture s z m(lrs _ _ _ _ _ _ Next Edge2)E2 Fin T Ps). }
refine(YhiM s t o P lower Ms Same _ _ _ Site Out Time Ps).
- intros z m E Fin T _;exact(Keep m _ E Fin T).
- intros m E T _;exact(Keep m None E Logic.I T).
- intros m key z y Sel K Nz Pm Ev Fin Lo.
pose proof(evaluate_clock _ _ _ _ Ev)as Cm;change(clock y<=clock m)in Cm.
pose proof(YhiJ head s(proj1 Mh)Lex)as Zero.
destruct(YiuX s m key Ms Zero Sel K Nz)as(At&check&fn&ll&shape&ok&v&Path&En&Rec&Eval&Eq&Dom&Byte&TimeV).
destruct(Post s check fn ll shape ok v key(Yqu _ _ _ _ _ _ Test At)Ps Path En Rec Nz Eval ltac:(lia))as(Hv&Q).
pose proof(path_mapped _ _ _ _ Ms(Y8 _ _ _ _(Yqu _ _ _ _ _ _ At Path)))as Mc.
pose proof(Carry key v m Eq Dom Byte(YI _ _ _ _ Eval Mc)Hv)as Hm.
assert(Guard:eval m YflB=Some(ValWord(n2w 1))).
{ rewrite(YhiK m key K);destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Sel))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
exact(Body m key z y(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard))K Nz Hm Q Ev Fin Lo Pm).
Qed.
End Qckq.
Module Qckr.
Import Qck9 QY1 Qcjy QnT Qck8 Q9N QcDy QZM Qck6 QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaU Qbo QaV QcK Qbk.
Local Opaque evaluate Yi guestAst.
Import QyN QXd.
Import SourceSemantics Parameters.
Import QKD QbJb QbJZ QfO Qht Qmv Qaa Qad Qbk.
Import QpI SiteTracker QVk.
Import QbLJ QGS Qcb9 Qcb3 Qap.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck5 QbK1 QcDj QcDJ QeS QkM.
Local Example accepted_calls:allcalls(strlit "recover_authority")Yjr=[] /\ allcalls(strlit "validate_authorization_checks")Yjr=[].
Proof. vm_compute;split;reflexivity. Qed.
Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg) /\ Yjf s written second/\forall a,watch a ->memory s a=memory head a.
Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u/\Ydl u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem accepted_body_run(m last:S)r:mapped start ->reached QG.entry_call start Yg9 head ->lreach Yg9 head Yjr m ->evaluate(Yjr,m)=(r,last) ->YaX r ->lower<=clock last -> (forall q f xs u b ls rt o t,YLN f=true ->f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->lreach Yjr m q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->live call ->live t/\(Track call ->Track t)) ->live m ->live last/\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x/\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls&Rs) &J0);split.
2:{ intros First;destruct(J0 First)as(A&C&L&Fee&St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YDt s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YLN f=true ->lreach Yjr m q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(Ygi _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old&J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post&J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,Ybpf q=true ->lreach Yjr m q s ->evaluate(q,s)=(o,t) ->YaX o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout&Tables&Pair&Words) &_& (Cold&Cache) &Fields) &Rows0) &J0);pose proof(Y8 _ _ _ _ Lex)as Visit.
pose proof(Yfjn start s q(proj1 M)(reached_trans _ _ _ _ _ _ Global(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(Yfji s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Y8 _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(Yv7 s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(YmB _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(Ywj s mid written second hp _ Pair H Top(YmB _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0(Names journal_key ltac:(discriminate))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Lim&_).
pose proof(Yne s h0 hp H0 H)as Eq0;subst h0.
refine(YHz s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48 H Top(YmB _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_ D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+intros k[->| ->];apply Names;discriminate.
+intros a Low _;apply Cells;now left.
- refine(YwO s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached) (Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+intros a Low _;apply Cells;now left.
+unfold Yl;apply Cells;right.
destruct rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz&Cap);change(w2n(Yac hp(n2w 24))<=scratchStart)in Cap.
rewrite Yq by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach Yjr m YXC mid)by(exact(Yqu _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEx YXC mid Joint(fun _=>false)Yiu2 Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yqu _ _ _ _ _ _ At V)as Caller.
pose proof(Y8 _ _ _ _ Caller)as VC.
pose proof(Ybz _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(Yiu3 f Write)as(W&Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia) (Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YI _ _ _ _ Pub Mm) (f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(YhiP m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.
End Qckr.
Module Qcks.
Import QaE Qcjx QckB Qcjy Qcji Qio QckH Qck1 Qck8 QckV Q9N QckY Qdv QdF Qcka QcDo Qck4 Qck2 Qckc Qaw QcDt Qck5 Qckd Qca QkM QcDJ Q9s Qckh QckG Qag Qa6 Qcki QDI Qck9 Qckj Qbz QKM QaD Qas Qgn Qckf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK Qcu QQt QRa Qaw QtS QfO Qht QcG QaR QbKo QkY QaD Qb3 Qas Qgk Qby Qae QZ Qaa Qad QaG QaM Qdg QY Qab Qaj QaU QJ QG QQ QN QT Qac QaH QfF QU Qai Qbk ProtectedGlobal Qag.
Import QEs QLH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG QZJ Qb3 Qap.
Import QKD QHK.
Import QbLt Qat SiteTracker QVk QbLI.
Import Qckl Qck7 Qckm Qcju Qcjw QQZ QXd QQs QbJ6 QyN Qcq Qmv Qbo Qab QdZ Qan QaR Qai QkY QS7 Q7D QcbK Qbk QEs QYy QLH QKM QZy QhA Qek QcbE QDI QcbF QaD Qas Qaz QUS Q0q Qgk Qaw Qaa QcK QXH Qw3 Qcu Qag Qaq QGS QtS QfO Qht QJ QVV QJm Qx9 Qcb8 Qdv.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qaw Qb3 Qbk QaG Qht QQ QaH Qdg Qgk QAi Qac Qai QJ QaU Qab Qaj QQt QcG QtS QfO QkY QfF QY QaR QN QG Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap Qckn QbJf Qek QfO.
Import Qcko Qckq Qckr QcDn QeS SiteTracker QKD QXd QpI.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition joint_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcL call ->Yx call=Yx after -> (exists depth,reached YaA after Ya4 depth/\Yx depth=Yx after/\reached Ya4 depth YcL call) ->YF call frame ->YAt after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YCT head YnM written 20 24 second ->Yzs head second upper 20 24 ->Data frame head ->YU7 call head written ->reached YcL call Yg9 head ->evaluate(Yg9,head)=(r,last) ->YaX r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\(loop_rollback bs tx log fence head ->loop_rollback bs tx log fence last) /\forall a,Yi4 frame msg tab a ->memory last a=memory head a.
Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->Yis start pl ->w2n YG<=w2n pl ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->wrapper_packet_origin start lower YaA after msg packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->Ytl after msg bs ->YQp after msg stop ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx -> (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA after msg) ->process_cache_exit start after bs arr tx msg fence first packet ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall p x,reached YaA after p x ->YbC x log) ->Ydl after tx ->joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth&ToDepth&EqDepth&ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbk.reached_byte_order _ _ _ _ Global),(Qbk.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yz2 after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan&CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr&Low&High&_);unfold sourceBase in Low;lia).
destruct(YfpH call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(YfpM written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base(Yfh4 head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
pose proof(proj1(proj1 Scan))as(hp&os&fs&ws0&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as<-.
destruct FreeHead as(w& (Field&Head) &BeforeTab&MsgB&TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as<-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yy<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA&_)];[|left;lia].
exact(Y60 frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YE bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower YaA after msg packet YaA after D Origin(reached_root _ _))as(bs0&Bs0&Key0).
rewrite Bs in Bs0;injection Bs0 as<-;exact Key0. }
assert(Link:Yl head msg 152=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yl head tab 72=Word(n2w 0)).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yl head frame 168=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo&Hi&_);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x/\Ydl x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key/\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yk7 owns key)hp second watch frame owns(Extra key)x/\Ydl x tx).
set(P:=fun x=>P0 x/\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x/\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(Yk7 owns key)L0 x y(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YDt x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yk7 owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',lreach Yg9 head Yng sc ->QJ.entry_call sc(strlit "recover_authority")[Yt4]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in(exists q,lreach Yng sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yah o' ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in P sc ->exists key,rv=ValWord key/\ Ext key t' /\Ycg 20(Yk7 owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q&Path)En Run Fin live(Old&J0).
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Path))as Ru.
assert(Cur:YF u frame).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite<-E in WarmStep.
destruct(WarmStep(reached_trans _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Sub Order Link Free TabHead Cur En Run Fin Old)as(k0&V0&Live0&RowsK&Query0&J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }
pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YDt x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Yitz after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Yfh4 head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result&Ry) &J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:Y7 y bs tx msg fence first owns).
{ exact(Yen y bs tx msg fence first(Yk7 owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yk7 owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop), (forall b0 len,owns b0 len ->R b0 len) ->reached YcL call b entry ->mapped entry -> (forall field x,reached b entry(YlP field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Ycg 20 R key) ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_& <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(proj1 Mcall) (eq_refl:keeps_key sk_key YdE YcL=true)Inside));exact Key. }
assert(Child:YF x frame).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 sub bs tx msg fence first Kx/\Ycg 20 Kx key end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];match type of Visit0 with|reached _ _(YlP ?field)_=>destruct(Keys field x Visit0 ltac:(discriminate))as(key&Name&Query);exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite<-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW&NextW).
split;[exact PostW|].
intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }
assert(ReadStep:forall q f xs u b ls rt o y selected,let R:=Yk7 owns selected in YLN f=true ->List.In f loop_readers ->lreach Yg9 head q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(b,entry)=(o,y) ->Yah o ->lower<=clock y -> (f=strlit "get_code" \/exists key,Ya entry(YiuO f)key/\Ycg 20 R key) ->E0 selected entry ->E0 selected y/\(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(YlP field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Ycg 20 R key).
{ intros field x Vis Ne.
rewrite(Qca.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(YiuP entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc&Keep).
destruct Addr as[Bad|(key&Nm&Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time(reached_trans _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }
assert(Validate:forall sc q u xs b ls rt o y,lreach Yg9 head Yng sc ->P sc ->lreach Yng sc q u ->YJ q(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yah o ->lower<=clock y ->exists key,Ya u(strlit "rec")key/\Ext key y/\Ycg 20(Yk7 owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yqu _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lq))as Mu.
destruct(YiuW sc u q xs b ls rt owns Ext Mu Path Here Enter Carry(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz(ex_intro _ YTm Path0)En Run Logic.I Old))as(key&Name&Arg&Live&Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok&J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_&_&_&Words) &DataLast) &_) &J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(YiuZ head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YiuV head sc y o lower P(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
*pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite<-E in StepR.
split.
1:exact(StepR(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite<-E in Ret.
exact(Ret(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
*destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key&_&Result&_).
exact(Drop key z Result).
+intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key&_&Res&_);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y9B check[Yt4;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' &Name' &Result&Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as<-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=Yk7 owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y/\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key) (Inc _ _ Own)Order Rec Outside m y o M(reached_trans _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yqu _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YF u frame)by(unfold YF;rewrite G;exact Active).
destruct(YqE f)eqn:Fee.
+destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF&KeepF).
split;[exact PostF|].
intros(A0&B0&L0&F0&S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+destruct(classic(f=strlit "get_code"))as[->|Ncode].
*exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
*destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YjI _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(YiuU head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(YhiZ f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v, (forall a len,R a len ->R0 a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcL call p x ->Ya x(strlit "addr")key ->Ycg 20 R0 key ->evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in live x ->Ydl x tx ->(live y0/\Ydl y0 tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX(reached_trans _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YiuM _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)input ctxt s0 k lower x nextstate key rv D E U Pa(reached_trans _ _ _ _ _ _ Global VisX)ClockX(JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall VisX)))Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX&KeepX&TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yaa _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out M Base0 Global(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(YhiV m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcD u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaP _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(reached_trans _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YjI _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yaa _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0&_&_&_).
pose proof New as(_&_& (_&Hi) &_).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R q xs b rt out upper key watch frame owns M Base0(reached_trans _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name ltac:(lia)Outside Rec Prior Below)as(PostT&_&KeepT).
exact(conj PostT KeepT).
Qed.
Theorem split_authorization_loop after frame:w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->joint_authorization_loop after frame ->cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame/\ journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&_&Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH&Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&J&_).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Qcks.
Module Qckt.
Import QfL Qcaw.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import QcH QZ QaG Qb7 Qek QcQ0 Qim Qi4 Qjx Qb0 QN Qau Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcax.
Lemma ordinary_target_seed {F}(s:state 64 F)bs msg(owns:word 64->N->Prop): (forall ev,YF s ev ->Yl s ev 112=Word msg) -> ((exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\Yl s msg 32=Word ptr) \/ (exists key,Yl s msg 32=Word key/\aligned 3 key=true/\w2n msg+176<=w2n key/\Ycg 20 owns key)) ->w2n msg+40<=scratchStart ->owns(n2w 88:word 64)(w2n bs+80-88) ->Yjv s msg owns/\ (Yoy(Ydf s) ->Yp2 s bs msg(Ydf s)) /\ Yny owns s.
Proof.
intros Ptr[(key&Low&High&Name)|(key&Name&A&Beyond&Query)]Fit Area.
2:{ split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intro Root;exact(YiHU(Ydf s)bs msg Root Ptr(ex_intro _ key(conj Name(conj A Beyond)))).
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))). }
assert(Query:Ycg 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a(j&J& ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold YD;rewrite(YoW key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intros(e&r&E&R&Tag)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(YmQ _ e r _ Ch _(spill_root(Ydf s)e r Tag))as Eq.
injection Eq as ->.
apply YiHR;split.
+left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+intros[|i pre]p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
Import QcbK Qb3 QaD QcbL QhO Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas Qb2 Qdv Qan FrameIterationWork Qa3 QaG QaP QQ QaH Qb7 Qai Qb4 QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qim Qi4 Qjx QcG Qb0 QN Qgn QG Qa2 Qaz Qcp.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qqg QcdG Qx9 QhO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qqc Qp7 Qp5 Qp6 Qzq QdZ QcdM QZF QnJ QeB Qat QAm Qe9 QcdK Qceg Qb6g Qb6c QkD QcgK Qol QYX QmH.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation GW start wide:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition ordinary_reservation_inputs(start s:S) :=YAP s dir(w2n tx) /\YbF s msg/\ Yav(Ydf s) /\YMW s dir/\ (forall ev,YF s ev ->Yl s ev 112=Word msg/\Ybi s ev msg/\Ybw s ev 16=0) /\ YihM s bs tx msg fence first/\ YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf s) /\ ordinary_range_roots start(lower+1) /\ordinary_range_debits start(lower+1).
Theorem reserved_active_heads input ctxt s0 k(s t:S)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->Yg0 start driver s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->Yis start pl ->w2n(YE bs)+64<=w2n arr+128 ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor -> (forall x,reached driver s Yce x ->YbC x log) ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->ordinary_reservation_inputs start s ->exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\ (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) /\ GW start wide s/\ ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct Init as(Limit&Warm&Links&Cache&Fields&Dest&Entry&Roots&Due).
destruct(YiO8 s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(proj1 Live)Limit Warm(proj2(proj2(proj2(proj2 Bounds)))))as(hp&parts&records&zones&index&Hptr&Max&Frozen&Group&Span).
set(base:=fun b len=>owns b len \/ (YeW s hp dir parts records zones b len \/YV index b len)).
destruct(YihN s bs tx msg fence first base Group Dest)as(wide&Wide&Incl&TargetSeed).
assert(Cover:YfH dir(w2n arr+128) (w2n tx)wide s).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(Incl b len(or_intror Q))(Span b len Q)). }
assert(W:GW start wide s)by exact(conj(conj Wide(proj2(proj1 Live)))(proj2 Live)).
assert(Base:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)by(intros b len R;apply Incl;left;exact(Protect b len R)).
pose proof Wide as(h&_&_&_&_&_&Hi&BT&_&_&MF&FH&_&_&_&_&_&_&_&Bds).
change(w2n Yy)with scratchStart in Hi.
assert(Area:wide(n2w 88:word 64)(w2n bs+80-88)).
{ apply Base;left;left;left;right;right;right;right;right;split;reflexivity. }
destruct(ordinary_target_seed s bs msg wide(fun e E=>proj1(Fields e E))TargetSeed ltac:(lia)Area)as(QueryW&Initial&Target).
assert(Stack:Ycs(Ydf s)).
{ destruct(proj1(proj1 Entry))as(ev&rec&tail&root&stack& (Start&_&e&r&Act&C&Fr&Lo&Hi0&_) &_).
pose proof Start as(A' &C' &_).
unfold YF in Act,A';rewrite Act in A';injection A' as<-.
rewrite C in C';injection C' as<-.
exists e,r;exact(conj Fr(conj Lo(conj Hi0 Start))). }
set(sel:=YibQ s(w2n tx)wide).
pose proof(YibS s dir(w2n arr+128) (w2n tx)wide Cover Cache)as Selected.
assert(Sizes:forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx).
{ intros p len Z;destruct(Bds p len(proj1 Z))as(Lp&Sz&_).
exact(conj Lp(conj Sz(proj1(proj2 Z)))). }
exists wide;refine(conj(fun b len Own=>Incl b len(or_introl Own))(conj Base(conj W _))).
refine(ordinary_meter_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s0 k input ctxt s t rv D M At U P Run Cut W _ Roots Due).
intros x H O T Fuel.
pose proof Bounds as(BL&LB&BA&AT&AF).
set(cut:=clock x-1).
assert(Le:lower<=cut)by(unfold cut;lia).
assert(Up:YC QG.entry_call start cut)by(intros p y f args b ls sh C0 S0 A0 E B0;exact(U p y f args b ls sh C0 S0 A0 E ltac:(lia))).
assert(Sp:YB QG.entry_call start cut)by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
refine(YioZ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide sel input ctxt s0 k s cut D Up Sp(fun high Le0=>Seeds high ltac:(lia)) (proj1 M)At Digit Sponge Low ltac:(lia)ltac:(lia) (fun b len R=>Base b len(or_introl R))Bound Bounds Journal Wide QueryW Initial(fun e E=>proj1(proj2(Fields e E))) (fun e E=>proj2(proj2(Fields e E)))Map(Base _ _(or_intror(conj eq_refl eq_refl)))Room Target Entry(Fuel _)Nib Out Base(conj(conj(proj1 W)(Ycc(Ydf s)s eq_refl Links)) (registered_stack_frame(Ydf s)s eq_refl Stack))Selected(YibR s(w2n tx)wide) (fun b len R=>proj1 R)Sizes x(YUj _ _ _ H)O ltac:(unfold cut;lia)_).
Qed.
Theorem ordinary_reserved_return input ctxt s0 k(s t:S)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->Yg0 start driver s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->Yis start pl ->w2n(YE bs)+64<=w2n arr+128 ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor -> (forall x,reached driver s Yce x ->YbC x log) ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t -> (~YB2 s ->~YCI s ->ordinary_reservation_inputs start s) -> (forall wide:word 64->N->Prop, (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(~YB2 s/\~YCI s))as[(A&B)|Skip].
2:{ refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(Protect _ _(or_intror(conj eq_refl eq_refl)))Room s t rv Map Live _ Run Cut).
intros A B;exact(False_rect _(Skip(conj A B))). }
destruct(reserved_active_heads input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))as(wide&_&Base&W&Heads).
refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(Base _ _(or_intror(conj eq_refl eq_refl)))Room s t rv Map W _ Run Cut).
intros _ _;exact(Sites wide Base Heads).
Qed.
End Driver.
End Qckt.
Module Qcku.
Import QTx QU2 QcHN Qab Qdv QcHB QcHA Qb4Y QbRY.
Import panLang.
Import QcHr QQp Qaa QZ.
Import string.
Import mlstring.
Import QcHD.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qau Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qai QdZ Qan QhW Qh9 QY.
Import panProps.
Import QGI Qb48 Qah QkM QPu QcHs QDM.
  Theorem deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) (watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) -> (forall a,watch a ->exists b len,base b len/\YD b len a) ->forall en mid val packet stop,let owns:=Yai base packet stop in Y45 en bs tx msg fence first owns ->YwZ en tx fence ->YbC en log ->Yho1 en msg fence ->Yl en msg 24=Word(n2w 0) ->Yy2 en msg ->YOX en bs tx msg fence first ->wrapper_packet_origin start lower(Yh guestFn_account_deployable)en msg packet ->reached QG.entry_call start(Yh guestFn_account_deployable)en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->YEr mid bs tx log msg fence first owns/\ (forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Low Included Covered en mid val packet stop owns(KeyRegion&Target)InitialStorage InitialNames Env Zero Loc SenderSeed Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct KeyRegion as(key&previous&Addr&Gr0&Q0).
destruct(Yhq1 en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)as(extra&sender&Gr&Operand&SenderCell&SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YT5 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YT5 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(Yho0 en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:YwZ mid tx fence/\YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\ forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _(ex_intro _ key(conj Addr Operand))_(conj Gr(proj2 Init))InitialStorage).
{ intros b len[B|B];left;[left;now apply Included|now right]. }
split.
{ apply(Yepx en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen(path_mapped _ _ _ _ M Root)).
- intros b len[B|B];left;[left;now apply Included|now right].
- intros a[W|Fields].
+destruct(Covered a W)as(b&len&R&C);exists b,len;split;[left;now left|exact C].
+exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold YD;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Broad as(AfterStorage& (Final&Cat) &Keep);split;[|intros a W;exact(Keep a(or_introl W))];split.
2:{ split;[|split;[apply(Yho2 en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold Yl;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(YKr en mid msg(Keep _(or_intror(or_introl eq_refl)))Loc)|];exists sender,wide;split;[unfold Yl;rewrite(Keep _(or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(Yeqa(Yh guestFn_account_deployable)en mid _ log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold Yl;rewrite(Keep _(or_intror(or_introl eq_refl)));exact(Target key Addr).
Qed.
End Qcku.
Module Qckv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qab QN Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import ProtectedGlobal QQ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QAm Qas Qby.
Import Qx7 QSE Qaj Qad.
Section Cache.
Variables(start:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Lemma exit_heap(s:S):P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&_&_&h&_&_&_&H&A&L&_).
exists h;auto.
Qed.
Lemma exit_transfer(s t:S)hp:mapped s ->table_heap_frame s t hp hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Proof.
intros _ Frame W(w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
pose proof Tables as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(live_placed_at_open s t bs hp hp w q Frame ltac:(lia)W L Placed)as(NewQ&PQ).
exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart(YuI s t bs tx msg fence first _ hp hp Tables Frame)))))))).
Qed.
Lemma exit_move(s t:S):mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Proof.
intros M E D B Live;destruct(exit_heap s Live)as(h&H&A&L).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
refine(exit_transfer s t h M _ _ Live);[constructor|now rewrite Gl].
all:try assumption;try now rewrite Gl.
- unfold Yn;now rewrite Gl.
- exact(conj(N.le_refl _)L).
- intros;now rewrite Mem.
Qed.
Lemma exit_ev(s:S)val:mapped s ->P s ->P(set_global(strlit "ev")val s).
Proof.
intros M Live;destruct(exit_heap s Live)as(h&H&A&L).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")val s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(exit_transfer s _ h M);[|apply Names;discriminate|exact Live].
constructor;[exact H|unfold Yn;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)L)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
End Cache.
End Qckv.
Module Qckw.
Import Qmv.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRY QcH5 QFu QaM QfF Qdx Qab QJ Qap Qby QN QT QbX QaH.
Open Scope N_scope.
Import HostMemory.
Import Qckv QAm QbRb QbRa Qwr.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_create_finish).
Local Opaque evaluate Yi guestAst.
Section Deposit.
Variables(start s:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun x=>process_cache_exit start x bs arr tx msg fence first packet).
Local Abbreviation ws:=(fun x:S=>FLOOKUP(globals x)(strlit "ws")).
  End Deposit.
End Qckw.
Module Qckx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qap QcG Qby QJ QQ QG QT QN Qak Qa4 ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import HostMemory.
Import QbRW QAm QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yiua {F}(s t:state 64 F)f args p ls rt r:mapped s ->Yg6w f ->QJ.entry_call s f args p ls rt ->let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Names Enter en Run.
refine(YbU _ _(YbM _ 4)p _ en t _(proj1 M)Run).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yal s(strlit "refill_frame_state_gas")vs[]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
pose proof(Yal s(strlit "frame_halt")vs[(strlit "err",One)]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
Qed.
End Qckx.
Module Qcky.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QbRW QJ QT QcK QaG QQ QG Qac Qby Qae Qap Qad Qbo QaV QbP ProtectedGlobal QU.
Open Scope N_scope.
Import QUz QbK Qdx Qaj Qab Qaq QGV QbRY Qckx QbRX.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s/\YF s child.
Hypotheses(M:mapped start)(Fr:YH child)(Empty:YiN start(strlit "evm_empty")).
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->YJ q f args ->forall s p ls rt r z,reached root start q s ->P s ->YF s child -> (f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z.
Lemma Yiub q f args:List.In f Yg70 ->YJ q f args ->forall s p ls rt r z,reached root start q s ->live s -> (f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->live z.
Proof.
intros Member Here s p ls rt r z At(Ps&Act)Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(Yg72 s z f args p ls rt child r(proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:Yg6w f).
{ unfold Yg6w;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h&Hp&Al&Max).
destruct(Yg6x s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H&A&I).
exact(transfer(set_locals ls(dec_clock s))z h Ms H(Yiua s z f args p ls rt r Ms Helper Enter Run) (same s(set_locals ls(dec_clock s))eq_refl Ps)).
Qed.
Lemma Yiuc f args:f<>strlit "create_finish" ->List.In f Yg70 ->Yez root start live(Yvl f args).
Proof.
intros NotFinish Member;refine(Y3E root start live(fun _=>false)(fun g=>bool_decide(g=f))_ M _ _ _ _).
- intros s t Ms E D B(Ps&A);split;[exact(move s t Ms E D B Ps)|unfold YF;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(Yiub q f es Member Here s p ls rt r z At Live ltac:(contradiction)Enter E Flow).
- cbn[Yvl Yfm local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma Yiud q:(q=Yg73 \/q=Yg74) ->Yez root start live q.
Proof.
intros Kind s r t At(Ps&Ev)E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h&H&A&Max).
destruct(Yg75 s t q child h r Ms Ev Fr(Yse _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm&G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|exact Ps]|unfold YF;now rewrite G].
Qed.
Theorem Yiue:forall s r t,reached root start YFA s ->live s ->Ya s(strlit "msg")message ->evaluate(YFA,s)=(r,t) ->YaX r ->live t.
Proof.
assert(SameLive:forall s t,Yj t=Yj s ->live s ->live t).
{ intros s t E(Ps&A);split;[exact(same s t E Ps)|].
change(YF(Yj t)child);rewrite E;exact A. }
unfold YFA;apply(Yg6y root start live SameLive(fun s=>Ya s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(Yiub YFA(strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl)s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply YbND.
+apply Yiuc;[discriminate|cbn;tauto].
+apply Yiuc;[discriminate|cbn;tauto].
+apply Yiuc;[discriminate|cbn;tauto].
+apply Yiud;now left.
+apply Yiud;now right.
Qed.
End Catch.
End Qcky.
Module Qckz.
Import Qmv.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRY QcH5 QFu QaM Qji QcZ Qd7 QBz QfF QaWh QdR QUz Qdx QbK Qab QQ QG Qac QY QJ Qaf Qaq Qbo QGV QaV Qap QbP Qby QN QT QU Qak QaU QbX QaH.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(Ypy(strlit "process_message"))[strlit "msg"]creation_body=Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjy).
Proof. reflexivity. Qed.
Import HostMemory.
Import SourceSemantics.
Import Qckv QAm Qcky QcH8 Qai QaG QcK.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guestAst evaluate Yi Yjy YFA.
Section Return.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
  Definition returned_creation_site(q:prog 64)(x:S):=exists s ls rt fr mid,caller_path(Ypy(strlit "process_message"))YfG s root entry/\ reached root entry YfG s/\ QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycq ls rt/\ let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg/\ evaluate(Ycq,call)=(Some(panSem.Return(ValWord fr)),mid) /\ lower<=clock mid/\P mid/\ reached Yjy(set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))q x.
Definition creation_exit_steps:= (forall s ls rt fr mid,caller_path(Ypy(strlit "process_message"))YfG s root entry ->reached root entry YfG s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycq ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycq,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->P mid) /\ (forall q args s p ls rt r z,YJ q(strlit "state_restore")args ->reached root entry q s ->returned_creation_site q s ->P s ->QJ.entry_call s(strlit "state_restore")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->lower<=clock z ->P z) /\ (forall q args s p ls rt r z child,Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->YJ q(strlit "create_finish")args ->reached root entry q s ->returned_creation_site q s ->P s ->YF s child ->YH child ->QJ.entry_call s(strlit "create_finish")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->lower<=clock z ->P z).
End Return.
Local Abbreviation root:=creation_body.
Import Parameters.
Theorem creation_packet_exit(start:S)lower entry last v bs arr tx msg fence first packet:mapped start ->base_addr start=n2w sourceBase ->YiN entry(strlit "evm_empty") ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start root entry ->evaluate(root,entry)=(Some(panSem.Return v),last) ->lower<=clock last ->Ya entry(strlit "msg")msg ->creation_exit_steps start entry lower bs arr tx msg fence first packet ->process_cache_exit start last bs arr tx msg fence first packet.
Proof.
intros Map Base Empty U Saved Root Run Cut Msg(Process&Restore&Finish).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(same:forall s t,Yj t=Yj s ->P s ->P t).
{ intros s t;exact(process_exit_frame start s t bs arr tx msg fence first packet). }
pose proof(exit_move start bs arr tx msg fence first packet)as Move.
assert(Timed:forall p a r z,reached root entry p a ->evaluate(p,a)=(r,z) ->lower<=clock z).
{ intros p a r z V E;pose proof(YaP _ _ _ _ V)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
destruct(Yhh _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s&end_&Path&At&Slots&Eval).
destruct(Ykq _ _ _ _ _ Path _ _ Eval)as(u&FinalEval&Close);rewrite Run in FinalEval;injection FinalEval as<-.
destruct(YTq _ _ _ _ _ root entry s end_ v At Eval)as(vs&p&ls&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(Y2h _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycq ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:Ya(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:Ya s(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Timed _ _ _ _ Inside Child)as Time.
pose proof(Process s ls rt fr mid Path At Enter MsgCall Child Time)as B.
assert(Fr:YH fr).
{ refine(QzZ.YcTM start _ mid _ fr lower Map _ _ _(or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Inside)Child Time).
- exact Base.
- intros a x f args b lm sh Ok Hit Here Ent High Arena;exact(U a x f args b lm sh Ok Hit Here Ent ltac:(lia)Arena).
- intros tag x scratch frame Hit High Sx A;exact(Saved tag x scratch frame Hit ltac:(lia)Sx A). }
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots(strlit "msg") (or_introl eq_refl));exact Msg. }
assert(TailSite:forall q x,reached Yjy en q x ->returned_creation_site start entry lower bs arr tx msg fence first packet q x).
{ intros q x Hit;exists s,ls,rt,fr,mid.
exact(conj Path(conj At(conj Enter(conj MsgCall(conj Child(conj Time(conj B Hit))))))). }
pose proof(path_mapped _ _ _ _ M InTail)as Me.
assert(RestoreAt:forall q args,YJ q(strlit "state_restore")args ->YcR Yjy en P q(strlit "state_restore")args).
{ intros q args Here x p0 ls0 rt0 r z Hit Ps Ent E Flow.
pose proof(reached_trans _ _ _ _ _ _ InTail Hit)as V.
exact(Restore q args x p0 ls0 rt0 r z Here V(TailSite q x Hit)Ps Ent E Flow(Timed _ _ _ _(Ybz _ _ _ _ _ _ _ _ _ V Here Ent)E)). }
assert(Discard:Yez Yjy en P YhoE).
{ unfold YhoE.
refine(Y3E Yjy en P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore"))_ Me Move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(RestoreAt q es Here).
- cbn[Yvl Yfm local_destination];apply bool_decide_spec;reflexivity. }
assert(Catch:forall x r out,reached Yjy en YFA x ->P x/\QaG.YF x fr ->Ya x(strlit "msg")msg ->evaluate(YFA,x)=(r,out) ->YaX r ->P out/\QaG.YF out fr).
{ apply Yiue;[exact Me|exact Fr|exact(Yse _ _ _ _ _ InTail Empty)|exact same|exact Move|exact(exit_heap start bs arr tx msg fence first packet)|exact(exit_transfer start bs arr tx msg fence first packet)|].
intros q f es[->| ->]Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- pose proof(reached_trans _ _ _ _ _ _ InTail Visit)as V.
destruct(Origin eq_refl)as(-> &Bound).
exact(Finish q _ u p ls0 rt0 r outstate fr(YhoO u p ls0 rt0 msg(YN _ _(proj1 M)_ _ V)Bound Enter0)Here V(TailSite q u Visit)Previous Active Fr Enter0 Exec Flow(Timed _ _ _ _(Ybz _ _ _ _ _ _ _ _ _ V Here Enter0)Exec)).
- exact(RestoreAt q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(YhoI Yjy en P fr msg Me same(exit_ev start bs arr tx msg fence first packet)Catch Discard en _ last_(reached_root _ _) (conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Qckz.
Module Qcl0.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import QaD Qas QT Qb3 Qef QJ Qab QcG QaT.
Open Scope N_scope.
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Abbreviation insert:=(Yh guestFn_htab_set).
Local Abbreviation del:=(Yh guestFn_htab_del).
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64) (owns:word64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
End Replay.
End Qcl0.
Module Qcl1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QKg QaV QQ QdF QJ Qcl0 QcG QN Qak Qadn Qcp.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import QcdH QAm QzU Qdv Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.
Definition creation_undo_rows(s:S)bs arr tx msg fence first:=Yav s/\exists log0,cache_journal_clear s bs arr tx log0/\ exists pl rows n bo buf address floor,YbW bs tx log0 bo arr floor/\ Yks s bs pl rows n bo arr tx first log0(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Theorem creation_undo_cache(start s z:S)bs arr tx msg fence first packet args body ls rt r:mapped s ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yah r ->process_cache_exit start s bs arr tx msg fence first packet -> (forall rv,body=undo ->evaluate(undo,call)=(Some(panSem.Return rv),z) ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->creation_undo_rows call bs arr tx msg fence first) ->process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Ms Enter call Ev Flow Cache Rows.
pose proof(process_exit_frame start s call bs arr tx msg fence first packet eq_refl Cache)as Live.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcD s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCx call z rv Eq Ev)as ->.
exact(process_exit_frame start call(empty_locals call)bs arr tx msg fence first packet eq_refl Live).
- destruct(Rows rv eq_refl Ev Ne)as(Links&log0&Clear&pl&rows&n&bo&buf&address&floor&Bounds&prior&Roll&Low).
exact(restore_process_cache start call z bs pl rows n bo arr tx log0 buf address msg fence first floor packet rv prior Ms Links Bounds Roll Low Clear Ev Live).
Qed.
End Qcl1.
Module Qcl2.
Import Qmv.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRY QcH5 QFu QaM QcZ QfF Qdx Qab QJ Qap Qby QN QT QbX QaH.
Open Scope N_scope.
Import HostMemory.
Import Qckv QAm Qckw Qckz Qcl1 QcK QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Local Example finish_body:Ypj(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Writers.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
End Writers.
End Qcl2.
Module Qcl3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QJ Qcl0 QcG QN Qcp.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import QcdH QAm Qdv Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.
Import QLN Qcl1 QcLL Qe5 Qfb.
  Lemma Yiuf(s:S)bs pl rows n bo arr tx log buf msg fence first floor:YbW bs tx log bo arr floor ->Yav s ->Yrb s bs pl rows n bo arr tx log buf msg fence first ->creation_undo_rows s bs arr tx msg fence first.
Proof.
intros Bounds Links(ws&kb&X&_&item&address&inner&Placed&_&_&_&Rows&Sep).
split;[exact Links|exists log;split].
- intros w q Live _ b len Seg _ _.
destruct(live_cache_unique s ws item w q(proj1(proj2 Placed))Live)as(-> & ->).
refine(Yi3M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r I c k R;exact(Sep r I b len c k(or_intror(or_intror Seg))R).
- exists pl,rows,n,bo,buf,address,floor;split;[exact Bounds|].
destruct Rows as(prior& (rn&State) &Floor).
exists prior;split;[exists rn,inner;exact State|exact Floor].
Qed.
End Qcl3.
Module Qcl4.
Import Qmv.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRY QcH5 QFu QaM QcZ QfF Qdx Qab QJ Qap Qby QN QT QbX QaH.
Open Scope N_scope.
Import HostMemory.
Import Qckv QAm Qckw Qckz Qcl1 QcK QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import Qcl2 QcG Qas Qcp QkY Qcl3 QLN.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first(s:S):=Yav s/\Yrb s bs pl rows n bo arr tx log buf msg fence first.
Section Inputs.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
End Inputs.
  End Qcl4.
Module Qcl5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL Qas QT QQ QJ Qcl0 QcG QN.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import QcdH QAm Qdv Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.
Import QLN Qcl1 Qfb.
Import QWG QFo Qcl4 QcdT Qwa QaG Qap Qby Qae QnT QlZ.
Section Transfer.
Variables(bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Hypothesis Bounds:YbW bs tx log bo arr floor.
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Lemma Yiug(s t:S):Yj t=Yj s ->Pre s ->Pre t.
Proof.
intros Eq(L&w&kb&X&B).
split;[exact(Ycc s t Eq L)|exists w,kb,X].
destruct Bounds as(BL&LB&BA&AT&_).
exact(YiQx s t bs pl rows n bo arr tx log buf msg fence first w kb X BL ltac:(lia)Eq B).
Qed.
Lemma Yiuh(s t:S)h top:table_heap_frame s t h top -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Pre s ->Pre t.
Proof.
intros Step Names(Links&w&kb&X&B).
split;[exact(YtH s t bs tx msg fence first X h top(proj1 B)Step Links)|exists w,kb,X].
destruct Bounds as(BL&LB&BA&AT&_).
destruct Step as[H T A Cap Bs Ts Dom Byte Keep].
refine(YiSM s t h top bs pl rows n bo arr tx log buf msg fence first w kb X H T A Cap Dom Byte _ BL ltac:(lia) (fun a _=>Keep a)B).
intros k[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try assumption;apply Names;cbn;tauto.
Qed.
Lemma Yiui(s:S)v:Pre s ->Pre(set_global(strlit "ev")v s).
Proof.
intros Live;pose proof Live as(_&w&kb&X& (h&old&fresh&warm&Ptr&A&Cap&_) &_).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(Yiuh s _ h h);[|intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate|exact Live].
constructor;[exact Ptr|unfold Yn;rewrite Names by discriminate;exact Ptr|exact A|exact(conj(N.le_refl _)Cap)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
Lemma Yiuj(s t:S)child err:mapped s ->YF s child ->YH child ->evaluate(Yh guestFn_create_finish,s)=(Some(Exception(strlit "EvmErr")err),t) ->Pre s ->Pre t.
Proof.
intros M A Fr Run Live.
pose proof Live as(_&w&kb&X& (h&old&fresh&warm&Ptr&Al&Cap&_) &_).
destruct(YikN s t child h err M A Fr Ptr Al Cap Run)as(Frame&_).
destruct(Ygkg s child t err M A Run)as(G&_).
apply(Yiuh s t h h Frame);[intros;now rewrite G|exact Live].
Qed.
End Transfer.
End Qcl5.
Module Qcl6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QQ QJ Qcl0 QcG QN.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import QcdH QAm Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.
Import QLN Qcl1 Qfb.
Import QWG Qcl4 Qwa Qap Qby QlZ.
Import Qav Qbs QN QT QbRY QcH5 Qcl5 QcK.
Definition Yiuk(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "state_restore")|_=>false end.
Definition restore_free f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"finish_child";"frame_epilogue";"main";"process_checked_system_transaction";
"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";
"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";
"verify_stateless_new_payload"])).
Lemma Yiul:forallb(YaD Yiuk restore_free)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Locate.
Variable P:S->Prop.
Definition Yium(p:prog 64)(s:S):=forall q x,reached p s q x ->Yiuk q=true ->P x.
Local Abbreviation G:=Yium.
Lemma Yiun p(s:S):mapped s ->excludes_site Yiuk restore_free p=true ->G p s.
Proof.
intros M E q x At Mk.
pose proof(YaR _ _ Yiul p s q x(proj1 M)E At);congruence.
Qed.
Lemma Yiuo s f args p ls rt:mapped s ->QJ.entry_call s f args p ls rt ->restore_free f=true ->G p(set_locals ls(dec_clock s)).
Proof.
intros M E Ok;apply Yiun;[exact M|exact(YeI _ _ Yiul _ _ _ _ _ _(proj1 M)E Ok)].
Qed.
Lemma Yiup a b(s:S):G a s ->(forall t,evaluate(a,s)=(None,t) ->G b t) ->G(Seq a b)s.
Proof.
intros L R q x At Mk;destruct(Ya3 _ _ _ _ At)as[(<- &_)|(u&z&Step&Tail)];[discriminate Mk|].
inversion Step;subst;[eapply L|eapply R];eassumption.
Qed.
Lemma Yiuq k sh e p(s:S): (forall v,eval s e=Some v ->G p(set_var k v s)) ->G(Dec k sh e p)s.
Proof.
intros IH q x At Mk;destruct(Ya3 _ _ _ _ At)as[(<- &_)|(u&z&Step&Tail)];[discriminate Mk|].
inversion Step;subst;eapply IH;eassumption.
Qed.
Lemma Yiur g a b(s:S):G a s ->G b s ->G(If g a b)s.
Proof.
intros L R q x At Mk;destruct(Ya3 _ _ _ _ At)as[(<- &_)|(u&z&Step&Tail)];[discriminate Mk|].
inversion Step;subst;destruct(negb _)in Tail;[eapply L|eapply R];eassumption.
Qed.
Lemma Yius(s:S):mapped s ->P s ->G YhoE s.
Proof.
intros M Init q x At Mk;destruct(Ya3 _ _ _ _ At)as[(_& <-)|(u&z&Step&Tail)];[exact Init|].
unfold YhoE,Yvl in Step;inversion Step;subst.
eapply Yiuo;[exact M|eassumption|reflexivity|exact Tail|exact Mk].
Qed.
End Locate.
End Qcl6.
Module Qcl7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QQ QcZ QJ Qcl0 QcG QN.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import QcdH QAm Qdv Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.
Import QLN Qcl1 Qfb QVT.
Import QWG Qcl4 Qwa QaG Qap Qby QlZ.
Import Qbs QN QT QbRY QcH5 QLP Qcl5 QcK.
Import Qcl6 Qckz QU.
Local Example Yiut:Ypj(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Locate.
Variables(bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Hypothesis Bounds:YbW bs tx log bo arr floor.
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation G:=(Yium Pre).
Lemma handler_restores(s:S):mapped s ->Pre s ->G Yg6z s.
Proof.
intros M Live;rewrite deposit_handler_shape;apply Yiup.
- exact(Yius _ s M Live).
- intros t E;apply Yiun;[exact(YI _ _ _ _ E M)|reflexivity].
Qed.
Lemma deposit_restores(s:S)child:mapped s ->YF s child ->YH child ->Pre s ->G YFA s.
Proof.
intros M A Fr Live q x At Mk.
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(u&z&Step&Tail)];[discriminate Mk|].
unfold YFA in Step;inversion Step;subst.
- eapply Yiuo;[exact M|eassumption|reflexivity|exact Tail|exact Mk].
- lazymatch goal with|Ent:QJ.entry_call s _ _ ?p ?ls ?rt,E:evaluate(?p,_)=(Some(Exception _ ?err),?t)|-_=>assert(Fn:p=Yh guestFn_create_finish)by(rewrite(YF6 _ _ _ _ _ _(proj1 M)Ent);exact Yiut);subst p;pose proof(Yiuj bs pl rows n bo arr tx log buf msg fence first floor Bounds(set_locals ls(dec_clock s))t child err M A Fr E(Yiug bs pl rows n bo arr tx log buf msg fence first floor Bounds s(set_locals ls(dec_clock s))eq_refl Live))as Rest;pose proof(YI _ _ _ _ E M)as Mt;refine(handler_restores _ _ _ q x Tail Mk);[exact Mt|eapply(Yiug _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds t);[reflexivity|exact Rest]]end.
Qed.
Lemma tail_restores(s:S)child:mapped s ->Ya s(strlit "child")child ->YH child ->Pre s ->G Yjy s.
Proof.
intros M Name Fr Live;rewrite deposit_tail_shape;apply Yiup.
- apply Yiur;[|apply Yiun;[exact M|reflexivity]].
apply Yiuq;intros v _.
set(a:=set_var(strlit "parent")v s).
apply Yiup;[apply Yiun;[exact M|reflexivity]|].
intros t E.
assert(Child:eval a YhoC=Some(ValWord child)).
{ change(FLOOKUP(locals a)(strlit "child")=Some(ValWord child)).
unfold a;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Name. }
pose proof(YI _ _ _ _ E M)as Mt.
change(evaluate(set_ev YhoC,a)=(None,t))in E.
unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Child in E.
destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
apply Yiuq;intros err _;apply Yiup.
+apply(deposit_restores _ child);[exact Mt| |exact Fr|].
*unfold YF;cbn[set_var set_locals set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
*eapply(Yiug _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds(set_global(strlit "ev")(ValWord child)a));[reflexivity|].
apply(Yiui _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds).
exact(Yiug _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds s a eq_refl Live).
+intros u Ex;apply Yiun;[exact(YI _ _ _ _ Ex Mt)|reflexivity].
- intros t E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval _ _)as[[[w]| |]|]eqn:C in E;try discriminate E.
destruct(negb _)in E.
+exfalso;refine(Ydxn _ _ _ _ E);reflexivity.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-.
apply Yiup;[exact(Yius _ s M Live)|].
intros u Ex;apply Yiun;[exact(YI _ _ _ _ Ex M)|reflexivity].
Qed.
End Locate.
End Qcl7.
Module Qcl8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QQ QcZ Qac Qaq QJ Qcl0 QcG QN.
Open Scope N_scope.
Import alignment.
Import HostMemory.
Import QcdH QAm Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.
Import QLN Qcl1 Qfb.
Import QWG Qcl4 Qwa Qap Qby QlZ.
Import Qav Qbs QN QT QbRY QcH5 Qcl5 QcK.
Import Qcl6 Qckz QU.
Local Example Yiut:Ypj(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Definition finish_mark(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "create_finish")|_=>false end.
Lemma no_nested_finish:forallb(YaD finish_mark restore_free)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Locate.
Variable(s:S)(child:word 64).
Local Abbreviation args:=([Var Local(strlit "msg");Var Local(strlit "child")]:list(exp 64)).
Definition finish_location(p:prog 64)(u:S):=forall q x es,reached p u q x ->YJ q(strlit "create_finish")es ->es=args/\Ya x(strlit "child")child/\ Yj x=Yj(set_global(strlit "ev")(ValWord child)s).
Local Abbreviation G:=finish_location.
Lemma excludes_finish p u:mapped u ->excludes_site finish_mark restore_free p=true ->G p u.
Proof.
intros M E q x es At Call.
pose proof(YaR _ _ no_nested_finish p u q x(proj1 M)E At)as No.
destruct q;cbn[YJ]in Call;try contradiction;destruct Call as(-> &_);discriminate No.
Qed.
Lemma finish_seq a b u:G a u ->(forall t,evaluate(a,u)=(None,t) ->G b t) ->G(Seq a b)u.
Proof.
intros L R q x es At Call;destruct(Ya3 _ _ _ _ At)as[(<- &_)|(v&z&Step&Tail)];[contradiction|].
inversion Step;subst;[eapply L|eapply R];eassumption.
Qed.
Lemma finish_decl k sh e p u: (forall v,eval u e=Some v ->G p(set_var k v u)) ->G(Dec k sh e p)u.
Proof.
intros IH q x es At Call;destruct(Ya3 _ _ _ _ At)as[(<- &_)|(v&z&Step&Tail)];[contradiction|].
inversion Step;subst;eapply IH;eassumption.
Qed.
Lemma finish_if g a b u:G a u ->G b u ->G(If g a b)u.
Proof.
intros L R q x es At Call;destruct(Ya3 _ _ _ _ At)as[(<- &_)|(v&z&Step&Tail)];[contradiction|].
inversion Step;subst;destruct(negb _)in Tail;[eapply L|eapply R];eassumption.
Qed.
Lemma finish_catch u:mapped u ->Ya u(strlit "child")child ->Yj u=Yj(set_global(strlit "ev")(ValWord child)s) ->G YFA u.
Proof.
intros M Name Eq q x es At Call;destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(v&z&Step&Tail)].
- destruct Call as(_& <-);exact(conj eq_refl(conj Name Eq)).
- assert(Mz:mapped z)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
refine(excludes_finish v z Mz _ q x es Tail Call).
unfold YFA in Step;inversion Step;subst.
+eapply YeI;[exact no_nested_finish|exact(proj1 M)|eassumption|reflexivity].
+reflexivity.
Qed.
Lemma finish_tail:mapped s ->Ya s(strlit "child")child ->G Yjy s.
Proof.
intros M Name;rewrite deposit_tail_shape;apply finish_seq.
- apply finish_if;[|apply excludes_finish;[exact M|reflexivity]].
apply finish_decl;intros v _.
set(a:=set_var(strlit "parent")v s).
apply finish_seq;[apply excludes_finish;[exact M|reflexivity]|].
intros t E.
assert(Child:eval a YhoC=Some(ValWord child)).
{ change(FLOOKUP(locals a)(strlit "child")=Some(ValWord child)).
unfold a;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Name. }
pose proof(YI _ _ _ _ E M)as Mt.
change(evaluate(set_ev YhoC,a)=(None,t))in E.
unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Child in E.
destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
apply finish_decl;intros err _;apply finish_seq.
+apply finish_catch;[exact Mt| |reflexivity].
unfold Ya,a;cbn[set_var set_locals set_global globals set_globals locals];rewrite !FLOOKUP_UPDATE;exact Name.
+intros u Ex;apply excludes_finish;[exact(YI _ _ _ _ Ex Mt)|reflexivity].
- intros t E;apply excludes_finish;[exact(YI _ _ _ _ E M)|reflexivity].
Qed.
End Locate.
End Qcl8.
Module Qcl9.
Import QFo Qcp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QbjW QbjV QbjX QbRb QZ QT QU Qaa Qap Qbk QaG QaV QQ Qzh Qac Qek QJ QaU Qaj QFo QcG QY QaR Qae Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QcdT QMd QcdU Qx9 QSE.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdV Qckv QAm Qcl4 QLN QsP Qml Qab Qas Qfb Qcl5.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
  Definition install_key(s:S):=exists key wide,Yl s msg 32=Word key/\ Y7 s bs tx msg fence first wide/\Ycg 20 wide key.
Lemma install_cache(s:S):creation_restore_input bs pl rows n bo arr tx log buf msg fence first s ->Yow s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(_&w&kb&X&_&item&addr&inner& (Place&Prefix) &Gap&Sep&_).
exists w,item;exact(conj Gap(conj Place(conj(proj1 Prefix)(conj Sep(YG4 s w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix))))).
Qed.
Theorem root_deposit(entry last:S)child r:mapped entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YF entry child ->YH child ->Ya entry(strlit "child")child ->Ya entry(strlit "msg")msg ->install_key entry ->Yav entry ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns entry ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->Yah r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Ch Ms(key&wide&Cell&Tables&Query)Links Publish Run Flow Time(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Cap&_).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(YgqK entry last child msg ret M Active Ch Ms Run)as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yn c hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(YgqM c done_ hp len ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YW6 entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
pose proof Tables as(h&_&_&_&Ph&_&_&_&_&_&Gap&Fits&_).
unfold Yn in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
unfold Yl in Read,Cell;rewrite Older in Read.
- rewrite Cell in Read;now injection Read.
- rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
subst addr.
assert(OwnedKey:Y0r bs tx msg fence first x).
{
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YHm entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaP _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YhJ entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia) (YtH entry x bs tx msg fence first owns _ _(proj1 Reg)Step Links) (conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
assert(Eq:Yx last=Yx y)by(rewrite<-Back;exact(f_equal(@Yx _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top&_&_&_&Top&_).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room y last top(YI _ _ _ _ Body(path_mapped _ _ _ _ M Hit))Top _ _ _ _ Py).
+rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbk.reached_byte_order _ _ _ _ Visit);reflexivity.
+now rewrite Globals.
+split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YikN entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step&A&I&W).
split.
+exact(YhJ entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.
End Qcl9.
Module QclA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QbjV QbRb QZ QT QU Qap QQ Qzh QJ QcG Qae Qby.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QcdU Qx9 QSE.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdV Qckv QAm Qcl4 QLN Qab Qas Qfb QVT Qcl5.
Import QN Qcl8 Qcl9 Qckz Qcl6 Qcl7 Qdv Qcl1 Qcl3 QcK QcH5.
Import extra.
Lemma Yiuu(s:S)p ls rt child:code s=Yi ->Ya s(strlit "child")child ->QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->Ya(set_locals ls(dec_clock s))(strlit "child")child.
Proof.
intros C Ch(vs&V&L&_).
cbn[extra.OPT_MMAP eval]in V;rewrite Ch in V;destruct(FLOOKUP(locals s)(strlit "msg"))as[m|]in V;[injection V as<-|discriminate V].
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;reflexivity|discriminate L].
Qed.
Section Transfer.
Variables(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
Definition YHn(s:S):=Pre s/\Reg s/\install_key bs msg tx fence first s.
Lemma Yiuv(s t:S)child:mapped s ->YbW bs tx log bo arr floor ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->Yj t=Yj(set_global(strlit "ev")(ValWord child)s) ->YHn s ->YHn t.
Proof.
intros M Geo Owned Room Eq(Pre0&R&key&wide&Cell&Tables&Query).
pose proof Tables as(h&_&_&_&H&A&Cap&_).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite(f_equal(@globals 64 HostMemory.HostMemory)Eq:globals t=globals(set_global(strlit "ev")(ValWord child)s)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
pose proof(f_equal(@memory 64 HostMemory.HostMemory)Eq:memory t=memory s)as Mem.
assert(Frame:table_heap_frame s t h h).
{ constructor;[exact H|unfold Yn;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)Cap)|apply Names;discriminate|apply Names;discriminate|exact(f_equal(@memaddrs 64 _)Eq)|exact(f_equal(@be 64 _)Eq)|intros;now rewrite Mem]. }
split.
- exact(Yiug _ _ _ _ _ _ _ _ _ _ _ _ _ Geo _ t Eq(Yiui _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s(ValWord child)Pre0)).
- split.
+refine(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M R Owned Room Frame _ _);apply Names;discriminate.
+exists key,wide;split;[unfold Yl;now rewrite Mem|split;[|exact Query]].
destruct Frame as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YHm s t bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older).
Qed.
End Transfer.
End QclA.
Module QclB.
Import Qmv.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRY QcH5 QFu QaM QcZ Qd7 QfF Qdx Qab QQ QG Qac QY QJ Qaq Qap Qby QN QT QU QbX QaH.
Open Scope N_scope.
Import HostMemory.
Import Qckv QAm Qckw Qckz Qcl1 QaG QcK QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcl2 QcG Qas Qcp Qdv QkY Qai Qcl3 QLN.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first(s:S):=Yav s/\Yrb s bs pl rows n bo arr tx log buf msg fence first.
Import Qcl4 Qcl6 Qcl7 Qcl5 Qai.
Import QclA Qcl8 Qcl9 QcdV Qx9.
Local Example root_finish_fn:Ypj(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Inputs.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
Variables(pl rows n bo log buf ws dir:word 64)(floor:N)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation Data:=(YHn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Definition root_child_result(process_input:S->word 64->S->Prop):= (forall s ls rt fr mid,caller_path(Ypy(strlit "process_message"))YfG s root entry ->reached root entry YfG s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycq ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycq,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->process_input call fr mid/\Data mid).
Theorem root_exit_steps:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start root entry ->YbW bs tx log bo arr floor ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet -> (forall call,reached root entry(Yh guestFn_create_finish)call ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->root_child_result(fun _ _ mid=>P mid) ->creation_exit_steps start entry lower bs arr tx msg fence first packet.
Proof.
intros M Base U Saved Root Geo Owned Room Publish Proc.
assert(Origin:forall q x,returned_creation_site start entry lower bs arr tx msg fence first packet q x ->exists mid en fr,mapped mid/\Data mid/\YH fr/\Yj en=Yj mid/\ Ya en(strlit "child")fr/\reached Yjy en q x).
{ intros q x Origin.
destruct Origin as(s&ls&rt&fr&mid&Path&At&Enter&Name&Run&Cut&_&Tail).
pose proof(proj2(Proc s ls rt fr mid Path At Enter Name Run Cut))as Live.
pose proof(Ybz root entry YfG s _ _ Ycq ls rt At ltac:(split;reflexivity)Enter)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
assert(Fr:YH fr).
{ refine(QzZ.YcTM start _ mid _ fr lower M Base _ _(or_introl eq_refl)Hit Run Cut).
- intros a y f es b lm sh Ok V Loc Ent High Arena;exact(U a y f es b lm sh Ok V Loc Ent ltac:(lia)Arena).
- intros tag y scratch frame V High Sy A;exact(Saved tag y scratch frame V ltac:(lia)Sy A). }
pose proof(YI _ _ _ _ Run(path_mapped _ _ _ _ M Hit))as Mm.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Named:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists mid,en,fr;exact(conj Mm(conj Live(conj Fr(conj eq_refl(conj Named Tail))))). }
split;[|split].
- intros s ls rt fr mid Path At Enter call Name Run Cut.
exact(proj1(Proc s ls rt fr mid Path At Enter Name Run Cut)).
- intros q args x body ls rt r z Here At Site Cache Enter E Flow Cut.
refine(creation_undo_cache start x z bs arr tx msg fence first packet args body ls rt r(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))Enter E Flow Cache _).
intros rv ->Exec Diff.
destruct(Origin q x Site)as(mid&en&fr&Mm& (Live&_) &Fr&Eq&Named&Tail).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Eq;exact Mm).
assert(Mk:Yiuk q=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as(-> &_);reflexivity. }
pose proof(tail_restores bs pl rows n bo arr tx log buf msg fence first floor Geo en fr Me Named Fr(Yiug _ _ _ _ _ _ _ _ _ _ _ _ _ Geo mid en Eq Live)q x Tail Mk)as Init.
destruct(Yiug _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x(set_locals ls(dec_clock x))eq_refl Init)as(L&Bag).
exact(Yiuf _ bs pl rows n bo arr tx log buf msg fence first floor Geo L Bag).
- intros q args x body ls rt r z child Nm Here At Site Cache Active Fr Enter E Flow Cut.
destruct(Origin q x Site)as(mid&en&fr&Mm&Data0&Frame&Eq&Named&Tail).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Eq;exact Mm).
destruct(finish_tail en fr Me Named q x args Tail Here)as(-> &Ch&Ex).
assert(Act:YF x fr).
{ change(YF(Yj x)fr);rewrite Ex;unfold YF.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord fr)en))(strlit "ev")=Some(ValWord fr)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(ChildEq:fr=child)by(change(QaG.YF x child)in Active;unfold QaG.YF in Act,Active;rewrite Act in Active;now injection Active);subst child.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Mx.
assert(Fn:body=Yh guestFn_create_finish).
{ rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);exact root_finish_fn. }
subst body;set(call:=set_locals ls(dec_clock x))in*.
assert(Fc:Yj call=Yj(set_global(strlit "ev")(ValWord fr)mid)).
{ unfold call;change(Yj x=Yj(set_global(strlit "ev")(ValWord fr)mid));rewrite Ex.
change(Yj(set_global(strlit "ev")(ValWord fr)(Yj en))=Yj(set_global(strlit "ev")(ValWord fr)(Yj mid)));now rewrite Eq. }
destruct(Yiuv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns mid call fr Mm Geo Owned Room Fc Data0)as(Pre&Reg&Key).
pose proof(Ybz root entry q x _ _ _ ls rt At Here Enter)as Visit.
exact(proj2(proj2(root_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call z fr r Mx Owned Room Act Frame(Yiuu x _ ls rt fr(proj1 Mx)Ch Enter)Nm Key(proj1 Pre) (Publish call Visit)E Flow Cut(conj Reg(conj(install_cache bo arr pl rows n bs msg tx log buf fence first call Pre) (process_exit_frame start x call _ _ _ _ _ _ _ eq_refl Cache)))))).
Qed.
End Inputs.
End QclB.
Module QclC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaa Qab QqA QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD QaR.
Import QnY Qa4 QU QnL ProtectedGlobal QavX QQ QZ.
Import pan_commonProps.
Import Qcay QMz Qava.
Import list.
Import Qcb0 QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QAm Qb4b QC3 QbQ.
Local Example collision_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)Yt7=true.
Proof. vm_compute;reflexivity. Qed.
Theorem packet_cache_writes(start s t:S)bs arr tx msg fence first packet p rv:mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet -> (p=Ylp \/ (p=Yt7/\empty_word s)) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Out AfterMsg Kind Run(world&item&owns&bytes&Guard&MsgGap&Owned&End&Work&Place&Live&Gap&Apart&Tables).
pose proof Tables as(hp&os&fs&warm&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Ysi ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;refine(YbU k _(YbM k 5)p _ s t _(proj1 M)Run).
destruct Kind as[->|[->_]];[pose proof result_catalog_keys as Check|pose proof collision_catalog_keys as Check];rewrite forallb_forall in Check;exact(Check k K). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ refine(YbU _ _(YbM _ 5)p _ s t _(proj1 M)Run).
destruct Kind as[->|[->_]];[apply YihQ;auto|exact collision_ws]. }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ destruct Kind as[->|[->Empty]].
{ intros a Bound;refine(YeE1 s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia. }
rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)YZQ ->scalar_field[]e).
{ intros d e I;cbn[YZQ List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbSJ YZQ s t packet rv Out Empty Fields Run)as(_&Away).
intros a Dist;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YZQ List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;auto. }
rewrite Yq in Dist by(pose proof(w2n_lt hp);lia);lia. }
assert(New:Y7 t bs tx msg fence first owns).
{ refine(YeDq s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros;apply Keep;lia. }
exists world,item,owns,bytes.
refine(conj Guard(conj MsgGap(conj Owned(conj End(conj Work(conj _(conj _(conj Gap(conj Apart New))))))))).
all:destruct Live as(h&H&A&Cap&Low&Cache).
all:(pose proof Cache as(_& (_&Slot) &_&Room&Ready);destruct Place as(lo&hi&Min&Forest);pose proof Forest as(tab&_&_&_&_&Eq&Limit&_);unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->).
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists h;split;[unfold Yn;rewrite Keys by(cbn;tauto);exact H|].
refine(conj A(conj Cap(conj Low(Yjd s t h h world item Cache(N.le_refl _)Ws Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold YD in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold YU in Sep;lia.
Qed.
End QclC.
Module QclD.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QaM QaWh QQ Qac QeL Qab Qaf QJ Qbj Qae Qby Qak QajP QaA QcI Qad.
Import QN.
Open Scope N_scope.
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example YbF2:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.
Local Example nonce_callee_bindings:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YB5 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YEB a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Import Qa4 Qbt QaN.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)nonce_copy) [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yiuw {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u v,Yj v=Yj u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite YbF2 in Run.
destruct(YTq _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-YbF2;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(Qbt.Yed _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl(Read _ _ _ ReadAt Arg(Same s(set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp&Heap&Align&Cap).
destruct(YaG nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbX before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&Frame).
destruct(YaG nonce_store nonce_finish copied finish ret eq_refl Suffix)as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaG nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)as(saved&CommitRun&End).
apply Yqg in End;subst finish.
destruct(Ydh updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yal updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybg _ nonce_store eq_refl _ _ _ Store Logic.I), (Ybg(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybg _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
assert(Updated:table_heap_frame before updated hp(Yac hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold Yn;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(YbU key _(YbM key 5)nonce_copy(Check key In)before copied None(YN _ _(proj1 Map)_ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(Yj saved=Yj last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg(Same updated(set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys))Body).
Qed.
Import QGI QkS QcG QY1 QOt QSR QaE QcH8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition nonce_fee(tx log fence:word 64)(u:S):=YeV tx log u/\YqH u tx fence.
Import QchB QfL.
Lemma YMl tx log fence(s t:S):Yj t=Yj s ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof. intros E((Links&J) &St);split.
- exact(conj(Ycc s t E Links)(YDj s t tx log E J)).
- change(YqH(Yj t)tx fence);now rewrite E. Qed.
Section Fee.
Variables(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation pre s:=(YwZ s tx fence/\reg s/\nonce_fee tx log fence s).
Theorem Yiux(entry last:S)ret:mapped entry ->evaluate(nonce_body,entry)=(Some(panSem.Return ret),last) ->pre entry ->owns packet bytes ->w2n msg+176<=w2n packet ->owns fence(w2n first-w2n fence) ->w2n log+YP<=w2n tx -> (forall en z v,reached nonce_body entry getter en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->pre en ->evaluate(getter,en)=(Some(panSem.Return v),z) ->pre z) -> (forall en z v,reached nonce_body entry commit en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->pre en ->evaluate(commit,en)=(Some(panSem.Return v),z) ->nonce_fee tx log fence z) ->nonce_fee tx log fence last.
Proof.
intros M Run Init Owned Room Fence Below Read Commit.
refine(Yiuw entry last ret(fun s=>pre s) (nonce_fee tx log fence)M Init _(YMl tx log fence)Read _ _ Commit Run).
- intros s t E(C&R&W);split;[change(YwZ(Yj t)tx fence);now rewrite E|].
exact(conj(YgR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)(YMl _ _ _ s t E W)).
- intros u _(_& (Gr&_) &_);destruct Gr as(h&os&fs&ws0&Ptr&A&Max&_);exists h;auto.
- intros u v h top At(C&R&Fee&St)Frame Names.
split;[exact(YenU u v bs tx msg fence first owns h top(proj1 R)C Frame)|].
split;[refine(YhJ u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top(path_mapped _ _ _ _ M At)R Owned Room Frame _ _);apply Names;cbn;tauto|].
destruct Frame as[H E A Span B U D By W].
exact(fee_links_outside_message u v bs tx log msg fence first h top owns(proj1 R)Fence H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below(Names _(or_intror(or_intror(or_introl eq_refl))))Fee St).
Qed.
End Fee.
End QclD.
Module QclE.
Import QcD Qaj QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qas QZ QU Qb3 Qmv QQ QbB QvP Qac QJ QkY QN QG Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaR.
Import alignment.
Import HostMemory.
Import QeF QyK QsP.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG QY Qab QU QbB QvP Qb3r QaR Qb3 Qas Qt5 Qk3 QaQ Qby QJ QaE QZ Qh5 QaH QQ Qac QkS Qau Qb5.
Open Scope N_scope.
Import Qcho QAm Qcb0 Qxd QSj QT QkY Qb4c QHu QbP QaX.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.
Import Qcje QclC Qcay Qcl2 Qcl4 QsP QJ Qab Qac QLN QlZ QfL Qcp QaE QDM QclD.
Definition creation_watch(msg log packet:word 64)(owns:word 64->N->Prop)(a:word 64):=YD msg 176 a \/ (w2n log+YP<=w2n a/\w2n a+8<=w2n packet/\ exists b len,owns b len/\YD b len a).
Theorem creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->forall route last packet stop,let owns:=Yai regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Yd9 route msg packet ->reached QG.entry_call start Yd9 route ->evaluate(Yd9,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yl route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) -> (forall key,List.In key Yr3 ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->reached Ybk entry Yd9 route ->registered route ->Yow route bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start route bs arr tx msg fence first packet -> (let cold:=fun s=>Yow s bs pl rows n bo arr tx log buf msg fence first in let exit:=fun s=>process_cache_exit start s bs arr tx msg fence first packet in(forall ls rt mid val,let en:=set_locals ls(dec_clock route)in QJ.entry_call route(strlit "account_deployable")YFz(Yh guestFn_account_deployable)ls rt ->reached create_branch route(Yh guestFn_account_deployable)en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->clock last<=clock mid ->registered en ->cold en ->exit en -> (nonce_fee tx log fence mid/\YEr mid bs tx log msg fence first owns/\(forall a,creation_watch msg log packet owns a ->memory mid a=memory route a)) /\registered mid/\Yav mid/\Yrb mid bs pl rows n bo arr tx log buf msg fence first/\cold mid/\exit mid/\(forall w q,Yay mid w q ->Yay route w q)) /\ (forall en mid val,reached create_branch route(Yh guestFn_process_create_message)en ->evaluate(Yh guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->clock last<=clock mid ->Ya en(strlit "msg")msg ->registered en ->cold en ->exit en ->(forall w q,Yay en w q ->Yay route w q) ->(nonce_fee tx log fence en/\YEr en bs tx log msg fence first owns/\(forall a,creation_watch msg log packet owns a ->memory en a=memory route a)) ->Yav en ->Yrb en bs pl rows n bo arr tx log buf msg fence first ->exit mid)) ->YdM start last bs arr.
Proof.
intros D start M BL LX route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Heap Keys Globals Path Reg Cold Init(Deploy&Create).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
set(Q0:=fun s=>registered s/\Yow s bs pl rows n bo arr tx log buf msg fence first).
assert(Fr:forall u v,Yj v=Yj u ->P u ->P v)by(intros u v;exact(process_exit_frame start u v bs arr tx msg fence first packet)).
assert(F0:forall u v,Yj v=Yj u ->Q0 u ->Q0 v).
{ intros u v E(T&C);split.
- exact(YgR u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T).
- exact(creation_cache_frame u v bs pl rows n bo arr tx log buf msg fence first E C). }
set(Q:=fun s=>(forall w q,Yay s w q ->Yay route w q) /\Q0 s/\(nonce_fee tx log fence s/\YEr s bs tx log msg fence first owns/\(forall a,creation_watch msg log packet owns a ->memory s a=memory route a)) /\Yav s/\Yrb s bs pl rows n bo arr tx log buf msg fence first).
assert(Fq:forall u v,Yj v=Yj u ->Q u ->Q v).
{ intros u v E(Back&T& (Fees&J&Same) &Ln&w&kb&X&Pack).
split.
{ intros a q Z;exact(Back a q(Ypm v u a q Z(f_equal Yx(eq_sym E)) (f_equal memaddrs(eq_sym E))(f_equal be(eq_sym E)))). }
assert(SameV:forall a,creation_watch msg log packet owns a ->memory v a=memory route a).
{ intros a W;rewrite(f_equal(@memory _ _)E:memory v=memory u);exact(Same a W). }
refine(conj(F0 u v E T)(conj(conj(YMl _ _ _ u v E Fees)(conj(Yhq3 u v bs tx log msg fence first owns E J)SameV))(conj(Ycc u v E Ln)_))).
exists w,kb,X;exact(YiQx u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Pack). }
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached Yd9 route create_branch route).
{ rewrite(proj2 Ysu);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(YeqV route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
enough(Final:P last).
{ destruct Final as(world&item&kept&bytes&_&_&_&_&W&A&L&G&B&T).
exact(YihP start last bs arr tx msg fence first world item kept W A L G T(fun b len Seg Late=>proj2(B b len Seg Late))). }
refine(YeqW route last _ msg packet P Mr Out Msg Zero Run Init _ _).
- intros r mid Ev Good Time.
refine(YeqU route packet P Fr Mr Out Q mid r Fq Ev Good Init _ _ _).
+intros ls rt z v en Enter To Ex T Live.
destruct(Deploy ls rt z v Enter To Ex ltac:(lia) (proj1(F0 route en eq_refl(conj Reg Cold))) (proj2(F0 route en eq_refl(conj Reg Cold)))Live)as(J&R&Ln&Bag&C&L&Back).
refine(conj L(conj(conj Back(conj(conj R C)(conj J(conj Ln Bag))))_)).
refine(Yuv _ en z _(strlit "evm_empty")_ Ex).
exact(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Outer To) (or_introl eq_refl)).
+intros en z v To Ex T Name(Back& (R&C) &J&Ln&Bag)Live.
exact(Create en z v To Ex ltac:(lia) (Name msg Msg)R C Live Back J Ln Bag).
+intros en z v To Output E Ex Live.
exact(packet_cache_writes start en z bs arr tx msg fence first packet _ _(path_mapped _ _ _ _ Mr To)Output Room(or_intror(conj eq_refl E))Ex Live).
- intros post To Ex Output Live.
exact(packet_cache_writes start post last bs arr tx msg fence first packet _ _(path_mapped _ _ _ _ Mr To)Output Room(or_introl eq_refl)Ex Live).
Qed.
End QclE.
Module QclF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import QiZ Qhr Qas QT Qag QTx Qdv QQp Qaw Qav Qan Qah Qa6 QnM Qd4 QcW QQ Qc1 QbB Qai Qcc Qf7 Qaf QJ QbR QcTn QcTz QTe QcPz Qagy Qfb QkY QY QkH QN QG Qmo Qcp Qjp QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Yiuy(p:prog 64):bool:=match p with DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "get_account") |_=>false end.
Example deploy_getter_obs_tables:forallb(YaD Yiuy Ynx)(functions guestAst)=true/\ forallb(YaD Yiuy Ykd)(functions guestAst)=true/\ Yiuy QG.entry_call=false/\Yiuy(Seq YgO Ypq)=false/\ excludes_site Yiuy Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yiuz input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower(Yh guestFn_account_deployable)s msg packet ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yav s ->YbC s log ->Y45 s bs tx msg fence first owns ->Yy2 s msg ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Sponge Links(J&_) ((key&extra&Name&Group&Query) &Cell)Placement Seed.
pose proof Seed as(_&item&address&L&Place&Gaps&JGap&Empty&Rows&Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybk(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(YdUo start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(YN _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yev st p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF).
{ intros p u Route.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3s input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y7S input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YiRq input ctxt s0 k st _ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init Path RM J)as(High&Order&_&Before&After&_).
pose proof(Yu6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key(Cell key Name))as(Al&Low).
pose proof(Y8h s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1&T2&T3&T4&T5).
assert(Ob:Yiuy(Yh guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(Yld Yiuy start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)M(Qaw.Yaa _ _ _ D)U P Ob(reached_trans _ _ _ _ _ _ Wrapper Later)ltac:(lia))as(top&fp&sp& (_&Fp&Sp) & (_&_&B1&B2&_)).
exact(YiSP X ws kb Yev st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first D Origin Init Path Work Before After U P Run Time Sp ltac:(lia)Sponge Order Name Key Ix Seed).
Qed.
End QclF.
Module QclG.
Import QcD Qe5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import QiZ Qhr Qas QT Qag QTx Qdv QQp Qaw Qan Qah Qa6 QnM Qd4 QQ Qc1 QbB Qai Qcc Qaf QJ QbR QcTn QcTz QTe QcPz Qagy Qfb QkY QY QkH QN QG Qcp Qjp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QcD Qe5 Qas Qab.
Open Scope N_scope.
Import QsP QAm Qml QbZ QaR Qat.
Import QclF QiM QVT QLN.
Theorem root_deploy_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower(Yh guestFn_account_deployable)s msg packet ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yav s ->YbC s log ->Y45 s bs tx msg fence first owns ->Yy2 s msg ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb X ->forall stop:word 64,Y7 t bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->process_cache_exit start s bs arr tx msg fence first packet ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X/\ Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet/\ (forall v q,Yay t v q ->Yay s v q).
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Sponge Links(J&_) ((key&extra&Name&Group&Query) &Cell)Placement Seed.
pose proof Seed as(_&item&address&L&Place&Gaps&JGap&Empty&Rows&Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybk(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(YdUo start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(YN _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yev st p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF).
{ intros p u Route.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3s input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y7S input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YiRq input ctxt s0 k st _ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init Path RM J)as(High&Order&_&Before&After&_).
pose proof(Yu6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key(Cell key Name))as(Al&Low).
pose proof(Y8h s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1&T2&T3&T4&T5).
assert(Ob:Yiuy(Yh guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(Yld Yiuy start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)M(Qaw.Yaa _ _ _ D)U P Ob(reached_trans _ _ _ _ _ _ Wrapper Later)ltac:(lia))as(top&fp&sp& (_&Fp&Sp) & (_&_&B1&B2&_)).
intros stop Tables PacketOwned Span(world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb X s Seed)as(stamp&Pin).
pose proof(proj2(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp s Pin))as AtStart.
destruct(live_cache_unique s ws(fst stamp)world old AtStart Prior)as(Ew&Ei).
subst world old.
pose proof(YiSI stamp X ws kb Yev st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first D Origin Init Path Work Before After U P Run Time Sp ltac:(lia)Sponge Order Name Key Ix Pin)as Post.
split;[exact(proj1(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp t Post))|].
destruct Post as(_&newer&ptr&group& (Placed&Prefix) &Loc&JGap' &_&_&_&Eq&_).
subst newer.
pose proof(YG4 t ws(fst stamp)kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique t v q ws(fst stamp)Z(proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/YnU ws(fst stamp)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj Work(conj Placed(conj(proj1 Prefix)(conj Gap(conj _(Yi6 t bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End QclG.
Module QclH.
Import QcD Qzq.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas QT QQp Qb3 Qan Qai QJ QLN Q0o QkY QN QG QdZ Qcp Q08 QQ Qah Qac Qb4A Qb49 QhW Qh9 Qb48 QY Qaf Qaa Qb4X QcG Qau QTx Qdv.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import QclG QsP QAm QeK.
Theorem deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop)en mid val packet stop:let owns:=Yai base packet stop in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Y45 en bs tx msg fence first owns ->YbC en log ->Yy2 en msg ->wrapper_packet_origin start lower(Yh guestFn_account_deployable)en msg packet ->reached QG.entry_call start(Yh guestFn_account_deployable)en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered en ->Yav en ->Yrb en bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start en bs arr tx msg fence first packet ->registered mid/\Yav mid/\Yrb mid bs pl rows n bo arr tx log buf msg fence first/\ Yow mid bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start mid bs arr tx msg fence first packet/\ (forall v q,Yay mid v q ->Yay en v q).
Proof.
intros owns registered D start U P Nib Sponge Pl Floor Arr Included OperandSeed Journal Placement Origin Root Run Time Room Fit Init Links Bag Prior.
pose proof OperandSeed as((key&extra&Addr&Gr&Operand) &_).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Protect:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply Yq;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop x len ->wide x len)by(intros x len[R|R];left;[left;now apply Included|now right]).
assert(Out:Yav mid/\YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\ forall q,q=a ->memory mid q=memory en q).
{ refine(YiMd _(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val(fun q=>q=a)D U P Nib Sponge Pl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root Run Time Room Sub ltac:(intros q ->;lia)_(YiMf _(or_introl eq_refl)en lower bs tx msg fence first wide key(path_mapped _ _ _ _ M Root)ltac:(apply Protect;left;left;left;auto)ltac:(apply Protect;left;right;auto)Addr Operand) (conj Gr(proj2 Init))Links).
split.
- refine(Yepw _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root)Sub _(ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold YD;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros q ->;pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Out as(Ln& (Wide&Reg) &_).
pose proof(YeA mid bs tx msg fence first owns wide Wide(fun b len Own=>or_introl Own))as Tables.
split;[exact(conj Tables Reg)|]. split;[exact Ln|].
destruct Bag as(world&kb&X&Old).
destruct(root_deploy_cache input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X D Origin U P Run Time ltac:(lia)Links Journal OperandSeed Placement Old stop Tables(or_intror(conj eq_refl eq_refl))Fit Prior)as(Bundle&Result).
split;[exists world,kb,X;exact Bundle|exact Result].
Qed.
End QclH.
Module QclI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL QT QU QGI QQ QbFB Qac QJ Qab QFo QcG QkS Qcp.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yiv0:= (forall en z v,reached body entry(Yh guestFn_get_account)en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->YwZ en tx fence ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),z) ->Yav en ->YwZ z tx fence/\ reg z/\ Yav z) /\ (forall en z v,reached body entry(Yh guestFn_modify_state_commit)en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->YwZ en tx fence ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return v),z) ->Yav en ->reg z/\Yav z).
Theorem Yiv1:mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->YwZ entry tx fence ->owns packet bytes ->w2n msg+176<=w2n packet ->Yav entry ->Yiv0 ->reg last/\Yav last.
Proof.
intros M Run Init Cold Owned Room Links(Read&Commit).
set(P:=fun s:state 64 F=>reg s/\Yav s).
assert(SameP:forall s t,Yj t=Yj s ->P s ->P t).
{ intros s t E(R&W);split;[exact(YgR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc s t E W). }
refine(YfVy entry last ret(fun s=>YwZ s tx fence/\P s)P M(conj Cold(conj Init Links))_ _ _ _ _ _ Run).
- intros s t E(C&R);split;[change(YwZ(Yj t)tx fence);now rewrite E|exact(SameP s t E R)].
- exact SameP.
- intros en z v At Arg(C&R&W)Ev;exact(Read en z v At Arg R C Ev W).
- intros pre _(_& (Gr&_) &_);destruct Gr as(h&os&fs&ws0&Ptr&A&Max&_);exists h;auto.
- intros pre updated h top At(C&R&W)Frame Names.
split;[exact(YenU pre updated bs tx msg fence first owns h top(proj1 R)C Frame)|].
split;[refine(YhJ pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top(path_mapped _ _ _ _ M At)R Owned Room Frame _ _);apply Names;cbn;tauto|].
exact(YtH pre updated bs tx msg fence first owns h top(proj1 R)Frame W).
- intros en z v At Arg(C&R&W)Ev;exact(Commit en z v At Arg R C Ev W).
Qed.
End Nonce.
End QclI.
Module QclJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import QfL Qbt QT QU QGI QQ QcHB QcZ QbRY Qkm Qek QJ QclI QcG QkS QkM QN Qcp.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s o:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition Yiv2:=forall en fin v key(extra:word 64->N->Prop),let wide:=fun b len=>owns b len \/extra b len in reached QcZ.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ya en(strlit "addr")key ->Ycg 20 wide key ->reg en wide ->YwZ en tx fence ->Yiv0 en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide.
Theorem Yiv3(s t:state 64 F):let call:=Yvl(strlit "increment_nonce")[Var Local(strlit "target")]in mapped s ->reached QcZ.creation_body entry call s ->lower<=clock t ->YhoW s bs tx msg fence first owns ->reg s owns ->owns packet bytes ->w2n msg+176<=w2n packet ->Yav s ->Yiv2 ->evaluate(call,s)=(None,t) ->reg t owns/\Yav t.
Proof.
intros call M At Time((arg&LocalKey&Cell) & (key&extra&Target&Gr&Operand) &Cold)R Owned Room Links Children Ev.
rewrite Target in Cell;injection Cell as<-.
destruct(Y8p s t _ _ Ev)as(pc&ls&sh&v&fin&Enter&Execute&Shape& ->).
pose proof Enter as(args&Actual&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock s))in*;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(YgR s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcZ.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(Yiv1 en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide M Execute Ren Cold(or_introl Owned)Room(Ycc s en eq_refl Links) (Children en fin v key extra Visit Execute Time Addr Operand Ren Cold))as(Final&L).
pose proof(YgR fin(set_locals(locals s)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
split;[exact(conj(Yen _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact(Ycc fin(set_locals(locals s)fin)eq_refl L)].
Qed.
End Nonce.
End QclJ.
Module QclK.
Import Qzq.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas QT Qdv QcHE Qb3 Qan Qah QQ Qac Qai QJ QaU Q0o Q08 QclJ Qca6 Q7P QkY Qb4Y QY QG QdZ.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate guestAst.
Theorem payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first en packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len) ->YbW bs tx log bo arr floor ->YbC en log ->wrapper_packet_origin start lower(Yh guestFn_process_create_message)en msg packet ->reached QG.entry_call start(Yh guestFn_process_create_message)en ->w2n msg+176<=w2n packet ->Yiv2 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold.
assert(Sub:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)by(intros b len B;left;exact(Protect b len B)).
split.
2:{ intros u z value Visit Arg R C Ev Links.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(Yl8(Yh guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YRg u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
exact(proj2(YigD u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Path))(Arg key Key)Query Sub Room Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev Links)). }
intros getter z value GAt Arg R ColdG Ev Links.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaP _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
assert(FromPacket:wrapper_packet_origin start lower(Yh guestFn_get_account)getter msg packet).
{ destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun _=>False)getter z value key D U P Nib Sponge Bl Arr Floor FromPacket To Ev ltac:(lia)Room(fun _ E=>False_rect _ E)Sub(fun _ E=>False_rect _ E) (Arg key Key)Query R ColdG)as(After&Final&_).
split;[exact After|split;[exact Final|]].
exact(proj2(YiMe _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide getter z value D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D FromPacket)To Ev ltac:(lia)Room Sub(ex_intro _ key(conj(Arg key Key)Query)) (YiMf _(or_intror(or_introl eq_refl))getter lower bs tx msg fence first wide key(path_mapped _ _ _ _ M To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto) (Arg key Key)Query)R Links)).
Qed.
End QclK.
Module QclL.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQY QfZ Qas QT QU QC1 Qdv QcH6 Qb3w Qmv Qan QaM QQ QcZ Qd7 Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ Qfb Qsv QDM QkY QN QG Qcp QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QaD QcaO QcHP Qas QclJ QclK QdZ Qan Qdv QcG Qb3 Qae QkS Qab QfL.
Theorem creation_prefix_registered input ctxt s0 k lower(entry s call:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbW bs tx log bo arr floor ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YEr entry bs tx log msg fence first owns ->Yav entry ->caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->Yj call=Yj s ->let reg:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in reg entry ->reg call/\Yav call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Protect Bounds Origin Root Room Msg((Storage&Key) &Names&_)Links Path Cut Frame reg Init.
pose proof(path_mapped _ _ _ _ Map Root)as M.
destruct(YhoM entry s msg tx fence M Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qmv.Yxr creation_body entry _ YfG s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qmv.Yxr creation_body entry _ YfG s _ YfG marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3w.YUE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
assert(Packet:owns packet(w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:reg z).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(YhJ entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(Yhp2 entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Protect Mz Rz Key Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
pose proof(Yigg entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Protect Mz Rz Key Data Dom Byte Named Execute(YJH entry z Data Dom Byte Links))as Lt.
destruct(Yiv3 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns marked s(path_mapped _ _ _ _ M AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Packet Room Lt(payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first entry packet stop owns D U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room)Inc)as(Rs&Ls).
exact(conj(YgR s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs) (Ycc s call Frame Ls)).
Qed.
End QclL.
Module QclM.
Import QcD Qe5.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQY Qbt QfZ Qbfw Qas QZ QT QU QC1 Qdv QQp QcH6 Qb3w Qmv Qan Qah QaE QaM QQ QcZ Qd7 QbB Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ QTe QcPz Qagy Qfb Qsv QDM QkY QY QN Qc5 QG Qaz Qcp QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM.
Theorem pinned_creation_prefix stamp input ctxt initial k lower(entry s:S)msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->Ya entry(strlit "msg")msg ->YEr entry bs tx log msg fence first owns ->Yav entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+59<=w2n tx ->w2n YG<=w2n bs ->caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->YcU stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->YcU stamp s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P(site&l&v&Seen&Bound&_&_&_&_&Later)Msg(((Storage&_) &Key) &Names&_&_&Place&_)Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybk(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(YdUo start _(proj1 Map)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Wrapper)Later)as M.
destruct(YhoM entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qmv.Yxr creation_body entry _ YfG s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qmv.Yxr creation_body entry _ YfG s _ YfG marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3w.YUE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(Yho7 entry z bs tx msg fence first owns Data Dom Byte Key)as(key&extra&Field&Gr&Operand).
assert(Target:Yl entry msg 32=Word key)by(unfold Yl in*;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al&Low).
pose proof(Y8h z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:YcU stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(YtI stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:Ybu z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_&item&address&L&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(YJH entry z Data Dom Byte Links)as W.
pose proof(Yu6 z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(W bs tx B T)as(Order&Fields&_).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(Y8p z marked _ _ Execute)as(pc&ls&sh&rv&fin& (args&Actual&Lookup&Tick) &Body&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock z))in*.
destruct(Ym7 z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te&Ke).
pose proof(YiSL stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(YQX en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf&Keep&_).
pose proof(Yca en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in*.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(Y8p m s _ _ Inc)as(b&ll&rt&value&last&Enter&Call&_& ->).
pose proof Enter as(vs&Act&Look&_).
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(Yed _ _ _ _ _ _ _ _ Decl Look)as(w& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as<-.
set(u:=set_locals ll(dec_clock m))in*.
assert(V:reached creation_body entry(Yh guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(Ym7 fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu&Ku).
pose proof(proj1(Yl8 creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)V Names))as J.
apply(pinned_frame stamp last(set_locals(locals m)last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(YiRr stamp X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value D Init(reached_trans _ _ _ _ _ _ Route V)U P Mm Tu Arg(or_intror Ku)J Sponge Call Cut(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
Import Qab Qe5 QsP QAm Qml QbZ QaR Qat Qaz QaE.
Import QiM QLN.
  Theorem creation_prefix_caches input ctxt initial k lower(entry s call:S)msg packet bs pl rows n bo arr tx log buf fence first owns(stop:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->Ya entry(strlit "msg")msg ->YEr entry bs tx log msg fence first owns ->Yav entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+59<=w2n tx ->w2n YG<=w2n bs ->caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->Yj call=Yj s ->Yrb entry bs pl rows n bo arr tx log buf msg fence first ->Y7 call bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->process_cache_exit start entry bs arr tx msg fence first packet ->Yrb call bs pl rows n bo arr tx log buf msg fence first/\ Yow call bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start call bs arr tx msg fence first packet/\ (forall v q,Yay call v q ->Yay entry v q).
Proof.
intros D start U P Origin Name Seed Links BL LX Limit Sponge Path Time E(ws&kb&X&Old)Tables PacketOwned Span(world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb X entry Old)as(stamp&Pin).
pose proof(proj2(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp entry Pin))as AtStart.
destruct(live_cache_unique entry ws(fst stamp)world old AtStart Prior)as(Ew&Ei).
subst world old.
pose proof(pinned_creation_prefix stamp input ctxt initial k lower entry s msg packet bs pl rows n bo arr tx log buf fence first owns ws kb X D U P Origin Name Seed Links BL LX Limit Sponge Path Time Pin)as Moved.
pose proof(pinned_frame stamp s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Moved)as Post.
split;[exists ws,kb,X;exact(proj1(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp call Post))|].
destruct Post as(_&newer&ptr&group& (Placed&Prefix) &Loc&JGap' &_&_&_&Eq&_).
subst newer.
pose proof(YG4 call ws(fst stamp)kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique call v q ws(fst stamp)Z(proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/YnU ws(fst stamp)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj OldWork(conj Placed(conj(proj1 Prefix)(conj Gap(conj _(Yi6 call bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End QclM.
Module QclN.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfZ Qas QZ QT QU QC1 Qdv QQp QcH6 Qb3w Qmv Qan Qah QaE QaM QQ QcZ Qd7 Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ Qfb Qsv QDM QkY QY QN QG Qcp QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QclJ Qae QkS QaD Qas QZ QT QU QU2 Qdv QQp QcHP QcHE QcHO Qb3 Qan Qaa Qah QaE QQ QcHB Qac Qai QbRY QcHr QJ QaU Qab Q7P QcHN QDM QcHH QcG QPC QcHC QkY QkM Qb4Y QcHF QY QaR Qau QG QdZ QaM Qd7 QcZ QJm QcHe QcHs Qby Qzh QTx.
Theorem creation_transfer_origin input ctxt s0 k lower(entry s call:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbW bs tx log bo arr floor ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YEr entry bs tx log msg fence first owns ->Yav entry ->caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->Yj call=Yj s ->let reg:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in reg entry ->forall(after:S)hp child,table_heap_frame call after hp hp ->Yl after child 112=Word msg ->exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\ Y7 after bs tx msg fence first wide/\ Yl after msg 8=Word fence/\Yl after fence 152=Word(n2w 0) /\ Yl after msg 24=Word(n2w 0) /\Yy2 after msg/\ transfer_fields after msg tx fence child wide/\ (forall a,YD msg 176 a ->memory after a=memory entry a) /\ (forall b len a,owns b len ->YD b len a ->w2n log+YP<=w2n a ->w2n a+8<=w2n packet ->memory after a=memory entry a).
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds Origin Root Room Msg((Storage&Key) &Names&Env&Zero&Loc&Sender)Links Path Cut Frame reg Init after hp child HF Link.
destruct Key as(target&previous&TargetCell&Gr&Operand).
destruct(Yhq1 entry bs tx msg fence first owns previous target Gr Operand Sender)as(YM8&sender&TargetTables&TargetQuery&SenderCell&SenderQuery).
set(protected:=fun b len=>owns b len \/YM8 b len).
assert(Protect:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len)by(intros b len H;left;apply Included;exact H).
set(fields:=fun a=>YT5 msg fence a \/YD msg 176 a).
set(seen:=fun a=>fields a \/ (w2n log+YP<=w2n a/\w2n a+8<=w2n packet/\ exists b len,owns b len/\YD b len a)).
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(FieldSpan:forall a,fields a ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[Field|Field];[exact(Yho0 entry msg fence a(proj1 Env)Field)|unfold YD in Field;lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|[Lo[Hi _]]];[pose proof(FieldSpan a W)|];unfold YbW in Bounds;lia).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|[Lo[Hi _]]];[pose proof(FieldSpan a W)|];unfold YbW in Bounds;lia).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros a[Fields|[Lo _]];[pose proof(FieldSpan a Fields)|];unfold YbW in Bounds;lia. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YD b len a).
{ intros a[Fields|(_&_&b&len&R&C)];[|exists b,len;exact(conj(or_introl R)C)].
exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YD;lia]. }
assert(BroadKey:Yho3 entry bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(Yen entry bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Nonce:YhoY entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as InnerPath.
destruct(Yl8(Yh guestFn_process_create_message)entry _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)InnerPath Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YRg u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(Yfr7 u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root InnerPath))(Arg key Key)Query _ Room _ AwaySeen Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as InnerPath.
pose proof(YaP _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key D U P Nib Sponge Bl Arr Floor _(reached_trans _ _ _ _ _ _ Root InnerPath)Ev ltac:(lia)Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier InnerPath))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(YhoM entry s msg tx fence Me Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qmv.Yxr creation_body entry _ YfG s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qmv.Yxr creation_body entry _ YfG s _ YfG marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3w.YUE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:protected packet(w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(YhJ entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me(conj TargetTables(proj2 Init))Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(Yhp2 entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected Protect Mz Rz BroadKey Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
destruct(YhoZ entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen marked s(fun st=>commit_rows st tx fence)ltac:(intros u v E Q;change(commit_rows(Yj v)tx fence);now rewrite E) (path_mapped _ _ _ _ Me AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Packet Room BeforeSeen Nonce Inc)as(Rows&Rs&K).
pose proof(YgR s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs)as Rc.
assert(RowsC:commit_rows call tx fence)by(change(commit_rows(Yj call)tx fence);now rewrite Frame).
pose proof(YRq call after bs tx msg fence first protected hp hp(proj1 Rc)ltac:(apply Protect;left;left;left;right;right;right;right;right;auto)HF RowsC)as RowsA.
destruct HF as[H T A Span BG TG Domain Byte0 Older].
pose proof(proj1 Rc)as(h&os&fs&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Carry:forall a,seen a ->memory after a=memory entry a).
{ intros a W;rewrite Older by(pose proof(Fits _ _ Packet);pose proof(BeforeSeen a W);lia).
rewrite(f_equal(@memory _ _)Frame:memory call=memory s), (K _ W).
destruct(Saved a W)as(b&len&R&Fit);rewrite(Keep b len a R Fit).
now rewrite(f_equal fst Data:memory z=memory entry). }
exists protected;split;[intros b len I;left;exact I|].
split;[exact(YHm call after bs tx msg fence first hp hp protected(proj1 Rc)H T A Span BG TG Domain Byte0 Older)|].
pose proof(proj1 Env)as(_&_&E8&E152).
assert(WordAt:forall i,i+8<=176 ->Yl after msg i=Yl entry msg i).
{ intros i Fit;unfold Yl;apply Carry;left;right;unfold YD.
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(Addr:Yl after msg 32=Word target)by(rewrite WordAt by lia;exact TargetCell).
split;[unfold Yl;rewrite(Carry(msg+n2w 8)%w ltac:(unfold seen,fields,YT5;tauto));exact E8|].
split;[unfold Yl;rewrite(Carry(fence+n2w 152)%w ltac:(unfold seen,fields,YT5;tauto));exact E152|].
split;[rewrite WordAt by lia;exact Zero|].
split;[exact(YKr entry after msg(WordAt 32 ltac:(lia))Loc)|].
split;[|split].
2: { intros a W;apply Carry;left;right;exact W. }
2: { intros b len a R C Lo Hi;apply Carry;right;split;[exact Lo|split;[exact Hi|now exists b,len]]. }
refine(conj RowsA(conj Link(conj _(ex_intro _ target(conj Addr TargetQuery))))).
exists sender;split;[rewrite WordAt by lia;exact SenderCell|exact SenderQuery].
Qed.
End QclN.
Module QclO.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QdO QlO Qau Qat Qa9.
Open Scope N_scope.
Import Qby.
Import QaE.
Definition Yiv4(tx log:word 64)(owns:word 64->N->Prop)(a:word 64):=w2n log+YP<=w2n a/\w2n a+8<=w2n tx/\ exists b len,owns b len/\YD b len a.
End QclO.
Module QclP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QaG Qadk Qam QaO QaK QaQ QaB QJ Qgj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qaw5 Qadl Qadm Qadk Qadn QH4 Qdg QaG Qai Qap Qa4 ProtectedGlobal Qgj QU QaB QG QQ Qac QN QT QJ Qab.
Import Qaw7 QS6.
Lemma Yiv5 {F}(s t:state 64 F)child msg bank err rv:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->w2n(msg+n2w 48)%w<scratchStart ->evaluate(Yzq,s)=(Some(panSem.Return rv),t) ->Yl t msg 48=Word bank.
Proof.
intros M Fr Ev Msg Bank Err Low Run.
set(a:=(msg+n2w 48)%w)in*;change(memory t a=Word bank).
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir"))) (Seq(Store(YfP(strlit "ev")200)(Const(n2w 0)))(Seq YdCr(Seq YdCs YdCv))),s)= (Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl End)as(last&Halt&Restore)end.
destruct(Ybr _ _ _ _ First)as(Lu&Gu),(Ybr _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YbT _ _ _ _ _ _(Ybj s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_&Wu&_).
destruct(YbT _ _ _ _ _ _(YdQ u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_&_&Wy).
pose proof(YI _ _ _ _ First M)as Mu;pose proof(YI _ _ _ _ Second Mu)as My.
destruct(YeF7 y z child a My Fr Ey Low Refill)as(Lz&Ez&Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YeF8 z last child err a(YI _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(Ybl7 YdCv last a(proj1(YI _ _ _ _ Halt(YI _ _ _ _ Refill My))) (fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdCv eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy;[exact Wu|apply(heap_away_child child a Fr Low);lia].
Qed.
  Theorem Yiv6 {F}(start h t:state 64 F)lower child msg rv keys:forallb(fun k=>call_global_check k(preserves_key k 4)Yzq)keys=true ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->Yfnr h h msg -> (forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\ (forall a,w2n a<scratchStart ->memory t a=memory h a).
Proof.
intros Check M B U P At Time Fr Ev Msg Snap Run(bank&Bank&Cell).
destruct(YeFC start h t lower child msg rv keys Check M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
split;[exact Keys|].
intros a Low;destruct(classic(a=(msg+n2w 48)%w))as[->|Away];[|exact(Words a Low Away)].
change(Yl t msg 48=Yl h msg 48);rewrite Cell.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdCp h t _ Run)as(err&Err).
destruct(YdCo h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaG journal_call Yzq h t _ eq_refl End)as(u&Call&Rest).
destruct(YdCy h u(proj1 Mh)Snap Call)as(Frame&Names).
refine(Yiv5 u t child msg bank err rv(YI _ _ _ _ Call Mh)Fr _ _ _ _ Low Rest).
- change(YF(Yj u)child);now rewrite Frame.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
Qed.
End QclP.
Module QclQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QaG Qadk QaQ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qadk QH4 Qdg QaG Qai Qap Qa4 ProtectedGlobal QU QG QQ QN QT QJ Qab.
Import QS6 QclP Qby Qad Qae Qb5 QnT.
Import alignment.
Import ListNotations.
Definition Yiv7:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;journal_key;strlit "journal";strlit "journal_cap";strlit "ws"].
Lemma Yiv8:forallb(fun k=>call_global_check k(preserves_key k 4)Yzq)Yiv7=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yiv9 {F}(start h t:state 64 F)lower child msg rv hp:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->Yfnr h h msg ->Yn h hp ->aligned 3 hp ->w2n hp<=w2n Yy ->table_heap_frame h t hp hp/\ (forall k,List.In k Yiv7 ->FLOOKUP(globals t)k=FLOOKUP(globals h)k).
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Saved Ptr Al Max.
destruct(Yiv6 start h t lower child msg rv Yiv7 Yiv8 M B U P At Time Fr Ev Msg Snap Run Saved)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|exact Keys].
constructor;[exact Ptr|unfold Yn;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;right;left;reflexivity|apply Keys;right;right;left;reflexivity|exact Dom|exact Byte|].
intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End QclQ.
Module QclR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL QZ Qm6 QU QcK Qah QaM QQ QcZ QaH Qd7 Qgk Qac Qai QJ QFo QcG QkS QbKo QkY QbL QfF QY QG Qez Qby Qcp QcSO Qbr4 Qagy Qhr Qag QbB Qxd Qaf.
Open Scope N_scope.
Section Creation.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
Local Abbreviation linked s:=(reg s/\Yav s).
Definition YivA(start:state 64 F):=forall s ls rt child z,caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->reached creation_body entry YfG s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycq ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycq,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->linked call ->forall after last hp,table_heap_frame call after hp hp -> (forall key,List.In key Yr3 ->FLOOKUP(globals after)key=FLOOKUP(globals call)key) ->reached creation_body entry YaA after ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")child ->Ya after(strlit "msg")msg ->opened_child_layout after child ->Ynz after child ->Yl after child 112=panSem.Word msg ->YdH after child msg ->linked after ->reg last ->YiMk after msg fence owns ->linked last.
Definition YivB:= (forall s ls rt child z,caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->reached creation_body entry YfG s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycq ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycq,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->linked call ->reg z ->YiMk call msg fence owns ->linked z).
End Creation.
Theorem YivC input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YivA entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ->YivB entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns.
Proof.
intros D start U P Origin0 Root0 PacketOwned MsgEnd Tail s ls rt frame mid Path At Enter en Name Run Cut((Group&Catalog) &Links)FinalMid Fields.
pose proof(Ybz creation_body entry YfG s(strlit "process_message") [Var Local(strlit "msg")]Ycq ls rt At ltac:(split;reflexivity)Enter)as VisitCall.
pose proof(reached_trans _ _ _ _ _ _ Root0 VisitCall)as Root.
assert(Origin:wrapper_packet_origin start lower Ycq en msg packet).
{ destruct Origin0 as(o&l&r&A&B&C&T&L&H&V).
exists o,l,r;exact(conj A(conj B(conj C(conj T(conj L(conj H(reached_trans _ _ _ _ _ _ V VisitCall))))))). }
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&_&_&_&_&_&_&_&Fits).
destruct(Ycd _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yh4M input ctxt s0 k lower en mid frame msg hp D U' P' Root Name ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower YaA after msg packet).
{ destruct Origin as(originSite&originLs&ret&R&E&V&T&Local&Heap&To).
exists originSite,originLs,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(After:YbK after bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YhJ en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
assert(Storage:forall key,List.In key Yr3 ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try(apply Keys;cbn;tauto).
destruct Origin as(o&l&v&Seen&Bound&_&_&_&_&Next).
assert(Wrapper:reached QG.entry_call start Ybk(set_locals l(dec_clock o))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(YdUo start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(reached_trans _ _ _ _ _ _ From Next)as Here.
exact(eq_trans(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ st _ after C(proj2 ws_pointer_after_init) (reached_trans _ _ _ _ _ _ Here Visit))) (eq_sym(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ st _ en C(proj2 ws_pointer_after_init)Here)))). }
destruct(Tail s ls rt frame mid Path At Enter Name Run Cut(conj(conj Group Catalog)Links)after last hp Frame Storage(reached_trans _ _ _ _ _ _ VisitCall Visit)OriginAfter(reached_trans _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link(Handles(Yfnl en bs tx msg fence first owns Group)) (conj After(YtH en after bs tx msg fence first owns hp hp Group Frame Links)) (YgR mid last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)FinalMid) (YiMn en after msg fence owns hp Fields ltac:(lia)Frame))as(Final&L).
exact(conj(YgR last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Final)(Ycc last mid Exit L)).
Qed.
End QclR.
Module QclS.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaD QfL Qas QZ QT QcS Qdv QbGA QbBk QcHT QcK Qb3 Qil Qan Qaa Qap QcHg QcHi QiK Qam Qbk QaG Qah QaE QbP QaV QQ Qf2 Qrr Qac Qai Qbr Qek QbO QdF QdI Q44 Qaf Qaq QJ QcHd Qab QFo Qcb4 Qcb5 Q7P QcG QkS QbBH QkY QcHe QcHf Q0S QY QN Qau QG Qae Qby Qip Qak QbBG QdZ Qcp.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Opaque Yi evaluate guestAst.
Local Example emitter_decl:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:YeU(strlit "move_ether")=true/\YeU(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import HostMemory.
Import QaR.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YivD(Inv:T->Prop) (s:T)lower bs tx msg fence first owns:= (forall p,reached startup s prologue p ->Yj p=Yj s ->lower<=clock(snd(evaluate(prologue,p))) ->forall site args x body ls rt r z,YJ site(strlit "move_ether")args ->reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Y7 z bs tx msg fence first owns ->Inv z) /\ (forall x ls z h top value,let en:=set_locals ls(dec_clock x)in mapped en ->evaluate(emitter,en)=(Some(panSem.Return value),z) ->table_heap_frame en z h top ->Inv x ->Inv z).
Theorem YivE input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)s child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) -> (exists dst,Yl s msg 32=Word dst/\Ycg 20 owns dst) ->YF s child ->YH child ->Yl s child 112=Word msg -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbW bs tx log bo arr floor -> (forall en,reached startup s move en ->YbC en log) -> (exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\Yhy s child(rec+n2w 103)%w) ->commit_rows s tx fence -> (exists from,Yl s msg 16=Word from/\Ycg 20 owns from) ->forall Inv,YivD Inv s lower bs tx msg fence first owns ->Yihd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns Inv s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered(dst&Target&QD)Active Fr Link Away Geo Journal(rec&Cur&Low&Gap&FreshS)RowsStart(from&FromS&QF)Inv(MoveInv&EmitInv)p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg Links Final IXold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:YF p child)by(change(YF(Yj p)child);now rewrite Frame).
assert(LinkP:Yl p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yl z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Ycr p child 112 Mp Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ybc(strlit "ev")112)(Seq Ywq Yly):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p(Seq Ywq Yly)(YFh p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(Y0w p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p Ywq(YFh p msg))by(eapply reached_child;[exact Both|constructor]).
assert(From:Yl p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>Yl z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->YeK(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal(@globals _ _)Frame:globals p=globals s).
destruct(Yhpe start s(proj1 M)Root)as(caller&Same&Path).
assert(Ordered:YbqY(globals s)).
{ change(YbqY(globals(Yj s)));rewrite Same;destruct Path as[R|Ch].
- exact(Ydyb start caller(proj1 M)R).
- exact(ProofBatch0119.QcHi.Yhpk start caller(proj1 M)Ch). }
destruct Ordered as(ptr&Name&fp&sp&Fp&Sp&RangeO);rewrite Cur in Name;injection Name as<-.
rewrite Yq in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,YJ site(strlit "move_ether")args ->reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->lower<=clock z ->YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ (forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\(Yav x ->Yav z)).
{ clear IXold Final Links;clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(YN _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(Yj p)tx fence);now rewrite Frame).
assert(Dst:Yl p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>Yl z msg 32)Frame)Target)).
destruct(Yhpa p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> &Sender&Recipient).
destruct(YcD x z _ _ _ _ _ r Cx(proj1 transfer_quiet)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o&ls0&rt0&V&E&Ex&Cl&N&Hp&Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof(proj1 RegP)as(h&old&fresh&warm&Ptr&Al&Max&_).
pose proof(Ydb4 p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YhJ p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp RegP(Sub _ _(or_intror(conj eq_refl eq_refl)))Room F _ _);now rewrite G. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold YbE;right;right;right;right;right;auto).
pose proof(YRq p en bs tx msg fence first owns h h(proj1 RegP)Protect F Rows)as RowsEn.
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
destruct(Yhpc input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch high en z value from dst D U P Nib Sponge Bl Arr Floor O(reached_trans _ _ _ _ _ _ Root Nested)Room Range Sub Covered Sender Recipient QF QD Away J Geo ltac:(unfold high;intros;lia) (fun u v val key Read Ou Addr Operand Ru Body Time a Later=>YhpB input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp(reached_trans _ _ _ _ _ _ At Read)(Order a Later)ltac:(unfold high in Later;lia)Body Time Room Sub Addr Operand Ru)RowsEn Full Run Cut)as(Rz& (_&Hi) &Wa).
split;[exact Rz|split;[exact Hi|]].
intro Prev;exact(Yihb input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z value from dst D U P Nib Sponge Bl Arr Floor O(reached_trans _ _ _ _ _ _ Root Nested)Room Sub Sender Recipient QF QD J Geo RowsEn Full Run Cut(Ycc x en eq_refl Prev)). }
pose proof(reached_trans _ _ _ _ _ _ Pre Visit)as Caller;pose proof(Ybz _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(YN _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(YgR x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold YfaH in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;split.
+exact(proj2(proj2(Move site args x body ls rt r z Here Caller Enter Run Flow Cut))Links).
+exact(MoveInv p To Frame CutP site args x body ls rt r z Here Caller Enter Run Flow(proj1 Final)).
- apply bool_decide_spec in Emit;subst f.
destruct(YcD x z _ _ _ _ _ r Cx(proj2 transfer_quiet)Enter Run Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:Yhy p child floorA)by(change(Yhy(Yj p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->YJ q(strlit "emit_transfer_log")actual ->Yhy u child floorA).
{ intros q u actual Path H;apply(YuF p u child floorA Fr Fresh);intros w Later.
refine(YZn input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(reached_trans _ _ _ _ _ _ Rp At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
assert(Sys:YiN en(strlit "vm_system_address")).
{ apply(Yse _ _ _ _ _ Hit);change(YiN s0(strlit "vm_system_address")).
exact(Y5x _ guestAst _ s0 false ltac:(discriminate)D ProofBatch0082.QbBk.system_word). }
pose proof(YfEM input ctxt s0 k p en child floorA D(proj1 M)Rp At Ap Fr(AtEmitter site x args Caller Here)Low)as Layout.
pose proof(proj1 Re)as(h&os&fs&warm&Ptr&Al&Max&_).
pose proof(YfAy en z h value Me Sys Ptr Max Layout Run)as Words.
destruct(YfAw en z emitter h value(or_introl eq_refl)Me Ptr Al Max Run Words)as(top&HF&Names&Ix).
split;[|exact(EmitInv x ls z h top value Me Run HF IXold)].
exact(YtH en z bs tx msg fence first owns h top(proj1 Re)HF(Ycc x en eq_refl Links)).
Qed.
End QclS.
Module QclT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas QZ QT Qdv QcHk Qb3 Qil Qan Qaa Qah QaE QQ Qac Qai QJ QcSO Q7P QbGD QcG QQa QkY QN Qau QG QdZ QclS Qcb5 Qcp QdX Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YivF(msg te a:word 64):=YiMj msg te a \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Definition YivG(child a:word 64):=YfaN child a \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w.
Lemma YivH {F}(s:state 64 F)msg te owns a:YiMk s msg te owns ->YivF msg te a ->w2n te<=w2n a/\w2n a+8<=w2n msg+176.
Proof.
intros Seed[W|R];[exact(YiMm s msg te owns a Seed W)|].
destruct(proj1(proj1 Seed))as(Cap&Gap&_).
change(w2n msg+176<=2952790016)in Cap.
destruct R as[->| ->];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YivI child rec a:YH child ->w2n rec+104<=w2n child ->YivG child a ->Yfq child rec a/\w2n child<=w2n a.
Proof.
intros Fr Gap[W|R];[exact(YfaO child rec a Fr Gap W)|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
assert(O:forall j,j=168 \/j=176 ->Yfq child rec(child+n2w j)%w/\w2n child<=w2n(child+n2w j)%w).
{ intros j J;split;[split|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i In Eq;apply(f_equal w2n)in Eq;cbn[List.In]in In;repeat destruct In as[<-|In];try contradiction;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct R as[->| ->];apply O;auto.
Qed.
Theorem YivJ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let startup:=Yh guestFn_frame_start in let reg:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YiMk s msg fence owns ->Yfnh s child ->Yl s child 112=Word msg ->YbW bs tx log bo arr floor -> (forall en,reached startup s(Yh guestFn_move_ether)en ->YbC en log) -> (exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\Yhy s child(rec+n2w 103)%w) ->commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->Yav s ->forall Inv,Yihc Inv ->Inv s ->YivD Inv s lower bs tx msg fence first owns ->reg t/\Yav t/\Inv t/\ (forall a,YivF msg fence a \/YivG child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields(Active&Fr&Empty&rec&Cur&Low&Gap)Link Geo Journal Logs Ready Run Cut R Links Inv Frames Initial Effects.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&Bt&Tf&Fm&Mf&_).
set(watch:=YivF msg fence).
assert(Watch104:watch(msg+n2w 104)%w)by(left;left;right;right;reflexivity).
assert(Range:forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet)by(intros a A0;pose proof(YivH s msg fence owns a Fields A0);lia).
assert(Cover:forall a,watch a ->exists b len,owns b len/\YD b len a).
{ intros a A0;pose proof(YivH s msg fence owns a Fields A0);exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|unfold YD;lia]. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros a A0;pose proof(YivH s msg fence owns a Fields A0);destruct Geo as(_&Hgeo&B&A&_);lia. }
destruct Fields as((_&Code) &_&Target&_&sender&Sender&Query&_).
pose proof(Yhpn input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch s child D U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Cover Target Active Fr Link Away Geo Journal Logs Ready(ex_intro _ sender(ex_intro _ owns(conj Sender(conj Query(proj1 R))))))as Actions.
pose proof(YivE input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch s child D U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Cover Target Active Fr Link Away Geo Journal Logs Ready(ex_intro _ sender(conj Sender Query)))as Transfers.
set(both:=fun a=>watch a \/YivG child a).
assert(WithStack:YfaQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns both s lower).
{ intros en V Same T0 R0 q f args x b ls sh o z Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Same T0 R0 q f args x b ls sh o z Pick H Hq E Run0 Flow Time0 Rx)as((Rt&Keep) &Live).
split;[|exact Live];split;[exact Rt|].
intros a[W|Field];apply Keep;[left;exact W|right;exact(proj2(YivI child rec a Fr Gap Field))]. }
refine(Yihe bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns Inv s t child rec ret lower both(or_introl Watch104)_(path_mapped _ _ _ _ M Root) (Sub _ _(or_intror(conj eq_refl eq_refl)))Room Active Fr Empty Cur Low Gap Code Link WithStack Frames Initial(Transfers Inv Effects)Run Cut R Links).
intros a[W|H];[left;exact(proj2(Range a W))|right;exact(proj1(YivI child rec a Fr Gap H))].
Qed.
Theorem YivK input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let startup:=Yh guestFn_frame_start in let reg:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YiMk s msg fence owns ->Yfnh s child ->Yl s child 112=Word msg ->YbW bs tx log bo arr floor -> (forall en,reached startup s(Yh guestFn_move_ether)en ->YbC en log) -> (exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\Yhy s child(rec+n2w 103)%w) ->commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->Yav s ->reg t/\Yav t/\ (forall a,YivF msg fence a \/YivG child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields Geometry Link Geo Journal Logs Ready Run Cut R Links.
destruct(YivJ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields Geometry Link Geo Journal Logs Ready Run Cut R Links(fun _=>True)ltac:(split;intros;exact Logic.I)Logic.I ltac:(split;intros;exact Logic.I))as(Post&End&_&Keep).
exact(conj Post(conj End Keep)).
Qed.
End QclT.
Module QclU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qil Qap QZ QT.
Import Qaa QiK QbRb QQa.
Open Scope N_scope.
Definition YivL(fr rec a:word 64):=w2n rec+104<=w2n a/\Yg7E fr a.
Lemma YivM {F}(s t:state 64 F)fr rec msg:YH fr ->w2n rec+104<=w2n fr ->Yhy s fr(rec+n2w 103)%w ->Yl s fr 112=Word msg -> (forall a,YivL fr rec a ->memory t a=memory s a) ->Yhy t fr(rec+n2w 103)%w/\Yl t fr 112=Word msg.
Proof.
intros Record Gap Logs Link Keep.
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_&Top&_);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
split.
- apply(YdyT s t fr _ Record Logs).
intros a A Loc;apply Keep;split.
+rewrite Yq in A by lia;lia.
+intros i I E;subst a;destruct Loc as[L|E].
*destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in L by lia;lia.
*apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
- unfold Yl;rewrite Keep;[exact Link|].
split;[rewrite Yq by lia;lia|exact(Y1L fr Record)].
Qed.
Lemma YivN {F}(s t:state 64 F)fr rec:YH fr ->w2n rec+104<=w2n fr ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yfni s t ->forall a,YivL fr rec a ->memory t a=memory s a.
Proof.
intros Record Gap Cur(_&Keep)a(High&_).
apply(Keep rec Cur);intro E;subst a;rewrite Yq in High by(pose proof(w2n_lt fr);lia);lia.
Qed.
End QclU.
Module QclV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb2 Qap QclT QclU Qbv QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YivO {F}(after head:state 64 F)child rec msg te:YH child ->w2n rec+104<=w2n child ->Ybi after child msg -> (forall a,YivF msg te a ->memory head a=memory after a) -> (forall a,YivG child a ->YivL child rec a ->memory head a=memory after a) ->Ybi head child msg.
Proof.
intros Fr Gap(A&B)Low High.
assert(Field:forall i,i=168 \/i=176 ->memory head(child+n2w i)%w=memory after(child+n2w i)%w).
{ intros i I.
assert(Slot:YivG child(child+n2w i)%w)by(right;destruct I as[->| ->];auto).
apply High;[exact Slot|].
destruct(YivI child rec _ Fr Gap Slot)as((Outside&_) &Bound).
split;[lia|intros j J;apply Outside;cbn[List.In]in J|-*;tauto]. }
unfold Ybi,load_table in*.
rewrite(Field 168(or_introl eq_refl)),(Field 176(or_intror eq_refl)), (Low _(or_intror(or_introl eq_refl))),(Low _(or_intror(or_intror eq_refl)));auto.
Qed.
End QclV.
Module QclW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb2 QZ QU Qco Qaa Qah QQ Q59 Qof Qai Qaf QJ Qbv QBz QbW QgE QfF QN QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import SourceSemantics Parameters.
Import extra.
Local Opaque guestAst Yi evaluate.
Theorem YivP input ctxt s0 k lower after child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start YaA after ->lower<=clock after ->Ya after(strlit "child")child ->Ya after(strlit "msg")msg ->w2n msg+176<=scratchStart -> (forall i,i=152 \/i=160 ->exists tab,Yl after msg i=panSem.Word tab/\w2n tab+88<=scratchStart) ->Ybi after child msg.
Proof.
intros D start U P At Time Child Msg Sized Tabs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YkM _ _ _ _ _(proj2(proj2 preparation_origins)) (proj1 M)At eq_refl)as(x&Open&Call).
pose proof(YN _ _(proj1 M)_ _ Open)as Cx.
change(child_run root_open x YQY after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Ybqp L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>set(entry:=en)in*;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs&Args&Lookup&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Ybqp Lookup)as ->.
unfold Ya in Child,Msg;cbn[set_var set_locals locals]in Child,Msg.
rewrite FLOOKUP_UPDATE in Child,Msg;injection Child as ->.
change(Ya x(strlit "msg")msg)in Msg.
lazymatch type of Body with evaluate(_,_)=(Some(panSem.Return _),?z)=>rename z into mid end.
change(lower<=clock mid)in Time.
change(Ybi mid child msg).
destruct(YRZ input ctxt s0 k x _ _ mid child lower D U P Open Enter Body Time msg Msg Sized)as(_&Heap).
assert(Bound:forall i,i=152 \/i=160 ->w2n(load_table(memory x)msg i)+32<=scratchStart).
{ clear -Sized Tabs Heap;intros i I;destruct(Tabs i I)as(q&Slot&Fit).
change(Yl mid msg i=panSem.Word q)in Slot.
unfold Yl in Slot;rewrite Heap in Slot.
- unfold load_table;rewrite Slot;change(w2n q+32<=scratchStart);lia.
- rewrite Yq by(assert(scratchStart<dimword 64)by reflexivity;lia);lia. }
destruct(YdDd input ctxt s0 k x _ _ mid child lower D U P Open Enter Body Time msg _ Sized Msg(Ybx x msg 152)Bound)as((tab&_&A&B) &K&_).
rewrite !Ybx in A,B;split;[injection A as A;injection B as B;exact(eq_trans A(eq_sym B))|exact K].
Qed.
End QclW.
Module QclX.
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
Import QeO QaD QaB Qb9k QbNl Qbcd Qbce Qc7 Qas QZ QT QU Qrz Qan Qah QS3 QQ QbF QtJ Qnz Qac Qai QJ Qab Qnu QY QaJ QaR QQ6 QN Qau Qat QG QLj QaT QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation S:=(state 64 F).
Local Abbreviation TK:=(fun x:S=>Yfp x tx 8 20).
Local Abbreviation BK:=(fun x:S=>Yfp x bs 72 20).
Variables(root:prog 64)(start:S).
Hypothesis Map:mapped start.
Variable P:S->Prop.
Hypothesis Frame:forall x y,RM x ->Yj y=Yj x ->P x ->P y.
Hypothesis Tx:forall x y key,RM x ->RM y ->mapped x ->TK x key ->Ya x(strlit "addr")key ->evaluate(Yep 8 "addr",x)=(None,y) ->P x ->P y.
Hypothesis Block:forall x y key v,RM x ->RM y ->mapped x ->BK x key ->Ya x(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),y) ->P x ->P y.
Hypothesis Witness:forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->P x ->RM y/\P y.
Theorem YivQ(s t:S)key ret:reached root start(Yh guestFn_get_pre_state_account_optional)s ->RM s ->TK s key ->BK s key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->P s ->RM t/\P t.
Proof.
intros Visit Tables Phase B Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj2 installed_account_marks)in Run.
set(tail:=Yoe(Yh guestFn_get_pre_state_account_optional)).
destruct(YaG(Yep 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YgZ8 bs pl rows n bo arr tx log builder msg fence first P Tx s u key Tables Ms Phase B Addr Mark I)as(Ru&Ku&Bu&Iu).
assert(AtTail:reached root start tail u).
{ rewrite(proj2 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
exact(YgZ9 bs pl rows n bo arr tx log builder msg fence first root start Map P Frame Block Witness u t key ret AtTail Ru Bu(YFZ s u key Addr Mark)Tail Iu).
Qed.
End Account.
Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>Y7 x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Variable P:S->Prop.
Hypothesis Carry:forall(x y:S), (forall b len a,O b len ->YD b len a ->memory y a=memory x a) ->P x ->P y.
Theorem YivR root(start s t:S)key ret:mapped start ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->RM s ->Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) -> (forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x/\P x ->RM y/\Own y/\P y) ->Own s/\P s ->RM t/\Own t/\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(YivQ bs pl rows n bo arr tx log builder msg fence first root start Map(fun x=>Own x/\P x)_ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E(O0&I0);split;[exact(Ywg x y bs tx msg fence first O E O0)|].
exact(Carry x y(fun b len a _ _=>f_equal(fun st:S=>memory st a)E)I0).
- intros x y addr(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(Ymj x y 8 "addr" tx(Yo row)addr(proj1 M)Ts Slot A Mark)as(en&fin&rv&T&Arg&V&Entry&Body&Exit).
refine(YgZA bs tx msg fence first O BsR TxR MsgR P Carry x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(Yl(Yj en)tx 8=Word(Yo row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(Yp7 x y bs(Yo row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(YgZA bs tx msg fence first O BsR TxR MsgR P Carry x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yl(Yj en)bs 72=Word(Yo row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
Theorem YivS {F} base root(start s t s0:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->YIM root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
refine(YivR bs pl rows n bo arr tx log builder msg fence first owns BsR TxR MsgR(frozen owns base s0) (frozen_owned owns base s0)root start s t key ret Map Visit Tables Phase Block Addr Run _(conj TablesO Fz)).
intros x y v Hit Rx Read Own;exact(Witness x y v Hit(conj Rx Own)Read).
Qed.
Theorem YivT input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_pre_state_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YfwH bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=YfwH bs pl rows n bo arr tx log builder msg fence first).
pose proof(@YfwI HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(YivQ bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_pre_state_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(YfwJ bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(YfwJ bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Be&_).
refine(YfwK bs pl rows n bo arr tx log builder msg fence first x y R T Dom Be _ _).
+intro a;exact(Y51 x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)(Build_record_table 8 20 24 32)"addr" addr R(or_introl eq_refl)Mx A Mark tx 72 a(or_introl(or_intror(conj eq_refl eq_refl)))).
+intros hp;exact(Yf3p x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)hp(Build_record_table 8 20 24 32)"addr" addr R(or_introl eq_refl)Mx A Mark(or_introl eq_refl)).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(YfwN bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YfwL bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YWi input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End QclX.
Module QclY.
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
Import QaD QbNb Qhr Qml QcD Qju Qhe Qb9V QyT Qb9Z Qc7 QZ QT Qag Qa4 QU Qb9a QDW Qve Qwr Qan Qvo Qah QaE QS3 Qd4 QnT QQ QbF Qc1 QtJ Q2b Qac Qai Qp9 Qij Qaf QJ QbR QclX QaS Qcw Qnu QY QSv QaJ QaR QQ6 QN Qau QG Qae QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YivU {F}(s t:state 64 F)low ret:code s=Yi ->YaJ low(globals s) ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Init Run;refine(Yie _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.
Theorem YivV input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_pre_state_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yv0 s bs pl rows n bo arr tx log builder msg fence first L ->Yak t bs pl rows n bo arr tx log builder msg fence first/\ Yv0 t bs pl rows n bo arr tx log builder msg fence first L/\ frozen(YIv(YS bs pl rows n bo arr tx log builder fence first)L)bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(Yf2i s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YIv(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YIM(Yh guestFn_get_pre_state_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf4c en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(YivS bs(Yh guestFn_get_pre_state_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(Post&Own&Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&_&Lim&_).
destruct(YivU s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(stop&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf2j s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf33 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YD in Cell;lia.
Qed.
Lemma YivW {F}(s t:state 64 F)r:panSem.code s=Yi ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbU _ _(@Yoh F key) (Yh guestFn_get_pre_state_account_optional)ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Theorem YivX input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_pre_state_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yn s hp ->Yf30 s t tx hp ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
destruct(YivV input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop&old' &fresh' &warm' &New) &Et&Keep).
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Ydo s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_&_&Lim&BT&_&_&_&_&Bs&Ts&_).
pose proof New as(Pt&_&_&_&_&_&_&_&Bs' &Ts' &_).
destruct(YivU s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&Ptr&Grow&_).
pose proof(Ydo t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf31 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YivW s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold YD in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold YD in Cell;lia|].
exists log,YP;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf33 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YD in Cell;lia.
Qed.
Theorem YivY input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_pre_state_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YivT input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_&_&_&_&Keep).
destruct RM as(hp&_&_&_&H&_).
exact(YivX input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H(Keep hp H)).
Qed.
Theorem YivZ input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF) ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_pre_state_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya1 start ws ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm s ws bs ->Ycm t ws bs/\YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=YnU ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l&r&Min&tab&_&_&_&_&Slot&Below&_).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold QZ.Yl in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qah.YQ guestAst _ initial D)).
assert(W:YIM(Yh guestFn_get_pre_state_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Origin after_block_read en(QY.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf4c en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfvi ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
assert(Done:Yak t bs pl rows n bo arr tx log builder msg fence first/\ Y7 t bs tx msg fence first O/\frozen O ws s t).
{ exact(YivS ws(Yh guestFn_get_pre_state_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run). }
destruct Done as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold YD;change(w2n(n2w 88:word 64))with 88;lia. }
refine(YRo t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YivU s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yn in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yjd s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_pre_state_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YuG s hp item Ready b len Seg);lia.
Qed.
End QclY.
Module QclZ.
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
Import Qbt QaB Q26 QyT QVT QbkO QFa QT QU Qbjg Qaw Qan Qvo QaE Qd4 QQ QbF Qc1 Qda Qac Qai QbC QJ QbR Qab QclY Qfv Qic Qnu QY QN Qu2 QG.
Open Scope N_scope.
Import ListNotations.
Local Example pre_decl_k:FLOOKUP Yi(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_pre_state_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma get_pre_state_account_shape:Yh guestFn_get_pre_state_account=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[loc "addr"] (Seq(If YrW Yg7 panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If YrW Yg7 panLang.Skip).
Theorem Yiva input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=fun x=>YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first/\YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF) ->mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_pre_state_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->Ya1 start ws ->Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Phase Block Addr Run Time.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yj b=Yj a ->G a ->G b).
{ intros a b E(Pl&Rows);exact(conj(YoN a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl) (Yc2 a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(Yh guestFn_get_pre_state_account)s(Yh guestFn_get_pre_state_account_optional)en ->Yj en=Yj s -> (forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yh guestFn_get_pre_state_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(YoZ s en tx 8 20 key E Phase)as Tx.
pose proof(YoZ s en bs 72 20 key E Block)as Bs.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place&Cache) &Rows).
split.
- exact(YivZ input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Origin Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P Get ltac:(lia)Work Sponge key Tx Bs(Ad _ Addr)Cache Place).
- exact(YivY input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout D(QY.reached_trans _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows). }
pose proof(reached_root(Yh guestFn_get_pre_state_account)s)as Visit.
rewrite get_pre_state_account_shape in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yed _ _ _ _ _ _ _ _ pre_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaG empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_pre_state_account)s Yg7 b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YrW Yg7 panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as((Place&Cache) &Rows).
pose proof Rows as(_& (_&_&_&_&_& (hp&os&fs&warm&H&A&Hi&BT&TF&FM&MF&FH&_) &_) &_).
pose proof(QY.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Ygqb start b u hp Map(Yaa _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
split.
{ destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
split.
- refine(Yhg b u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros;apply Keep;lia.
- exact(Ygrb b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Cache H Pt Al Span(YgZi b u(path_mapped _ _ _ _ Map Site)Empty)Dom By Keep). }
exact(YxN b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Rows Alloc(fun k I=>YgZi b u(path_mapped _ _ _ _ Map Site)Empty k ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.
End QclZ.
Module Qcla.
Import QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import Qhr QfZ Qas QT Qag QU Qan Qah Qa6 QaE QnM Qd4 QQ Qc1 QbB Qai Qaf QJ QbR QTe QclZ Qagy QkY QY QkH QaR QN QG Qaz Qcp Qjp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QsP QAm Qml QbZ QaR Qat Qaz QaE.
Import QVT QLN.
Import Qe5 QcD.
Theorem creation_pre_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first key packet(stop:word 64)owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower(Yh guestFn_get_pre_state_account)s msg packet ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->Yav s ->Yci s bs tx msg fence first key ->Ya s(strlit "addr")key ->Y7 t bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->Yrb s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet/\ Yrb t bs pl rows n bo arr tx log buf msg fence first/\ (forall w q,Yay t w q ->Yay s w q).
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Before After Sponge KeyGap Links Key Name Tables PacketOwned Span(ws&kb&X&_&item&address&L&Place&Loc&JGap' &Empty&Rows&Sep) (world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(live_cache_unique s ws item world old(proj1(proj2 Place))Prior)as(Ew&Ei).
subst world old.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybk(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(YdUo start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(YN _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yev st p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF).
{ intros p u Route.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3s input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y7S input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof(Yu6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links KeyGap)as Ix.
destruct(YlJ s bs tx msg fence first key Key(proj2(proj2 Ix)))as(Tx&Bl).
destruct(Yiva input ctxt s0 k lower Yev st s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)L key ret ws item kb D Origin M Init Path U P(conj Place Rows)Before After Sponge Work Tx Bl Name Run Time)as(PlaceT&RowsT).
assert(Bag:Yrb t bs pl rows n bo arr tx log buf msg fence first).
{ exists ws,kb,(fun _ _=>False);split.
- exact(YeA t bs tx msg fence first _ owns Tables(fun _ _ bad=>False_rect _ bad)).
- exists item,address,L;refine(conj PlaceT(conj Loc(conj JGap'(conj _(conj RowsT _))))).
+intros b len Bad;contradiction.
+intros q I b len c width[Bad|Zone]Seg;[contradiction|exact(Sep q I b len c width(or_intror Zone)Seg)]. }
destruct PlaceT as(Placed&Prefix).
pose proof(YG4 t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,item;exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ split;[exact Bag|];intros w q Q.
destruct(live_cache_unique t w q ws item Q(proj1 Prefix))as(-> & ->);exact Prior. }
exists ws,item,(fun b len=>owns b len \/YnU ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj OldWork(conj Placed(conj(proj1 Prefix)(conj Gap(conj _(Yi6 t bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End Qcla.
Module Qclb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxd QZ QT Qa4 QU QcHo QcHn Qap QaG QaE QaL QQ Qac Ql4 Qig Qij QJ Qab Qfb QoQ QN Qae QWG.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import extra.
Local Opaque evaluate Yi.
Import HostMemory.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example after_read_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Y4S)Yr3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yivb raised(s t:T)child ret bs pl rows n bo arr tx log buf msg fence first ws kb X:YH child ->mapped s ->YF s child ->evaluate(Y4S,s)=(YdZ raised ret,t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Fr M Ev Run Before After Old.
pose proof Old as((hp&os&fs&warm&H&A&Max&_) &_).
set(Q:=fun x:T=>Yn x hp/\memaddrs x=memaddrs s/\be x=be s/\ forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(Yhpv Q child Fr _ _ _ raised s t ret M(conj _ Ev)Run).
- intros x y _ E D B(P&Dom&Byte&K).
unfold Q,Yn;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte K))).
- intros x(P&_);exists hp;auto.
- intros x y h _[P S0 Al Span Bs Ts D B L]_ _ _(P' &Dom&Byte&K).
unfold Yn in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)_))).
intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(fun a _=>eq_refl)))). }
destruct End as(P&D&B&L).
refine(YiSM s t hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H P A(conj(N.le_refl _)Max)D B _ Before After(fun a _=>L a)Old).
intros k I;exact(YbU k _(YbM k 5)Y4S(proj1(forallb_forall _ _)after_read_keys k I)s t _(proj1 M)Run).
Qed.
Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(YHB(strlit "ev")))(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
  Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->Yj v=Yj u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->YF u child ->evaluate(Y4S,u)=(YdZ raised rv,v) ->P v.
Theorem Yivc raised(s t:T)msg key ret:mapped s ->YF s child ->Yan s child 112 msg ->Yl s msg 24=Word(n2w 0) ->Yl s msg 32=Word key ->evaluate(YaN,s)=(YdZ raised ret,t) ->P s -> (forall en fin v,reached YaN s(Yh guestFn_get_pre_state_account)en ->Ya en(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(Yhps raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)as(arm&end1&To&Name&Fa&Fend&Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yl arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yl x msg 32)Fa)Key)).
destruct(Yhpt raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)as(en&fin&v&post&last&At&Addr&EnFrame&Ex&Post&Pf&Tail&Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YI _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YI _ _ _ _ Tail Mp)as Ml.
assert(Active:YF post child).
{ unfold YF in*.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbU _ _(@Yoh HostMemory.HostMemory _)_ pre_keeps_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
End Qclb.
Module QAD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QJ QY Qr5 Qcd QgG Qbd QaW QbB QaH QfF QkY QcK Qae Qas QcG Qc1 QSq QyJ QdZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QJ QY Qr5 Qcd QgG Qbd QaW QbB QaH QfF QkY QcK Qae Qas QcG.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QgG Qas QT QU QcHR QcHE QcHT Qap QcHS QaW Qbd Qc1 QbB QSq QyJ QJ Q9K QcG QkY QY QN QG QdZ.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Parameters.
Import QkY Qzq QG QJ QY Qab QU QbB Qa5.
  Definition wrapper_packet_origin {F}(start:state 64 F)(lower:N)p(en:state 64 F)msg packet:=exists site ls(ret:state 64 F),let entry:=set_locals ls(dec_clock site)in reached QG.entry_call start YcT site/\ QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybk ls One/\ (ret=ret/\ lower<=clock site/\ Ya entry(strlit "msg")msg/\Yn entry packet/\reached Ybk entry p en).
Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower root after msg packet ->reached root after p en ->Ybe start pl ->exists nib,FLOOKUP(globals en)YaF=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybk(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc7 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))as Later.
destruct(YGE input ctxt s0 k out p en D R Later)as(bs&nib&B&N&Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(YiY input ctxt s0 k out en p D R Later)in N;exact N].
Qed.
Lemma wrapper_path_key input ctxt s0 k lower root after msg packet p en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower root after msg packet ->reached root after p en ->installed_key_address en.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybk(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc7 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exact(Yo3 input ctxt s0 k out p en D R(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))).
Qed.
Lemma wrapper_under_output input ctxt s0 k lower root after msg packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower root after msg packet ->Yg0 start root after.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybk(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc7 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R(reached_trans _ _ _ _ _ _ Sub Path)).
Qed.
End QAD.
Module Qclc.
  Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qau Qas QaD Qb3 QAD.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qai QdZ Qan QhW Qh9 QY QU QAD.
Import panProps.
Import Qb48 Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QbO QGI Qb4Z Qek QxM Qby.
Import panLang.
Import Qf5 Q2H Qb4B Qdx Qb4Y Q7P Q2G Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHe QcHE Q7P QbM2 QcHF.
Local Abbreviation getter:=(Yh guestFn_get_account).
Theorem transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en key world:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start world ->w2n YG<=w2n world ->w2n world<=w2n bs ->w2n world<=w2n arr+128 ->w2n world<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en -> (forall a,watch a ->w2n world<=w2n a) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch getter.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Yepw getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet sub x world D Origin At Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(Range a W);destruct(Covered a W)as(b&len&O& [_ BoundA]);pose proof(Fits b len O).
destruct Kind as[->| ->].
+apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem transfer_read_frame(body:prog 64)world input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YYH body ->Yfm YmL(phrase_tree_check YWC Yepb 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start world ->w2n YG<=w2n world ->w2n world<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->exists b len,owns b len/\YD b len a) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Ycg 20 owns key) ->Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->commit_rows en tx fence ->commit_rows mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold YbE;right;right;right;right;right;auto. }
assert(Empty:Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)body).
{ split.
- intros site f args x child ls rt r z Pick Visit Here Enter call Ev Flow Cut0 R.
exact(conj(proj1(proj1 Updates site f args x child ls rt r z Pick Visit Here Enter Ev Flow Cut0 R))(fun _ E=>False_rect _ E)).
- intros p x z v Kind To Ev End Reg.
exact(conj(proj1(proj2 Updates p x z v Kind To Ev End Reg))(fun _ E=>False_rect _ E)). }
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a ->memory u a=memory en a).
refine((fun out=>conj(proj1(proj1 out))(conj(proj1(proj2 out))(proj2(proj1 out))))(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)body Checked(fun s=>commit_rows s tx fence/\W s)mid val _ _ _ Me Run Cut Empty Init(conj Storage(fun _ _=>eq_refl)))).
- intros s z h top Reg Frame(Q&Words).
split.
2:{ intros a Seen;rewrite<-(Words a Seen);apply(table_older_words _ _ _ _ Frame).
destruct(Before a Seen)as(b&len&O& [_ BoundA]).
destruct(proj1 Reg)as(h0&os&fs&wm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
pose proof(Fit b len O);lia. }
exact(YRq s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z ->Visit Here Enter call Ev Flow Cut0 R((S&h&Ptr&A) &Words).
split.
2:{ intros a Seen;exact(eq_trans(proj2(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R)a Seen)(Words a Seen)). }
destruct(Yeq1 body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz&Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top&_&_&_&H&_).
split;[exact Sz|exists top;exact(conj H(YRg z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg(Q&Words).
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&Keep).
split;[|intros a Seen;exact(eq_trans(Keep a Seen)(Words a Seen))].
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&Top&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x world D Root To Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence/\YSC z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YRg z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YXJ x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YkW x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YFt x z a v Code);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End Qclc.
Module Qcld.
  Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qp9 Qau QfS Qae QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QaE QiN QdO QcG Qab QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM QbZ QcD Qml QnY Qhe Qhr Qx9 QAm Qe5 Qcw Qag Qdv QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qclc QcHE QkY Q9K QdZ Qai QG QAD.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Theorem transfer_leaf_cache input ctxt s0 k lower p(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p s ->lower<=clock t -> ((p=commit/\YbC s log) \/ (p=getter/\wrapper_packet_origin start lower getter s msg packet)) ->mapped s ->Ya s(strlit "addr")key ->Ycg 20 owns key ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor ->commit_rows s tx fence ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Live s ->commit_rows t tx fence/\Live t.
Proof.
intros D Start U P Root Time Kind M Addr(KeyFit&Query)Owned Room(BL&LB&BA&AT&AF)Rows Run((Tables&Catalog) & (w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=YnU w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yi6 s bs tx msg fence first owns _ Tables(Yi6 s bs tx msg fence first X other Group Extra)). }
assert(Q:Ycg 20 R key).
{ split;[exact KeyFit|intros a A;destruct(Query a A)as(b&len&O&C);exists b,len;split;[now left|exact C]]. }
pose proof Live0 as(h&H&A&Max&Base&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Size&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a/\exists b len,R b len/\YD b len a/\ ~(w2n log<=w2n a<w2n log+YP)).
assert(Sub:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len).
{ intros b len[B|(-> & ->)];[right;left;now left|now left]. }
assert(Cover:forall a,watch a ->exists b len,R b len/\YD b len a).
{ intros a(_&b&len&O&C&_);exists b,len;auto. }
assert(Post:commit_rows t tx fence/\ YbK t bs pl rows n bo arr tx log buf ws dir floor msg fence first R packet(w2n stop-w2n packet) /\ forall a,watch a ->memory t a=memory s a).
{ destruct Kind as[(-> &J&Cap)|(-> &Origin)].
- exact(Yfr6 s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch key ret M Addr Q Sub Room(fun a Seen=>or_intror(Cover a Seen))ltac:(intros a(_&_&_&_&_&Outside);exact Outside)BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap(conj Full Catalog)Rows Run).
- destruct Work as(Front&_&_&nib&Nib&Early).
assert(Order:Ybe start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
subst start.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s key w D U P Order Front ltac:(lia)ltac:(lia)ltac:(lia)Origin Root(fun a Watch=>proj1 Watch)Sub Cover Addr Q)as Updates.
exact(transfer_read_frame getter w input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s t ret(or_intror(or_introl eq_refl))nonce_getter_checked D U P Order Front ltac:(lia)Origin Root Run Time Room Cover Sub(ex_intro _ key(conj Addr Q))Updates(conj Full Catalog)Rows). }
destruct Post as(Next& (New&Cat) &Keep).
split;[exact Next|].
pose proof New as(top&_&_&_&After&Al&Limit&_).
destruct(Yie p s t(w2n h)ret(proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity) (ex_intro _ h(conj H(conj(N.le_refl _)Max)))Run)as(top' &Ptr&Grow&_).
unfold Yn in After;rewrite After in Ptr;injection Ptr as<-.
assert(Stable:Ycm t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t w bs lo hi(Yo item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply Ylb|].
unfold YD;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cache:Yay t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(Yjd s t h top w item Ready Grow(Yao _ _(proj1 ws_pointer_after_init) (p,s) (proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)_ _ Run)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low&_);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(YuG s h item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YD in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split;[split;[exact(Yen t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)|exact Cat]|split].
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(Yen t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(Yen t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End Qcld.
Module QSb.
  Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qby QQ QN QT Qap.
Open Scope N_scope.
Import QcG Qaj QbN4 Qab QaU Qaq QcK QJ Qaf QY Qf2 QdF Qak Qac Qae Qad QU.
Import panProps.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Example YhpX:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\YeU(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Import Qcb6 QSE Qx9 Q0T QAm Qca QdI.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcld QbMu Q1B QcHe Qdv QbM2 QkY Qai Qek Qw2 Qas QG QAD.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Strong s:=(commit_rows s tx fence/\Live s).
Definition move_seed(s:S):=commit_rows s tx fence/\ exists sender recipient,Ya s(strlit "sender")sender/\Ya s(strlit "recipient")recipient/\ Ycg 20 owns sender/\Ycg 20 owns recipient.
Theorem transfer_seed_return input ctxt s0 k(en t:S)lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start move en ->wrapper_packet_origin start lower move en msg packet -> (forall s,reached move en commit s ->YbC s log) ->YbW bs tx log bo arr floor ->mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Live en ->move_seed en ->Live t.
Proof.
intros D Start U P Root Origin Journal Geo M Owned Room Run Cut Init(Rows&sender&recipient&Sender&Recipient&QS&QR).
set(R:=fun x:S=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->Strong v).
{ intros u v h top Mu(Initial&Ru&Cold&Cache)Frame W Names Ix.
split.
{ destruct Cold as(world&item&_&_&_&_&Tables).
exact(YRq u v bs tx msg fence first _ h top Tables(or_introl(Ylb _ _ _ _ _ _ _ _ _ _ _))Frame Initial). }
split;[exact(YhJ u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
exact(packet_cache_open start u v h top bs pl rows n bo arr tx log buf msg fence first packet Frame W Cold Cache). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;pose proof(Extract u Ru)as State.
pose proof(YaP _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Key:exists key,Ya u(strlit "addr")key/\Ycg 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YLI en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YId en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
assert(Route:(b=commit/\YbC u log) \/ (b=getter/\wrapper_packet_origin start lower getter u msg packet)).
{ destruct Kind as[->| ->];[right|left;exact(conj eq_refl(Journal _ At))].
destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
split;[reflexivity|exists o,ls,ret0].
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower b u v key value D Start U P(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)Route(path_mapped _ _ _ _ M At)Addr Operand Owned Room Geo(proj1 State)Ex(proj2 State))as End.
apply(Intro v(YI _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact End. }
apply(fun Rt=>proj2(Extract t Rt));refine(Yihg en t R ret M(Intro en M(conj Rows Init))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame W A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj2 YhpX)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 YhpX)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
Definition move_seeds(p:S)lower:=forall site x args ls rt v y,reached prologue p site x ->YJ site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args move ls rt ->reached prologue p move(set_locals ls(dec_clock x)) ->evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->Live(set_locals ls(dec_clock x)) ->move_seed(set_locals ls(dec_clock x)).
Lemma move_writer_from_seeds input ctxt s0 k(p:S)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet -> (forall s,reached prologue p commit s ->YbC s log) ->YbW bs tx log bo arr floor ->mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->move_seeds p lower ->YWO Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(B:b=move)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x y(strlit "move_ether")args move ls rt r C ltac:(vm_compute;reflexivity)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move(set_locals ls(dec_clock x))msg packet).
{ destruct Origin as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(transfer_seed_return input ctxt s0 k _ _ lower value D Start U P(reached_trans _ _ _ _ _ _ Root Visit)O(fun s Path=>Journal s(reached_trans _ _ _ _ _ _ Visit Path))Geo(path_mapped _ _ _ _ Mp Visit)Owned Room Run Time Init(Sites site x args ls rt value y At Here Enter Visit Run Time Init)).
Qed.
End Transfer.
End QSb.
Module Qcle.
  Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QajO QfV QaB QT QU QQ QaWh Qac Qab Qaj Qaf QJ Qbj QN Qa2a Qae Qby Qak QajP QaA Qad.
Module Receiver.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add") [panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit") [Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")] (Seq(Y7f(strlit "r")) (Seq add_amount(Seq(YdbT(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)], (Yh guestFn_u256_add,fields)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yivd {F}(s t:state 64 F)(R:state 64 F->Prop)ret: (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->R v) ->mapped s ->R s -> (forall ls rt last v,entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) -> (forall en last v,reached receiver_balance_suffix s commit en ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YTq _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)as(vs&body&ls&shape&value&loaded&finish&Args&Lookup&_&ReadRun&AtCopy&Tail& ->).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(YaG(Y7f(strlit "r"))_ before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbW before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaG add_amount _ copied finish ret eq_refl Suffix)as(sum&Add&Rest).
destruct(Ydh copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YN _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@Yt3 F 8(strlit "u256_add")eq_refl vals fn ls' sh L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yx sum=Yx copied).
{ change(Yx(Yj sum)=Yx copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUD copied sum(strlit "nb")(strlit "u256_add")_ _ _ _ ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(YaG(YdbT(strlit "r"))_ sum finish ret eq_refl Rest)as(updated&Write&CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yy)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(YdbY sum updated(strlit "r")hp word SumPtr Bound Width Room Write)as(Globals&Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1&_&E1&_).
destruct(evaluate_invariants _ _ _ _ Write)as(D2&_&E2&_).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yac hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yn;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(YdbU sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yy);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YI _ _ _ _ Write(YI _ _ _ _ Add(YI _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaG commit_receiver end_return updated finish ret eq_refl CommitTail)as(saved&Committed&Return).
apply Yqg in Return;subst finish.
destruct(Ydh updated saved None(strlit "modify_state_commit")_ Committed)as(proc&locals' &result_shape&res&final&Entry&Call&Exit&_).
pose proof Entry as(argv&_&Look&_).
pose proof(Yal updated _ _ _ _ _ _ _ _(YN _ _(proj1 Map)_ _ AtCommit) (proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End Receiver.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qagp QT QU QbMv Q6h QaM QQ Qac QdF Qaj Q2T Qaf Qaq QJ QbK QY QN Qak.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target YdbE[]move=Some receiver_balance_suffix/\ YdbE receiver_balance_suffix=true/\YJ receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate.
Import QbMt QajR Qby Qae Qad QcK Qf2.
Import alignment.
Local Example move_writer_decls:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\ YeU(strlit "acct_copy")=true/\YeU(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qji Qab.
Local Opaque Yi.
Theorem Yive {F}(en t:state 64 F)(R:state 64 F->Prop)ret:mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->R v) -> (forall p args,YJ p getter args ->YcR move en R p getter args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check&Mark&Call).
destruct(Yhh _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s&last&Path&Found&_&Suffix).
assert(Live:R s).
{ refine(YdbM en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ydbq en pre R M Init Same Read At)as Before.
destruct(Ydbr en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yftd u y h v Mx Ptr Al Max Body)as Frame.
destruct(Y9k u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(Ybz _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(Receiver.Yivd s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(reached_trans _ _ _ _ _ _ Found At)). }
destruct(Ykq _ _ _ _ _ Path _ _ Suffix)as(done&Back&Frame);rewrite Run in Back;injection Back as<-.
exact(Same last t(f_equal(@Yx F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End Qcle.
Module Qclf.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qdt Qbm QT QU Qb4X QcK QQ Qac Qek QdF QN QaT Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb49 Qc7 Qb5 QT Qag Qan Qah QQ Qai Qaf QJ Qcw QaR QN QG Qb48 QhW Qh9.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb5 Qas QZ QT QJX QJs QU Q2G Qb3 QaE QQ Qac Qek QJ QcG Qae Qa0.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas QZ QT QU Q2G Q3u Qb3 QaE QQ Qac Qek QJ Qab Qaj Qca5 Q7P QcG QkS QPC Qae Qby QFq QxM.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qby QaR Qb5 QQ QN QT Qap QcG Qaj QbN4 Qab QaU QcK QJ Qaf QY Qf2 QdF Qak Qac Qae Qad QU.
Import panProps.
Import Qcb6 Qx9 Qca.
Import HostMemory.
Import QbMu Q1B QcHe Qdv QbM2 QkY Qai Qek Qw2 Qas QG.
Import QOt QSR QY1 Q5l Qcjn QcbA QckM Qcjy QxH Qx7 Qio QcG Q08 Qca5 Qca6 Qb49 Q9K QAD Qclc Qcld QSb Qcle Qeh QdZ Qaz QcHE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition fee_rows(tx log fence:word 64)(s:T):=YeV tx log s/\YqH s tx fence.
Definition with_count rn(s:T):T:=set_globals(globals s|+(journal_key,ValWord rn))s.
Lemma with_count_same rn(s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->with_count rn s=s.
Proof.
intro H;unfold with_count.
assert(E:globals s|+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.
Lemma with_count_key rn(s:T)key:key<>journal_key ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intro N;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|reflexivity]. Qed.
Lemma with_count_heap_frame rn(s t:T)hp top:table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros[H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold Yn in*;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.
Lemma with_count_tables rn(s:T)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->Y7(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h&_&_&_&Ptr&Al&Max&_).
refine(YuI s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold Yn;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.
Lemma fee_rows_growth(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->fee_rows tx log fence s ->fee_rows tx log fence t.
Proof.
intros G Own[H E A Span B U D By W]Below Count(Fee&St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below Count Fee St).
Qed.
Lemma counted_growth rn(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->fee_rows tx log fence(with_count rn s) ->fee_rows tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top(with_count_tables rn s _ _ _ _ _ _ G)Own(with_count_heap_frame rn s t hp top F)Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.
Lemma fee_rows_same(s t:T)bs tx log msg fence first owns:w2n log+YP<=w2n tx ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows tx log fence s ->fee_rows tx log fence t.
Proof.
intros Below G Own Eq D B(Fee&St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.
  Local Definition read_calls:=Eval vm_compute in call_closure 5000[](Qeh.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\ Qag.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yaf _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yao _ _(proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
assert(KeyOwn:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YP)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter nonce_getter_checked(fun s=>fee_rows tx log fence(with_count rn s))mid val _ _ _ Me Run Time(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)en key pl D U P Nib Sponge Bl Arr Floor Origin Root(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(Ybz getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yaf _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)Inside)as(Kb&_).
rewrite(Qag.Yao _ _(proj1 read_count_check)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(Yepu getter en call(or_intror(or_introl eq_refl)) (proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YF7 YX8]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y7l getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y7l getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaL dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yaf _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At)as(Kb&_).
exact(Qag.Yao _ _(proj1 read_count_check)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YkW x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YFt x z a v(proj1 Mx));[|exact Ev].
apply(YFE input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yie child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g Yr6 child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yao _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YE bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.
Theorem commit_journal(en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->YbC en log ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->fee_rows tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo(J&Cap)Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows tx log fence s).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((St&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YFx s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YYF s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem].
- refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region Data Dom Byte W). }
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yj z)tx fence);now rewrite E|split].
- exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym2 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
assert(Names:YbC u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(YeqM en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo(proj1 Names) (proj2 Names)C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzr en u tx Code Visit Ts)as(tab&arg&val&_&Slot&Tab&K1&Value).
pose proof(Yzb en u key Code Key Visit)as K0.
change(Ya u(strlit "key")key)in K0;unfold Ya in K0,K1;rewrite K0 in K1;injection K1 as<-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns Yxp tab key val value Mu ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)ltac:(apply Base;left;left;left;right;right;right;left;right;auto)Names Before After ltac:(unfold Yxp,tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot ltac:(left;reflexivity)Q Tab K0 Value(proj1 R)Eval(proj1 W)(proj2 W)).
- pose proof(YSH u v value Mu(YenI u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y3J en t P ret Map Run Lift Same Writers(conj Rows(conj Init Fee))).
Qed.
Local Lemma move_returns:YeU(strlit "get_account")=true/\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en t:T)ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycg 20 owns sender ->Ycg 20 owns recipient -> (forall u,reached move en commit u ->YbC u log) ->YbW bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->fee_rows tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL&LB&BA&AT&AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
assert(Below:w2n log+YP<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows tx log fence s).
set(R:=fun x:T=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Strong v).
{ intros u v h top Mu(Rows&Ru&Fu)Frame A I0 J.
split;[exact(YRq u v bs tx msg fence first _ h top(proj1 Ru)Area Frame Rows)|split].
- exact(YhJ u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1 Ru)Region Frame Below J Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows&Reg&Fu).
pose proof(YaP _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,Ya u(strlit "addr")key/\Ycg 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YLI en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YId en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v(YI _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u key pl D U P Nib Sponge Bl Arr Floor O To(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia)Room(fun _ E=>False_ind _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&New&_).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia)Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Mu Addr Operand Sub Room BL Below ltac:(lia)ltac:(lia) (Names u At)Reg Rows Ex Fu). }
apply(Extract t);refine(Yive en t R ret M(Intro en M(conj InitialRows(conj Init Fee)))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Qclf.
Module Qclg.
Import QclO QaE QFo QLN QWG Qfb QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qa4 QaG QQ QaH Qgk QAi Ql4 QJ Qab QQt QcG QkY QfF QN Qae Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap QcbK Qclb QcHn QcHo QcHe QbRb Qaa QZ Qxd QclD.
Section Creation.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Example after_read_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Y4S)Yr3=true.
Proof. vm_compute;reflexivity. Qed.
  Import QcD Qe5.
Lemma creation_read_suffix raised(s t:S)child ret:YH child ->mapped s ->YF s child ->evaluate(Y4S,s)=(YdZ raised ret,t) ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->owns(n2w 88)(w2n bs+80-88) ->live_child_cache s ->transfer_fields s msg tx fence child owns ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->owns fence(w2n first-w2n fence) ->nonce_fee tx log fence s ->Yav s ->Yrb s bs pl rows n bo arr tx log buf msg fence first -> (forall v q,Yay t v q ->Yay s v q) /\ (live_child_cache t/\transfer_fields t msg tx fence child owns) /\ nonce_fee tx log fence t/\Yav t/\Yrb t bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl t msg i=Yl s msg i) /\ forall a,Yiv4 tx log owns a ->memory t a=memory s a.
Proof.
intros Fr M Ev Run Owned Room Prefix((Group&Cat) &Cold&Cache) (Rows&Link&Src&Dst)BL LX Fence Fees Links(w&kb&X&Bundle).
pose proof Group as(hp&os&fs&warm&H&A&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
set(Q:=fun x:S=>Yn x hp/\memaddrs x=memaddrs s/\be x=be s/\ Yl x child 112=Word msg/\forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(Yhpv Q child Fr _ _ _ raised s t ret M(conj _ Ev)Run).
- intros x y _ E D B(P&Dom&Byte&Child&K).
unfold Q,Yn,Yl;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte(conj Child K)))).
- intros x(P&_);exists hp;auto.
- intros x y h _[P S0 Al Span Bs Ts D B L]_ _ Cells(P' &Dom&Byte&Child&K).
unfold Yn in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)(conj _ _)))).
+unfold Yl;rewrite(Cells _(Y1L child Fr));exact Child.
+intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(conj Link(fun a _=>eq_refl))))). }
destruct End as(P&D&B&L&Keep).
assert(Keys:forall k,List.In k Yr3 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbU k _(YbM k 5)Y4S(proj1(forallb_forall _ _)after_read_keys k I)s t _(proj1 M)Run). }
assert(F:table_heap_frame s t hp hp).
{ constructor;try assumption;[exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto]. }
split.
{ intros v q Q0.
destruct Cold as(world&item&_&Place&Before&_).
pose proof(Fits _ _ Prefix)as(_&_&Size);change(w2n(n2w 88:word 64))with 88 in Size.
destruct(live_placed_at_open s t bs hp hp world item F ltac:(lia) (Keys(strlit "ws")ltac:(cbn;tauto))Before Place)as(Z&_).
destruct(live_cache_unique t v q world item Q0 Z)as(-> & ->);exact Before. }
split.
2:{ split;[exact(Qclf.fee_rows_growth s t bs tx log msg fence first owns hp hp Group Fence F LX(Keys _(or_introl eq_refl))Fees)|].
split;[exact(YtH s t bs tx msg fence first owns hp hp Group F Links)|].
split.
- exists w,kb,X;exact(YiSM s t hp hp bs pl rows n bo arr tx log buf msg fence first w kb X H P A(conj(N.le_refl _)Max)D B Keys BL LX(fun a _=>Keep a)Bundle).
- split.
+intros i Fit;pose proof(Fits _ _ Owned);unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt packet);lia);lia.
+intros a(_&Hi&_);apply Keep;destruct Group as(_&_&_&_&_&_&_&_&BT&FM&_);pose proof(Fits _ _ Owned);lia. }
split.
- split.
+refine(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M(conj Group Cat)Owned Room F _ _).
all:exact(YbU _ _(YbM _ 5)Y4S ltac:(vm_compute;reflexivity)s t _(proj1 M)Run).
+exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet F(Keys(strlit "ws")ltac:(cbn;tauto))Cold Cache).
- refine(conj(YRq s t bs tx msg fence first owns hp hp Group Prefix F Rows)(conj L _)).
pose proof(Fits _ _ Owned).
destruct Src as(a&Sa&Qa);destruct Dst as(b&Db&Qb).
split;[exists a;split;[|exact Qa]|exists b;split;[|exact Qb]];unfold Yl;rewrite Keep; [exact Sa|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|exact Db|rewrite Yq by(pose proof(w2n_lt packet);lia);lia].
Qed.
End Creation.
End Qclg.
Module Qclh.
Import QclO Qzq Qi4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaM QQ QaH Qdg Qgk Qac Qai QJ Qab QQt QcG QkY QfF QY QN QG Qby Qcp QcHo Q0o Q08 QdZ Qan QaD Qb3 Qas QcHF Qau QbKo QclU Qaa QcHq Qil QcHR QcS QcHe Qcla QcPz QJm Qx9 QLN QaE Qap Qek Qaz.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account).
Import QcD.
Theorem creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (depth x fin:S)value key frame cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+59<=w2n tx ->wrapper_packet_origin start lower pre x msg packet ->reached QG.entry_call start Ya4 depth ->reached Ya4 depth pre x ->YeK cap(globals depth) ->cap<=w2n(frame+n2w 112)%w ->YH frame ->evaluate(pre,x)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya x(strlit "addr")key ->Ycg 20 owns key ->aligned 3 key ->w2n msg+176<=w2n key ->Yav x ->Yrb x bs pl rows n bo arr tx log buf msg fence first ->live x ->transfer_fields x msg tx fence frame owns -> (forall w q,Yay fin w q ->Yay x w q) /\ (live fin/\transfer_fields fin msg tx fence frame owns) /\ Yav fin/\Yrb fin bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl fin msg i=Yl x msg i) /\ forall a,Yiv4 tx log owns a ->memory fin a=memory x a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd O RootDepth At Order Cap Rec Read Cut Room Span Sub Name Query Al Low W Bag(R&Cold&Cache) (Q&Link&Src&Dst).
pose proof(reached_trans _ _ _ _ _ _ RootDepth At)as ToRead.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&A&Max&BT&TF&FM&MF&_).
set(watch:=fun a=>Qau.YD msg 176 a \/Yiv4 tx log owns a).
assert(Range:forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet).
{ intros a[[Lo Hi]|(Lo&Hi&_)];lia. }
assert(Inside:forall a,YD msg 176 a ->YD fence(w2n first-w2n fence)a).
{ intros a[Lo Hi];unfold YD;lia. }
assert(Slab:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Save:forall a,watch a ->exists b len,owns b len/\YD b len a).
{ intros a[A0|(_&_&SeenWord)];[exists fence,(w2n first-w2n fence);exact(conj Slab(Inside a A0))|exact SeenWord]. }
pose proof(registered_account_read_updates _(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value key D U P Nib Sponge Bl Arr Floor O ToRead Read ltac:(lia)Room Range Sub Save Name Query)as Updates.
destruct(YiMd _(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value watch D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D O)ToRead Read ltac:(lia)Room Sub(fun a A=>proj2(Range a A))Updates(YiMf _(or_intror(or_intror eq_refl))x lower bs tx msg fence first owns key(path_mapped _ _ _ _ M ToRead)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R W)as(Wf&Rf&Kf).
destruct(creation_pre_cache input ctxt s0 k lower x fin value bs pl rows n bo arr tx log buf msg fence first key packet stop owns D O U P Read Cut BL LX ltac:(lia)KeyEnd W(Y8h x bs tx msg fence first owns key(proj1 R)Al Low Query)Name(proj1 Rf) (Sub _ _(or_intror(conj eq_refl eq_refl)))Span Bag Cache)as(Cf&Pf&BagF&Back).
split;[exact Back|].
assert(MsgKeep:forall i,i+8<=176 ->Yl fin msg i=Yl x msg i).
{ intros i Fit;unfold Yl;apply Kf;left;unfold YD.
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
split;[|exact(conj Wf(conj BagF(conj MsgKeep(fun a W0=>Kf a(or_intror W0)))))].
split;[exact(conj Rf(conj Cf Pf))|].
split.
{ exact(proj1(regular_account_read _ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value(or_intror(or_intror eq_refl))ProofBatch0118.QcHF.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia)Room(fun a A=>proj2(Range a A))Sub(ex_intro _ key(conj Name Query))Updates R Q)). }
split.
- assert(Hi:scratchStart<=w2n(frame+n2w 112)%w).
{ destruct Rec as(F&Top&_);change(w2n frame+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yl;rewrite(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key(frame+n2w 112)%w cap D U P Nib Sponge Bl Arr Floor O RootDepth At Order Cap Hi Read Cut Room Sub Name Query R);exact Link.
- destruct Src as(a&Sa&Qa);destruct Dst as(b&Db&Qb);split.
+exists a;split;[rewrite MsgKeep by lia;exact Sa|exact Qa].
+exists b;split;[rewrite MsgKeep by lia;exact Db|exact Qb].
Qed.
End Qclh.
Module Qcli.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qdt Qbm QT QU Qb4X QcK QQ Qac Qek QdF QN QaT Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb49 Qc7 Qb5 QT Qag Qan Qah QQ Qai QJ Qcw QN QG Qb48 QhW Qh9.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb5 Qas QT QJs QU Qb3 QaE QQ Qac Qek QJ QcG Qa0.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas QT QU Qb3 QaE QQ Qac Qek QJ Qab QcG Qby.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qby Qb5 QQ QN QT Qap QcG QbN4 Qab QcK QJ QY QdF Qak Qac QU.
Import panProps.
Import Qcb6 Qx9 Qca.
Import HostMemory.
Import QbMu QkY Qai Qek Qw2 Qas QG.
Import QY1 Q5l Qcjn QcbA Qcjy QxH Qio QcG Q08 Qb49 Q9K QAD Qclc Qcld QSb Qcle Qeh QdZ Qaz QcHE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qzq.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb49 QaD Qas QT QU Qb4X Qb3 Qan Qah QQ Qac Qai Qek QJ Q9K QcG QkY QY QN QG Qby QdZ.
Import Qclf QcHF QcHE.
Open Scope N_scope.
Local Definition read_calls:=Eval vm_compute in call_closure 5000[] (Qeh.callees(Yh guestFn_account_deployable)++Qeh.callees(Yh guestFn_get_account)++Qeh.callees(Yh guestFn_get_pre_state_account)).
Section Reads.
Variable getter:prog 64.
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check(Choice:YYH getter):List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\ Qag.keeps_key journal_key read_member getter=true.
Proof. destruct Choice as[->|[->| ->]];vm_compute;split;reflexivity. Qed.
Theorem creation_read_fee(Choice:YYH getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Yg0 start getter en ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(read_count_check Choice)as Checked.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yaf _ _(proj1 Checked)_ _ _ _(proj1 Me)(proj2 Checked)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yao _ _(proj1 Checked)(getter,en)(proj1 Me)(proj2 Checked)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
assert(KeyOwn:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YP)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcHF.pre_getter_checked]) (fun s=>fee_rows tx log fence(with_count rn s))mid val _ _ _ Me Run Time _ Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(Ybz getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yaf _ _(proj1 Checked)_ _ _ _(proj1 Me)(proj2 Checked)Inside)as(Kb&_).
rewrite(Qag.Yao _ _(proj1 Checked)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(Yepu getter en call Choice(proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YF7 YX8]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y7l getter en call key k0 Choice(proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y7l getter en call key k0 Choice(proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaL dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(Y4J input ctxt s0 k getter en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yaf _ _(proj1 Checked)_ _ _ _(proj1 Me)(proj2 Checked)At)as(Kb&_).
exact(Qag.Yao _ _(proj1 Checked)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YkW x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YFt x z a v(proj1 Mx));[|exact Ev].
apply(YFE input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yie child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g Yr6 child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yao _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YE bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- split.
+exact(Yepw getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)Choice Me Sub(fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
+intros child x z v Kind At Ev Cut Reg.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.
Theorem creation_read_region_fee(Choice:YYH getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->QkY.wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yepv en bs tx msg fence first owns ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BK KL Below(key&extra&Addr&Gr&Operand)Init Run Time Rows.
exact(creation_read_fee Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(fun b len=>owns b len \/extra b len)en mid val key D U P Nib Sponge Bl Arr Floor(Qzq.wrapper_under_output input ctxt s0 k lower getter en msg packet D Origin)Root Room(fun b len B=>or_introl(Sub b len B))BK KL Below Addr Operand(conj Gr(proj2 Init))Run Time Rows).
Qed.
End Reads.
End Qcli.
Module Qclj.
Import QclO Qzq Qi4 QTx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL QZ QT Qa4 QU QaG QaM QQ QaH Qdg Qgk Qac Qai Qbr Ql4 Qij QJ QaU Qab Qaj QQt QcG QkY QfF QY QN QG Qby Qcp QyW QcHo QdZ Qan QaD Qb3 Qas QaL QbKo QclU QcHq Qil QcS QJm Qx9 QLN QaE Qap Qig Qaz.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account).
Import QcbK Qclg Qclh QlZ QcHn QVV QaH QAm Qclb.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(YHB(strlit "ev")))(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
  Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->Yj v=Yj u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->YF u child ->evaluate(Y4S,u)=(YdZ raised rv,v) ->P v.
Theorem creation_dispatch_entry raised(s t:T)msg key ret:mapped s ->YF s child ->Yan s child 112 msg ->Yl s msg 24=Word(n2w 0) ->Yl s msg 32=Word key ->evaluate(YaN,s)=(YdZ raised ret,t) ->P s -> (forall en fin v,reached YaN s(Yh guestFn_get_pre_state_account)en ->Yj en=Yj s ->Ya en(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(Yhps raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)as(arm&end1&To&Name&Fa&Fend&Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yl arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yl x msg 32)Fa)Key)).
destruct(Yhpt raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)as(en&fin&v&post&last&At&Addr&EnFrame&Ex&Post&Pf&Tail&Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YI _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YI _ _ _ _ Tail Mp)as Ml.
assert(Active:YF post child).
{ unfold YF in*.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbU _ _(@Yoh HostMemory.HostMemory _)_ pre_keeps_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At(eq_trans EnFrame Fa)Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
Import QclD Qcli.
Import QcD.
Theorem creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (depth finish:S)raised v frame cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+59<=w2n tx ->wrapper_packet_origin start lower Ya4 depth msg packet ->reached QG.entry_call start Ya4 depth ->YeK cap(globals depth) ->cap<=w2n(frame+n2w 112)%w ->YH frame ->evaluate(Ya4,depth)=(YdZ raised v,finish) ->lower<=clock finish ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YF depth frame ->Yl depth msg 8=Word fence ->Yl depth fence 152=Word(n2w 0) ->Yl depth msg 24=Word(n2w 0) ->Yy2 depth msg ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->nonce_fee tx log fence depth ->Yav depth ->Yrb depth bs pl rows n bo arr tx log buf msg fence first ->live depth ->transfer_fields depth msg tx fence frame owns -> (forall w q,Yay finish w q ->Yay depth w q) /\ (live finish/\transfer_fields finish msg tx fence frame owns) /\ nonce_fee tx log fence finish/\Yav finish/\Yrb finish bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl finish msg i=Yl depth msg i) /\ forall a,Yiv4 tx log owns a ->memory finish a=memory depth a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Origin Root Order Cap Rec Body Time Room Span Sub Active Env Empty Zero Place BK KL Fees Links Bag Live Fields.
pose proof Fields as(_&Link&_&key&Addr&Query).
destruct(Place key Addr)as(Al&Low).
pose proof(path_mapped _ _ _ _ M Root)as Md.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
set(G:=fun s=>(forall w q,Yay s w q ->Yay depth w q) /\ (live s/\transfer_fields s msg tx fence frame owns) /\ nonce_fee tx log fence s/\Yav s/\Yrb s bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl s msg i=Yl depth msg i) /\ forall a,Yiv4 tx log owns a ->memory s a=memory depth a).
assert(Exit:forall a b,Yj b=Yj a ->G a ->G b).
{ intros a b E(Back& (L&F) &Fee&C& (w&kb&X&Bundle) &Keep&Band);split.
{ intros vv q Z;apply Back;exact(Ypm b a vv q Z(f_equal Yx(eq_sym E))(f_equal memaddrs(eq_sym E))(f_equal be(eq_sym E))). }
split.
2:{ split;[exact(YMl _ _ _ a b E Fee)|].
split;[exact(Ycc a b E C)|split].
- exists w,kb,X;exact(YiQx a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Bundle).
- split;intros i Fit;unfold Yl;rewrite(f_equal(@memory _ _)E:memory b=memory a);[exact(Keep i Fit)|exact(Band i Fit)]. }
split.
- exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a b E L).
- exact(Yihq a b bs tx msg fence first frame owns owns(proj1(proj1 L))Prefix(f_equal(@Yx HostMemory.HostMemory)E) (f_equal(@memaddrs 64 HostMemory.HostMemory)E) (f_equal(@be 64 HostMemory.HostMemory)E)F). }
destruct(YSN raised depth finish frame msg fence v(proj1 Md)Active(Ycr depth frame 112 Md Rec ltac:(lia)eq_refl)Link Env Empty Body)as(dispatch&ended&rv&ToBody&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md ToBody)as Ms.
apply(Exit ended finish End).
refine(creation_dispatch_entry G frame(fun u t _=>Exit u t)_ raised dispatch ended msg key rv Ms _ _ _ _ Eval(Exit depth dispatch Frame(conj(fun _ _ Z=>Z)(conj(conj Live Fields)(conj Fees(conj Links(conj Bag(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))))_).
- intros flag fa fb result MapA(Back& (L&F) &Fee&C&B&Words&Band)Act RunA.
destruct(creation_read_suffix start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns flag fa fb frame result Rec MapA Act RunA Owned Room Prefix L F BL LX ltac:(apply Sub;left;right;auto)Fee C B)as(Rev&Next&Ft&Ct&Bt&Kept&ReadBand).
split;[exact(fun w q Z=>Back w q(Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj(fun i Hi=>eq_trans(Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans(ReadBand i Hi) (Band i Hi))))))).
- exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Frame)Active).
- exact(conj(Ycr dispatch frame 112 Ms Rec ltac:(lia)eq_refl) (eq_trans(f_equal(fun x=>Yl x frame 112)Frame)Link)).
- exact(eq_trans(f_equal(fun x=>Yl x msg 24)Frame)Zero).
- exact(eq_trans(f_equal(fun x=>Yl x msg 32)Frame)Addr).
- intros x fin value Earlier Same Name Read(Back& (L&F) &Fee&C&B&Words&Band).
pose proof(reached_trans _ _ _ _ _ _ ToBody Earlier)as At.
pose proof(YaP _ _ _ _ At)as Cut;rewrite Body,Read in Cut;cbn[snd]in Cut.
assert(Source:wrapper_packet_origin start lower pre x msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&C0&N&Hp&Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 At))))))). }
pose proof(creation_read_fee pre(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value key D U P Nib Sponge Bl Arr Floor(Qzq.wrapper_under_output input ctxt s0 k lower pre x msg packet D Source) (reached_trans _ _ _ _ _ _ Root At)Room Sub BK KL LX Name Query(proj1 L)Read ltac:(lia)Fee)as Ft.
destruct(creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key frame cap D M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Source Root At Order Cap Rec Read ltac:(lia)Room Span Sub Name Query Al Low C B L F)as(Rev&Next&Ct&Bt&Kept&ReadBand).
split;[exact(fun w q Z=>Back w q(Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj(fun i Hi=>eq_trans(Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans(ReadBand i Hi) (Band i Hi))))))).
Qed.
End Qclj.
Module Qclk.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qat QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QfI QLN Qbv QJ QaH Qek QaR QTx QnJ Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yivf(entry opened head:S)bs tx msg fence first(owns:word 64->N->Prop):w2n msg+176<dimword 64 ->YbF entry msg -> (forall a,YD msg 176 a ->memory opened a=memory entry a) -> (forall i,List.In i[24;32;152;160] ->Yl head msg i=Yl opened msg i) ->Yy2 opened msg ->(exists dst,Yl opened msg 32=Word dst/\Ycg 20 owns dst) ->Y7 head bs tx msg fence first owns ->YbF head msg/\Yy2 head msg/\ exists key,Yl head msg 32=Word key/\Ycg 20 owns key/\Y7 head bs tx msg fence first owns.
Proof.
intros Fit Order Keep Words Place(dst&Name&Query)Tables.
split.
- pose proof(Ysb entry opened msg ltac:(lia)Keep Order)as Warm.
unfold YbF,load_table in*;unfold Yl in Words.
rewrite(Words 152 ltac:(cbn;auto)),(Words 160 ltac:(cbn;auto));exact Warm.
- pose proof(Words 32 ltac:(cbn;auto))as Target.
split;[exact(YKr opened head msg Target Place)|].
exists dst;exact(conj(eq_trans Target Name)(conj Query Tables)).
Qed.
End Qclk.
Module Qcll.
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
Import Qbe QT Qap QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qay Qa7 Qum QbM.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import Qbp Qb7 QaH QJ Qab QgQ.
Import Qceh.
Lemma Yivg {F}(s t:state 64 F)rv:code s=Yi ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->clock t+2<=clock s.
Proof.
intros C E.
destruct(Yaz YA driver s)as(k&K).
destruct(Yai4 _ _ _ _ E K)as(fin&j&Trace&_).
inversion Trace as[st Off|st y last h rest On Run Work More];subst.
- cbn[Yap eval Ydf set_var set_locals locals]in Off.
rewrite FLOOKUP_UPDATE in Off;discriminate.
- exact(YilQ s t(Ydf s)rv C E(prefix_entry s)On).
Qed.
End Qcll.
Module Qclm.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qdv QaE Qat QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QcU1 QfI QLN QeW Qai QJ QaH QG Qb7 QTx QnJ QOt QfL Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qclk Qckt Qcjf Qcll QcJ Qaf QbL QJm Qx9 Qqg Qe9 QmH QSR QaG Qb2 Qa2 QOt QfK Qad QcU6 Quf.
Theorem creation_reservation input ctxt s0 k cut(entry after head finish:S)rv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->evaluate(driver,head)=(Some(panSem.Return rv),finish) ->cut<=clock finish ->w2n msg+176<=w2n packet ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbC head log ->YbF entry msg -> (forall a,YD msg 176 a ->memory after a=memory entry a) ->Yy2 after msg ->transfer_fields after msg tx fence child owns ->live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head ->ordinary_range_roots start(cut+1) ->ordinary_range_debits start(cut+1) ->YeV tx log head ->YqH head tx fence -> (forall i,List.In i[24;32;152;160] ->Yl head msg i=Yl after msg i) ->YAP head dir(w2n tx) ->YMW head dir ->YF head child ->Yl head child 112=Word msg ->Ybi head child msg ->Yl head child 16=Word(n2w 0) ->ordinary_reservation_inputs cut bo arr pl rows n bs msg tx log buf dir fence first start head.
Proof.
intros D start At U P Seeds Run Paid End Base BL LX Names Warm Keep Placement Fields((Tables&_) &Cold&_)Roots Debits(Links&Journal)Storage Words Limit Cache Active Handle Child Height.
destruct(Seeds cut(N.le_refl _))as(Setters&Auth&Transfers&_).
destruct(Ycd _ _ _ U P)as(Up&Sp).
pose proof(Yivg head finish rv(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ At)Run)as Ticks.
destruct(Yivf entry after head bs tx msg fence first owns ltac:(pose proof(w2n_lt packet);lia)Warm Keep Words Placement(proj2(proj2(proj2 Fields)))Tables)as(Order&Place&key&Name&Query&Owned).
assert(Low:w2n bs<=w2n Yy).
{ destruct Tables as(hp&_&_&_&_&_&Bound&Before&After&Fm&Mf&Top&_);lia. }
pose proof(Yitk head bs pl rows n bo arr tx log buf msg fence first Base(Yk3 bs Low)LX Names Storage Journal Cold)as Bag.
refine(conj Limit(conj Order(conj(Ycc head(Ydf head)eq_refl Links) (conj Cache(conj _(conj _(conj _(conj Roots Debits)))))))).
- intros ev E;unfold YF in E,Active;rewrite Active in E;injection E as<-.
split;[exact Handle|split;[exact Child|unfold Ybw;rewrite Height;reflexivity]].
- right;split;[exact Place|exists key,owns;exact(conj Name(conj Owned Query))].
- destruct Bag as(world&kb&X&Bundle).
refine(YiSg input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D At Up Sp(YiC _ _ Setters)Auth(Y4F start cut(cut+1)ltac:(lia)Transfers)ltac:(lia)_).
intros Root Fields2;exact(YiSQ head bs pl rows n bo arr tx log buf msg fence first world kb X BL LX Root Fields2 Bundle).
Qed.
End Qclm.
Module Qcln.
Import QclO.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qdv QaE Qat QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QfI QLN Qai QJ QaH QG QY QTx QnJ QOt Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qclk Qckt Qcjf QcJ QJm Qx9 Qqg Qe9 QmH QSR QaG Qb2 Qa2 QOt.
Import Qclm QfF Qb6c Qb6g QQt QcbK.
Import lemmas.
Local Opaque evaluate guestAst.
Import QclD QcD.
Definition creation_prepared(after:S)msg tx log fence frame wide(post:S):=nonce_fee tx log fence post/\transfer_fields post msg tx fence frame wide/\ (forall i,i+8<=176 ->Yl post msg i=Yl after msg i) /\ (forall w q,Yay post w q ->Yay after w q) /\ forall a,Yiv4 tx log wide a ->memory post a=memory after a.
Section Sites.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
  Definition replay_sites_for(ready:S->Prop)msg tx log buf dir floor fence first packet stop owns(after last:S) (frame:word 64):=let live:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in(forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->ready post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head ->~YB2 head ->~YCI head ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start head).
Definition child_replay_sites:=replay_sites_for(fun _=>True).
End Sites.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_facts:=forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head ->YeV tx log head/\YqH head tx fence/\ (forall i,List.In i[24;32;152;160] ->Yl head msg i=Yl after msg i) /\ (~YB2 head ->~YCI head ->YAP head dir(w2n tx) /\YMW head dir/\ YF head frame/\Yl head frame 112=Word msg/\Ybi head frame msg/\ Yl head frame 16=Word(n2w 0)).
Theorem creation_replay_from_heads input ctxt s0 k(entry:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->w2n msg+176<=w2n packet ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall p s,reached YaA after p s ->YbC s log) ->YbF entry msg -> (forall a,YD msg 176 a ->memory after a=memory entry a) ->Yy2 after msg ->transfer_fields after msg tx fence frame wide ->creation_launch_facts ->replay_sites_for start lower bo arr pl rows n bs ws(creation_prepared after msg tx log fence frame wide)msg tx log buf dir floor fence first packet stop wide after last frame/\ (forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head ->YB2 head \/YCI head ->YeV tx log head/\YqH head tx fence/\Yl head msg 32=Yl after msg 32).
Proof.
intros D Init Root U P Seeds Roots Debits Room Base BL LX Names Order Keep Place Fields Facts.
split;intros post ToPost Body Active Lp Ready head finish out Visit Run Cut Live.
all:destruct(Facts post ToPost Body Active Lp Ready head finish out Visit Run Cut Live)as(Fee&Untouched&Words&More).
2:{ intro Short;exact(conj Fee(conj Untouched(Words 32 ltac:(cbn;auto)))). }
intros NS NM;destruct(More NS NM)as(Limit&Cache&Ev&Handle&Link&Height).
pose proof(reached_trans _ _ _ _ _ _ ToPost Visit)as ToHead.
pose proof(creation_reservation input ctxt s0 k lower entry after head finish out bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide frame D)as Step.
rewrite<-Init in Step.
exact(Step(reached_trans _ _ _ _ _ _ Root ToHead)U P Seeds Run Cut Room Base BL LX(Names _ _ ToHead)Order Keep Place Fields Live Roots Debits Fee Untouched Words Limit Cache Ev Handle Link Height).
Qed.
End Replay.
End Qcln.
Module Qclo.
Import QclO QclQ QYy QZy QhA QcbE QcbF QaD Qas Qaz QUS Q0q Qgk Qaw QbL Qaa QcK QXH QGS QJ Qch QVV QJm Qx9 Qcb8 Qdv.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch Qa4 QU QxH Qaw Qb3 Qbk QaG Qah QQ QaH Qdg Qgk QAi Qac Qai Qbr QH4 Qij QJ QaU Qab Qaj QQt QcG QkY QbL QfF QY QS6 QN QG Qby Qbb Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap QcbK Qclj Qsv QLN QTx QaEz QcQY Qan QdZ Qcln QclD Qcjy.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Import QcD.
Theorem creation_child_return(Post:S->Prop)input ctxt s0 k(after last:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->YbW bs tx log bo arr floor ->wrapper_packet_origin start lower YaA after msg packet -> (forall z,reached YaA after(Yh guestFn_modify_state_commit)z ->YbC z log) ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->Yl after frame 112=Word msg ->mapped after ->Ya after(strlit "msg")msg ->YF after frame ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->live_child_cache after ->transfer_fields after msg tx fence frame owns ->w2n packet+96<=w2n stop ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n(YE bs)+59<=w2n tx -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Yl after msg 8=Word fence ->Yl after fence 152=Word(n2w 0) ->Yl after msg 24=Word(n2w 0) ->Yy2 after msg ->Yav after ->Yrb after bs pl rows n bo arr tx log buf msg fence first ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->nonce_fee tx log fence after -> (forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live_child_cache head ->Post finish) -> (forall x y,Yj y=Yj x ->Post x ->Post y) -> (forall x h t hp,live_child_cache x ->transfer_fields x msg tx fence frame owns ->Yav x ->Yrb x bs pl rows n bo arr tx log buf msg fence first ->mapped h ->Yj h=Yj x ->table_heap_frame h t hp hp -> (forall k,List.In k Yiv7 ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->Done t ->Post t) ->Post last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields Span Nib Sponge Bl Arr Floor KeyEnd Cover EnvA EmptyA ZeroA Placement Links Bag BK KL FeeA PreparedSites PostFrame Matched.
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->Post last).
{ intros post To Ev Ac Live Ready.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_post_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Post input ctxt s0 k post last frame D Init U P Seeds Geo O(fun z R=>JournalAt z(reached_trans _ _ _ _ _ _ To R)) (reached_trans _ _ _ _ _ _ Root To)Cut Ac Owned Room Ev Live(proj1(proj2 Ready))PostFrame(PreparedSites post To Ev Ac Live Ready)). }
pose proof Geo as(BL&LB&BA&AX&AF).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
assert(KeepFee:forall x y,live_child_cache x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->nonce_fee tx log fence x ->nonce_fee tx log fence y).
{ intros x y L Eq Dm B(F&St);exact(same_journal bs msg tx log fence first owns ltac:(lia)x y(proj1(proj1 L))Fence Eq Dm B F St). }
destruct(Yfns after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post Owned Room Ma Same(YbH _ _ _ _ At) (Qbk.reached_byte_order _ _ _ _ At)Initial).
+split;[exact(KeepFee after post Initial Same(YbH _ _ _ _ At) (Qbk.reached_byte_order _ _ _ _ At)FeeA)|].
split.
2:{ split;[intros i _;unfold Yl;now rewrite(f_equal fst Same:memory post=memory after)|].
split;[|intros a _;now rewrite(f_equal fst Same:memory post=memory after)].
intros w q Z;exact(Ypm post after w q Z(eq_sym Same) (eq_sym(YbH _ _ _ _ At))(eq_sym(Qbk.reached_byte_order _ _ _ _ At))). }
exact(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post frame Initial Same(YbH _ _ _ _ At) (Qbk.reached_byte_order _ _ _ _ At)Fields).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbH _ _ _ _ Depth)as Dom;pose proof(Qbk.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as RootDepth.
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
destruct Layout0 as(_&_&rec&NameRec&Gap).
destruct(YHk start depth(proj1 M0)RootDepth)as(_&current&NameCur&Bound).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem0.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl0.
rewrite Gl0,NameRec in NameCur;injection NameCur as<-.
assert(AtDepth:wrapper_packet_origin start lower Ya4 depth msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Depth))))))). }
assert(BagD:Yrb depth bs pl rows n bo arr tx log buf msg fence first).
{ destruct Bag as(w&kb&X&Old);exists w,kb,X.
exact(YyU after depth bs pl rows n bo arr tx log buf msg fence first w kb X BL ltac:(lia) (conj Gl0(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq))))Old). }
assert(Gf0:(forall w q,Yay finish w q ->Yay depth w q) /\ (live_child_cache finish/\transfer_fields finish msg tx fence frame owns) /\ nonce_fee tx log fence finish/\Yav finish/\Yrb finish bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl finish msg i=Yl depth msg i) /\ forall a,Yiv4 tx log owns a ->memory finish a=memory depth a).
{ pose proof(creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth finish raised v frame(w2n rec)D)as Step.
rewrite<-Init in Step.
refine(Step M0 U P Nib Sponge Bl Arr Floor BL ltac:(lia)KeyEnd AtDepth RootDepth Bound _ Rec Body ltac:(lia)Room Span Cover _ _ _ _ _ BK KL(KeepFee after depth Initial Eq Dom Byte FeeA) (YJH after depth Eq Dom Byte Links)BagD(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth Owned Room Ma Eq Dom Byte Initial) (fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth frame Initial Eq Dom Byte Fields)).
- destruct Rec as(_&High&_);change(w2n frame+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold YF;now rewrite Gl0.
- unfold Yl;now rewrite Mem0.
- unfold Yl;now rewrite Mem0.
- unfold Yl;now rewrite Mem0.
- exact(YKr after depth msg ltac:(unfold Yl;now rewrite Mem0)Placement). }
destruct Gf0 as(Back& (Gf&Ff) &FeeF&LinksF&BagF&BankF&BandF).
assert(Live:YF finish frame).
{ unfold YF;rewrite(YbU _ _(@Yoh _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
pose proof(YaP _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(PostFrame done last End).
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(L:YF handler frame)by(unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish handler Same Gf)as Current.
destruct(classic(YCo handler))as[Yes|No].
*destruct(Ycd _ _ _ U P)as(Up&Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
pose proof(reached_trans _ _ _ _ _ _ Root Entry)as AtHandler.
assert(TimeH:lower<=clock handler)by(pose proof(evaluate_clock _ _ _ _ Handler);lia).
assert(Base:base_addr start=n2w sourceBase)by(rewrite Init;exact(Yaa _ _ _ D)).
assert(Saved:Yfnr handler handler msg).
{ destruct SavedBank as(bank&Local&Cell);exists bank;split;[exact Local|].
change(Yl(Yj handler)msg 48=Word bank);rewrite Same.
change(Yl finish msg 48=Word bank);rewrite(BankF 48 ltac:(lia)).
unfold Yl;rewrite Mem0;exact Cell. }
pose proof(proj1(proj1 Current))as(hp&os&fs&ws0&Ptr&Al&Max&_).
destruct(Yiv9 start handler done lower frame msg _ hp M Base Up Sp AtHandler TimeH Rec L N Yes Handler Saved Ptr Al Max)as(Framed&Keeps).
exact(Matched finish handler done hp Gf Ff LinksF BagF(path_mapped _ _ _ _ M AtHandler)Same Framed Keeps(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet M Base Up Sp AtHandler TimeH Rec L N Yes Handler(proj2(proj2 Current)))).
*assert(Auth:~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd8I depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _); [rewrite Gl;exact Active|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|reflexivity]. }
exfalso;apply Auth;exists fence;exact(conj EnvA EmptyA).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post Owned Room(YI _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbH _ _ _ _ At)|rewrite Bf,Byte;exact(Qbk.reached_byte_order _ _ _ _ At)|exact Gf].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
split.
{ refine(KeepFee finish post Gf Same _ _ FeeF).
- rewrite Df,Dom;exact(YbH _ _ _ _ At).
- rewrite Bf,Byte;exact(Qbk.reached_byte_order _ _ _ _ At). }
split.
2:{ split.
2:{ split;[|intros a W;rewrite(f_equal fst Same:memory post=memory finish),(BandF a W);now rewrite Mem0].
intros w q Z;refine(Ypm depth after w q(Back w q _) (eq_sym Eq) (eq_sym Dom) (eq_sym Byte)).
refine(Ypm post finish w q Z(eq_sym Same)_ _).
- rewrite Df,Dom;exact(eq_sym(YbH _ _ _ _ At)).
- rewrite Bf,Byte;exact(eq_sym(Qbk.reached_byte_order _ _ _ _ At)). }
intros i Fit;transitivity(Yl finish msg i);[unfold Yl;now rewrite(f_equal fst Same:memory post=memory finish)|].
rewrite(BankF i Fit);unfold Yl;now rewrite Mem0. }
refine(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post frame Gf Same _ _ Ff).
-- rewrite Df,Dom;exact(YbH _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qbk.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End Qclo.
Module Qclp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork Qa3 Qbp QaP QaH Qb7 Qay QJ Qab QN Qao Qkd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QgQ.
  Theorem Yivh {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower: (forall x y:state 64 F,Yj y=Yj x ->Live x ->Live y) -> (forall x y:state 64 F,Yj y=Yj x ->Result x ->Result y) ->Live s -> (forall x y j,(exists pre,Qbp.driver_prefix s pre/\live_history Live s pre/\Yam Yap pre=true/\x=dec_clock pre) ->reached driver s YR x ->evaluate(YR,x)=(None,y) ->source_work YA YR x=Some j ->lower<=clock y ->Live x -> (eval y Yap=Some(ValWord(n2w 0)) ->Result y) /\(Yam Yap y=true ->Live y)) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 Step Run Time;destruct(Yaz YA driver s)as(k&W).
destruct(Yai4 s t rv k Run W)as(fin&j&Trace&End&_);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->Qbp.driver_prefix s u ->live_history Live s u ->reached driver s Yce u ->(eval u Yap=Some(ValWord(n2w 0)) ->Result u) ->(Yam Yap u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact(Before Off)|].
destruct(Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YDr _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl))))Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R&L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter(More On)L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(prefix_entry s) (Yi1B Live s) (Yaxn s));[cbn[Ydf Yap eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;discriminate|intros _;exact(Lf s(Ydf s)eq_refl L0)].
Qed.
End Qclp.
Module Qclq.
Import QcdL QcTc QU QN.
Import QaF FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag Qlx QQ QaH Qb4 Qab Qlj QcG Qm2 QN Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp Qb7 QaP Qa3 QbS QkJ QaC Qaf Qab Qap QgQ.
Import HostMemory.
Import QcbK QAm Qx9 Qhr QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK.
Import Qclp QcdM Qc0 Qdz Qgl QsB QbqG Q6q QcO.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):evaluate(Yex,YaZ(dec_clock x))=(None,a) ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->evaluate(Ygx,ep)=(None,b) ->eval(YcX(dec_clock x)b(strlit "done"))Yap=eval x Yap.
Proof.
intros Sel Epi Arm.
pose proof(YeO(strlit "go") (Yex,YaZ(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeO(strlit "go") (Qdz.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeO(strlit "go") (Ygx,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcX(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcX;cbn[set_locals locals];rewrite YcMM;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Yhx(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).
exact Guard.
Qed.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
  Definition terminal_sites(s:S)(Result:S->Prop):=forall pre a b ep,Qbp.driver_prefix s pre ->live_history G s pre ->Yam Yap pre=true ->lower+1<=clock pre ->G pre ->reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->Yj a=Yj pre ->G a ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->evaluate(YoO,ep)=(None,b) ->Result b.
Theorem ordinary_terminal(s t:S)rv(Result:S->Prop):mapped s ->G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s -> (forall x y,Yj y=Yj x ->Result x ->Result y) ->terminal_sites s Result ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros M Init(Finish&Other)Gf Last Run Time.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
apply(Yivh G Result s t rv lower Lf Gf Init);[|exact Run|exact Time].
intros x y j(pre&Prefix&History&On0& ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(Yfo _ On0)as(w&_&_&Pos);lia. }
destruct(YiR0 driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&Sel&Done0&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
- assert(Origin:Yd4 G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
split.
+intro Off.
destruct(YeuV mid fin Done0 End)as(ep&_&Epi& [(_&Root)|(_&_&Arm)]).
*eapply(Gf fin);[reflexivity|].
exact(Last pre mid fin ep Prefix History On0 Above(Lf(dec_clock pre)pre eq_refl Before)Site Done0 Frame(Lf _ _ Frame Before)End Cut Epi Root).
*rewrite(child_guard_unchanged pre mid ep fin Sel Epi Arm)in Off.
destruct(Yfo _ On0)as(w&Test&NZ&_);rewrite Off in Test;injection Test as<-;contradiction NZ;reflexivity.
+destruct(Finish _ _ Site Done0 End Cut Origin(Lf _ _ Frame Before))as[(Stop&Z)|Next].
*intro On;destruct(Yfo _ On)as(w&Guard&Pos&_).
pose proof(YcJ(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
*intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybp(YaZ(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YVI a out Body)as(op&Fetch).
assert(Origin:Yd4 G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
pose proof(YikJ s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(Ye6 a op/\Ycs a))as[(Test&ev&rec&Fr&Low&Gap&St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&ws0&Ptr&Al&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YH0 a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(YhJ a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F(Yao _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 Ma)eq_refl _ _ Body)Cold Cache). }
split;[|intros _;eapply(Lf out);[reflexivity|exact Next]].
intro Off.
set(z:=Yku(dec_clock pre)out pc)in*.
assert(Go:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals pre)(strlit "go")).
{ unfold z,Yku.
do 3(rewrite Yh3J by discriminate).
rewrite(YfQX(strlit "go")Yz eq_refl _ _ _ Body Logic.I).
unfold a;cbn[Ybp YaZ set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z Yap=eval pre Yap)by(unfold Yap;cbn[eval];now rewrite Go).
destruct(Yfo _ On0)as(w&Test&NZ&_);rewrite Guard,Test in Off;injection Off as ->;contradiction NZ;reflexivity.
Qed.
End Driver.
End Qclq.
Module Qclr.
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
Import list.
Import pan_commonProps.
Import Qml QVT QEU Qas QfJ Qux Qau Qat.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QLN Qfb Q1K Qaz QiM QcWQ Qdz QcSh Qcp Qdv Qcl4 QQ.
  Lemma Yivi(a:S)bs pl rows n bo arr tx log buf msg fence first frames:w2n bs<=w2n(YE bs) ->w2n bs<=w2n log ->Yf9 bs pl rows n bo arr tx log buf msg fence first a frames ->Yrb a bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Low Before(Cache0&Loc&_&address&lo&prior&Min&R&Fl&Gap).
assert(Empty:Yf9 bs pl rows n bo arr tx log buf msg fence first a[]).
{ split;[exact Cache0|split;[exact Loc|split]].
- intros _ w i C p r I;contradiction.
- exists address,lo,prior;split;[exact Min|split;[exact R|split;[exact Fl|]]].
intros hp q H Ready Reg b k c l[(Res&p&r&I&_)|Live]Seg;[contradiction|].
exact(Gap hp q H Ready Reg b k c l(or_intror Live)Seg). }
destruct Cache0 as(world&item&Gaps&Place&Cache&Group).
assert(Apart:YfZO world item bs).
{ pose proof(Yk9 a world bs item Cache Place).
intros p len[(-> & ->)|Seg];unfold YU;[lia|].
destruct(Gaps p len Seg)as([L|L] &_);lia. }
exists world,(YE bs),(YnF a[]).
refine(YBw a bs pl rows n bo arr tx log buf msg fence first[]world item _ Empty _ _ Before _).
- eexists;split;[exact Group|intros p r I;contradiction].
- eexists;split;[exact Group|intros p r I;contradiction].
- refine(YRo a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len T;specialize(Apart p len T);unfold YU in*;lia.
Qed.
Lemma Yivj(a ep:S)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped a ->w2n bs<=w2n(YE bs) ->YbW bs tx log bo arr floor ->Yav a ->Yf9 bs pl rows n bo arr tx log buf msg fence first a frames ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->creation_restore_input bs pl rows n bo arr tx log buf msg fence first ep.
Proof.
intros M Low Bounds Links Head Run.
split;[exact(proj1(YiNs a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Bounds Links Head Run))|].
destruct(Yivi a bs pl rows n bo arr tx log buf msg fence first frames Low ltac:(pose proof(proj1 Bounds);lia)Head)as(ws&kb&X&Bundle).
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp&Pin).
pose proof(YiX6 stamp a ep bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Run Pin)as Post.
exists ws,kb,X;exact(proj1(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp ep Post)).
Qed.
End Qclr.
Module Qcls.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfL Qag Qlx QQ QaH Qab Qlj QcG Qm2 QN Qae Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import HostMemory.
Import QclA Qcl9 Qcl5 Qclr Qdv QfJ Qdz Qzh QcSh QZ Qcl4 Qaz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaD QfL Qup Qas Qdv QUD QBm Qa3 Qbp QaP QQ QaH QJ Qab Qb9T QgQ QfI QfJ Qm2 QN Qae Qcp Qdz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9U Qap QhK Qlj Qpn QZ QqG QcG.
Import QcSj Qb3 QaD Qas QcSk Qe9 QcSm QcWo QzU QcWr QJ.
Section Driver.
Variables(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data:=(YHn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Geo:YbW bs tx log bo arr floor.
Lemma Yivk(s t:S):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(YoO,s)=(None,t) ->Data s ->Data t.
Proof.
intros M Owned Room Run(Live&Reg&key&wide&Cell&Tables&Query);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)YoO=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yao k(fun _=>false)_(YoO,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YO6 _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split.
- refine(Yiuh _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s t hp hp Heap _ Live).
intros k[<-|[<-|[<-|[<-|[]]]]];apply Keys;reflexivity.
- split.
+refine(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap _ _);apply Keys;reflexivity.
+exists key,wide;split;[unfold Yl;now rewrite Mem|split;[|exact Query]].
destruct Heap as[H T Align Size BG TG D B Older].
exact(YHm s t bs tx msg fence first _ _ wide Tables H T Align Size BG TG D B Older).
Qed.
Lemma Yivl(x ep:S)frames:mapped x ->Yav x ->Yf9 bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(Qdz.epilogue_call,x)=(None,ep) ->Yl ep msg 32=Yl x msg 32.
Proof.
intros M Links H Run;pose proof Geo as Bounds.
destruct(Y9Y x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ unfold Yl;now rewrite(f_equal(@memory _ _)Eq:memory ep=memory x). }
destruct H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Fe).
pose proof(Y8G x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))as Live.
destruct(YNj e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycc x e Fe Links)Bounds Live W)as(_&_&High&_&Groups).
pose proof(Yf2g e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first Live Groups 32 ltac:(lia))as K.
unfold Yl in K|-*.
rewrite(f_equal(@memory _ _)Fl:memory ep=memory last),K,(f_equal(@memory _ _)Fe:memory e=memory x);reflexivity.
Qed.
Lemma Yivm(a ep:S)frames:mapped a ->w2n bs<=w2n(YE bs) ->Yav a ->Yf9 bs pl rows n bo arr tx log buf msg fence first a frames ->evaluate(Qdz.epilogue_call,a)=(None,ep) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->YAP a dir(w2n tx) ->YbK a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->install_key bs msg tx fence first a ->Data ep.
Proof.
intros M Low Links Storage Run Cover Room Keep RegA(key&wide&Cell&R&Q).
pose proof(Yivl a ep frames M Links Storage Run)as Eq.
assert(Reg:YbK ep bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
{ pose proof Storage as(_&_&_&address&lo&prior&Min&State&Floor&Gap).
assert(Active:Yks a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros p T;exact(N.le_trans _ _ _ Min(Floor p T))]. }
exact(YiNz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep frames Cover Room M Links Geo Storage Run(YiO5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep(fun b len K=>Cover b len(or_introl K)) (YiO7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep address M Links Geo Active(proj2 RegA)Keep))RegA). }
split;[exact(Yivj a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Low Geo Links Storage Run)|].
split;[exact Reg|exists key,wide;split;[exact(eq_trans Eq Cell)|split;[|exact Q]]].
exact(proj2(proj2(YiNs a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Geo Links Storage Run))wide R).
Qed.
End Driver.
End Qcls.
Module Qclt.
Import QU QN.
Import FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfL Qlx QQ QaH Qab Qlj QcG QkS Qm2 QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 Qab Qap QgQ.
Import HostMemory.
Import QcbK QAm Qx9 QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK.
Import QcdM Qdz.
Import Qclq Qcls QclA Qcl9 Qcl5 Qceg Qtx QkD QfJ QhK QfI QcdG QLj Qas QaD Qb3 Qdv Qaz QZ QbJ.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation Data:=(YHn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbW bs tx log bo arr floor.
Lemma root_return_frame(s t:S):Yj t=Yj s ->Data s ->Data t.
Proof.
intros Frame(Pre&R&key&wide&Cell&T&Query).
split;[exact(Yiug _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s t Frame Pre)|split].
- exact(YgR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exists key,wide;split;[unfold Yl;now rewrite(f_equal(@memory _ _)Frame:memory t=memory s)|].
exact(conj(Ywg s t bs tx msg fence first wide Frame T)Query).
Qed.
Definition last_target(s:S):=forall pre a b ep,Qbp.driver_prefix s pre ->live_history G s pre ->Yam Yap pre=true ->lower+1<=clock pre ->G pre ->reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->Yj a=Yj pre ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->evaluate(YoO,ep)=(None,b) ->exists key,Yl s msg 32=panSem.Word key/\Yl pre msg 32=panSem.Word key.
Lemma terminal_from_heads(s:S):mapped s ->w2n bs<=w2n(YE bs) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->last_target s ->terminal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s Data.
Proof.
intros M Low Base(Heads&_)Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq Ga E Cut Epi Root.
destruct(Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq E Cut Epi Root)as(key&HeadWord&Now).
destruct(Heads pre Hist On Tick)as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof Active as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &_) &_&_&Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_&_&_&_&_&_&Caller&_).
pose proof(proj1 X)as(EvHead&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(Yivk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo ep b(YI _ _ _ _ Epi Ma)Owned Room Root _).
refine(Yivm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo a ep((ev,rec)::tail)Ma Low(Ycc pre a Eq Caller) (Yf0 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))Epi Base Room(Yti pre a dir(w2n tx)Eq(Y7j _ _ _ _ _ Cover)) (proj1 Ga)_).
exists key,owns;split;[unfold Yl;now rewrite(f_equal(@memory _ _)Eq:memory a=memory pre)|].
exact(conj(proj1(proj1 Ga))(Query key HeadWord)).
Qed.
Theorem active_root_data(s t:S)rv:mapped s ->w2n bs<=w2n(YE bs) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->last_target s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Data t.
Proof.
intros M Low Base Live Sites Heads Key Run Cut.
exact(ordinary_terminal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t rv Data M Live Sites root_return_frame(terminal_from_heads s M Low Base Heads Key)Run Cut).
Qed.
End Driver.
End Qclt.
Module Qclu.
Import Qaa QN.
Import FrameIterationWork QJ.
Import Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag Qb6g QbQ QaG QQ QaH Qay Qab Qlj QtD Qb6c QcG QN Qao Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 Qab Qap Qao Qay QgQ.
Import HostMemory.
Import QcbK QAm Qx9 QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK.
Import QcdM.
Import Qclq QclA Qcl9 Qcl5 Qceg QhK QfI QcdG Qas Qdv QZ Qclt Qcls Qap Qzh Qag.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation Data:=(YHn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbW bs tx log bo arr floor.
Theorem Yivn(s t:S)rv:mapped s ->Data s ->(~YB2 s ->~YCI s ->Data t) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->Data t.
Proof.
intros M Initial Sites Run.
pose proof(root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Geo)as Same.
destruct(Yaz YA driver s)as(k&Work).
destruct(classic(YB2 s))as[Stopped|More].
{ destruct(proj2(Yew3 s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(Same s t E Initial).
- assert(Me:mapped ep)by(change(mapped(Yj ep));now rewrite E).
exact(Same fin t Back(Yivk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo ep fin Me Owned Room Root(Same s ep E Initial))). }
destruct(classic(YCI s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(YewH s t rv k Data M Ready Run Work Same _ _ Initial)).
- intros x y Mx Root;exact(Yivk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo x y Mx Owned Room Root).
- intros en last err v Eq Arg Body(Pre&Re&key&wide&Cell&Tables&Query).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yj en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(Yj en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Yvn en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&MF&FH&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+refine(Yiuh _ _ _ _ _ _ _ _ _ _ _ _ _ Geo en last hp hp Frame _ Pre).
intros name Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao name helpers _(YnY,en)(proj1 Me)_ _ _ Body);destruct Member as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity.
+split.
*refine(YhJ en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
*exists key,wide;split;[unfold Yl;rewrite Words by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia);exact Cell|split;[|exact Query]].
destruct Frame as[H T Align Size BG TG X Y Older].
exact(YHm en last bs tx msg fence first _ _ wide Tables H T Align Size BG TG X Y Older).
Qed.
End Driver.
End Qclu.
Module Qclv.
Import QfK Qcaw.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import QcQ0 Qi4 QN Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcbK Qb3 QaD QcbL QhO Qq1 QoF QqG Qoz QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas Qdv Qan FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN Qgn QG Qa2 Qaz.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qqg QcdG Qx9 QhO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qqc Qp7 Qp5 Qp6 Qzq QdZ QcdM Qat QAm QcdK Qceg Qb6g Qb6c QcgK Qol QYX QmH Qckt Qclu Qclt QclA QeK.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation GW start wide:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Local Abbreviation Data:=(YHn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem reserved_root_data input ctxt s0 k(s t:S)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->Yg0 start driver s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->Yis start pl ->w2n(YE bs)+64<=w2n arr+128 ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor -> (forall x,reached driver s Yce x ->YbC x log) ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t -> (~YB2 s ->~YCI s ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start s) -> (forall wide:word 64->N->Prop, (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) -> (YB2 s \/YCI s ->Data s) ->Data t.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(YB2 s \/YCI s))as[Early|Later].
{ refine(Yivn bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map(Before Early)_ Run).
intros A B;exfalso;tauto. }
assert(A:~YB2 s)by tauto.
assert(B:~YCI s)by tauto.
assert(BKey:w2n bs<=w2n(YE bs)).
{ pose proof(proj1(proj1 Live))as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_).
pose proof(Yk3 bs ltac:(lia));lia. }
destruct(reserved_active_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))as(wide&Incl&Base&W&Heads).
assert(Key:last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s).
{ intros pre a b ep Prefix Hist On Tick Pre AtA Done0 Eq E Cut0 Epi Root.
destruct(proj1 Heads pre Hist On Tick)as((_&_& (_&WordAt) &_) &_).
destruct(Init A B)as(_&_&_&_&_&Dest&_).
destruct Dest as[(key&_&_&Field)|(_&key&w&Field&_)];exists key;exact(conj Field(eq_trans WordAt Field)). }
destruct(active_root_data start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(Base _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map BKey Base W(Sites wide Base Heads)Heads Key Run Cut)as(Undo& (Tables&Reg) &Install).
exact(conj Undo(conj(conj(YeA t bs tx msg fence first owns wide Tables Incl)Reg)Install)).
Qed.
End Driver.
End Qclv.
Module Qclw.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt Qbfw Qas QT QU QC1 Qdv Qmv Qan Qah QaM QQ QcZ Qd7 Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ Qfb Qsv QkY QY QN QG Qaz QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QcaO QclJ QkS QaD Qas QT QU Qdv QcHE Qb3 Qan Qah QQ QcHB Qac Qai QbRY QcHr QJ QaU Qab QcHN QcG QkY QkM Qb4Y QY QG Qaz QdZ QaM Qd7 QcZ QJm Qby.
Import QclD Qclf.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Theorem marked_nonce_fee input ctxt s0 k lower(entry s t:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbW bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->QkY.wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->YbC entry log ->let call:=Yvl(strlit "increment_nonce")[Var Local(strlit "target")]in reached creation_body entry call s ->lower<=clock t ->YhoW s bs tx msg fence first owns ->YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(call,s)=(None,t) ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect(Lo&End&Hi&Tx&Lim)BK KL Origin Root Room Names call At Time((arg&LocalKey&Cell) & (key&extra&Target&Gr&Operand) &Cold)R Ev Fee.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as M.
rewrite Target in Cell;injection Cell as<-.
destruct(Y8p s t _ _ Ev)as(pc&ls&sh&v&fin&Enter&Execute&Shape& ->).
pose proof Enter as(args&Actual&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock s))in*;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet))by(exact(YgR s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcZ.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
change(lower<=clock fin)in Time.
assert(Sub:forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->wide b size)by(intros b size B;left;exact(Protect b size B)).
refine(YMl _ _ _ fin(set_locals(locals s)fin)eq_refl _).
refine(Yiux bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide en fin v M Execute(conj Cold(conj Ren(YMl _ _ _ s en eq_refl Fee)))_ Room _ ltac:(lia)_ _).
- apply Sub;right;auto.
- apply Sub;left;right;auto.
- intros u z value GAt Arg(C&Reg&Fees)Run.
pose proof(reached_trans _ _ _ _ _ _ Visit GAt)as Inner.
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as Path.
pose proof(YaP _ _ _ _ GAt)as T;rewrite Execute,Run in T;cbn[snd]in T.
assert(O:QkY.wrapper_packet_origin start lower(Yh guestFn_get_account)u msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&Cut&N&Hp&Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj Cut(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Inner))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun _=>False)u z value key D U P Nib Sponge Bl Arr Floor O Path Run ltac:(lia)Room ltac:(intros;contradiction)Sub ltac:(intros;contradiction) (Arg key Addr)Operand Reg C)as(C1&R1&_).
refine(conj C1(conj R1(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide u z value key D U P Nib Sponge Bl Arr Floor _ Path Room Sub BK KL ltac:(lia) (Arg key Addr)Operand Reg Run ltac:(lia)Fees))).
destruct O as(o&l&ret&V&E&Ex&Cut&N&Hp&Earlier);exists o,l,ret.
pose proof(evaluate_clock _ _ _ _ Ex)as Bound;change(clock ret<=clock o-1)in Bound.
refine(conj V(conj E(conj eq_refl(conj _(conj N(conj Hp Earlier))))));lia.
- intros u z value CAt Arg(C&Reg&Fees)Run.
pose proof(reached_trans _ _ _ _ _ _ Visit CAt)as Inner.
pose proof(Yl8 creation_body entry _ u log(proj1 Me)ltac:(split;reflexivity)Inner Names)as N.
pose proof(proj1 Reg)as(h&os&fs&warmRows&Ptr&_).
exact(proj2(proj2(commit_journal u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value(path_mapped _ _ _ _ Me Inner) (Arg key Addr)Operand Sub Room Lo ltac:(lia)ltac:(lia)ltac:(lia)N Reg(conj(proj1 C) (ex_intro _ h(conj Ptr(YRg u bs tx msg fence first wide fence h(proj1 Reg)Ptr(proj2 C)))))Run Fees))).
Qed.
End Qclw.
Module Qclx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import QeO QaD QfL Qbt QaB Qas QZ QT QU QQp Qb4X Qb3 QQ Qzh QbRY Qkm Qab Qaj Qb9P QcG QkS QkM QaR QN Qat QaT QbE Qa0 QaA.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Import HostMemory.
Import QclD Qcjm.
Theorem Yivo(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let regular:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->Yepv s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof.
intros regular reg Base M(Tables&Cat)(key&extra&Local&Group&Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybv s tx _ fresh spec Tx Member)as(pre&stored&post&Rows& (Slot&_)).
change(evaluate(Seq(Yep 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(Yep 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid&Mark&Tail);apply Yqg in Tail;subst t.
destruct(Ymj s mid 56 "addr" tx(Yo stored)key(proj1 M)Ts Slot Local Mark)as(en&fin&value&Dst&K&V&Entry&E&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Cell:Yl en tx 56=Word(Yo stored)).
{ change(Yl(Yj en)tx 56=Word(Yo stored));rewrite Entry;exact(proj2 Slot). }
intro Links.
assert(G:Y7 en bs tx msg fence first wide).
{ exact(proj1(YgR s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
destruct(YMl _ _ _ s en Entry Links)as((L&J) &St).
apply(YMl _ _ _ fin(empty_locals mid)Exit).
destruct(Yitv en fin bs tx msg fence first wide log(Some false)spec(Yo stored)key(n2w 1)value G Member ltac:(cbn;tauto)Cell Me Dst K V E ltac:(left;apply Base;left;left;right;auto)ltac:(left;apply Base;left;left;left;right;right;right;left;right;auto)J St)as(J1&St1).
split;[split;[|exact J1]|exact St1].
exact(Yf2X en fin bs tx msg fence first wide false spec(Yo stored)key(n2w 1)value G ltac:(left;apply Base;left;left;left;left;auto)ltac:(left;apply Base;left;left;right;auto)L ltac:(intro FalseEq;discriminate FalseEq)Member Cell Me Dst K V(proj1 Query)(proj2 Query)E).
Qed.
Theorem Yivp(en s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:let regular:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->Yho3 en bs tx msg fence first owns ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yl en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yvl(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(Yho7 en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key&extra&Field&Gr&Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yl in*;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y8p s t _ _ Ev)as(pc&ls&sh&v&fin& (args&Actual&Lookup&Tick) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(call:=set_locals ls(dec_clock s))in*.
assert(Reg:reg call)by(exact(YgR s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:Y7 call bs tx msg fence first wide).
{ pose proof Gr as(h&os&fs&ws0&Ptr&A&Max&_).
exact(YHm s call bs tx msg fence first h h _ Gr Ptr Ptr A(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:Yepv call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(Yen call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
intro Links.
apply(YMl _ _ _ fin(set_locals(locals s)fin)eq_refl).
exact(Yivo call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute(YMl _ _ _ s call eq_refl Links)).
Qed.
End Qclx.
Module Qcly.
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
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfZ Qas QT QU QC1 Qdv QcH6 Qb3w Qmv Qan QaM QQ QcZ Qd7 Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ Qfb Qsv QDM QkY QN QG Qaz QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QclJ Qae QaD Qas QT QU Qdv QcHP QcHO Qb3 Qan QQ QcHB Qac Qai QbRY QcHr QJ Qab QcHN QDM QcHH QcG QcHC QkY QG Qaz QdZ QaM Qd7 QcZ QJm Qby Qclw Qclx QclD Qcjy.
Theorem creation_prefix_fee input ctxt s0 k lower(entry s call:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbW bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YEr entry bs tx log msg fence first owns ->caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->Yj call=Yj s ->let reg:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in reg entry ->nonce_fee tx log fence entry ->nonce_fee tx log fence call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds BK KL Origin Root Room Msg((Storage&Key) &Names&Env&Zero&Loc&Sender)Path Cut Frame reg Init(Fee&St).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(YhoM entry s msg tx fence Me Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qmv.Yxr creation_body entry _ YfG s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qmv.Yxr creation_body entry _ YfG s _ YfG marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3w.YUE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:owns packet(w2n stop-w2n packet))by(apply Included;right;auto).
assert(Rz:YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(YhJ entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me(conj(proj1 Init)(proj2 Init))Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(Yhp2 entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Included Mz Rz Key Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(same_journal bs msg tx log fence first owns ltac:(lia)entry z(proj1 Init)ltac:(apply Included;left;right;auto)Data Dom Byte Fee St)as AtZFee.
pose proof(Yivp entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Included Mz Rz Key Data Dom Byte Named Execute AtZFee)as Marked.
refine(YMl _ _ _ s call Frame _).
exact(marked_nonce_fee input ctxt s0 k lower entry marked s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U P Nib Sponge Bl Arr Floor Included(conj Lo(conj End(conj Hi(conj Tx Lim))))BK KL Origin Root Room Names(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Inc Marked).
Qed.
End Qcly.
Module Qclz.
  Import QcZt QcZw Qra.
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
Import QT Qag QgH Qh6 Qcu Qaa QbQ Qap QaG QbP QaV QQ QdI QJ Qab QlZ Qfb Qsv QoQ QtD QN QbB4 Qk1 QA9.
Open Scope N_scope.
Import QkF QiM Qat.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QMz Qa4 ProtectedGlobal.
Section Start.
Variable Step:S->Prop.
Hypothesis Yigj:forall x y,Yj y=Yj x ->Step x ->Step y.
Hypothesis Yii4:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k(strlit "journal_n"::strlit "ws"::Ysi) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Step x ->Step y.
Lemma Yivq(s t:S)ev rec ret:mapped s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->Step z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YW9 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(Yigj z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Yvn st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
apply(Yigj u before Res).
refine(Yii4 st u Mst D Byte _(fun a Bound=>Words a ltac:(lia)) (Yigj z st Hst(Keep en z _ Site Entry B eq_refl))).
intros k[<-|[<-|K]].
+exact(YbU(strlit "journal_n")_(YbM(strlit "journal_n")5)YnY ltac:(vm_compute;reflexivity)st u _(proj1 Mst)Hand).
+exact(YbU(strlit "ws")_(YbM(strlit "ws")5)YnY ltac:(vm_compute;reflexivity)st u _(proj1 Mst)Hand).
+apply Keys;cbn in K|-*;tauto. }
destruct Pre as(R&Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YLE _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(Yigj last t End).
refine(Yii4 before last _ D Byte _ Low Prev).
2:{ intros k _;now rewrite G. }
change(mapped(Yj before)).
destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- rewrite S0;exact(YI _ _ _ _ B Men).
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
rewrite Res;apply(YI _ _ _ _ Hand).
change(mapped(Yj handler));rewrite S0;exact(YI _ _ _ _ B Men).
Qed.
End Start.
End Qclz.
Module Q22.
  Import Qb3h QckJ QckL QOt QSR Q5T QchB QbE QaR.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL Qb5 Qas QZ QT QU Qdv Qaa QaE QQ Qac Qek QJ Qab QAq QcG Qau QaT Qae Qa0 Qcp.
Import alignment.
Import Qcji Qab.
Import lemmas.
Import QGS QY1 QOt QSR QnT QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QcK Qaa Qap QQ QaH Qgk QAi Qac QJ Qaj QkY QfF QaR QN Qae Qcb3 Qcb9 QJm QAm Qx9.
Import HostMemory.
Import Qcdh Qau Qa0.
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
Import QZ Qaa QaE QnT QN Qau Qat QaT Qae Qa0 Qcp QOt Qby QaR QAq QZM QbE QSR Q5T.
Import HostMemory.
Import QT.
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
Import QZ Qaa QaE QnT QN Qau Qat QaT Qae Qa0 Qcp QOt Qby QaR QAq QZM QbE QSR Q5T.
Import HostMemory.
Import QcbA QQ QU QaQ Qcjm Qa9 QSR Q5T QY1 Q5l Qcjn QckL QckM Qcjy Qckb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition message_offsets:=[24;32;152;160].
  Class MessageWords:Type:=kept_words:N ->word_lab 64 ->Prop.
Section Words.
Context {Yjm:MessageWords}.
Definition words_kept(msg:word 64)(s:S):=forall i,List.In i message_offsets ->kept_words i(Yl s msg i).
Definition untouched_message(msg:word 64)(s:S)tx fence:=YqH s tx fence/\words_kept msg s.
Lemma message_words_keep(s t:S)msg: (forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i) ->words_kept msg s ->words_kept msg t.
Proof. intros K W i I;rewrite(K i I);exact(W i I). Qed.
Lemma message_offset_bound i:List.In i message_offsets ->24<=i/\i+8<=176.
Proof. unfold message_offsets;cbn;intros[<-|[<-|[<-|[<-|[]]]]];lia. Qed.
Lemma message_words_low(s t:S)bs tx msg fence first owns hp:Y7 s bs tx msg fence first owns ->Yn s hp -> (forall a,w2n a+8<=w2n hp ->w2n msg<=w2n a ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H K i I;pose proof(message_offset_bound i I).
pose proof(Yne s h hp Ptr H)as Eq;subst h.
unfold Yl;apply K;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma message_words_region(s t:S)bs tx msg fence first owns:Y7 s bs tx msg fence first owns -> (forall a,YD fence(w2n first-w2n fence)a ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&Fm&Mf&Fh&_)K i I;pose proof(message_offset_bound i I).
unfold Yl;apply K;unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma same_journal bs msg tx log fence first(owns:word 64->N->Prop) (Bound:w2n log+YP<=w2n tx) (s t:S):Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeV tx log s ->(untouched_message msg)s tx fence ->YeV tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee(St&Words).
destruct(Qcjy.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F&U).
split;[exact F|split;[exact U|]].
apply(message_words_keep s t msg);[|exact Words].
intros;unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key -> (forall i,List.In i message_offsets ->Yl site msg i=Yl e msg i) ->YeV tx log e ->(untouched_message msg)e tx fence ->YeV tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L W Fee(St&Words).
destruct(QY1.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
Lemma fee_links_scratch(e site:S)bs tx log msg fence first hp top owns key low:low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeV tx log e ->(untouched_message msg)e tx fence ->YeV tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Fee(St&Words).
destruct(Q5l.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe&U).
refine(conj Fe(conj U(message_words_keep e site msg(message_words_low e site bs tx msg fence first owns hp G H _)Words))).
pose proof G as(_&_&_&_&_&_&_&BT&TF&FM&_).
intros a Fit High;apply O;lia.
Qed.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YCi in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YM9 in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owns bs 80 ->owns fence(w2n first-w2n fence) ->Yitw s in_block row dst key owns ->owns tx 72 ->owns log YP ->YeV tx log s ->(untouched_message msg)s tx fence ->YeV tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee(St&Words).
destruct(Qcjn.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe&U).
pose proof(proj1(Yihl s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a K))Words))).
Qed.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->List.In row tx_rows ->record_offset row<>32 ->Yl s tx(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Ycg(record_key_size row)owns key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeV tx log s ->(untouched_message msg)s tx fence ->YeV tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee(St&Words).
destruct(QckL.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe&U).
pose proof(proj1(Yihl s t bs tx msg fence first owns(Some false)row dst key value ret A E G H I J K M))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a R))Words))).
Qed.
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->YbC s log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst ->List.In(record_offset spec)[16;48;64] ->Ycg(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->YeV tx log s ->(untouched_message msg)s tx fence ->YeV tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybv s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(YiuC s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YZm s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yav en).
{ refine(YN7 s en bs tx msg fence first h top owns log YP 0 R Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Se:YqH en tx fence).
{ destruct St as(St&_);refine(Yitt s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:words_kept msg en).
{ refine(message_words_keep s en msg(message_words_low s en bs tx msg fence first owns h R Ptr _) (proj2 St)).
intros a Fit High;apply Write;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF OwnB OwnT Jown Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je) (conj Se Words))as((Lf&Jf) &Sf).
split;[exact(conj(Ycc fin t End Lf)(YDj fin t tx log End Jf))|].
change((untouched_message msg) (Yj t)tx fence);rewrite End.
exact Sf.
Qed.
Lemma fee_links_lookup(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->YikW e site bs tx msg owns ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeV tx log e ->(untouched_message msg)e tx fence ->YeV tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L Fee(St&Words).
assert(W:forall i,List.In i message_offsets ->Yl site msg i=Yl e msg i).
{ pose proof A as(h&old&fresh&warm&Ptr&_&_&_&_&_&Mf&Fh&_&_&Bl&Tr&Wa&Gr&_).
intros i In;pose proof(message_offset_bound i In).
unfold Yl;apply(J h old fresh warm Ptr Bl Tr Wa Gr);right;right;left.
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(Qckb.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
  Lemma message_words_field(s t:S)bs tx msg fence first owns hp off:Y7 s bs tx msg fence first owns ->Yn s hp ->off<=168 ->~List.In off message_offsets -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H Hi Ne K i I;pose proof(message_offset_bound i I).
pose proof(Yne s h hp Ptr H)as Eq;subst h.
unfold Yl;apply K;[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia).
apply Ne;replace off with i by lia;exact I.
Qed.
End Words.
End Q22.
Module Qcm0.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qdt Qbm QT QU Qb4X QcK QQ Qac Qek QdF QN QaT Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb49 Qc7 Qb5 QT Qag Qan Qah QQ Qai Qaf QJ Qcw QaR QN QG Qb48 QhW Qh9.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb5 Qas QZ QT QJX QJs QU Q2G Qb3 QaE QQ Qac Qek QJ QcG Qae Qa0.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas QZ QT QU Q2G Q3u Qb3 QaE QQ Qac Qek QJ Qab Qaj Qca5 Q7P QcG QkS QPC Qae Qby QFq QxM.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qby QaR Qb5 QQ QN QT Qap QcG Qaj QbN4 Qab QaU QcK QJ Qaf QY Qf2 QdF Qak Qac Qae Qad QU.
Import panProps.
Import Qcb6 Qx9 Qca.
Import HostMemory.
Import QbMu Q1B QcHe Qdv QbM2 QkY Qai Qek Qw2 Qas QG.
Import QOt QY1 Q5l Qcjn QcbA QckM Qcjy QxH Qx7 Qio QcG Q08 Qca5 Qca6 Qb49 Q9K Q22 QAD Qclc Qcld QSb Qcle Qeh QdZ Qaz QcHE.
Section Words.
Context {Yjm:MessageWords}.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition fee_rows(msg tx log fence:word 64)(s:T):=YeV tx log s/\(untouched_message msg)s tx fence.
Definition with_count rn(s:T):T:=set_globals(globals s|+(journal_key,ValWord rn))s.
Lemma with_count_same rn(s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->with_count rn s=s.
Proof.
intro H;unfold with_count.
assert(E:globals s|+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.
Lemma with_count_key rn(s:T)key:key<>journal_key ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intro N;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|reflexivity]. Qed.
Lemma with_count_heap_frame rn(s t:T)hp top:table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros[H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold Yn in*;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.
Lemma with_count_tables rn(s:T)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->Y7(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h&_&_&_&Ptr&Al&Max&_).
refine(YuI s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold Yn;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.
Lemma fee_rows_growth(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros G Own[H E A Span B U D By W]Below Count(Fee&St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below Count(message_words_low s t bs tx msg fence first owns hp G H(fun a Fit _=>W a Fit))Fee St).
Qed.
Lemma counted_growth rn(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->fee_rows msg tx log fence(with_count rn s) ->fee_rows msg tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top(with_count_tables rn s _ _ _ _ _ _ G)Own(with_count_heap_frame rn s t hp top F)Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.
Lemma fee_rows_same(s t:T)bs tx log msg fence first owns:w2n log+YP<=w2n tx ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros Below G Own Eq D B(Fee&St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.
  Local Definition read_calls:=Eval vm_compute in call_closure 5000[](Qeh.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\ Qag.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows msg tx log fence en ->fee_rows msg tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yaf _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yao _ _(proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
assert(KeyOwn:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YP)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter nonce_getter_checked(fun s=>fee_rows msg tx log fence(with_count rn s))mid val _ _ _ Me Run Time(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)en key pl D U P Nib Sponge Bl Arr Floor Origin Root(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(Ybz getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yaf _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)Inside)as(Kb&_).
rewrite(Qag.Yao _ _(proj1 read_count_check)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(Yepu getter en call(or_intror(or_introl eq_refl)) (proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YF7 YX8]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y7l getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y7l getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaL dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yaf _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At)as(Kb&_).
exact(Qag.Yao _ _(proj1 read_count_check)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YkW x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YFt x z a v(proj1 Mx));[|exact Ev].
apply(YFE input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yie child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g Yr6 child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yao _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YE bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.
Theorem commit_journal(en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->YbC en log ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->fee_rows msg tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo(J&Cap)Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg tx log fence s).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((St&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YFx s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YYF s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem].
- refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region Data Dom Byte W). }
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yj z)tx fence);now rewrite E|split].
- exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym2 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
assert(Names:YbC u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(YeqM en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo(proj1 Names) (proj2 Names)C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzr en u tx Code Visit Ts)as(tab&arg&val&_&Slot&Tab&K1&Value).
pose proof(Yzb en u key Code Key Visit)as K0.
change(Ya u(strlit "key")key)in K0;unfold Ya in K0,K1;rewrite K0 in K1;injection K1 as<-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns Yxp tab key val value Mu Region ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)ltac:(apply Base;left;left;left;right;right;right;left;right;auto)Names Before After ltac:(unfold Yxp,tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot ltac:(left;reflexivity)Q Tab K0 Value(proj1 R)Eval(proj1 W)(proj2 W)).
- pose proof(YSH u v value Mu(YenI u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y3J en t P ret Map Run Lift Same Writers(conj Rows(conj Init Fee))).
Qed.
Local Lemma move_returns:YeU(strlit "get_account")=true/\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en t:T)ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycg 20 owns sender ->Ycg 20 owns recipient -> (forall u,reached move en commit u ->YbC u log) ->YbW bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->fee_rows msg tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL&LB&BA&AT&AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
assert(Below:w2n log+YP<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg tx log fence s).
set(R:=fun x:T=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Strong v).
{ intros u v h top Mu(Rows&Ru&Fu)Frame A I0 J.
split;[exact(YRq u v bs tx msg fence first _ h top(proj1 Ru)Area Frame Rows)|split].
- exact(YhJ u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1 Ru)Region Frame Below J Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows&Reg&Fu).
pose proof(YaP _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,Ya u(strlit "addr")key/\Ycg 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YLI en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YId en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v(YI _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u key pl D U P Nib Sponge Bl Arr Floor O To(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia)Room(fun _ E=>False_ind _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&New&_).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia)Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Mu Addr Operand Sub Room BL Below ltac:(lia)ltac:(lia) (Names u At)Reg Rows Ex Fu). }
apply(Extract t);refine(Yive en t R ret M(Intro en M(conj InitialRows(conj Init Fee)))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Words.
End Qcm0.
Module Qcm1.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QcD Qe5 Qab Q4x QN Qat Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qhe QmO.
Import Qby QSE.
Lemma Yivr(s t:S)bs hp top w item:table_heap_frame s t hp top ->w2n bs<=w2n hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yay s w item ->Ycm s w bs ->forall v q,Yay t v q ->Yay s v q.
Proof.
intros Frame End Key L P v q Q.
destruct(live_placed_at_open s t bs hp top w item Frame End Key L P)as(Z&_).
destruct(live_cache_unique t v q w item Q Z)as(-> & ->);exact L.
Qed.
End Qcm1.
Module Qcm2.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qav QG2 QHj QG Qbd QaH QYM QZ Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcG Qby QaG Qck QaM QY Qab Qaj QaU QJ Qaf QG QN QT Qae Qai Qap QaH Qau.
Import Q1X QbL QQa Qcln QclD QJm QSj Qb1c QSE QAm Qx9 QaE Qaa.
Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Lemma unique_prepared_driver(sys s t:S):code sys=Yi ->reached prepared sys driver s ->reached prepared sys driver t ->s=t.
Proof.
destruct driver_unique_tables as(Closed&Inv&_).
assert(Body:excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names YDi)prepared=true)by(vm_compute;reflexivity).
assert(Hit:driver_mark driver=true)by reflexivity.
intros C A B.
set(mark:=driver_mark)in*;set(outside:=outside_driver)in*;set(root:=prepared)in*;set(p:=driver)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaR(fun q=>negb(separated mark outside q)) (outside_names YDi)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdZc mark outside Closed root sys p s(YUw mark outside Closed root sys p s C Safe A Live)Hit C p t(YUw mark outside Closed root sys p t C Safe B Live)Hit)).
Qed.
Import QcD Qcm1.
Section Origin.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Theorem creation_start_origin input ctxt s0 k post head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prepared post ->lower<=clock last ->YF post frame ->wide packet(w2n stop-w2n packet) ->wide fence(w2n first-w2n fence) ->w2n msg+176<=w2n packet ->w2n log+YP<=w2n tx ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->live post ->creation_prepared after msg tx log fence frame wide post ->reached prepared post driver head ->exists launch en mid rv,reached prepared post Ycj launch/\ lower<=clock launch/\Yj en=Yj launch/\ reached prepared post(Yh guestFn_frame_start)en/\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\ lower<=clock mid/\Yj head=Yj mid/\Yfnh en frame/\ live en/\creation_prepared after msg tx log fence frame wide en.
Proof.
intros D Init U P Root Cut Active Packet Fence Room Below Run L(Fee&Fields&Words&Back&Band)At.
destruct(Ycd _ _ _ U P)as(Up&Sp).
pose proof(Yfnj input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)D)as Step.
rewrite<-Init in Step.
destruct(Step Up Sp Root Cut Active(proj1 L)Packet Room Run)as(launch&en&mid&rv&actual&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&Link&Geometry&Quiet).
assert(Code:code start=Yi)by(rewrite Init;exact(evaluate_decls_functions _ guestAst s0 D)).
pose proof(unique_prepared_driver post head actual(YN _ _ Code _ _ Root)At(reached_trans _ _ _ _ _ _ Visit Head))as ->.
pose proof(reached_trans _ _ _ _ _ _ Visit Entry)as To.
pose proof(YaP _ _ _ _ To)as Time;rewrite Run,InitRun in Time;cbn[snd]in Time.
exists launch,en,mid,rv;refine(conj Visit(conj _(conj In _))).
{ pose proof(Y34 _ _ _ _ Entry);pose proof(evaluate_clock _ _ _ _ InitRun);lia. }
refine(conj To(conj InitRun(conj(N.le_trans _ _ _ Cut Time)(conj Fh(conj Geometry _))))).
pose proof L as(Reg&Cold&Cache).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite(proj1 Cells))Cold Cache)as(CL&PL).
split;[exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL) (process_exit_frame start launch en _ _ _ _ _ _ _ In PL)))|].
split.
- refine(YMl _ _ _ launch en In _).
exact(Qclf.fee_rows_growth post launch bs tx log msg fence first wide h h(proj1 Reg)Fence HF Below ltac:(now rewrite(proj1 Cells))Fee).
- split;[exact(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide post launch en h frame L HF In Link Fields)|].
split.
2:{ split.
{ intros w item Live;apply Back.
destruct Cold as(v&q&_&Place&L0&_).
pose proof(proj1 Reg)as(g&_&_&_&Hp&_&_&B&F&M&J&End&_).
pose proof(table_heap_before _ _ _ _ HF)as Hp0.
unfold Yn in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as<-.
exact(Yivr post launch bs h h v q HF ltac:(lia)ltac:(now rewrite(proj1 Cells))L0 Place w item(Ypm en launch w item Live(f_equal Yx(eq_sym In)) (f_equal memaddrs(eq_sym In))(f_equal be(eq_sym In)))). }
intros a W;rewrite<-(Band a W);destruct W as(_&_&b&len&O&C);exact(Older b len a O C). }
intros i Fit;rewrite<-(Words i Fit).
pose proof(proj1 Reg)as(hp&_&_&_&_&_&_&_&_&Fm&Mf&_).
unfold Yl;apply(Older _ _ _ Fence);unfold YD.
rewrite Yq by(pose proof(w2n_lt packet);lia);lia.
Qed.
End Origin.
End Qcm2.
Module Qcm3.
  Import QYy QZy QhA.
Import QaD Qas Qaz.
Import QUS Q0q Qgk QbL QcK QXH Qag Qaq QGS QJ QVV Qw2 QJm Qx9 Qcb8 Qdv QAD.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qa4 QxH Qb3 QaG Qah QQ QaH Qgk QAi Qac Qai QMz QWK Qd8 QJ QaU Qab Qaj QQt QcG QQa QkY QbL QfF QY QN QG Qae Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV QdI Q0G Qap.
Import alignment.
Import QcbK QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE Qx9 QOt QSR Q5T QY1 Q5l QxH Qio QbnU Qxd Qclf Qclz Q22 Qcm0.
Import Qaf Qj9 Qf5 QXv QdF Qcm2 Qcln QclD QQa QAD.
Section Words.
Context {Yjm:MessageWords}.
  Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in reached QG.entry_call start prologue p ->YF p child ->YH child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->forall site x args b ls rt r y,reached prologue p site x ->YJ site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(wd&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_& (_&_&_&tab&_&_&_&_&Value&Span&_) & (_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yl in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(Y1W x y(strlit "run_precompile")args Yia ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygy4 input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yr3 ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];exact(Yao _ _ Cl(Yia,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YE bs) (w2n wd)Le BsKey KeyLog(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(Ylb _ _ _ _ _ _ _ _ _ _ _))Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl))Fee St).
Qed.
Local Lemma count_kept_at_start:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::Ysi)=true.
Proof. vm_compute;reflexivity. Qed.
Import QdZ Qan.
Theorem creation_started_journal input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(post x en mid head:state 64 HostMemory.HostMemory)child rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Live:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->YbW bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->QkY.wrapper_packet_origin start cut prepared post msg packet -> (forall q,reached prepared post(Yh guestFn_modify_state_commit)q ->YbC q log) ->reached QG.entry_call start prepared post ->reached prepared post Ycj x ->cut<=clock x ->Yj en=Yj x ->reached prepared post(Yh guestFn_frame_start)en ->evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->cut<=clock mid ->Yj head=Yj mid ->Yfnh en child ->Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg tx log fence en ->Live head/\fee_rows msg tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head(EvEn&Fr&Empty&rec&Name&Low&Gap)Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Ycj x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(reached_trans _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YF x child)by(unfold YF in*;now rewrite<-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite<-Gen.
enough(Live mid/\Rows mid)as(Lm&Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(YkC en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeE4 en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::Ysi)count_kept_at_start ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(YhJ en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycd _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(Yivq Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu&Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu&Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl))Fu).
constructor;[exact Ph|unfold Yn;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaP _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial(f_equal Yx SameU) (f_equal memaddrs SameU) (f_equal be SameU)Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:QkY.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qcb8.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RootEn Site)O(fun q R=>Names q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YWO(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yiht input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YhJ x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(Yiha Step u z0 r cut _(path_mapped _ _ _ _ Me Site) (conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:QAD.wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj(N.le_trans _ _ _ C0(N.le_trans _ _ _ Bound(N.le_sub_l _ _)))(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yao _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.
End Words.
End Qcm3.
Module Qcm4.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QG2 QHj Qbd QaH QYM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcG Qby QaM Qab QJ QN QT Qap QaH.
Import Qcln QclD QJm QSj QSE QAm Qx9.
Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QfF QboR QiB QYM.
Lemma Yivs(sys post:S):code sys=Yi ->reached YaA sys prepared post ->evaluate(preparation,sys)=(None,post).
Proof.
intros C Path.
destruct(Ygzp sys post C Path)as(mid&Run).
enough(post=mid)as ->by exact Run.
assert(Other:reached YaA sys prepared mid).
{ change(reached(Seq Skip(Seq preparation prepared))sys prepared mid).
eapply reached_child;[|apply seq_right_run;exact Run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct prepared_unique_tables as(Closed&Inv&_).
assert(Body:excludes_site(fun q=>negb(separated YbNZ Y5X q))(outside_names YDi)YaA=true)by(vm_compute;reflexivity).
assert(Hit:YbNZ prepared=true)by reflexivity.
set(mark:=YbNZ)in*;set(outside:=Y5X)in*;set(root:=YaA)in*;set(p:=prepared)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaR(fun q=>negb(separated mark outside q)) (outside_names YDi)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdZc mark outside Closed root sys p post(YUw mark outside Closed root sys p post C Safe Path Live)Hit C p mid(YUw mark outside Closed root sys p mid C Safe Other Live)Hit)).
Qed.
End Qcm4.
Module Qcm5.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZa QaEp Qv7 Qbf Qdb Qdg Qdx QbK QZJ Qch Qap Qea QaK Qam QZ QU Qcu Qag QJ Qaf Qac QQ QN QT Qc9 Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import Qar6 Qad7 Qaa QaG Qad8 QdT QbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgk Q2A Q0u QeW Qap QQ QT QN QJ QU QZ Qab QHK QyN QaH Qdg Qaf Qv7 Qag Qcu Qac Qaa QcK Q17.
Open Scope N_scope.
Import QaG QzZ Qgk Qap QbQ Qch.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZa QaEp Qv7 Qbf Qdb Qdg Qdx QbK QZJ Qch Qap Qea QaK Qam QZ QU Qcu Qag QJ Qaf Qac QQ QN QT Qc9 Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import Qar6 QaG Qad8 QdT QbF QaH Q2A QeW Qad7 Qcju Qcjw QyN Qmv Qc9 Qab QkY QS7 QcbK QYy QZy QhA QcbE QcbF Qas QUS Q0q Qgk Qaa QcK QXH Qv7 Qcu Qak Qag QGS QJ QbK Qch QJm Qx9 Qcb8 QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch QU QaG QQ QaH Qdg Qgk QAi Qac QJ Qab QQt QcG QkY QfF QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Qap QkY QS7 QYy QZy QhA Qas QUS Q0q Qgk Qaa QcK QXH Qv7 Qcu Qak Qag QGS QJ QbK Qch QJm Qx9 QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch QU QaG QQ QaH Qdg Qgk QAi Qac QJ Qab QQt QcG QkY QfF QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Qap QYy QZy QhA Qas QUS Q0q Qgk Qaa QcK QXH Qv7 Qcu Qak Qag QGS QJ QbK Qch QJm Qx9 QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch QU QaG QQ QaH Qdg Qgk QAi Qac QJ Qab QQt QcG QkY QfF QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Qap Qckm Qdg.
Open Scope N_scope.
Import Qcjx Qcji Qcjy Q2A.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Definition link_field(ev a:word 64):=exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Lemma link_field_offset ev a:link_field ev a ->exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Proof. exact(fun H=>H). Qed.
Lemma link_store {F}(s t:state 64 F)ev a e off:YH ev ->YF s ev ->link_field ev a ->(off=192 \/off=200) ->Qad7.word_locals s ->word_value e=true ->evaluate(Store(YfP(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(_&Bound&_)Current Field O Loc One Run.
destruct(link_field_offset _ _ Field)as(i&I& ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite Yq by lia;reflexivity).
destruct(YMV _ e s t None(ev+n2w off)%w 8(YdQ s _ ev off Current)ltac:(rewrite Addr;lia)ltac:(intros v V;rewrite(Yd9k s e v Loc One V);reflexivity)Run)as(_&Keep).
apply Keep;unfold Ymy;rewrite Addr;rewrite Yq by(cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem depth_prepare_link_field {F}(en t:state 64 F)ev msg ret a:mapped en ->YF en ev ->Yl en ev 112=panSem.Word msg ->Yer ev ->YH ev ->w2n msg+176<=scratchStart ->link_field ev a -> (forall p s,reached Ya4 en p s ->Qad7.word_locals s) ->YdyV en a ->evaluate(Ya4,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i&I& ->);destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@YnW F a(memory en a)).
assert(Plan:Yez Ya4 en P Ya4).
{ refine(YAr Ya4 en P(YyH a(memory en a))Y21 YbRE _ _ Ya4 direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold Y21 in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+apply(YyH _ _ s z);[|exact Prior].
exact(YdJ no_reads Yh3 p Pure s z outcome(proj1 Ms)Eval).
+apply YbRD in Stores;unfold P,YnW in*.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)Ya4 en p s(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YNe _ _ _ _ _ Eval Flow)as ->.
*rewrite(link_store s z ev a(Var Local(strlit "used"))200 Fr Current Field(or_intror eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*rewrite(link_store s z ev a(panLang.Const(n2w 0))192 Fr Current Field(or_introl eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YbpQ en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yl s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(Yfl s ev 72 w Current Slot Read)as Value.
destruct(YbT s z _ _ _ _(Ybj s _ msg(n2w 48)LocalMsg)Value Eval)as(_&_&Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YxH in Eq by(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+unfold P,YnW in*.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yal s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(YyH _ _ s z);[|exact Prior].
exact(YdJ _ Yh3(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End Qcm5.
Module Qcm6.
  Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import QZ QT Qag Qch QcS Qca Qea QdX Qj5 Qil Qaa QiK QaG Qah QnN Qg4 QmD Qn2 QbP QaV QQ QbF QaH QlX Qac Qai Qbr Qf5 QmV QjF QdI Qna Qd8 QiX Qaf QeW QJ Qab Qgz Qck QY QN QG Qj9 Qng Qk1 QfP Qip Qak QaA Quf QhQ QcTR QcTQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbC7 QbCE QbX1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yivt input ctxt s0 k cut x en r fin ev rec a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(cut+1) ->Yih start cut ->Yit start cut ->cut<=clock x ->reached QG.entry_call start Ycj x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yj en=Yj x ->evaluate(prologue,en)=(r,fin) ->Yah r ->cut<=clock fin ->YfGj ev a ->w2n ev<=w2n a ->memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiQN input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YN _ _ C0 _ _ Site).
destruct(Yl en ev 112)as[msg]eqn:Ptr;destruct(classic(YiP en msg))as[Quiet|Busy].
- exact(YgM8 input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(YiQP input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YxH;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:Yhy en ev(rec+n2w 16)%w).
{ apply(YuF x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ydyb start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(Scopes:forall w,scratchStart<=w2n w ->YeK(w2n w)(globals en) ->YxS en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
refine(YfRz input ctxt s0 k en fin r ev(rec+n2w 16)%w a cut D Site Even Fr FreshEn ltac:(lia)ltac:(lia)High Run Flow TimeFin _ _).
+intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:YeK(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
+intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YN _ _ Ce _ _ AtY).
assert(Target:b=Yia)by(rewrite(Qca.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YfGz input ctxt s0 k site y args ls rt ev a o z D(QY.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y5R a Above)Eval Good).
Qed.
  Theorem Yivu input ctxt s0 k lower(x y:state 64 HostMemory.HostMemory)ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1+1) ->Yih start(lower+1) ->Yit start(lower+1) ->reached QG.entry_call start Ycj x ->YF x ev ->lower+1<=clock y ->evaluate(Qck.start_call,x)=(None,y) ->forall i,List.In i[16;112;168;176] ->Yl y ev i=Yl x ev i.
Proof.
intros D start U P Setters Auth Sites At E Time Call i Ii.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(Y0a input ctxt s0 k lower x ev D U P At ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Ye8 input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 Mx);apply(Ycr x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
assert(Wide:w2n ev+280<=18446744073709551616)by(destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;lia).
assert(Ib:i<=232)by(cbn in Ii;intuition lia).
set(a:=(ev+n2w i)%w).
assert(Outside:Yfq ev rec a).
{ split;[intros j K Eq;unfold a in Eq;apply(f_equal w2n)in Eq;cbn in K,Ii;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|intro Eq;unfold a in Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
change(memory y a=memory x a).
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(Yerq _ _ _ _ _ Call)).
pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*.
change(memory last a=memory en a).
destruct(classic(YkC x ev))as[Q|B].
+exact(proj2(Yd8z en last ev rec ret Mx Empty E Cur Fr Gap Q Body)a Outside).
+assert(Entry:reached Ycj x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->Yj pen=Yj en ->evaluate(prologue,pen)=(rr,z) ->Yah rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(Ya7 _ _ _ _ _ _ _ _ Sub Body Do)as T.
assert(Hi:w2n ev<=w2n a)by(unfold a;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
refine(Yivt input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur(QY.reached_trans _ _ _ _ _ _ At(QY.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
cbn in Ii;destruct Ii as[<-|[<-|[<-|[<-|[]]]]];[left;right;exists 16;split;[tauto|reflexivity]|right;exists 112;split;[tauto|reflexivity]|left;right;exists 168;split;[tauto|reflexivity]|left;right;exists 176;split;[tauto|reflexivity]]. }
exact(proj2(Y4x en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End Qcm6.
Module Qcm7.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import QG2 QHj QG QaH QcA Qib QZ Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcG Qby QawY QaG Qck QaM QY Qab QJ Qaf QG QQ QN QT Qah Qai Qap QaH Qac Qg4.
Import Qcln QclD QJm QSj Qb1c QSE QAm Qx9 Qaa.
Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QiB.
Import QaB Qak Qcm4 Qcm2 Qcll QcJ Qgk Qbj QcA Qib QfF.
Import panLang.
Local Opaque evaluate Yi guestAst.
Theorem Yivv input ctxt s0 k lower(post last head finish:S)child out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start prepared post ->YF post child ->evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last) ->reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->exists x y,reached QG.entry_call start Ycj x/\YF x child/\ evaluate(Qck.start_call,x)=(None,y) /\Yj head=Yj y/\lower+1<=clock y/\ (forall i,List.In i[16;112;168;176] ->Yl x child i=Yl post child i).
Proof.
intros D start U P Root Active Run Visit DriveRun Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(Yivg _ _ _(YN _ _(proj1 Mp)_ _ Visit)DriveRun)as Time.
pose proof(Y34 _ _ _ _ Visit)as Top.
destruct(Yhh _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared post)Run)as(s&t&Path&To&_&Actual).
pose proof(path_mapped _ _ _ _ Mp To)as Ms.
destruct(YaG Qck.start_call Yqq s t _ eq_refl Actual)as(next&Call&Tail).
assert(Step:reached Ycj s Yqq next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaG drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Ydh next back None _ _ Drive)as(q&ds&rt&out0&last0&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(actual:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Ycj s driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
pose proof(unique_prepared_driver post head actual(proj1 Mp)Visit(reached_trans _ _ _ _ _ _ To Rhead))as Heq.
assert(T:lower+1<=clock next).
{ rewrite Heq in Time;change(clock finish+2<=clock next-1)in Time;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root To)as RX.
destruct(YeFv input ctxt s0 k lower post s D U P Root ltac:(lia)Path)as(Gl&_).
assert(A:YF s child)by(unfold YF;now rewrite Gl).
exists s,next;refine(conj RX(conj A(conj Call(conj _(conj T _))))).
- rewrite Heq;reflexivity.
- destruct(Y0a input ctxt s0 k lower s child D U P RX ltac:(pose proof(evaluate_clock _ _ _ _ Call);lia)A)as(rec&Fr&Cur&Low&Gap).
rewrite Gl in Cur.
destruct(YfS _ _ _ _ _ Path)as(atmark&Prefix&Data).
destruct(YXY post atmark rec(proj1 Mp)Cur Prefix)as(_&Words).
intros i I;unfold Yl;rewrite<-(f_equal fst Data:memory atmark=memory s);apply Words.
destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi.
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
End Qcm7.
Module Qcm8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qbf Qv7 QZ QT Qag Qch QU QyN QbQo QsQ Q2A Qar6 QZa QPj Qea Qaw QcK Qcu Qaa QbQ Qap QaK Qam Q1e QbI QaG Qah QaI QaQ Qad7 QQ QaH QZJ Qad8 Qdg Qakg Qgk QbBB QdT Qac Qai Qay Qbr QS8 Qig Qmr Qaf QeW Qaq QJ QaU QbK Qaj QhQ Qcjy QcT3 QcT4 QcTS Qdx QaEp Q1W Qdb Qlz QY QN Q17 Qln QG Qao Qc9 Qak QcI.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Definition link_field(ev a:word 64):=exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Lemma link_field_offset ev a:link_field ev a ->exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Proof. exact(fun H=>H). Qed.
Lemma link_store {F}(s t:state 64 F)ev a e off:YH ev ->YF s ev ->link_field ev a ->(off=192 \/off=200) ->Qad7.word_locals s ->word_value e=true ->evaluate(Store(YfP(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(_&Bound&_)Current Field O Loc One Run.
destruct(link_field_offset _ _ Field)as(i&I& ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite Yq by lia;reflexivity).
destruct(YMV _ e s t None(ev+n2w off)%w 8(YdQ s _ ev off Current)ltac:(rewrite Addr;lia)ltac:(intros v V;rewrite(Yd9k s e v Loc One V);reflexivity)Run)as(_&Keep).
apply Keep;unfold Ymy;rewrite Addr;rewrite Yq by(cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem depth_prepare_link_field {F}(en t:state 64 F)ev msg ret a:mapped en ->YF en ev ->Yl en ev 112=panSem.Word msg ->Yer ev ->YH ev ->w2n msg+176<=scratchStart ->link_field ev a -> (forall p s,reached Ya4 en p s ->Qad7.word_locals s) ->YdyV en a ->evaluate(Ya4,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i&I& ->);destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@YnW F a(memory en a)).
assert(Plan:Yez Ya4 en P Ya4).
{ refine(YAr Ya4 en P(YyH a(memory en a))Y21 YbRE _ _ Ya4 direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold Y21 in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+apply(YyH _ _ s z);[|exact Prior].
exact(YdJ no_reads Yh3 p Pure s z outcome(proj1 Ms)Eval).
+apply YbRD in Stores;unfold P,YnW in*.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)Ya4 en p s(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YNe _ _ _ _ _ Eval Flow)as ->.
*rewrite(link_store s z ev a(Var Local(strlit "used"))200 Fr Current Field(or_intror eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*rewrite(link_store s z ev a(panLang.Const(n2w 0))192 Fr Current Field(or_introl eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YbpQ en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yl s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(Yfl s ev 72 w Current Slot Read)as Value.
destruct(YbT s z _ _ _ _(Ybj s _ msg(n2w 48)LocalMsg)Value Eval)as(_&_&Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YxH in Eq by(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+unfold P,YnW in*.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yal s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(YyH _ _ s z);[|exact Prior].
exact(YdJ _ Yh3(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
  Theorem Yivw input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiPL start lower ->forall s en fin ev rec v,reached QG.entry_call start preparation s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation s Ya4 en ->Yx en=Yx s ->evaluate(Ya4,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->forall a,link_field ev a ->memory fin a=memory en a.
Proof.
intros D start U P Setters Raw prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(Yas _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yd80 input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YF en ev)by(unfold YF in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yl en ev 112=panSem.Word msg)by(unfold Yl in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
assert(Auth:forall cell,cell=(ev+n2w 112)%w \/link_field ev cell ->YfAX en msg cell).
{ intros cell Choice te count Te Cnt Pos entry Deleg site s f args b ls rt Hits Here Class Enter.
assert(Off:exists i,List.In i[16;112;168;176] /\cell=(ev+n2w i)%w)by(destruct Choice as[->|F];[exists 112;split;[cbn;auto|reflexivity]|exact(link_field_offset _ _ F)]).
destruct Off as(i&Off& ->).
assert(Roof:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(YfW9 YcL entry b _ _(Ybz _ _ _ _ _ _ _ _ _ Hits Here Enter)).
refine(YiPK input ctxt s0 k en entry ev msg _ D(Raw prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Cut))))Hit Deleg(preparation_depth_arenas start prep en lower M(Yaa _ _ _ D)U P Site Time Same)A(proj1 Fr)Cells V Ext _ _ _).
- rewrite Yq by(cbn in Off;intuition lia);pose proof(proj1 Fr);lia.
- apply(Yg3m start en rec _(proj1 M)Hit);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yq by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia. }
assert(Init:Qad7.word_locals start).
{ change(Qad7.word_locals s0);eapply YfAR;[exact D|apply Yd9b]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i&Fits& ->);rewrite Yq by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(link_field_offset _ _ Field)as(i&Fits& ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached Ya4 en p s ->YJ p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/cell=a ->YfJ b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(YfAY input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yq by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(depth_prepare_link_field en fin ev msg v a Me A V Cells Fr Ext Field);[| |exact Run].
- intros p x At;exact(proj1(Yd9i QG.entry_call start p x(proj1 M)eq_refl Init(reached_trans _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YFB in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+exact(Yh0 body(set_locals ls(dec_clock x))a(YN _ _ C _ _ At) (Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(YN _ _ C _ _ At)Enter)r z Body).
+pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in*.
assert(R:reached Ya4 en YaN entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yl x ev 112=panSem.Word msg).
{ apply(YbpX en x ev msg site args C V);try assumption.
apply(YbpZ en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(Yde6 start prep en entry lower ev rec a M(Yaa _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(pose proof(YiPR _ _ _ _ _ _ _ _ Run R Body);lia).
exact(YfAT input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away(YbrI entry a _(path_mapped _ _ _ _ Me R)Ord) (Yd66 input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.
Theorem Yivx input ctxt s0 k lower(p s:state 64 HostMemory.HostMemory)ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->reached QG.entry_call start preparation p ->opened_child_layout p ev ->evaluate(preparation,p)=(None,s) ->lower<=clock s ->forall i,List.In i[16;112;168;176] ->Yl s ev i=Yl p ev i.
Proof.
intros D start U P Setters Auth Site Lay Run Cut i I.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
destruct(Yaz YA preparation p)as(work&W).
destruct(YDx p s work(proj1 Mp)Run W)as[(Same&_)|(depth&fin&v&j&_&Entry&Body&_&Same&_&_&To)].
- unfold Yl;now rewrite(f_equal fst Same:memory s=memory p).
- destruct Lay as(Fr&Act&rec&Cur&Gap).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
pose proof(Yivw input ctxt s0 k lower D U P Setters(proj2 Auth)p depth fin ev rec v Site Act Cur Fr Gap To Entry Body ltac:(lia) (ev+n2w i)%w(ex_intro _ i(conj I eq_refl)))as Keep.
unfold Yl;rewrite(f_equal fst Same:memory s=memory fin),Keep;now rewrite(f_equal fst Entry:memory depth=memory p).
Qed.
  Theorem Yivy input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->YfAL start lower.
Proof.
intros D start U P Setters(_&Ret).
exact(YiQU input ctxt s0 k lower D U P Setters(YiQW input ctxt s0 k lower _(fun ev a H=>or_introl H)D(YiQX input ctxt s0 k lower D U P Ret))).
Qed.
End Qcm8.
Module Qcm9.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import QG2 QHj QG QaH QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcG Qby QaG Qck QaM QY Qab QJ Qaf QG QQ QN QT Qah Qai Qap QaH Qac.
Import QbL Qcln QclD QJm QSj Qb1c QSE QAm Qx9.
Import HostMemory.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QiB.
Import Qcm4 Qcm2 Qcll Qcm6 QcJ Qgk QcHV Qag Qb2 QboR QfF.
Import panLang.
Local Opaque evaluate Yi guestAst.
Import Qcm7 Qcu QcHV QbKo QZ QcJ Qcm8 Quf QeW.
Theorem Yivz input ctxt s0 k lower(p post last head finish:S)child out msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->reached QG.entry_call start YaA p ->opened_child_layout p child ->Yl p child 112=panSem.Word msg ->Ybi p child msg ->reached YaA p prepared post ->YF post child ->evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last) ->reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish -> (forall i,List.In i[24;32;152;160] ->Yl head msg i=Yl p msg i) ->YF head child/\Yl head child 112=panSem.Word msg/\Ybi head child msg/\ Yl head child 16=panSem.Word(n2w 0).
Proof.
intros D start U P Seeds Rp Layout Link Links To Active Run Visit Drive Cut Words.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Rp To)as Root.
pose proof(Yivs p post(YN _ _(proj1 M)_ _ Rp)To)as Prep.
pose proof(reached_trans _ _ _ _ _ _ Rp(YrU p))as Site.
destruct(Ycd _ _ _ U P)as(Up&Sp).
destruct(Seeds lower(N.le_refl _))as(Setters&Auth&Busy&_).
destruct(Seeds(lower+1)ltac:(lia))as(_&Auth1&_).
pose proof(Yivg _ _ _(YN _ _(YN _ _(proj1 M)_ _ Root)_ _ Visit)Drive)as T.
pose proof(Y34 _ _ _ _ Visit)as T0.
pose proof(Yivx input ctxt s0 k lower p post child D Up Sp(YiC _ _ Setters)Auth Site Layout Prep ltac:(lia))as Prepared.
pose proof(YhpE input ctxt s0 k p child D Site(proj1(proj2 Layout)))as Zero.
destruct(Yivv input ctxt s0 k lower post last head finish child out D Up Sp Root Active Run Visit Drive Cut)as(x&y&RX&ActiveX&StartRun&Head&Time&Snapped).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(Yivu input ctxt s0 k lower x y child D Up Sp(YiC _ _(YiC _ _ Setters))Auth1(Y4F start lower(lower+1)ltac:(lia)Busy)RX ActiveX Time StartRun)as Started.
assert(All:forall i,List.In i[16;112;168;176] ->Yl head child i=Yl p child i).
{ intros i I;rewrite<-(Prepared i I),<-(Snapped i I),<-(Started i I);unfold Yl;now rewrite(f_equal(@memory _ _)Head:memory head=memory y). }
split.
{ unfold YF;rewrite(f_equal(@globals _ _)Head:globals head=globals y).
pose proof(Yao _ _(proj1 active_writer_table)(Qck.start_call,x)(proj1 Mx)eq_refl _ _ StartRun)as K;rewrite K;exact ActiveX. }
split;[rewrite All by(cbn;auto);exact Link|].
split;[|rewrite All by(cbn;auto);exact Zero].
destruct Links as(A&B);unfold Ybi in*.
change(theWord(Yl p child 168)=theWord(Yl p msg 152))in A;change(theWord(Yl p child 176)=theWord(Yl p msg 160))in B.
change(theWord(Yl head child 168)=theWord(Yl head msg 152) /\theWord(Yl head child 176)=theWord(Yl head msg 160)).
rewrite !All,!Words by(cbn;auto);exact(conj A B).
Qed.
End Qcm9.
Module QcmA.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaD QZ Qdv Qat QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QcU1 QfI QLN Qai QJ QaH QG QY QaR.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qclk Qckt Qcjf QcJ QbL QJm Qx9 Qqg Qe9 QmH QSR QaG Qa2 Qaz.
Import Qclm QfF Qb6c Qb6g QQt QcbK.
Import lemmas.
Local Opaque evaluate guestAst.
Import QclD Qcln Qcm3 Qcm2 Qb3 Qas QkY Qan QdZ Q22 Qcm9 QbKo QclW Qgk Qb1c Qap QU.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_layout:=forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head -> (~YB2 head ->~YCI head ->YAP head dir(w2n tx) /\YMW head dir).
Theorem creation_launch_with_layout input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->YbW bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->wrapper_packet_origin start lower YaA after msg packet -> (forall p q,reached YaA after p q ->YbC q log) ->reached QG.entry_call start YaA after ->lower<=clock last ->opened_child_layout after frame ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->Yl after frame 112=Word msg ->Y7 after bs tx msg fence first wide ->creation_launch_layout ->creation_launch_facts start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Open Child Msg Link Tables Layout post To Run Active Live Ready head finish out Visit Body Time AtHead.
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto)ltac:(apply Cover;left;right;auto)Room ltac:(destruct Geo as(_& ? & ? & ? &_);lia)Run Live Ready Visit)as(x&en&mid&rv&PX&Tx&In&At&Ev&T&H&Geometry&Initial& (Fee&St) &Fields&Words&_).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o&l&ret&V&E&Ex&C&N&Hp&Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
set(W:=(fun i v=>v=Yl after msg i):MessageWords).
assert(K:@words_kept W msg en).
{ intros i Hi;exact(Words i(proj2(message_offset_bound i Hi))). }
pose proof(@creation_started_journal W input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide post x en mid head frame rv D)as Step.
rewrite<-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room Cover Origin(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ To R))Rp PX Tx In At Ev T H Geometry Initial Fields(conj Fee(conj St K)))as(_&F&S0&WordsH).
refine(conj F(conj S0(conj WordsH _))).
intros NS NM.
destruct(Layout post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM)as(Limit&Cache).
refine(conj Limit(conj Cache _)).
destruct(Ycd _ _ _ U P)as(Up&Sp1).
pose proof(Yivz input ctxt s0 k lower after post last head finish frame out msg D)as Cells.
rewrite<-Init in Cells.
refine(Cells U P Seeds Root Open Link _ To Active Run Visit Body Time WordsH).
pose proof(YivP input ctxt s0 k lower after frame msg D)as Links.
rewrite<-Init in Links.
refine(Links Up Sp1 Root _ Child Msg _(Yfnl after bs tx msg fence first wide Tables)).
- pose proof(Y34 _ _ _ _ To);pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Tables as(hp&_&_&_&_&_&High&_&_&_&Mf&End&_).
change(w2n hp<=scratchStart)in High;lia.
Qed.
End Replay.
End QcmA.
Module QcmB.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QdO Qb5 Qld QeB QlO QQ Qau Qat Qae Qa9.
Open Scope N_scope.
Import QvB Qby.
Import QxT Qla QlT.
  Lemma Yiw0 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence packet stop area:mapped s ->YgU s bs pl rows n bo arr tx log buf ws dir floor fence ->Ydp s dir(Yc0 area tx) ->w2n tx<=w2n packet ->table_heap_frame s t packet stop ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->Ydp t dir(Yc0 area tx).
Proof.
intros M(hp&parts&records&zones&D& (old&fresh&B&T&G&_) &Ix&_) (h&ps&rs&zs&Alt&Within)Tx[H P Al Span Bl Tr Dom Byte Older]Ac Id.
destruct(Ix hp old fresh(proj1 D)B T G)as(index&Name&_&_&Ready&_).
assert(hp=packet)by(pose proof(proj1 D)as A;unfold Yn in A,H;rewrite H in A;now injection A).
assert(h=packet)by(pose proof(proj1 Alt)as A;unfold Yn in A,H;rewrite H in A;now injection A).
subst hp h.
pose proof Within as(Pieces&Index&_).
assert(Keep:forall b len,YeW s packet dir ps rs zs b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len I a W;apply Older;unfold YD in W;pose proof(proj1(Pieces b len I));lia. }
assert(New:YaB t stop index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t packet stop _ _ _(table_lanes index)_ Live(proj1 Span)W eq_refl Dom Byte).
intros b len a Seg Inside;apply Older;unfold YD in Inside.
pose proof(proj1(Index index Name(conj Base(conj W(conj Wide Live)))b len Seg));lia. }
exists stop,ps,rs,zs;split.
- exact(YqC s t packet stop dir ps ps rs zs Alt M Dom Byte P(proj1 Span) (or_introl eq_refl)Ac Keep).
- exact(YhZr s t packet stop dir ps ps rs zs _ index Alt Within Keep Name Id Ready New).
Qed.
End QcmB.
Module QcmC.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QdO QeB QlO Qau Qat Qae Qa9.
Open Scope N_scope.
Import Qe9 Qby.
Import HostMemory.
Import Qdv QaE QaD Qby Qe9 QeB QeH Qmu QcC QcF QfO Qht Qat QlO QaJ Qbi QdO Qa9 Qkk QH0 Qbm Qa0.
  Definition frozen_piece(s:state 64 HostMemory.HostMemory)dir parts records zones index(b:word 64)len:=exists hp,Yn s hp/\(YeW s hp dir parts records zones b len \/YV index b len).
Import Qla QlT.
Theorem scan_reads_fixed bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns(p:state 64 HostMemory.HostMemory)area:YbW bs tx log bo arr floor ->registered_scan_tables p bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns ->YbA p msg ->Ydp p dir(Yc0 area tx) ->exists parts records zones index,Yr9 p dir(w2n tx)parts records zones index/\ (forall b len,frozen_piece p dir parts records zones index b len ->area b len) /\ (forall hp old fresh warm,Yn p hp ->List.Forall2(YaU p bs)(block_rows++[YaL])old ->List.Forall2(YaU p tx)tx_rows fresh ->List.Forall2(YaU p msg)message_access_rows warm ->forall r,List.In r((old++fresh)++warm) ->Ybl p hp r ->forall b len c k,frozen_piece p dir parts records zones index b len ->YV r c k ->YU b len c k) /\ forall b len,frozen_piece p dir parts records zones index b len -> (88<=w2n b/\24<=len/\w2n b+len<=w2n tx) /\w2n log+YP<=w2n b.
Proof.
intros(_&LogBo&BoArr&ArrTx&Lo) (Runtime&Packet)IndexMsg(top&more&others&zs&Alt&Pieces&Idx&_).
destruct Packet as(hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Pack&Warm) &IX).
assert(top=hp)by(pose proof(proj1 Alt)as A;unfold Yn in A,H;rewrite H in A;now injection A);subst top.
pose proof(YhaF p hp dir parts records zones more others zs Dir Alt)as Meet.
set(rs:=fun v=>records v/\others v)in*.
assert(Origin:forall b len,YeW p hp dir parts rs zones b len ->YeW p hp dir more others zs b len).
{ intros b len P.
apply(YxF p p hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] &L)|(ad&k& [_ A] &V&L)]];[now left|right;left;auto|right;right;exists ad,k;auto]. }
assert(FloorR:YxE dir rs zones floor).
{ destruct Floor as(L&R&Z);split;[exact L|split];[intros ad[A _];exact(R ad A)|intros ad k b len[A _];exact(Z ad k b len A)]. }
assert(ReadIx:Ybl p hp index)by exact(YaQ _ _ _ Ready).
exists parts,rs,zones,index.
split.
{ exists hp;split;[exact Meet|split;[split|split;[exact Name|exact Ready]]].
- intros b len P;exact(proj1(Pieces b len(Origin b len P))).
- intros r A R b len P;exact(proj1(Idx r A R b len P)). }
split.
{ intros b len(h&Ptr&R).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct R as[I|I];[exact(proj2(Pieces b len(Origin b len I)))|exact(proj2(Idx index Name Ready b len I))]. }
split.
- intros h os fs wrs Ptr Os Fs Wrs r In R b len c k(h1&Ptr1&Piece)Seg.
unfold Yn in Ptr,Ptr1,H;rewrite H in Ptr,Ptr1;injection Ptr as<-;injection Ptr1 as<-.
assert(SameRow:forall x base specs xs ys,List.Forall2(YaU p base)specs xs ->List.Forall2(YaU p base)specs ys ->List.In x xs ->exists y,List.In y ys/\Yo y=Yo x).
{ intros x base specs xs ys F;revert ys;induction F as[|sp a sps az Row F IH];intros ys G I;[destruct I|].
inversion G as[|sp' b0 sps' bz RowB G'];subst;destruct I as[<-|I].
- exists b0;split;[now left|].
unfold YaU in Row,RowB.
destruct Row as((_&Row) &_),RowB as((_&RowB) &_);rewrite Row in RowB;now injection RowB.
- destruct(IH _ G' I)as(y&Iy&Ey);exists y;split;[now right|exact Ey]. }
assert(Cat:account_list_catalog p hp parts rs zones)by exact(proj2(proj2(proj2(proj2(proj2 Meet))))).
assert(TablePiece:YvK parts records zones r ->YeW p hp dir parts rs zones b len ->YU b len c k).
{ intros Cs P;destruct(Cs c k Seg)as(Cov&Recs&Zs).
exact(YDN p hp dir parts rs zones c k Cat Cov(fun ad A=>Recs ad(proj1 A))(fun ad j q m A=>Zs ad j q m(proj1 A))b len P). }
apply List.in_app_or in In as[In|In].
+assert(Member:List.In r(old++fresh)).
{ assert(Find:exists y,List.In y(old++fresh) /\Yo y=Yo r).
{ apply List.in_app_or in In as[In|In].
- destruct(SameRow r _ _ _ _ Os Bl In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;now left|exact Ey].
- destruct(SameRow r _ _ _ _ Fs Tr In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;now right|exact Ey]. }
destruct Find as(y&Iy&Ey).
pose proof(proj1(proj1 Group y Iy))as Ry.
rewrite(Yba p hp hp r y R Ry(eq_sym Ey));exact Iy. }
destruct Piece as[P|P];[exact(TablePiece(Sep r Member)P)|].
enough(Z:YU c k b len)by(unfold YU in*;tauto).
refine(Apart c k b len _ P);right;right;exists r;split;[exact Member|exact Seg].
+destruct Piece as[P|P].
*apply TablePiece;[|exact P].
destruct Warm as(_&warm&Wr&All).
destruct(SameRow r _ _ _ _ Wrs Wr In)as(y&Iy&Ey).
destruct(All y Iy)as(Ry&Sy).
rewrite(Yba p hp hp r y R Ry(eq_sym Ey));exact Sy.
*exact(proj2(IndexMsg hp index H Name Ready b len P)wrs r c k Wrs In R Seg).
- intros b len(h1&Ptr1&Piece).
unfold Yn in Ptr1,H;rewrite H in Ptr1;injection Ptr1 as<-.
destruct Piece as[P|P].
+pose proof(Yon p hp dir parts rs zones Meet b len P).
pose proof(proj1(Pieces b len(Origin b len P))).
pose proof(Ywb p hp dir parts rs zones floor(proj2(proj2(proj2(proj2(proj2 Meet)))))FloorR b len P).
lia.
+assert(Wide:24<=len).
{ destruct ReadIx as(_&_&Wd& (Min&_&_&_&End&pos&next&live&slots&Lay&_)).
pose proof Lay as((TR&NR&OR) &KF&KN&_);clear -P Wd Min.
unfold YV,YIi,Yr5 in P;destruct P as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yde,Qat.table_stride in*;nia. }
pose proof(proj1(Idx index Name Ready b len P)).
pose proof(Ymk p hp index b len ReadIx P).
lia.
Qed.
End QcmC.
Module QcmD.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QdO Qb5 QlO Qat Qae Qa9.
Open Scope N_scope.
Import Qe9 Qby.
Import HostMemory.
Import Qdv QaE Qb3 QaD QaR QTr Qby Qe9 QcC Qat QlO Qbi QdO Qa9 Qbm Qa0.
Import QcmC QJS Qdw QbE Qdq.
Import ListNotations.
Import Qla QlT.
Theorem Yiw1(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first hp stop(owns:word 64->N->Prop)area:Yfo4 s bs pl rows n bo arr tx log buf ws dir floor fence ->YPl s msg fence first ->YbW bs tx log bo arr floor ->YaV s bs tx msg fence first owns ->table_heap_frame s t hp stop ->w2n hp+96<=w2n stop -> (forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ydp t dir(Yc0 area tx) ->exists parts records zones index,Yr9 t dir(w2n tx)parts records zones index/\ let piece:=frozen_piece t dir parts records zones index in(forall b len,piece b len ->w2n log+YP<=w2n b/\w2n b+len<=w2n tx) /\ (forall b len,piece b len ->area b len) /\ YaV s bs tx msg fence first(fun b len=>owns b len \/piece b len) /\ Y7 t bs tx msg fence first(Yai(fun b len=>owns b len \/piece b len)hp stop).
Proof.
intros Seed Warmed Bounds0 Tables Frame Room Keys Limit.
pose proof Frame as[Ptr Stop Al Span BG TG Dom Byte Keep].
pose proof(Ycyh s t bs tx msg fence first hp stop owns Tables Ptr Stop Al ltac:(lia)BG TG Dom Byte Keep)as After.
destruct(Seed t hp stop msg first _ Warmed Frame Keys(Yzj _ _ _ _ _ _ _ After) (or_intror(conj eq_refl eq_refl)))as(Scan&Index&_).
destruct(scan_reads_fixed bs pl rows n bo arr tx log buf ws dir floor hp _ msg fence first _ t area Bounds0 Scan Index Limit)as(parts&records&zones&index&Frozen&Safe&Clear&SpanR).
exists parts,records,zones,index;split;[exact Frozen|intro piece].
split;[intros b len R;destruct(SpanR b len R)as((_&_&L) &E);auto|].
split;[exact Safe|].
assert(New:YaV s bs tx msg fence first(fun b len=>owns b len \/piece b len)).
{ destruct Tables as(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len[I|R];[exact(Bounds b len I)|destruct(SpanR b len R)as((L&W&E) &_);lia]]].
assert(B:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(T:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(W:List.Forall2(YaU t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
destruct(YcyB s t hp stop stop owns((old++fresh)++warm) []Gr Unique(fun b n O=>proj2(proj2(Bounds b n O)))ltac:(lia)Dom Byte Keep ltac:(cbn;lia))as(G&_).
rewrite app_nil_r in G;split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(Ready&Away);split;[exact Ready|].
intros b len c k[O|R]Seg;[exact(Away b len c k O Seg)|].
exact(Clear stop old fresh warm Stop B T W r I(YaQ _ _ _(proj1(proj1 G r I)))b len c k R Seg). }
split;[exact New|].
apply Yzj.
exact(Ycyh s t bs tx msg fence first hp stop _ New Ptr Stop Al ltac:(lia)BG TG Dom Byte Keep).
Qed.
End QcmD.
Module QcmE.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QdO Qb5 QlO QQ Qau Qat Qae Qa9.
Open Scope N_scope.
Import Qe9 Qby.
Import HostMemory.
Import QaE QaR Qby Qe9 Qat QlO QdO Qa9.
Import QcmC.
Import ListNotations.
Import QbB Qbb Qbk Qag QRo QJ QclO.
Import panLang.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition no_builder_init(f:mlstring):bool:=(YeXS f&&negb(bool_decide(f=strlit "bal_init")))%bool.
Example account_names_closed:List.forallb(Qag.entry_ok(strlit "bal_accounts")no_builder_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example index_names_closed:List.forallb(Qag.entry_ok(Yag false)no_builder_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example account_names_route:keeps_key(strlit "bal_accounts")no_builder_init QbB.Yd9=true.
Proof. vm_compute;reflexivity. Qed.
Example index_names_route:keeps_key(Yag false)no_builder_init QbB.Yd9=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yiw2(route t:S)q bs tx log msg fence first packet stop(owns:word 64->N->Prop)dir parts records zones index:mapped route ->reached QbB.Yd9 route q t ->Yn route stop ->w2n packet<=w2n stop ->Yr9 route dir(w2n tx)parts records zones index ->let piece:=frozen_piece route dir parts records zones index in(forall b len,piece b len ->w2n log+YP<=w2n b/\w2n b+len<=w2n tx) -> (forall b len,piece b len ->owns b len) ->owns packet(w2n stop-w2n packet) ->Y7 t bs tx msg fence first owns -> (forall a,Yiv4 tx log owns a ->memory t a=memory route a) ->Yr9 t dir(w2n tx)parts records zones index.
Proof.
intros M Path H Room Frozen piece Span Sub Packet(hp&os&fs&ws&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits)Keep.
refine(YPL route t dir _ _ _ _ _ stop hp Frozen M H P ltac:(pose proof(Fits _ _ Packet);lia) (YbH _ _ _ _ Path) (Qbk.reached_byte_order _ _ _ _ Path) (proj2(Yaf _ _ account_names_closed _ _ _ _(proj1 M)account_names_route Path)) (proj2(Yaf _ _ index_names_closed _ _ _ _(proj1 M)index_names_route Path))_).
intros b len Seg a W;apply Keep.
assert(R:piece b len)by(exists stop;auto).
destruct(Span b len R)as(Lo&Hi);unfold YD in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End QcmE.
Module QcmF.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QdO QlO QQ Qau Qat Qae Qa9.
Open Scope N_scope.
Import Qe9 Qby.
Import HostMemory.
Import QaE Qb3 QaR Qby Qe9 Qat QlO QdO Qa9.
Import QcmC.
Import ListNotations.
Import QbB QJ.
Import panLang.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcmE QmH QcD QeK.
  Theorem Yiw3(route head:S)q(bs tx log msg fence first packet stop:word 64) (owns:word 64->N->Prop)dir parts records zones index:mapped route ->reached QbB.Yd9 route q head ->Yn route stop ->w2n tx<=w2n packet ->w2n packet<=w2n stop ->Yr9 route dir(w2n tx)parts records zones index ->let piece:=frozen_piece route dir parts records zones index in(forall b len,piece b len ->w2n log+YP<=w2n b/\w2n b+len<=w2n tx) -> (forall b len,piece b len ->owns b len) ->owns packet(w2n stop-w2n packet) ->Y7 head bs tx msg fence first owns -> (forall b len,piece b len ->forall a,YD b len a ->memory head a=memory route a) -> (forall ws item,Yay head ws item ->forall b len,piece b len ->forall c k,YV item c k ->YU b len c k) ->YAP head dir(w2n tx) /\YMW head dir.
Proof.
intros M Path H Before Room Frozen piece Span Sub Packet T Keep Away.
assert(AtHead:Yr9 head dir(w2n tx)parts records zones index).
{ refine(Yiw2 route head q bs tx log msg fence first packet stop(Yai piece packet stop)dir parts records zones index M Path H Room Frozen Span(fun b len R=>or_introl R) (or_intror(conj eq_refl eq_refl)) (YeA head bs tx msg fence first _ owns T _)_).
- intros b len[I|[-> ->]];[exact(Sub b len I)|exact Packet].
- intros a(_&Hi&b&len& [I|[-> ->]] &W).
+exact(Keep b len I a W).
+unfold YD in W;lia. }
split;[exact(YhaI _ _ _ _ _ _ _ AtHead)|].
destruct AtHead as(top&New&_&Key&Ready).
exists top,parts,records,zones,index;split;[exact New|split;[exact Key|split;[exact Ready|]]].
destruct Frozen as(hp&Old&_).
intros ws item Live b len P;apply(Away ws item Live b len).
exists hp;split;[exact(proj1 Old)|].
destruct P as[D|I];[left|now right].
refine(YxF route head hp top dir parts parts records zones Old _ b len D).
intros c k C a W;refine(Keep c k _ a W);exists hp;exact(conj(proj1 Old)(or_introl C)).
Qed.
End QcmF.
Module QcmG.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaE Qat QaT.
Import Ast HostMemory.
Import SourceSemantics.
Import QfI QLN QJ QaH QY Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qclk Qckt Qcjf QcJ QQ QJm Qx9 Qqg Qe9 QmH QSR QaG Qa2.
Import Qclm QfF Qb6c Qb6g QQt QcbK.
Import lemmas.
Local Opaque evaluate guestAst.
Import QclD Qcln Qcm3 Qcm2 Qas QkY Q22 Qcm9 QbKo Qgk Qap QcmA QcmF QcmC Qe9 QcD QbB Qby Qae QY Qa9 Qau QaE Qat.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Variable route:S.
Definition creation_directory_steps(piece:word 64->N->Prop):=forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live head -> (~YB2 head ->~YCI head -> (forall b len,piece b len ->forall a,YD b len a ->memory head a=memory post a) /\ (forall ws0 item,Yay head ws0 item ->forall b len,piece b len ->forall c k,YV item c k ->YU b len c k)).
Theorem creation_layout_from_steps parts records zones index:mapped route ->reached QbB.Yd9 route YaA after ->Yn route stop ->w2n tx<=w2n packet ->w2n packet<=w2n stop ->Yr9 route dir(w2n tx)parts records zones index ->let piece:=frozen_piece route dir parts records zones index in(forall b len,piece b len ->w2n log+YP<=w2n b/\w2n b+len<=w2n tx) -> (forall b len,piece b len ->wide b len) ->wide packet(w2n stop-w2n packet) -> (forall b len,piece b len ->forall a,YD b len a ->memory after a=memory route a) ->creation_directory_steps piece ->creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros M Path H Before Room Frozen piece Span Sub Packet Read Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM.
destruct(Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM)as(Keep&Away).
refine(Yiw3 route head driver bs tx log msg fence first packet stop wide dir parts records zones index M(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Hit Visit))H Before Room Frozen Span Sub Packet(proj1(proj1 Live))_ Away).
destruct Ready as(_&_&_&_&Bank).
intros b len R a W;rewrite(Keep b len R a W),<-(Read b len R a W).
apply Bank;destruct(Span b len R)as(Lo&Hi);unfold YD in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End Replay.
End QcmG.
Module QcmH.
  Import Qb3h QckJ QckL QOt QSR Q5T QchB QbE QaR.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL Qb5 Qas QZ QT QU Qdv Qaa QaE QQ Qac Qek QJ Qab QAq QcG Qau QaT Qae Qa0 Qcp.
Import alignment.
Import Qcji Qab.
Import lemmas.
Import QGS QY1 QOt QSR QnT QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qag QU QcK Qaa Qap QQ QaH Qgk QAi Qac QJ Qaj QkY QfF QaR QN QG Qae Qcb3 Qcb9 QJm QAm Qx9.
Import HostMemory.
Import Qcdh Qau Qa0.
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
Import QZ Qaa QaE QnT QN Qau Qat QaT Qae Qa0 Qcp QOt Qby QaR QAq QZM QbE QSR Q5T.
Import HostMemory.
Import QT.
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
Import QZ Qaa QaE QnT QN Qau Qat QaT Qae Qa0 Qcp QOt Qby QaR QAq QZM QbE QSR Q5T.
Import HostMemory.
Import QcbA QQ Qaf QU QaQ Qcjm Qa9 QSR Q5T QY1 Q5l Qcjn QckL QckM Qcjy Qckb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q22 Qbd QbR QRo Qa6 Qhr Qah QaW.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(Yh guestFn_jset).
Class ReadPieces:Type:={read_piece:word 64->N->Prop;YSb:word 64->word_lab 64->Prop;read_world:word 64;read_block:word 64}.
Section Reads.
Context {reads:ReadPieces}.
Definition read_names(s:S):=FLOOKUP(globals s)(strlit "ws")=Some(ValWord read_world) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord read_block).
Definition read_band(log b:word 64)len:=w2n log+YP<=w2n b \/(w2n read_world<=w2n b/\w2n b+len<=w2n read_block).
Definition reads_kept(log:word 64)(owns:word 64->N->Prop)(tx:word 64)(s:S):= (forall b len,read_piece b len ->owns b len/\read_band log b len/\w2n b+len<=w2n tx) /\ (forall b len a,read_piece b len ->YD b len a ->YSb a(memory s a)) /\read_names s.
Definition untouched_reads(log:word 64)(owns:word 64->N->Prop)(s:S)tx fence:=YqH s tx fence/\reads_kept log owns tx s.
Lemma read_names_kept(s t:S):FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->read_names s ->read_names t.
Proof. intros W B(Ws&Bs);split;[now rewrite W|now rewrite B]. Qed.
Lemma reads_keep(s t:S)log owns tx:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall b len a,read_piece b len ->YD b len a ->owns b len ->read_band log a 8 ->w2n a+8<=w2n tx ->memory t a=memory s a) ->reads_kept log owns tx s ->reads_kept log owns tx t.
Proof.
intros W Bk K(B&V&N0);split;[exact B|split;[|exact(read_names_kept s t W Bk N0)]].
intros b len a P C;destruct(B b len P)as(O&Lo&Hi).
rewrite(K b len a P C O);[exact(V b len a P C)| |].
- unfold YD in C;destruct Lo as[Lo|(Lo&Up)];[left|right];lia.
- unfold YD in C;lia.
Qed.
Lemma block_run(p:prog 64)(s t:S)r:code s=Yi ->keeps_key(strlit "bs")YeXS p=true ->evaluate(p,s)=(r,t) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Proof.
intros C K Run.
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "bs")ltac:(cbn;tauto))as Keys;apply andb_true_iff in Keys as[Closed _].
exact(Yao _ _ Closed(p,s)C K r t Run).
Qed.
  Lemma world_run(p:prog 64)(s t:S)r:code s=Yi ->keeps_key(strlit "ws")YdE p=true ->evaluate(p,s)=(r,t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C K Run;exact(Yao _ _(proj1 ws_pointer_after_init)(p,s)C K r t Run). Qed.
Lemma world_reach(p q:prog 64)(s t:S):code s=Yi ->keeps_key(strlit "ws")YdE p=true ->reached p s q t ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C K At;exact(proj2(Yaf _ _(proj1 ws_pointer_after_init)p s q t C K At)). Qed.
Lemma same_journal {guard:word 64->N->Prop} bs msg tx log fence first(owns:word 64->N->Prop) (Bound:w2n log+YP<=w2n tx) (s t:S):Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeV tx log s ->(untouched_reads log guard)s tx fence ->YeV tx log t/\(untouched_reads log guard)t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee(St&Reads).
destruct(Qcjy.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F&U).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
refine(conj F(conj U(reads_keep _ _ _ _ _ ltac:(now rewrite Gl)ltac:(now rewrite Gl)_ Reads)));intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key -> (forall i,List.In i message_offsets ->Yl site msg i=Yl e msg i) ->FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->YeV tx log e ->(untouched_reads log guard)e tx fence ->YeV tx log site/\(untouched_reads log guard)site tx fence.
Proof.
intros A B C D E F G H I J K L W Wk Fee(St&Reads).
destruct(QY1.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
destruct A as(h0&_&_&_&P0&_&_&BT0&TF0&FM0&MF0&FH0&Bg0&_).
pose proof(Yne e h0 hp P0 C);subst h0.
pose proof(proj2(proj2 Reads))as(Wn&Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk F _ Reads)));intros b len a Pc Cw Ow Lo Hi.
apply J;destruct Lo as[Lo|(Lo&Up)];rewrite ?Bg0 in*;lia.
Qed.
Lemma fee_links_scratch {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns key low:low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") -> (forall w a,FLOOKUP(globals e)(strlit "ws")=Some(ValWord w) ->w2n w<=w2n a ->w2n a+8<=w2n bs ->w2n a+8<=w2n hp ->memory site a=memory e a) ->YeV tx log e ->(untouched_reads log guard)e tx fence ->YeV tx log site/\(untouched_reads log guard)site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Wk LowW Fee(St&Reads).
destruct(Q5l.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe&U).
destruct G as(h0&_&_&_&P0&_&_&BT0&TF0&FM0&MF0&FH0&Bg0&_).
pose proof(Yne e h0 hp P0 H);subst h0.
pose proof(proj2(proj2 Reads))as(Wn&Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk K _ Reads)));intros b len a Pc Cw Ow Lo Hi.
destruct Lo as[Lo|(Lo&Up)];rewrite ?Bg0 in*;[apply O;lia|apply(LowW _ a Wn);lia].
Qed.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YCi in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YM9 in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owns bs 80 ->owns fence(w2n first-w2n fence) ->Yitw s in_block row dst key owns ->owns tx 72 ->owns log YP ->YeV tx log s ->(untouched_reads log owns)s tx fence ->YeV tx log t/\(untouched_reads log owns)t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee(St&Reads).
destruct(Qcjn.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe&U).
refine(conj Fe(conj U(reads_keep _ _ _ _ _(world_run(Yh guestFn_htab_set)_ _ _(proj1 E)eq_refl I) (block_run(Yh guestFn_htab_set)_ _ _(proj1 E)eq_refl I)_ Reads)));intros b len a Pc Cw Ow Lo Hi.
exact(proj1(Yihl s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I)b len a Ow Cw).
Qed.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->List.In row tx_rows ->record_offset row<>32 ->Yl s tx(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Ycg(record_key_size row)owns key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeV tx log s ->(untouched_reads log owns)s tx fence ->YeV tx log t/\(untouched_reads log owns)t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee(St&Reads).
destruct(QckL.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe&U).
refine(conj Fe(conj U(reads_keep _ _ _ _ _(world_run(Yh guestFn_htab_set)_ _ _(proj1 H)eq_refl M) (block_run(Yh guestFn_htab_set)_ _ _(proj1 H)eq_refl M)_ Reads)));intros b len a Pc Cw Ow Lo Hi.
exact(proj1(Yihl s t bs tx msg fence first owns(Some false)row dst key value ret A E G H I J K M)b len a Ow Cw).
Qed.
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->YbC s log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst ->List.In(record_offset spec)[16;48;64] ->Ycg(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->YeV tx log s ->(untouched_reads log owns)s tx fence ->YeV tx log t/\(untouched_reads log owns)t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybv s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(YiuC s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YZm s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yav en).
{ refine(YN7 s en bs tx msg fence first h top owns log YP 0 R Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Se:YqH en tx fence).
{ destruct St as(St&_);refine(Yitt s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:reads_kept log owns tx en).
{ pose proof(proj2(proj2(proj2(proj2 St))))as Bn;rewrite Bs in Bn;injection Bn as Bn.
refine(reads_keep s en _ _ _ _ _ _(proj2 St)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- apply Nm;now left.
- intros b len a _ _ _ Lo Hi;apply Write;destruct Lo as[Lo|(Lo&Up)];rewrite<-?Bn in*;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF OwnB OwnT Jown Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je) (conj Se Words))as((Lf&Jf) &Sf).
split;[exact(conj(Ycc fin t End Lf)(YDj fin t tx log End Jf))|].
change((untouched_reads log owns) (Yj t)tx fence);rewrite End.
exact Sf.
Qed.
Lemma fee_links_lookup {guard:word 64->N->Prop} (e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->YikW e site bs tx msg owns ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws") ->YeV tx log e ->(untouched_reads log guard)e tx fence ->YeV tx log site/\(untouched_reads log guard)site tx fence.
Proof.
intros A B C D E F G H I J K L Wk Fee(St&Reads).
destruct(Qckb.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
destruct A as(h0&_&_&_&P0&_&_&BT0&TF0&FM0&MF0&FH0&Bg0&_).
pose proof(Yne e h0 hp P0 B);subst h0.
pose proof(proj2(proj2 Reads))as(Wn&Bn);rewrite Bn in Bg0;injection Bg0 as Bg0.
refine(conj Fe(conj U(reads_keep _ _ _ _ _ Wk E _ Reads)));intros b len a Pc Cw Ow Lo Hi.
apply I;lia.
Qed.
Lemma reads_wider(s:S)log(owns more:word 64->N->Prop)tx fence: (forall b len,owns b len ->more b len) ->untouched_reads log owns s tx fence ->untouched_reads log more s tx fence.
Proof. intros Sub(St&B&V);refine(conj St(conj _ V));intros b len P;destruct(B b len P)as(O&X);exact(conj(Sub b len O)X). Qed.
Lemma reads_narrow(s t:S)log(owns more:word 64->N->Prop)tx fence last:untouched_reads log owns s tx last ->untouched_reads log more t tx fence ->untouched_reads log owns t tx fence.
Proof. intros(_&B&_) (St&_&V);exact(conj St(conj B V)). Qed.
Lemma reads_return(s t:S)log(owns more:word 64->N->Prop)tx fence(A:Prop):untouched_reads log owns s tx fence ->A/\untouched_reads log more t tx fence ->A/\untouched_reads log owns t tx fence.
Proof. intros Old(L&New);exact(conj L(reads_narrow s t log owns more tx fence fence Old New)). Qed.
End Reads.
  Lemma world_order input ctxt s0 k p(x:S)w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YfA Yeg ProofBatch0087.Qsi.Y1B ProofBatch0087.Qsi.YfiR p=false ->reached QG.entry_call start p x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord w) ->Ya1 start w.
Proof.
intros D start Cut At W.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Cut At)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Y7S input ctxt s0 k st D Init)as(h&v&b&it&_&_&_&_&_&Work& (Name&_) &_).
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ _ _ _(YN _ _(proj1 M)_ _ Init) (proj2 ws_pointer_after_init)Path)),Name in W.
injection W as<-;exact Work.
Qed.
Ltac world_code:=first[assumption|match goal with M:mapped ?s|- code ?s=_=>exact(proj1 M)end|match goal with M:mapped _|- _=>exact(proj1 M)end].
Ltac YIg:=first[reflexivity|match goal with G:globals ?t=_|- FLOOKUP(globals ?t)_=_=>rewrite G,?FLOOKUP_UPDATE;reflexivity end|match goal with R:evaluate(?p,?s)=(_,?t) |- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_=>exact(world_run p s t _ ltac:(world_code)ltac:(vm_compute;reflexivity)R)end|match goal with R:reached ?p ?s ?q ?t|- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_=>exact(world_reach p q s t ltac:(world_code)ltac:(vm_compute;reflexivity)R)end|match goal with G:Yj ?t=Yj ?s|- FLOOKUP(globals ?t)_=FLOOKUP(globals ?s)_=>change(FLOOKUP(globals(Yj t))(strlit "ws")=FLOOKUP(globals(Yj s))(strlit "ws"));now rewrite G end].
End QcmH.
Module QcmI.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qdt Qbm QT QU Qb4X QcK QQ Qac Qek QdF QN QaT Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb49 Qc7 Qb5 QT Qag Qan Qah QQ Qai Qaf QJ Qcw QaR QN QG Qb48 QhW Qh9.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb5 Qas QZ QT QJX QJs QU Q2G Qb3 QaE QQ Qac Qek QJ QcG Qae Qa0.
Import alignment.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas QZ QT QU Q2G Q3u Qb3 QaE QQ Qac Qek QJ Qab Qaj Qca5 Q7P QcG QkS QPC Qae Qby QFq QxM.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qby QaR Qb5 QQ QN QT Qap QcG Qaj QbN4 Qab QaU QcK QJ Qaf QY Qf2 QdF Qak Qac Qae Qad QU.
Import panProps.
Import Qcb6 Qx9 Qca.
Import HostMemory.
Import QbMu Q1B QcHe Qdv QbM2 QkY Qai Qek Qw2 Qas QG.
Import QOt QY1 Q5l Qcjn QcbA QckM Qcjy QxH Qx7 Qio QcG Q08 Qca5 Qca6 Qb49 Q9K Q22 QcmH QAD Qclc Qcld QSb Qcle Qeh QdZ Qaz QcHE QbR.
  Section Reads.
Context {reads:ReadPieces}.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition fee_rows(msg:word 64)(owns:word 64->N->Prop)(tx log fence:word 64)(s:T):=YeV tx log s/\(untouched_reads log owns)s tx fence.
Definition with_count rn(s:T):T:=set_globals((globals s|+(strlit "ws",ValWord read_world)) |+(journal_key,ValWord rn))s.
Lemma with_count_same rn(s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord read_world) ->with_count rn s=s.
Proof.
intros H V;unfold with_count.
assert(E:(globals s|+(strlit "ws",ValWord read_world)) |+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|].
rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ws"=key))as[<-|N1];[now rewrite V|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.
Lemma with_count_key rn(s:T)key:key<>journal_key ->key<>strlit "ws" ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intros N N1;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|].
rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ws"=key));[congruence|reflexivity]. Qed.
Lemma with_count_heap_frame rn(s t:T)hp top:table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros[H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold Yn in*;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.
Lemma with_count_tables rn(s:T)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->Y7(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h&_&_&_&Ptr&Al&Max&_).
refine(YuI s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold Yn;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.
Lemma fee_rows_growth(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->fee_rows msg owns tx log fence s ->fee_rows msg owns tx log fence t.
Proof.
intros G Own[H E A Span B U D By W]Below Count Wk(Fee&St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below Count(message_words_low s t bs tx msg fence first owns hp G H(fun a Fit _=>W a Fit))Wk Fee St).
Qed.
Lemma counted_growth rn(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->fee_rows msg owns tx log fence(with_count rn s) ->fee_rows msg owns tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top(with_count_tables rn s _ _ _ _ _ _ G)Own(with_count_heap_frame rn s t hp top F)Below _ _);unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.
Lemma fee_rows_same(s t:T)bs tx log msg fence first owns:w2n log+YP<=w2n tx ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg owns tx log fence s ->fee_rows msg owns tx log fence t.
Proof.
intros Below G Own Eq D B(Fee&St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.
  Local Definition read_calls:=Eval vm_compute in call_closure 5000[](Qeh.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\ Qag.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid -> (forall w,FLOOKUP(globals en)(strlit "ws")=Some(ValWord w) ->Ya1 start w) ->fee_rows msg owns tx log fence en ->fee_rows msg owns tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time WorkEn Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yaf _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yao _ _(proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
assert(KeyOwn:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YP)by(apply Sub;left;left;left;right;right;right;left;right;auto).
pose proof(proj1(proj2(proj2(proj2(proj2 Rows)))))as WorldEn.
assert(Worlds:forall q x,reached getter en q x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord read_world)).
{ intros q x At;rewrite(world_reach getter q en x(proj1 Me)ltac:(vm_compute;reflexivity)At);exact WorldEn. }
assert(WorldMid:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run getter en mid _(proj1 Me)ltac:(vm_compute;reflexivity)Run);exact WorldEn. }
rewrite<-(with_count_same rn mid End WorldMid).
refine(proj1(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter nonce_getter_checked(fun s=>fee_rows msg owns tx log fence(with_count rn s))mid val _ _ _ Me Run Time(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)en key pl D U P Nib Sponge Bl Arr Floor Origin Root(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(Ybz getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside)(Worlds _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yaf _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)Inside)as(Kb&_).
rewrite(Qag.Yao _ _(proj1 read_count_check)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk(eq_trans(world_run setter call z _(proj1 Mx)ltac:(vm_compute;reflexivity)Body)(Worlds _ _ Inside))).
destruct(Yepu getter en call(or_intror(or_introl eq_refl)) (proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YF7 YX8]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y7l getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y7l getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaL dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At)(Worlds _ _ At))in Q;destruct Q as(Fee&St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yaf _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At)as(Kb&_).
exact(Qag.Yao _ _(proj1 read_count_check)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At)) (eq_trans(world_run child x z _(proj1 Mx)ltac:(destruct Kind as[->| ->];vm_compute;reflexivity)Ev)(Worlds _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YkW x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YFt x z a v(proj1 Mx));[|exact Ev].
apply(YFE input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yie child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g Yr6 child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yao _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YE bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk(world_run child x z _(proj1 Mx)ltac:(destruct Kind as[->| ->];vm_compute;reflexivity)Ev)ltac:(intros wx a Nwx Lox _ Top;destruct(WorkEn wx(eq_trans(eq_sym(world_reach getter child en x(proj1 Me)ltac:(vm_compute;reflexivity)At))Nwx))as(Fr0&_&_&nb&Nb&Nr);destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x wx D Origin At ltac:(intros z0 Nz;pose proof(eq_trans(eq_sym Nb)Nz)as Eqn;injection Eqn as<-;exact Nr))as(nib0&Bound0&Gap0);rewrite Bound in Bound0;injection Bound0 as<-;destruct Kind as[->| ->]; [apply(YkW x z a v(proj1 Mx));[|exact Ev];apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia|apply(YFt x z a v(proj1 Mx));[|exact Ev];apply(YFE input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia])Fee St).
- rewrite(with_count_same rn en Count WorldEn);exact Rows.
Qed.
Theorem commit_journal(en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->YbC en log ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->fee_rows msg owns tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg owns tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo(J&Cap)Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg owns tx log fence s).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((St&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YFx s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YYF s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem].
- refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region Data Dom Byte W). }
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yj z)tx fence);now rewrite E|split].
- exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym2 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
assert(Names:YbC u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(YeqM en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo(proj1 Names) (proj2 Names)C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzr en u tx Code Visit Ts)as(tab&arg&val&_&Slot&Tab&K1&Value).
pose proof(Yzb en u key Code Key Visit)as K0.
change(Ya u(strlit "key")key)in K0;unfold Ya in K0,K1;rewrite K0 in K1;injection K1 as<-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns Yxp tab key val value Mu Region ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)ltac:(apply Base;left;left;left;right;right;right;left;right;auto)Names Before After ltac:(unfold Yxp,tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot ltac:(left;reflexivity)Q Tab K0 Value(proj1 R)Eval(proj1 W)(proj2 W)).
- pose proof(YSH u v value Mu(YenI u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y3J en t P ret Map Run Lift Same Writers(conj Rows(conj Init Fee))).
Qed.
Local Lemma move_returns:YeU(strlit "get_account")=true/\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en t:T)ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycg 20 owns sender ->Ycg 20 owns recipient -> (forall u,reached move en commit u ->YbC u log) ->YbW bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall w,FLOOKUP(globals en)(strlit "ws")=Some(ValWord w) ->Ya1 start w) ->fee_rows msg owns tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg owns tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut WorkEn Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL&LB&BA&AT&AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
assert(Below:w2n log+YP<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg owns tx log fence s).
set(R:=fun x:T=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Strong v).
{ intros u v h top Mu(Rows&Ru&Fu)Frame A I0 J W0.
split;[exact(YRq u v bs tx msg fence first _ h top(proj1 Ru)Area Frame Rows)|split].
- exact(YhJ u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1 Ru)Region Frame Below J W0 Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows&Reg&Fu).
pose proof(YaP _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,Ya u(strlit "addr")key/\Ycg 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YLI en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YId en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v(YI _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u key pl D U P Nib Sponge Bl Arr Floor O To(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia)Room(fun _ E=>False_ind _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&New&_).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia) (fun w Nw=>WorkEn w(eq_trans(eq_sym(world_reach move getter en u(proj1 M)ltac:(vm_compute;reflexivity)At))Nw))Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Mu Addr Operand Sub Room BL Below ltac:(lia)ltac:(lia) (Names u At)Reg Rows Ex Fu). }
apply(Extract t);refine(Yive en t R ret M(Intro en M(conj InitialRows(conj Init Fee)))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J W)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Reads.
End QcmI.
Module QcmJ.
  Import QYy QZy QhA.
Import QaD Qas Qaz.
Import QUS Q0q Qgk QbL QcK QXH Qag Qaq QGS QJ QVV Qw2 QJm Qx9 Qcb8 Qdv QAD.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qa4 QxH Qb3 QaG Qah QQ QaH Qgk QAi Qac Qai QMz QWK Qd8 QJ QaU Qab Qaj QQt QcG QQa QkY QbL QfF QY QN QG Qae Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV QdI Q0G Qap.
Import alignment.
Import QcbK QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE Qx9 QOt QSR Q5T QY1 Q5l QxH Qio QbnU Qxd Qclf Qclz Q22 QcmH QcmI.
Import Qaf Qj9 Qf5 QXv QdF Qcm2 Qcln QclD QQa QAD.
Section Reads.
Context {reads:ReadPieces}.
  Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in reached QG.entry_call start prologue p ->YF p child ->YH child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->forall site x args b ls rt r y,reached prologue p site x ->YJ site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(wd&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_& (_&_&_&tab&_&_&_&_&Value&Span&_) & (_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yl in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(Y1W x y(strlit "run_precompile")args Yia ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygy4 input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yr3 ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];exact(Yao _ _ Cl(Yia,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YE bs) (w2n wd)Le BsKey KeyLog(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(Ylb _ _ _ _ _ _ _ _ _ _ _))Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl)) (All(strlit "ws")ltac:(cbn;tauto))ltac:(intros wx ax Nwx Lox _ Hix;rewrite W in Nwx;injection Nwx as<-;apply Mem;lia)Fee St).
Qed.
Local Lemma count_kept_at_start:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::Ysi)=true.
Proof. vm_compute;reflexivity. Qed.
Import QdZ Qan.
Theorem creation_started_reads input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(post x en mid head:state 64 HostMemory.HostMemory)child rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Live:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->YbW bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->QkY.wrapper_packet_origin start cut prepared post msg packet -> (forall q,reached prepared post(Yh guestFn_modify_state_commit)q ->YbC q log) ->reached QG.entry_call start prepared post ->reached prepared post Ycj x ->cut<=clock x ->Yj en=Yj x ->reached prepared post(Yh guestFn_frame_start)en ->evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->cut<=clock mid ->Yj head=Yj mid ->Yfnh en child ->Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg owns tx log fence en ->Live head/\fee_rows msg owns tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head(EvEn&Fr&Empty&rec&Name&Low&Gap)Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg owns tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Rows u ->Rows v).
{ intros u v h top Lu F J W0 Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J W0 Fu). }
assert(RX:reached QG.entry_call start Ycj x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(reached_trans _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YF x child)by(unfold YF in*;now rewrite<-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite<-Gen.
enough(Live mid/\Rows mid)as(Lm&Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(YkC en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeE4 en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::Ysi)count_kept_at_start ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl)) (K _(or_intror(or_introl eq_refl)))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(YhJ en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycd _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(Yivq Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu&Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu&Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl)) (Keys(strlit "ws")ltac:(cbn;tauto))Fu).
constructor;[exact Ph|unfold Yn;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaP _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial(f_equal Yx SameU) (f_equal memaddrs SameU) (f_equal be SameU)Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:QkY.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qcb8.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RootEn Site)O(fun q R=>Names q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YWO(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yiht input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YhJ x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(Yiha Step u z0 r cut _(path_mapped _ _ _ _ Me Site) (conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:QAD.wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj(N.le_trans _ _ _ C0(N.le_trans _ _ _ Bound(N.le_sub_l _ _)))(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 ltac:(intros wx Nwx;pose proof(proj2(proj2 Lx))as Px;destruct Px as(w1&it&ow&by0&_&_&_&_&Wk1&_& (h1&_&_&_&_&Nm1&_) &_);pose proof(eq_trans(eq_sym Nm1)Nwx)as Eqw;injection Eqw as<-;exact Wk1)Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(proj1(proj2(proj2(proj2(proj2 Fx)))))as World0.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count World0))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yao _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
assert(World1:FLOOKUP(globals y0)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run(Yh guestFn_emit_transfer_log) (set_locals ls(dec_clock x0))y0 _ C ltac:(vm_compute;reflexivity)Run0);exact World0. }
rewrite(with_count_same rn y0 End World1)in Fy;exact Fy.
Qed.
End Reads.
End QcmJ.
