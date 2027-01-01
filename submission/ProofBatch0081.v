From Candidate Require Import ProofBatch0062 ProofBatch0056 ProofBatch0046 ProofBatch0053 ProofBatch0054 ProofBatch0055 ProofBatch0080 ProofBatch0057 ProofBatch0040 ProofBatch0047 ProofBatch0007 ProofBatch0025 ProofBatch0012 ProofBatch0021 ProofBatch0002 ProofBatch0000 ProofBatch0003 ProofBatch0013 ProofBatch0024 ProofBatch0004 ProofBatch0037 ProofBatch0006 ProofBatch0010 ProofBatch0023 ProofBatch0022 ProofBatch0045 ProofBatch0032 ProofBatch0001 ProofBatch0018 ProofBatch0014 ProofBatch0036 ProofBatch0043 ProofBatch0011 ProofBatch0058 ProofBatch0035 ProofBatch0044 ProofBatch0051 ProofBatch0039 ProofBatch0049 ProofBatch0038 ProofBatch0029 ProofBatch0034 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0052 ProofBatch0020 ProofBatch0005 ProofBatch0026 ProofBatch0041 ProofBatch0078 ProofBatch0073 ProofBatch0071 ProofBatch0076 ProofBatch0009 ProofBatch0067 ProofBatch0008 ProofBatch0063 ProofBatch0060 ProofBatch0069 ProofBatch0066 ProofBatch0079 ProofBatch0072 ProofBatch0061 ProofBatch0059.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
Module Qnz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QUw QRI QO5 Qaj9 Qc7 Qkt QaJ QbA1 QgY QeO Qbj QJ QaB Qab QaT QU Qad QN QT QQ Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition optional_tail:=Yoe(Yh guestFn_get_account_optional).
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:= (Y3C s tx/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/Ydaz initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:Yj t=Yj s ->account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof.
intros Eq[(Linked&Lo&Hi)|Heap].
- left;exact(conj(Y6S s t tx Eq Linked)(conj Lo Hi)).
- right;exact(YJS phase s t tx key Eq Heap).
Qed.
Lemma account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(Linked&Lo&Hi)|Heap]Map Key Run.
- destruct(YdaL s t bs pl rows n bo arr tx log builder msg fence first key Tables Linked Lo Hi Map Key Run)as(Next&Reads).
split;[exact Next|intros _;left;auto].
- destruct(Ydb0 phase s t bs pl rows n bo arr tx log builder msg fence first key Tables Heap Map Key Run)as(Next&Reads).
split;[exact Next|intros ->;right;exact Reads].
Qed.
Definition YWj {F} root(start:state 64 F)a:Prop:=forall s t value,reached root start after_block_read s ->evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Theorem Yf4B {F} root(start s t:state 64 F)target ret a bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached root start block_lookup_tail s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")target ->scratchStart<=w2n a ->YWj root start a ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Map Visit Tables Key Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YqK _ _ s t target ret Visit(proj1 Ms)Key Run)as[Same|(mark&marked&before&done_&value&AtMark&Entry&K&Mark&Next&_&AtWitness&Read&Exit)].
- exact(f_equal(fun x=>memory x a)Same).
- pose proof(Ycu s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Rm.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Yf4A mark marked bs pl rows n bo arr tx log builder msg fence first value Rm Mm Mark a Above)as Keep.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
change(memory done_ a=memory mark a).
rewrite(Witness before done_ ret AtWitness Read).
change(memory(Yj before)a=memory mark a);rewrite Next;exact Keep.
Qed.
Lemma YFZ {F}(s t:state 64 F)key:Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->Ya t(strlit "addr")key.
Proof.
intros Addr Run.
destruct(Ydh s t None _ _ Run)as(body&ls&rt&value&last&Entry&Eval&Exit&Bind).
unfold Ya;rewrite Bind;exact Addr.
Qed.
Theorem Yf4C {F} root(start s t:state 64 F)key ret a bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached root start(Yh guestFn_get_account_optional)s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true s tx key ->Ya s(strlit "addr")key ->scratchStart<=w2n a ->YWj root start a ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Map Visit Tables Phase Addr Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")optional_tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(YdaS s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl)Ms Addr Mark a Above)as FirstMark.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- rewrite<-FirstMark;exact(f_equal(fun x=>memory x a)Same).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycu u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
pose proof(YdaS mark marked bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Rm(or_introl eq_refl)Mm AddrM MarkM a Above)as SecondMark.
pose proof(Yf4B root start marked last key value a bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark(YFZ mark marked key AddrM MarkM)Above Witness Read)as Block.
rewrite<-FirstMark;change(memory(Yj t)a=memory(Yj u)a).
rewrite Exit,<-Entry;change(memory last a=memory mark a).
rewrite Block,SecondMark;reflexivity.
Qed.
End Qnz.
Module QbA2.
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
Import QT QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QMs QaM QKr Qad Qhl QaT Qat Qau Qbm Qdq QbE QaJ Qae1 QcF Qa0 Qbi Qa9 QuP Qae2.
Open Scope N_scope.
Import QMX QaR.
  Theorem Yf4D {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row r hp stop:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->Ybl s hp r ->Ybl t stop r ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall base bytes addr,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp ->YoY base bytes(Yo r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(table_stride r) ->YD base bytes addr ->memory t addr=memory s addr) ->Y7 t bs tx msg fence first owns/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)BsR TxR MsgR Member Slot Hp Ptr Ast(Le&Lim)Ready New Dom Byte Bg Tg Writes.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&actual&post&ListEq&Bind);pose proof Bind as((_&Field) &Sz&Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply Yba;[exact Ready|exact Actual|congruence]);subst actual.
destruct(YdEd s t hp stop owns pre r post Group Unique Le Bounds Dom Byte Writes(proj2(proj2(proj2 New))))as(Kept&W).
split;[|exact W];rewrite<-ListEq in Kept,Unique.
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Ypp s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,old,fresh,warm.
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*split;[exact Kept|split;[exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
Theorem Yf4E {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row r hp stop ns ord:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->Ybl s hp r ->Ybl t stop(relocated_row r hp ns ord) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall base bytes addr,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp ->YoY base bytes(Yo r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(table_stride r) ->YD base bytes addr ->memory t addr=memory s addr) ->Y7 t bs tx msg fence first owns/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)BsR TxR MsgR Member Slot Hp Ptr Ast(Le&Lim)Ready New Dom Byte Bg Tg Writes.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&actual&post&ListEq&Bind);pose proof Bind as((_&Field) &Sz&Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply Yba;[exact Ready|exact Actual|congruence]);subst actual.
destruct(YdEf s t hp stop owns pre r post ns ord Group Unique Le Bounds Dom Byte Writes New)as(Kept&W).
split;[|exact W].
set(move:=YdEg r hp ns ord).
assert(Fixed:forall l,~List.In(Yo r)(map Yo l) ->map move l=l).
{ intros l;induction l as[|x xs IH];cbn[map];[reflexivity|]. intro No;rewrite IH by(intro I;apply No;right;exact I).
unfold move,YdEg;destruct(classical_dec _)as[E|D];[exfalso;apply No;left;exact E|reflexivity]. }
assert(No:~List.In(Yo r)(map Yo pre++map Yo post)).
{ rewrite map_app in Unique;cbn[map]in Unique;exact(List.NoDup_remove_2 _ _ _ Unique). }
assert(Changed:map move((old++fresh)++warm)=pre++relocated_row r hp ns ord::post).
{ rewrite ListEq,map_app;cbn[map];rewrite(Fixed pre),(Fixed post)by(intro I;apply No;apply in_or_app;auto).
unfold move,YdEg;destruct(classical_dec _)as[_|D];congruence. }
rewrite<-Changed,!map_app in Kept;rewrite<-ListEq in Unique.
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Ypp s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,(map move old),(map move fresh),(map move warm).
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|apply YdEi;exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|apply YdEi;exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|apply YdEi;exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*split;[exact Kept|split;[rewrite<-!map_app,map_map;change(List.NoDup(map(fun q=>Yo(move q))((old++fresh)++warm)));replace(map(fun q=>Yo(move q))((old++fresh)++warm))with(map Yo((old++fresh)++warm))by(apply map_ext;intro q;symmetry;apply YdEh);exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
End QbA2.
Module QbA3.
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
Import QT QU QQ QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal QcU.
Import Qab QMs QaM QKr Qad Qhl QaT Qat Qau Qa9 QuP Qae2 QlN QsA Qs2.
Open Scope N_scope.
Import QbA2 QaR.
  Theorem Yf4F {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row r hp key value ret(post:word 64->table_instance->Prop):Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> ( (YaT t hp r/\forall stop,w2n hp<=w2n stop ->post stop r) \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ post stop target/\Yo target=Yo r/\Yaw target=Yaw r/\YaT t stop target/\ Y7 t bs tx msg fence first owns/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Cases M T K V Run.
pose proof(proj1 R)as Ready.
pose proof(Ylk s t hp r key value ret Ready H Limit M T K V Run)as Keep.
destruct(YqA s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct Cases as[(Same&SamePost)|(ns&ord&stop2&Hp2&_&Grown&Post)].
- pose proof(YrR t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[exact(SamePost stop(proj1 Span))|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]]].
exact(Yf4D s t bs tx msg fence first owns o row r hp stop Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[exact Post|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]]].
exact(Yf4E s t bs tx msg fence first owns o row r hp stop ns ord Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
Qed.
End QbA3.
Module QYW.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ Qhy QaX Qae Qad.
Import SourceSemantics.
Import QaT QaL Qaa.
Import lemmas.
Import QZ QU Qaa QhI QbY Qab Qat QfS Qa0 Qa9 Qau.
Import alignment.
Import Qap QT QJ QQ QeO QaT Qae Qad Qab QaL QU Qaa QZ QiP QhA QaX Qa0 Qau QbX Qbe Qhl Qat Qa9 Qy6 QcU.
Import asm.
Import QT QU QQ QZ Qap Qa2 Qpy Qa7 QaM Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal QcU.
Import Qab QMs QaM QKr Qad Qhl QaT Qat Qau Qa0 Qa9 QuP Qae2 QlN QadK QadL Qy6 QajL QajD QajH Qap QUw QRI QsA QajJ.
Import Parameters SourceSemantics.
Import QT QaR Qa0 QnC Qaa QaL QZ Qat Qa9 QaT Qau Qae Qad QajD QajH QcU.
Open Scope N_scope.
Import QRI QajL QUw Q6t QajJ Qnc QbA2 QbA3.
  Lemma YhE {F}(s t:state 64 F)bs tx msg fence first owns:Yj t=Yj s ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros E G;apply(Yji s t bs tx msg fence first owns G).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros k _;now rewrite(f_equal(@globals 64 F)E:globals t=globals s).
- intros a _;now rewrite(f_equal(@memory 64 F)E:memory t=memory s).
Qed.
Theorem Yf4G {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)o row r hp key value ret(post:word 64->table_instance->Prop):Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall stop,w2n hp<=w2n stop ->post stop r) -> (YaT t hp r \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ post stop target/\Yo target=Yo r/\Yaw target=Yaw r/\YaT t stop target/\ Y7 t bs tx msg fence first owns/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field Ready Ptr Align Limit Keep Cases Map T K V Run.
apply(Yf4F s t bs tx msg fence first owns o row r hp key value ret post Tables BsR TxR MsgR Member Field Ready Ptr Align Limit);try assumption.
destruct Cases as[Same|Grown].
- left;exact(conj Same Keep).
- right;exact Grown.
Qed.
Theorem Yf4H {F}(first:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence firstmsg(owns:word 64->N->Prop)o row r hp key value ret:Y7 s bs tx msg fence firstmsg owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n firstmsg-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ydam first s hp r key ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ Ydan first t stop target key/\Yo target=Yo r/\Yaw target=Yaw r/\YaT t stop target/\ Y7 t bs tx msg fence firstmsg owns/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
apply(Yf4G s t bs pl rows n bo arr tx log builder msg fence firstmsg owns o row r hp key value ret(fun stop target=>Ydan first t stop target key)Tables BsR TxR MsgR Member Field R H Al Limit);try assumption.
- intros stop Grow;destruct first;[left;destruct Rel as[Small|(After&Align&Top)];[now left|right;repeat split;try assumption;lia]|exact Logic.I].
- destruct first.
+exact(Ydaa s t hp r key(Word value)ret R H Al Limit Rel M T K V Run).
+assert(Cases:YaT t hp r \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp ns ord)).
{ destruct Rel as[Pos|(Fresh&Q)].
- exact(YdBe s t hp r key(Word value)ret R H Al Limit Pos M T K V Run).
- exact(Ydai s t hp r key(Word value)ret(proj1 R)Fresh H Al Limit Q M T K V Run). }
destruct Cases as[Same|(ns&ord&stop&Hp&Ast&Done)];[now left|right;exists ns,ord,stop;exact(conj Hp(conj Ast(conj Done Logic.I)))].
Qed.
Theorem Yf4I {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)o row r hp key value ret:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YMH(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ Yo target=Yo r/\Yaw target=Yaw r/\YaT t stop target/\ Y7 t bs tx msg fence first owns/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready;pose proof Ready as(_&_&_&_&_&_&_&End&pos&idx&live&slots&Layout&_).
destruct(YdF0 s _ hp _ _ _ pos _ key _ _ Layout End Al Limit Rel)as(Sep&Fit).
pose proof(YdBf s t hp r key value ret R H Limit Sep Fit M T K V Run)as Keep.
destruct(YqA s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(YdF1 s t hp r key(Word value)ret R H Al Limit Rel M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- pose proof(YrR t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]].
exact(Yf4D s t bs tx msg fence first owns o row r hp stop Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(or_intror Bound))).
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]].
exact(Yf4E s t bs tx msg fence first owns o row r hp stop ns ord Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(or_intror Bound))).
Qed.
Theorem Yf4J {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)row name key item hp:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row tx_rows ->Yan s tx(record_offset row)(Yo item) ->Yn s hp ->YaT s hp item ->YMH(Yo item)(array_order(table_arrays_at item))(Yde(table_arrays_at item))key hp(Yaw item) ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->R t/\ (exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\Yo target=Yo item/\Yaw target=Yaw item/\YaT t stop target) /\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros R Tables BsR TxR MsgR Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Ymj s t _ name tx(Yo item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
destruct(Yf4I en fin bs pl rows n bo arr tx log builder msg fence first owns transaction_fields row item hp key(n2w 1)ret(YhE s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(YiZ s en hp item Entry Row)Pe Al Limit Rel Me T Key V Body)as(stop&target&Hp&Span&Addr&Size&Done&Tables' &Keep).
split;[eapply YhE;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yn(Yj t)stop);rewrite Exit;exact Hp|exact(conj Span(conj Addr(conj Size(YiZ fin t stop target Exit Done))))]|].
intros base bytes addr O C;change(memory(Yj t)addr=memory(Yj s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
Theorem Yf4K {F}(initial:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)row name key item hp:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row tx_rows ->Yan s tx(record_offset row)(Yo item) ->Yn s hp ->YaT s hp item ->Ydam initial s hp item key ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->R t/\ (exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\Ydan initial t stop target key/\Yo target=Yo item/\Yaw target=Yaw item/\YaT t stop target) /\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros R Tables BsR TxR MsgR Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Ymj s t _ name tx(Yo item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Pos:Ydam initial en hp item key)by(destruct initial;[exact Rel|exact(Ydax s en _ _ _ Entry Rel)]).
destruct(Yf4H initial en fin bs pl rows n bo arr tx log builder msg fence first owns transaction_fields row item hp key(n2w 1)ret(YhE s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(YiZ s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Post&Addr&Size&Done&Tables' &Keep).
split;[eapply YhE;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yn(Yj t)stop);rewrite Exit;exact Hp|split;[exact Span|split;[destruct initial;[exact(Ydax fin t _ _ _ Exit Post)|exact Logic.I]|exact(conj Addr(conj Size(YiZ fin t stop target Exit Done)))]]]|].
intros base bytes addr O C;change(memory(Yj t)addr=memory(Yj s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
Theorem Yf4L {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y3C s tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->R t/\Y3C t tx.
Proof.
intros R Tables BsR TxR MsgR(hp&item&H&Slot&Row&Width)High Fit M Key Run.
destruct(Yf4J s t bs pl rows n bo arr tx log builder msg fence first owns(Build_record_table 8 20 24 32) "addr" key item hp Tables BsR TxR MsgR(or_introl eq_refl)Slot H Row ltac:(right;rewrite Width;auto)M Key Run)as(Rt& (stop&target&Hp&Span&Addr&Sz&Done) &Keep).
split;[exact Rt|exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Width))]]].
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep tx 72 _ TxR);[exact Slot|].
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem Yf4M {F}(initial:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ydaz initial s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->R t/\(if initial then Ydaz false t tx key else Y3C t tx).
Proof.
intros R Tables BsR TxR MsgR(hp&item&H&Slot&Row&Width&Pos)M Key Run.
destruct(Yf4K initial s t bs pl rows n bo arr tx log builder msg fence first owns(Build_record_table 8 20 24 32) "addr" key item hp Tables BsR TxR MsgR(or_introl eq_refl)Slot H Row Pos M Key Run)as(Rt& (stop&target&Hp&Span&Post&Addr&Sz&Done) &Keep).
split;[exact Rt|].
assert(SlotT:Yan t tx 8(Yo target)).
{
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep tx 72 _ TxR);[exact Slot|].
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
}
destruct initial;exists stop,target;[exact(conj Hp(conj SlotT(conj Done(conj(eq_trans Sz Width)Post))))|exact(conj Hp(conj SlotT(conj Done(eq_trans Sz Width))))].
Qed.
Theorem Yf4N {F} phase(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables BsR TxR MsgR[(A&Hi&Fit)|H]M Key Run.
- destruct(Yf4L s t bs pl rows n bo arr tx log builder msg fence first owns key Tables BsR TxR MsgR A Hi Fit M Key Run)as(Rt&At).
split;[exact Rt|intros _;left;auto].
- destruct(Yf4M phase s t bs pl rows n bo arr tx log builder msg fence first owns key Tables BsR TxR MsgR H M Key Run)as(Rt&Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
End QYW.
Module QtJ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeO QaB Qc7 QT QU QRs Q1v Qgo QQ Qnz QO5 Qac QgY Qkt QJ Qab QaJ QaT Q4W Qad.
Open Scope N_scope.
Definition Yfv {F}(s:state 64 F)bs key:Prop:= (YcB s bs/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/Y1z s bs key.
Local Lemma Yf4O {F}(s t:state 64 F)bs key:Yj t=Yj s ->Yfv s bs key ->Yfv t bs key.
Proof.
intros Frame[(Linked&Lo&Hi)|Heap].
- left;exact(conj(Yov s t bs Frame Linked)(conj Lo Hi)).
- right;exact(YDU s t bs key Frame Heap).
Qed.
Local Lemma Yf4P {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfv s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->Yfv t bs key.
Proof.
intros Tables[(Linked&Lo&Hi)|Heap]Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(Ydar s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Tables Linked(or_introl eq_refl)Map Key Run).
- right.
exact(Ydaw s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Tables Heap(or_introl eq_refl)Map Key Run).
Qed.
Definition YIM {F} root(start:state 64 F)(R:state 64 F->Prop):Prop:=forall en t value,reached root start after_block_read en ->R en ->evaluate(after_block_read,en)=(Some(panSem.Return value),t) ->R t.
Theorem Yf4Q {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached root start block_lookup_tail s ->R s ->Yfv s bs key ->Ya s(strlit "addr")key ->YIM root start R ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YqK _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Ycu s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Ycu s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(Yf4O s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(YdaK mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(Ydav mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(Ycu marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
exact(Ycu done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit(Witness before done_ ret AtWitness Tb Read)).
Qed.
Local Definition optional_tail:=Yoe(Yh guestFn_get_account_optional).
Theorem Yf4R {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->R s ->account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->YIM root start R ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")optional_tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(Yf4P s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Ycu u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycu u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
pose proof(Yf4P mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(Yf4O u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
exact(Ycu last t _ _ _ _ _ _ _ _ _ _ _ _ Exit(Yf4Q root start marked last key value bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark BlockZ(YFZ mark marked key AddrM MarkM)Witness Read)).
Qed.
End QtJ.
Module QTX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qb2g QaB QT Qaw Qan Qah Qtt QQ Qac QbC Qab Qaj QJ Qfv Qic QY QN Qc5 Qu2 QG Qae Qby Qad Qak.
Open Scope N_scope.
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If YrW Yg7 panLang.Skip).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yf4S input ctxt initial k root scope s t ret(R:state 64 HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n YG<=w2n hp<=w2n Yy) -> (forall u v hp next,R u ->table_heap_frame u v hp next ->R v) -> (forall en last v,reached root scope optional_body en ->R en ->evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start Root Visit Tables Same Heap Transfer Optional Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Visit))as Ms.
rewrite YxI in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)optional_decl Lookup)as ->.
assert(Tm:R mid).
{ exact(Optional _ _ _ Read(Same s(set_locals ls(dec_clock s))eq_refl Tables)Get). }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:R b)by exact(Same mid b eq_refl Tm).
destruct(YaG empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached root scope Yg7 b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YrW Yg7 panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(Heap b Tb)as(hp&Ptr&Align&Low&High).
destruct(returning_empty_account_heap_frame start b u hp Map(Qaw.Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Root At)Ptr Align High Low Empty)as(next&Alloc&_).
exact(Transfer b u hp next Tb Alloc).
Qed.
Theorem Yf4T input ctxt initial k root scope s t ret bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun u=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->R s ->w2n YG<=w2n bs -> (forall en last v,reached root scope optional_body en ->R en ->evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start R Root Visit Live Sponge Optional Run.
refine(Yf4S input ctxt initial k root scope s t ret R D Root Visit Live _ _ _ Optional Run).
- intros u v Frame;exact(Yd0 u v bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx HostMemory)Frame)(f_equal(@memaddrs 64 HostMemory)Frame)(f_equal(@be 64 HostMemory)Frame)).
- intros u Ready;destruct(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(Tables&Indexes&Floor&Links).
exact(Yq1 u v bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Floor Links).
Qed.
Import Qau.
Theorem Yf4U input ctxt initial k root scope s t ret bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun u=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->R s ->w2n YG<=w2n bs -> (forall en last v,reached root scope optional_body en ->R en ->evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last/\forall a,YD msg 176 a ->memory last a=memory en a) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t/\forall a,YD msg 176 a ->memory t a=memory s a.
Proof.
intros D start R Root Visit Live Sponge Optional Run.
set(P:=fun u=>R u/\forall a,YD msg 176 a ->memory u a=memory s a).
refine(Yf4S input ctxt initial k root scope s t ret P D Root Visit(conj Live(fun _ _=>eq_refl))_ _ _ _ Run).
- intros u v Frame(Ready&Old);split.
+exact(Yd0 u v bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx HostMemory)Frame)(f_equal(@memaddrs 64 HostMemory)Frame) (f_equal(@be 64 HostMemory)Frame)Ready).
+intros a Own;exact(eq_trans(f_equal(fun st=>memory st a)Frame)(Old a Own)).
- intros u(Ready&Old).
destruct(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next((Tables&Indexes&Floor&Links) &Old)Frame;split.
+exact(Yq1 u v bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Floor Links Frame).
+intros a Own.
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&_&_&_&Msg&First&_).
pose proof(table_heap_before _ _ _ _ Frame)as Ptr.
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(Fit:w2n a+8<=w2n hp)by(unfold YD in Own;lia).
rewrite(table_older_words _ _ _ _ Frame a Fit);exact(Old a Own).
- intros en last v At(Ready&Old)Read.
destruct(Optional en last v At Ready Read)as(Next&Keep).
split;[exact Next|intros a Own;rewrite(Keep a Own);exact(Old a Own)].
Qed.
End QTX.
Module QbA4.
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
Import QT QU QQ QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import Qac Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal QcU.
Import QMs QaM QKr Qhl Qat Qbm QaJ Qa9 Qae2 Qxy QT QJ QQ QeO QaT Qae Qad Qab QU Qau Qaa QZ QiP QhA QaB Qrz.
Import Parameters.
Import QaX Qc7 Qac QbX Qbe Qa9.
Import QeO Qbm QZ QT QU Qaa QQ QgY Qab QaJ Qau Qat QaT Qae QcU Qad Qrz QRs Qhl.
Import panSem.
Import QeO QaB Qc7 QRs Q1v Qgo Qnz QO5 Qac QgY Qkt Qab QaJ QaT Q4W Qrz Qaa.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import QQ Qhy QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT QZ QU Qaa Qac QhI QaB QbY Qab Qat QfS Qa9 Qau QeO Qhl.
Import Qc7 Qkt QBM Qap QaJ QgY QO5 Qgo Q4W QRs Q1v.
Import Parameters SourceSemantics.
Import QT QaR Qbm QnC Qaa QZ QaJ Qat Qa9 QaT Qau Qae Qad QcU Q6t QgY.
Open Scope N_scope.
Import QYW Qgo Q1v QtJ Q4W QgY.
  Theorem Yf4V {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)o row r hp key value ret:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdBc(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ Yo target=Yo r/\Yaw target=Yaw r/\YaT t stop target/\ Y7 t bs tx msg fence first owns/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
exact(Yf4I s t bs pl rows n bo arr tx log builder msg fence first owns o row r hp key value ret Tables BsR TxR MsgR Member Field R H Al Limit(or_introl Rel)M T K V Run).
Qed.
Theorem Yf4W {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key ret:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YcB s bs ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\YcB t bs.
Proof.
intros R Tables BsR TxR MsgR(hp&item&Ptr&Slot&Row&Size)High Fit M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en bs 72=Word(Yo item))by(change(Yl(Yj en)bs 72=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Yf4I en fin bs pl rows n bo arr tx log builder msg fence first owns block_fields YaL item hp key(n2w 1)rv(YhE s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(YiZ s en hp item Entry Row)Pe Al Limit ltac:(right;rewrite Size;auto)Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
split;[eapply YhE;[exact Exit|exact Rt]|].
apply(Yov fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yj en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep bs 80 _ BsR).
- change(memory(Yj en)(bs+n2w 72)%w=Word(Yo item));rewrite Entry;exact Slot.
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Yf4X {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key ret:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y1z s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Tables BsR TxR MsgR(hp&item&Ptr&Slot&Row&Size&Pos)M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en bs 72=Word(Yo item))by(change(Yl(Yj en)bs 72=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Yf4V en fin bs pl rows n bo arr tx log builder msg fence first owns block_fields YaL item hp key(n2w 1)rv(YhE s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(YiZ s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
eapply YhE;[exact Exit|exact Rt].
Qed.
Lemma Yi7 {F}(s t:state 64 F)bs key:Yj t=Yj s ->Yfv s bs key ->Yfv t bs key.
Proof.
intros Frame[(Linked&Lo&Hi)|Heap].
- left;exact(conj(Yov s t bs Frame Linked)(conj Lo Hi)).
- right;exact(YDU s t bs key Frame Heap).
Qed.
Lemma Y3F {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfv s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->Yfv t bs key.
Proof.
intros Tables[(Linked&Lo&Hi)|Heap]Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(Ydar s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Tables Linked(or_introl eq_refl)Map Key Run).
- right.
exact(Ydaw s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Tables Heap(or_introl eq_refl)Map Key Run).
Qed.
  Theorem Yf4Y {F} root(start s t:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start block_lookup_tail s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yfv s bs key ->Ya s(strlit "addr")key ->YIM root start(fun u=>RM u/\RO u) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t.
Proof.
intros RM RO Map Visit Tables TablesO BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YqK _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycu s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(YhE s t _ _ _ _ _ _ Frame TablesO)).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Ycu s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(YhE s mark _ _ _ _ _ _ Entry TablesO)as TmO.
assert(Tz:RM marked/\RO marked).
{ destruct(Yi7 s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(YdaK mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf4W mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(Ydav mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write)|].
exact(Yf4X mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Heap Mm Key Write). }
destruct Tz as(Tz&TzO).
pose proof(Ycu marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(YhE marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb TbO)Read)as(Wd&WdO).
exact(conj(Ycu done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(YhE done_ t _ _ _ _ _ _ Exit WdO)).
Qed.
Local Definition optional_tail:=Yoe(Yh guestFn_get_account_optional).
  Theorem Yf4Z {F} root(start s t:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->YIM root start(fun u=>RM u/\RO u) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t.
Proof.
intros RM RO Map Visit Tables TablesO BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")optional_tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf4N true s u bs pl rows n bo arr tx log builder msg fence first owns key TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(Y3F s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycu u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(YhE u t _ _ _ _ _ _ Same RuO)).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycu u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YhE u mark _ _ _ _ _ _ Entry RuO)as RmO.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf4N false mark marked bs pl rows n bo arr tx log builder msg fence first owns key RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(Y3F mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(Yi7 u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(Yf4Y root start marked last key value bs pl rows n bo arr tx log builder msg fence first owns Map AtBlock Rmark RmarkO BsR TxR MsgR BlockZ(YFZ mark marked key AddrM MarkM)Witness Read)as(Lm&Lo).
exact(conj(Ycu last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(YhE last t _ _ _ _ _ _ Exit Lo)).
Qed.
End QbA4.
Module Qx7.
Import Qdq Qbm.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa0 Qa9 QbE Qby.
Import words alignment.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import QT Qab QJ Qbh Qae Qby Qad.
Import asm.
Import Qap Qa2 Qpy Qa7.
Import ProtectedGlobal.
Import QMs QaM QKr Qdq Qae2.
Import QJ QiP QhA QaX QbX Qbe Qbh Qa9.
Import Qbm QT Qab Qat QaT Qae QbE Qa0 Qad Qhl.
Import panSem.
Import QT QJ Qab QaT Qad Qa9 Qdq Qhl QbE.
Import Qap Qbh.
Import Parameters SourceSemantics.
Import QT QaR Qa0 Qbm QnC Qat Qa9 QaT Qae Qad.
Open Scope N_scope.
Import Qbh Qby.
Lemma Yf4a {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Limit);apply Keep;lia.
Qed.
Lemma YuI {F}(s t:state 64 F)bs tx msg fence first owns hp stop:Y7 s bs tx msg fence first owns ->table_heap_frame s t hp stop ->Y7 t bs tx msg fence first owns.
Proof. intros G[H E A Span B T D By W];exact(Yf4a s t bs tx msg fence first owns hp stop G H E A Span B T D By W). Qed.
  End Qx7.
Module QbA5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qrz.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat QbE Qbh Qa9 Qaj4 Qul Qbi Qgo Qbm QUw QajT Qs2 QaD.
Theorem Yf4b {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybl en hp item).
{ pose proof(YlZ s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bounds b len Own)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Ylk en fin hp item key(n2w 1)rv Re Ptr Lim Me T K V Body b len a Low Size End(proj1(YfV _ _)Apart b len Own)Cell).
Qed.
End QbA5.
Module Q2b.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qbm Qdq Qbh QaJ Qau Qat QaT Qae QbE Qa0 Qad.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qan Qai QJ QSv QaJ QG Qae Qad Qau.
Import words.
Import panLang.
Import SourceSemantics.
Import QT QJ QG Qdq Qbm.
Import alignment.
Import Qai.
Import Base Classical.
Import QT QJ QaM Qdc ProtectedGlobal.
Import QY QaX Qae Qad Qbm QaT QG.
Import lemmas.
Import QhI Qan QbY Qab Qat QfS Qa0 Qa9 QbE Qau QaJ Qby.
Import Ast HostMemory.
Import QT Qan Qab QJ QY Qbh QaJ QG Qae Qby Qad.
Import asm.
Import Qa2 Qpy Qa7 QY.
Import ProtectedGlobal.
Import QMs QaM QKr Qae2.
Import QG QiP QhA QaX QbX Qbe.
Import Qbm Qat Qae Qa0 QT QJ Qab QaT Qad Qa9 Qau Qdq Qhl QbE.
Import Qap QaJ Qbh.
Import Parameters SourceSemantics.
Import QT QaR Qa0 Qbm QnC QaJ Qat Qa9 QaT Qau Qae Qad QtJ Qbh Qby.
Import extra.
Import QT QaQ Qad QiF Qef QJ Qnj Qai QG Qha QgV QY Qae Qkb Qab QiP Qau QaT Qdq Qbm QaM Qan.
Open Scope N_scope.
Import QbF QSv QQ6 QS3.
Lemma Yf4c {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)P88 Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as((Base&Width&Wide&Rep) &Sep).
destruct(YcE s hp _ _ _ _ Rep Base Wide b len Seg)as(FloorB&Size&Limit).
specialize(Sep _ _ b len P88 Seg);unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia.
Qed.
  Lemma Yf4d input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YIM(Yh guestFn_get_account)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm&Ro)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yf4c en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.
End Q2b.
Module QbA6.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag Qaq QiB Qdx Qap.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import QY Qah Qaw.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QhA QaMx QAl QaN4 QaMy Qc1 Qh9 QhW Qc7 QaEq QaQ Qzx QgV QarB Qae Qai QaYo QCr Qad.
Local Opaque guestAst Yi evaluate.
Theorem Yf4e input ctxt s0 k en st last rv nib addr base sp lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaN en ->reached YaN en after_block_read st ->scratchStart<=w2n addr ->Yn st base ->w2n base<=w2n Yy ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)YaF=Some(ValWord nib) ->w2n nib+64<=w2n addr ->evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Sub))as C.
apply(YkW st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold YcvG in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(reached_trans _ _ _ _ _ _ Sub At)as Visit.
+refine(YbqI start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow(Yjx addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcPv start u site xs _ ls rt M Base All Here Enter).
assert(Mark:YJK site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybpp _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mark)as ->.
pose proof(Yxt _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Ycvh start st u base lower M Base U Saved(reached_trans _ _ _ _ _ _ Root Sub)Hp Fit At ltac:(lia))as(hp&fp&sc&Ptr&Ord&_).
assert(Arenas:YcPI(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_&S);rewrite(Ydyr st u C At),Sp in S;injection S as<-;exact Cap. }
assert(Fields:YcPH(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yi)by exact(YN _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcPS start u field_state Yw0 xs _ ls rt i e val(proj1 M) (YXh input ctxt s0 k D)All Here Enter Seen Read). }
unfold YnW in*;rewrite(YcPK start u t Yw0 xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yaf YaF Yr6(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as G.
apply(Ycvm st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End QbA6.
Module QbA7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qrz.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat QbE Qa9 Qaj4 Qul Qbi Qgo Qbm QUw QajT QsA.
Theorem Yf4f {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) -> (forall k,List.In k Yx7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ exists stop,Yn t stop/\w2n stop<=w2n Yy.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(YqA en fin hp rv Me Ptr Al Lim Body)as(Gl&stop&Hp&_&_&Fit).
split.
- intros k In;change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals(Yj s))k);rewrite Exit,<-Entry;exact(Gl k In).
- exists stop;split;[change(Yn(Yj t)stop);rewrite Exit;exact Hp|exact Fit].
Qed.
End QbA7.
Module QbA8.
Import QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import Qc7 QmA.
Import alignment.
Import Qkt QaJ QgY QbA1 QbA7 QsA.
Local Opaque guestAst Yi evaluate.
Import Q7q.
Theorem Yf4g {scope:prog 64} input ctxt s0 k sys en st last target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en block_lookup_tail st ->Yak st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Sys Active Site Tables Key Sp Cap Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Active)as Root.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
destruct(YqK _ _ st last target rv Site(proj1 Ms)Key Run)as[Eq|(m&fin&before&done_&v&AtMark&Entry&K&Mark&Next&_&AtW&Read&Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(Ycu st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(Yj m));rewrite Entry;exact Ms).
pose proof(Yf4A m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark addr Floor)as MarkHigh.
destruct(Yf4f m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl&h&H&Fit).
assert(Hb:Yn before h)by(change(Yn(Yj before)h);rewrite Next;exact H).
assert(G:forall k,List.In k Yx7 ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yj before))key=FLOOKUP(globals(Yj st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(reached_trans _ _ _ _ _ _ Active AtW)as Wsys.
destruct(Ycvk input ctxt s0 k sys after_block_read before D Sys Wsys)as(owner&nib&B&Nib&Nlo).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Lim&BsFit&TxFit&F0&F1&First&BG&_).
rewrite(G(strlit "bs") (or_introl eq_refl)),BG in B;injection B as<-.
pose proof(YaP _ _ _ _ Wsys)as Time;rewrite Read in Time;cbn[snd]in Time.
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold Yx7;cbn[List.map List.In];tauto]).
pose proof(Ydyt input ctxt s0 k before done_ rv nib addr h sp lower D(reached_trans _ _ _ _ _ _ Root AtW)Floor Hb Fit S Cap U P ltac:(lia)Nib ltac:(change(w2n Yy)with scratchStart in Lim;lia)Read)as W.
change(memory(Yj last)addr=memory(Yj st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(Yj before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
End QbA8.
Module QbA9.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QgW Qhy QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QeO.
Import alignment.
Import Qbj Qap QaJ QgY QUw QO5 QRI Qaj9 Qaji QsA.
Local Opaque guestAst Yi evaluate.
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:= (Y3C s tx/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/Ydaz initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:Yj t=Yj s ->account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof. intros E[(A&Hi&Fit)|H];[left;exact(conj(Y6S s t tx E A)(conj Hi Fit))|right;exact(YJS phase s t tx key E H)]. Qed.
Theorem account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(A&Hi&Fit)|H]M Key Run.
- destruct(YdaL s t bs pl rows n bo arr tx log builder msg fence first key Tables A Hi Fit M Key Run)as(Rt&At).
split;[exact Rt|intros _;left;auto].
- destruct(Ydb0 phase s t bs pl rows n bo arr tx log builder msg fence first key Tables H M Key Run)as(Rt&Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
Import QbA8.
Theorem Yf4h {scope:prog 64} input ctxt s0 k sys en mark after result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en(Yoe(Yh guestFn_get_account_optional))after ->Yak mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->mapped mark ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(Yoe(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->memory result addr=memory mark addr.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(YdaS mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(YdcH mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Yx7)by(unfold Yx7;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Sys)Active)After)as Ma.
destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(YdaS m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(YdcH m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yj m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Yf4g input ctxt s0 k sys en z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Floor U P Time Read)as Hb.
rewrite<-H1;change(memory(Yj result)addr=memory(Yj after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End QbA9.
Module QbAA.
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
Import QT QU QN Qax QBQ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qbg QaZ Qap Qbe QqT QgI QeE Qe6 QaL QdH QEB.
Import alignment.
Import Qr7 QZ0.
Lemma Yf4i {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->Yn7 s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n a) ->~YY0 nodes next a ->a<>Yf8 order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Dist&Stride&Width&Fit&KeyRoom&Len&Str&K&N&Count&O).
pose proof Ranges as(_&NodeRoom&_).
assert(Small:cap+2<dimword 64)by lia.
rewrite Y1G in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YEg entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ2 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply YdI in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:Yn7 pre tab keys nodes order pos size stride cap).
{ unfold Yn7;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(YeUp pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ix ltac:(lia)LayoutP Tail a Above Out Entry CountDist).
Qed.
End QbAA.
Module QbAB.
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
Import QT QU QN Qax QQ QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QaK Qa1 Qam QN QT Qa7 Qbg Qap Qbe QgI QeE QaL Qy1 Qdr QsX Qab QEB Qe6 QbX QbAA QZ0 QaQ QcZ.
Definition Yf4j(tab keys nodes order idx pos:word 64)(size stride:N):footprint:=fun a=> (w2n keys+w2n idx*stride<w2n a+8/\w2n a<w2n keys+w2n idx*stride+size) \/YY0 nodes idx a \/a=Yf8 order pos \/exists i,List.In i[24;56;64] /\a=(tab+n2w i)%w.
Lemma Yf4k {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->Yn7 s tab keys nodes order pos size stride cap ->evaluate(Yqr,s)=(Some(panSem.Return ret),t) ->Ywz(Yf4j tab keys nodes order idx pos size stride)(memory s)(memory t).
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Run A L Call)as Shape.
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YfI val Shape)as(w& ->);lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(Yc4 _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbT pre post _(Var Local(strlit "nl"))_ _(Ybj pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_&_&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
intros cell Apart;change(memory post cell=memory s cell);rewrite Else.
- apply(Yf4i entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call).
+destruct(N.le_gt_cases(w2n cell+8)(w2n keys+w2n idx*stride));[now left|right;apply NNPP;intro No;apply Apart;left;lia].
+intro X;apply Apart;right;now left.
+intro X;apply Apart;right;right;now left.
+intro X;apply Apart;right;right;right;exists 24;split;[cbn;auto|exact X].
+intro X;apply Apart;right;right;right;exists 64;split;[cbn;auto|exact X].
- intro X;apply Apart;right;right;right;exists 56;split;[cbn;auto|exact X].
Qed.
Theorem Yf4l {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YeB s tab ->Ydd s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->Yn7 s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ywz(Yf4j tab keys nodes order idx pos size stride)(memory s)(memory t).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZC entry z tab val eq_refl Empty Call)as ->.
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 YmZ=Some(ValWord(n2w 1)))by(cbn[YmZ eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If YmZ Yqr panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(Yqr,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaI st0 finish R))].
assert(Head0:Ydd st0 tab(n2w 0)idx cap stride)by(unfold Ydd,Yl;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:Yn7 st0 tab keys nodes order pos size stride cap)by(change(Yn7 z tab keys nodes order pos size stride cap);unfold Yn7,Yan,Yl;rewrite Dom,Mem;exact Layout).
intros cell Apart;change(memory fin cell=memory s cell);rewrite<-Mem.
exact(Yf4k st0 fin tab idx size stride keys nodes order pos cap value ret(YI _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R cell Apart).
Qed.
End QbAB.
Module QDa.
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
Import QiF Qaa QN QT Qa7 Qap Qbe QgI QeE Qfg QaL Qdr Qab QbX QZ0 QbAB Qaz3 QaBc Qau QaQ.
Import Parameters.
Definition YsR(tab keys nodes ord parent:word 64)stride cap:=scratchStart<=w2n ord/\ w2n ord+(cap+1)*8<=w2n nodes/\w2n nodes+(cap+1)*32<=w2n keys/\ w2n keys+(cap+1)*stride<=w2n tab/\w2n tab+88<=w2n parent.
Lemma Yf4m tab keys nodes ord parent stride cap:YsR tab keys nodes ord parent stride cap ->YeUj tab nodes ord cap/\YU tab 88 keys((cap+1)*stride).
Proof. intros(_&O&N&K&H);pose proof(w2n_lt parent);unfold YeUj,YU;repeat split;lia. Qed.
Lemma Yf4n tab keys nodes ord parent idx pos size stride cap:YsR tab keys nodes ord parent stride cap ->w2n idx<=cap ->w2n pos<=cap ->size<=stride ->forall a,Yf4j tab keys nodes ord idx pos size stride a ->scratchStart<w2n a+8/\w2n a<w2n parent.
Proof.
intros(Low&O&N&K&H)I J Len a[Copy|[Node|[->|(i&In& ->)]]];pose proof(w2n_lt parent)as Big.
- split;nia.
- destruct Node as(i&In& ->);assert(Small:i<=24)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Fit:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(YsI _ _ _ cap),Fit by(try rewrite Fit;lia);lia.
- rewrite Ybau,Yq by lia;lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
Qed.
Theorem Yf4o {F}(s t:state 64 F)tab keys nodes ord parent idx pos key value ret cap:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YsR tab keys nodes ord parent 24 cap ->YeB s tab ->Ydd s tab(n2w 0)idx cap 24 ->w2n idx<=cap ->w2n pos<cap ->Yan s tab 0(n2w 20) ->Yan s tab 8(n2w 24) ->Yan s tab 32 keys ->Yan s tab 40 nodes ->Yan s tab 24 pos ->Yan s tab 48 ord ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall P:footprint,(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->exists W,YiR P W/\Ywz W(memory s)(memory t).
Proof.
intros M T Key V Layout Root Head I J Len Str Keys Nodes Count Ord Run P Band.
exists(Yf4j tab keys nodes ord idx pos 20 24);split.
- intros a Read W;destruct(Yf4n tab keys nodes ord parent idx pos 20 24 cap Layout I ltac:(lia)ltac:(lia)a W);destruct(Band a Read);lia.
- apply(Yf4l s t tab idx 20 24 keys nodes ord pos cap(panSem.Word value)ret M T V Root Head I J);[|exact Run].
destruct(Yf4m _ _ _ _ _ _ _ Layout)as(Ranges&Apart);pose proof Layout as(_&_&_&K&_).
unfold Yn7;split;[exact Ranges|split;[exact Apart|]];repeat first[exact Len|exact Str|exact Keys|exact Nodes|exact Count|exact Ord|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End QDa.
Module QbAC.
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
Import QT QU QN Qax QQ QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QaK Qa1 Qam QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE QaL Qy1 Qdr QsX Qab Qe6 QbX QZ0 QaQ Qaz3 Qaz4 Qiy.
Definition Yf4p {F}(s:state 64 F)tab idx size stride keys nodes order pos cap:=Yn7 s tab keys nodes order(pos+n2w 1)%w size stride cap/\ Ydd s tab(n2w 0) (idx+n2w 1)%w cap stride/\Yl s tab 56=panSem.Word idx/\ YkV s nodes idx 24(n2w size*n2w 8)%w/\ memory s(Yf8 order pos)=panSem.Word idx.
Lemma Yf4q {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->Yn7 s tab keys nodes order pos size stride cap ->evaluate(Yqr,s)=(Some(panSem.Return ret),t) ->Yf4p t tab idx size stride keys nodes order pos cap.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YeUr entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Tag&Ord& -> &Gl&Hd&Lay).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(Yc4 _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbT pre post _(Var Local(strlit "nl"))_ _(Ybj pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_&New&Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dom.
assert(Keep:forall off w,off<88 ->off<>56 ->Yan z tab off w ->Yan post tab off w).
{ intros off w B D[Valid Old];split;[rewrite Dom;exact Valid|unfold Yl;rewrite Else;[exact Old|]].
intro Eq;apply YdI in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
change(Yf4p post tab idx size stride keys nodes order pos cap).
destruct Lay as(Ranges&Apart&Stride&Width&Fit&KeyRoom&Len&Str&K&N&Count&O).
destruct(YeUk tab nodes order cap idx pos Ranges Ix ltac:(lia))as(NH&OH&_).
split;[unfold Yn7;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
split;[intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Hd;exact Case]|].
split;[exact New|split].
- destruct Tag as(Link&In);split;[unfold YfZ;rewrite Else;[exact Link|intro Eq;apply(NH 56(n2w 24)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact Eq]|rewrite Dom;exact In].
- rewrite Else;[exact Ord|intro Eq;apply(OH 56 ltac:(reflexivity));symmetry;exact Eq].
Qed.
Theorem Yf4r {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YeB s tab ->Ydd s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->Yn7 s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yf4p t tab idx size stride keys nodes order pos cap.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZC entry z tab val eq_refl Empty Call)as ->.
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 YmZ=Some(ValWord(n2w 1)))by(cbn[YmZ eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If YmZ Yqr panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(Yqr,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaI st0 finish R))].
assert(Head0:Ydd st0 tab(n2w 0)idx cap stride)by(unfold Ydd,Yl;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:Yn7 st0 tab keys nodes order pos size stride cap)by(change(Yn7 z tab keys nodes order pos size stride cap);unfold Yn7,Yan,Yl;rewrite Dom,Mem;exact Layout).
exact(Yf4q st0 fin tab idx size stride keys nodes order pos cap value ret(YI _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End QbAC.
Module QD6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QEB Qfg Qe6 Qaa QQ QU QaQ QN QT QZ0 QbAA QeE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yuk(a base:word 64)len:=w2n a+8<=w2n base \/w2n base+len<=w2n a.
Definition YGl(a tab keys nodes order:word 64)stride cap:=Yuk a tab 88/\Yuk a keys((cap+1)*stride) /\Yuk a nodes((cap+1)*32) /\Yuk a order((cap+1)*8).
Definition Yf4s(tab keys nodes order:word 64)stride cap:=w2n tab+88<=dimword 64/\w2n keys+(cap+1)*stride<=dimword 64/\w2n nodes+(cap+1)*32<=dimword 64/\w2n order+(cap+1)*8<=dimword 64.
Lemma Yf4t(a tab:word 64)off:off+8<=88 ->w2n tab+88<=dimword 64 ->Yuk a tab 88 ->a<>(tab+n2w off)%w.
Proof.
intros O R S E;subst a;unfold Yuk in S;rewrite Yq in S by lia;lia.
Qed.
Lemma node_field_unsigned'(nodes i:word 64)cap off:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->off<32 ->w2n(Yb6 nodes i(n2w off))=w2n nodes+w2n i*32+off.
Proof.
intros R I O;change(dimword 64)with 18446744073709551616 in R.
unfold Yb6,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 32)by lia;rewrite(N.mod_small off)by lia.
rewrite(N.mod_small(w2n i*32))by lia;rewrite(N.mod_small(w2n i*32+off))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma order_slot_unsigned'(order pos:word 64)cap:w2n order+(cap+1)*8<=dimword 64 ->w2n pos<=cap ->w2n(Yf8 order pos)=w2n order+w2n pos*8.
Proof.
intros R I;change(dimword 64)with 18446744073709551616 in R.
unfold Yf8,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 8)by lia;rewrite(N.mod_small(w2n pos*8))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma Yf4u(a nodes i:word 64)cap off:w2n i<=cap ->off+8<=32 ->w2n nodes+(cap+1)*32<=dimword 64 ->Yuk a nodes((cap+1)*32) ->a<>Yb6 nodes i(n2w off).
Proof. intros I O R S E;subst a;unfold Yuk in S;rewrite(node_field_unsigned' nodes i cap off R I ltac:(lia))in S;lia. Qed.
Lemma Yf4v(a nodes i:word 64)cap:w2n i<=cap ->w2n nodes+(cap+1)*32<=dimword 64 ->Yuk a nodes((cap+1)*32) ->~YY0 nodes i a.
Proof. intros I R S(k&In&E);apply(Yf4u a nodes i cap k I ltac:(cbn in In;lia)R S E). Qed.
Lemma Yf4w(a order pos:word 64)cap:w2n pos<=cap ->w2n order+(cap+1)*8<=dimword 64 ->Yuk a order((cap+1)*8) ->a<>Yf8 order pos.
Proof. intros I R S E;subst a;unfold Yuk in S;rewrite(order_slot_unsigned' order pos cap R I)in S;lia. Qed.
      Lemma Yf4x {F}(s t:state 64 F)(tab next keys nodes order pos a:word 64)size stride cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->Yn7 s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->Yf4s tab keys nodes order stride cap ->YGl a tab keys nodes order stride cap ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout Run(R&Rk&Rn&Ro)(S&Sk&Sn&So).
pose proof Layout as(_&_&_&Width&_).
assert(Mul:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
apply(Yf4i s t tab next size stride keys nodes order pos cap value ret M T V Head Ix P Layout Run).
- unfold Yuk in Sk;destruct Sk as[L|H];[left;lia|right;lia].
- exact(Yf4v a nodes next cap Ix Rn Sn).
- exact(Yf4w a order pos cap ltac:(lia)Ro So).
- exact(Yf4t a tab 24 ltac:(lia)R S).
- exact(Yf4t a tab 64 ltac:(lia)R S).
Qed.
End QD6.
Module QbAD.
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
Import QT QU QN Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 QaZ Qap Qbe QgI QAI Qfg Qab QbX QbAB QaQ.
Import Parameters.
Import QDa Q5a Q6I.
Definition Yf4y(parent a:word 64):=w2n a+8<=scratchStart \/w2n parent<=w2n a.
Lemma Yf4z tab keys nodes ord parent idx pos a:YsR tab keys nodes ord parent 24 4 ->w2n idx<=4 ->w2n pos<=4 ->Yf4y parent a -> ~Yf4j tab keys nodes ord idx pos 20 24 a.
Proof. intros L I J Outside W;destruct(Yf4n tab keys nodes ord parent idx pos 20 24 4 L I J ltac:(change(20<=24);lia)a W);unfold Yf4y in Outside;lia. Qed.
Lemma Yf50 {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p ret:YsR tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->Ya s(strlit "t")tab ->eval s(Ye9 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yvo,s)=(Some(panSem.Return ret),t) ->forall a,Yf4y parent a ->memory t a=memory s a.
Proof.
intros L BI BL BN BP T Ns I Lf N P Run a Out.
destruct(YbYW s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w&_&In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=4 ->List.In off[0;8;16;24] ->a<>Yb6 nodes i(n2w off)).
{ intros i off B O Eq;apply(Yf4z _ _ _ _ _ i i a L B B Out);right;left;exists off;auto. }
assert(Header:a<>(tab+n2w 56)%w).
{ intro Eq;apply(Yf4z _ _ _ _ _ p p a L BP BP Out);right;right;right;exists 56;split;[cbn;auto|exact Eq]. }
unfold YTo in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try(symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=Yb6 nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption)ltac:(cbn;auto 6)Eq)end].
Qed.
End QbAD.
Module QbAE.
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
Import QT QU QN Qax QBQ Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qt2 Qa7 Qbg QaZ Qap Qbe QgI QAI QaL Qab QEB QbX Qaz3 QaQ Qax.
Import Parameters.
Import QDa QaAc QbAD.
Theorem Yf51 {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p bit ret:YsR tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->YEg s tab ni(n2w 4) ->Yan s tab 40 nodes ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->forall a,Yf4y parent a ->memory t a=memory s a.
Proof.
intros Layout BI BL BN BP Head Ns Code T Bit L N P Run.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbXG entry z tab nodes ni(n2w 4)bit id Code eq_refl eq_refl Head BI Ns Call)as(-> &Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Keep:forall a,a<>(tab+n2w 64)%w ->~YY0 nodes ni a ->memory z a=memory s a).
{ intros a D Out;rewrite Words,YXg by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye9 40)=Some(ValWord nodes)).
{ apply(YdB _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply YdI in Eq;[discriminate|reflexivity|reflexivity].
- intros(off&In&Eq);destruct(Yf4m _ _ _ _ _ _ _ Layout)as(Ranges&_).
apply(proj1(YeUk _ _ _ _ ni ni Ranges BI BI)40(n2w off)ltac:(reflexivity));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf50 pre fin tab keys nodes ord parent ni nl n p ret Layout BI BL BN BP Tp Read(YaS _ _ _));try exact Tail;try exact Outside;try(apply Yat;[discriminate|assumption]).
- change(memory z a=memory s a);apply Keep;intro Bad;apply(Yf4z _ _ _ _ _ ni ni a Layout BI BI Outside).
+right;right;right;exists 64;split;[cbn;auto|exact Bad].
+right;now left.
Qed.
End QbAE.
Module QbAF.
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
Import QT QU QN Qax QBQ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qbg QaZ Qap Qbe QgI QeE QAI Qab QbX QbAA QZ0 QaQ Qax.
Import Parameters.
Import QDa Qaz4 QbAC QbAD QbAE.
Theorem Yf52 {F}(s t:state 64 F)tab keys nodes ord parent bit value ret:YsR tab keys nodes ord parent 24 4 ->Yf4p s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")(n2w 1) ->Ya s(strlit "p")(n2w 0) ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->forall a,Yf4y parent a ->memory t a=memory s a.
Proof.
intros Region(Lay&Head&Root&Tag&Ord)M T Bit V N P Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(Yn7 s tab keys nodes ord(n2w 1)20 24 4)in Lay.
change(Ydd s tab(n2w 0)(n2w 2)4 24)in Head.
assert(B:w2n(n2w 2:word 64)<=4)by(change(2<=4);lia).
assert(J:w2n(n2w 1:word 64)<4)by(change(1<4);lia).
destruct(YeUr entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value id M eq_refl eq_refl Head B J Lay Call)as(_&_& -> &_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Alloc:YEg pre tab(n2w 3)(n2w 4))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf51 pre fin tab keys nodes ord parent(n2w 3)(n2w 2)(n2w 1)(n2w 0)bit ret Region);try(change(3<=4);lia);try(change(2<=4);lia);try(change(1<=4);lia);try(change(0<=4);lia);try exact Alloc;try exact Ns;try exact Tail;try exact Outside;try apply YaS;try(apply Yat;[discriminate|assumption]).
exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- pose proof(Yf4z _ _ _ _ _(n2w 2)(n2w 1)a Region B ltac:(change(1<=4);lia)Outside)as Out.
apply(Yf4i entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value _ M eq_refl eq_refl Head B J Lay Call).
+destruct(N.le_gt_cases(w2n a+8)(w2n keys+w2n(n2w 2:word 64)*24));[now left|right;apply NNPP;intro No;apply Out;left;lia].
+intro Hit;apply Out;right;now left.
+intro Hit;apply Out;right;right;now left.
+intro Hit;apply Out;right;right;right;exists 24;split;[cbn;auto|exact Hit].
+intro Hit;apply Out;right;right;right;exists 64;split;[cbn;auto|exact Hit].
Qed.
End QbAF.
Module QbAG.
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
Import QT QN QU Qax Qsk QgI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QSc Qam QaK QaO QZ Qa7 QiF.
Definition Yf53 {F}(s:state 64 F)(fp sp:word 64):=FLOOKUP(globals s)YCE=Some(ValWord fp) /\ FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ w2n fp<=w2n sp.
Definition Yf54 {F} (need:bool)names p:=forall(s t:state 64 F)tab fp sp ret,code s=Yi ->Yf53 s fp sp ->Ya s(strlit "t")tab ->YAw names s -> (need=true ->Yl s tab 24=panSem.Word(n2w 0)) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Yl t tab 24=panSem.Word(n2w 0).
Lemma Yf55 {F} need names off e p:off<>n2w 24 ->scalar_field names e=true -> @Yf54 F need names p -> @Yf54 F need names(Seq(Store(increment(strlit "t")off)e)p).
Proof.
intros Ne Sc Tail s t tab fp sp ret C A T V Z Run.
destruct(YaAH _ _ _ Sc V)as(v&E).
destruct(YaAI _ _ _ _ _ _ _ _(Ybj _ _ _ _ T)E Run)as(u' &L&G&O&R').
  assert(Cu:code u'=Yi)by(pose proof(evaluate_code_invariant _ _ _ _ Run);pose proof(evaluate_code_invariant _ _ _ _ R');congruence).
apply(Tail u' t tab fp sp ret Cu);try exact R'.
- unfold Yf53 in*;rewrite G;exact A.
- unfold Ya;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intro N;unfold Yl;rewrite O;[apply Z,N|].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.
Lemma Yf56 {F} names p:@Yf54 F true names p -> @Yf54 F false names(Seq(Store(increment(strlit "t")(n2w 24))(Const(n2w 0)))p).
Proof.
intros Tail s t tab fp sp ret C A T V _ Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Put&R).
destruct(YbT s u _(Const(n2w 0))_(n2w 0) (Ybj _ _ _ _ T)eq_refl Put)as(_&New&_).
destruct(Ybr _ _ _ _ Put)as(L&G).
apply(Tail u t tab fp sp ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)C));try exact R.
- unfold Yf53 in*;rewrite G;exact A.
- unfold Ya;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intros _;exact New.
Qed.
Lemma Yf57 {F} need names k e p:k<>strlit "t" ->YavX e=true -> @Yf54 F need(k::names)p ->@Yf54 F need names(DecCall k One(strlit "scratch_alloc")[e]p).
Proof.
intros Diff Arg Tail s t tab fp sp ret C(Fp&Sp&Ord)T V Z Run.
destruct(YavZ _ _ _ _ _ _ _ _ C Fp Sp Ord Arg Run)as(u&last&ptr&bytes&_&L&Mem&Cu&Gu&Low&_&Mt&_&R).
unfold Yl;rewrite Mt;apply(Tail u last tab fp ptr ret Cu);try exact R.
- unfold Yf53;rewrite Gu,!FLOOKUP_UPDATE;auto.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence||exact T.
- intros key In;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[eexists;reflexivity|].
destruct In as[Eq|I];[congruence|apply V,I].
- intro H;unfold Yl;rewrite Mem;apply Z,H.
Qed.
Lemma Yf58 {F} names:@Yf54 F true names(panLang.Return(Var Local(strlit "t"))).
Proof.
intros s t tab fp sp ret C A T V Z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite T in Run;destruct(_<=?_)in Run;[injection Run as<- <-;apply Z;reflexivity|discriminate].
Qed.
Theorem Yf59 {F}:@Yf54 F false table_names table_fields.
Proof.
repeat first[apply Yf56|apply Yf55;[vm_compute;discriminate|reflexivity|] |apply Yf57;[discriminate|reflexivity|]|apply Yf58].
Qed.
End QbAG.
Module QP5.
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
Import QT QN QU QgI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ Qam.
Import Parameters.
Import QaK QaO Qa7 QiF.
Definition Y7r(keys nodes ord:word 64):list(N*word 64):= [(0,n2w 20);(8,n2w 24);(16,n2w 4);(24,n2w 0);(32,keys);(40,nodes);(48,ord);(56,n2w 0);(64,n2w 1);(72,n2w 0);(80,n2w 4)].
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:Ya s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->forall i,i<88 ->off<88 ->Yl u tab i=if N.eq_dec i off then panSem.Word val else Yl s tab i.
Proof.
intros T V E i Small Off;destruct(YbT _ _ _ _ _ _(Ybj _ _ _ _ T)V E)as(_&New&Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply YdI in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold Ya in*;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_|-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _|-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_|-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _|-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in destruct(Yc4 _ _ _ _ _ _ run)as(next&put&tail);lazymatch type of put with evaluate(Store _ ?rhs,?st)=_=>pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local)ltac:(resolve_local)put)as effect end;destruct(Ybr _ _ _ _ put)as(loc&gl);pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put)previous_code)as new_code.
End QP5.
Module QOI.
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
Import QT QN QgI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ.
Import Parameters.
Import QDa QP5.
Definition Yf5A {F}(s:state 64 F)tab parent:=exists keys nodes ord,YsR tab keys nodes ord parent 24 4/\ forall i w,List.In(i,w)(Y7r keys nodes ord) ->Yl s tab i=panSem.Word w.
End QOI.
Module Q4M.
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
Import QiF Qa1 QN QT Qa7 QaZ Qap Qbe QgI QaL Qab QbX QaQ.
Import Parameters.
Import QOI QP5 QDa QaBD Qbr Qap.
Import alignment.
Lemma Yf5B {F}(s t:state 64 F)tab ret:mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->aligned 3 tab.
Proof.
intros M T Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&_).
change(eval s(panLang.Load One(increment(strlit "t")(n2w 0)))=Some v)in Read;cbn[eval]in Read.
rewrite(Ybj s _ _ _ T)in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
destruct(classical_dec _)as[D|D];[|discriminate Read].
apply YbZP;rewrite<-(proj2 M);rewrite(proj1 WORD_ADD_0)in D;exact D.
Qed.
Theorem Yf5C {F}(s t:state 64 F)parent tab key value ret P:mapped s ->YH parent ->Yf5A s tab parent ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->exists W,YiR P W/\Ywz W(memory s)(memory t).
Proof.
intros M Fr(keys&nodes&ord&Layout&Cells)T K V Run Band.
assert(Ftab:YH tab).
{ pose proof(Yf5B s t tab ret M T Run)as Al;destruct Fr as(_&Roof&_);destruct Layout as(Lo&A&B&C&End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(Y7r keys nodes ord) ->Yan s tab i w).
{ intros i w Small Div In;exact(conj(Ycr s tab i M Ftab ltac:(lia)Div)(Cells i w In)). }
apply(Yf4o s t tab keys nodes ord parent(n2w 1)(n2w 0)key value ret 4 M T K V Layout);try exact Run;try exact Band;try reflexivity.
{ apply Cells;cbn;auto 12. }
{ intros off w[Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
all:apply Slots;try reflexivity;cbn;auto 12.
Qed.
End Q4M.
Module QbAH.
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
Import QiF QN QT Qt2 Qa7 Qap Qbe QgI QAI QaL QdH.
Import Q6R QaBl QBn Qab.
Import Parameters.
Import QbAF QDa QbAD QbAC QaBD Qbr.
Lemma Yf5D {F}(s:state 64 F)tab keys nodes ord parent:mapped s ->YH parent ->YsR tab keys nodes ord parent 24 4 ->Yf4p s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->Yan s tab 56(n2w 1).
Proof.
intros M Fr Region((_&_&_&_&_&_&Len&_) &_&Root&_).
split;[|exact Root].
assert(Ftab:YH tab).
{ destruct Fr as(_&Roof&_);destruct Region as(Lo&A&B&C&End);split;[lia|split;[lia|]].
apply YbZP;rewrite<-(proj2 M);pose proof(proj1 Len)as Al;rewrite(proj1 WORD_ADD_0)in Al;exact Al. }
exact(Ycr s tab 56 M Ftab ltac:(lia)eq_refl).
Qed.
Theorem Yf5E {F}(s t:state 64 F)tab keys nodes ord parent d value ret:YsR tab keys nodes ord parent 24 4 ->YH parent ->Yf4p s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->w2n d<160 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->forall a,Yf4y parent a ->memory t a=memory s a.
Proof.
intros Region Fr State Strict M T D V Run a Out.
pose proof State as((_&_&_&_&_&_&_&_&_&Ns&_) &_&_&Tag&_).
pose proof(Yf5D s tab keys nodes ord parent M Fr Region State)as Root.
destruct(YbbG s t YjD nodes(n2w 1)(n2w 160)d ret Tag D ltac:(change(w2n d<=160);lia) (YdB _ _ _ _ T(proj1 Ns)(proj2 Ns))(YdB _ _ _ _ T(proj1 Root)(proj2 Root))Run)as(u&fin&N&P&Frame&Keep&Tail&End).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Frame;exact M).
assert(Su:Yf4p u tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(Yf4p(Yj u)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite Frame;exact State).
change(memory(Yj t)a=memory(Yj s)a);rewrite<-End,<-Frame.
apply(Yf52 u fin tab keys nodes ord parent d value ret Region Su Mu);try assumption.
all:unfold Ya;match goal with|- FLOOKUP _ ?k=_=>rewrite(Keep k eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));assumption end.
Qed.
End QbAH.
Module QbAI.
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
Import QiF QN QT Qt2 Qa7 Qbg Qap Qbe QgI QdH.
Import Q6R Qab QaCC QQO QOC QbAH QbAD QDa QbAC QaBz.
Theorem Yf5F {F}(s t:state 64 F)tab keys nodes ord parent a b value ret:YsR tab keys nodes ord parent 24 4 ->YH parent ->Yf4p s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Yps=Some(ValWord a) ->Ya s(strlit "klen")(n2w 20) ->Ya s(strlit "leaf")(n2w 1) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->forall x,Yf4y parent x ->memory t x=memory s x.
Proof.
intros Region Fr State M T B A Len Leaf V Run x Out.
destruct(YbcC s t a b 20 ret M B A Len(or_introl eq_refl)Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&Small&New&Frame)].
all:change(memory(Yj t)x=memory s x);rewrite Frame.
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof State as((_&_&_&_&_&_&_&_&_&Ns&_) &_).
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
apply(proj2(Ybbk pre fin nodes(n2w 1)value ret(YdB _ _ _ _ Tp(proj1 Ns)(proj2 Ns))ltac:(apply Yat;[discriminate|exact Leaf])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up)).
intro Eq;apply(Yf4z _ _ _ _ _(n2w 1)(n2w 1)x Region ltac:(change(1<=4);lia)ltac:(change(1<=4);lia)Out);right;left;exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
apply(Yf5E pre fin tab keys nodes ord parent d value ret Region Fr State Small M);try exact New;try exact Out.
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End QbAI.
Module QbAJ.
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
Import QT QU QN Qax QQ Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qa1 QN QT Qt2 Qa7 Qbg Qap Qbe QgI Qe6 QaL Qy1 QsX Qab.
Import QVX QQO Qiy QOC QbAH QbAD QDa QbAC QbAI.
Theorem Yf5G {F}(s t:state 64 F)tab keys nodes ord parent key value ret:YsR tab keys nodes ord parent 24 4 ->YH parent ->Yf4p s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,Yf4y parent a ->memory t a=memory s a.
Proof.
intros Region Fr State M T K V Run a Out.
pose proof(Yf5D s tab keys nodes ord parent M Fr Region State)as Root.
pose proof State as((_&_&_&_&_&_&Len&Str&Ks&Ns&_) &_&_&Tag&_).
assert(Tree:YpQ s nodes(n2w 160)(fun i=>i=n2w 1)(fun _=>n2w 160)).
{ intros i ->;split;[exact Tag|split;[reflexivity|contradiction]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w 20))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w 20))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Oe:YpQ entry nodes(n2w 20*n2w 8)%w(fun i=>i=n2w 1)(fun _=>n2w(20*8)))by(rewrite word_mul_n2w;exact Tree).
destruct(YbY2 entry z tab(n2w 20)nodes(n2w 1)_ _ val eq_refl Len Ns Root Oe eq_refl Call)as(leaf& -> &Valid&Terminal).
change(leaf=n2w 1)in Valid;subst leaf.
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")(n2w 1))by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body YmZ eval]in End;rewrite L in End.
change(evaluate(Yq4,st0)=(Some(panSem.Return ret),last))in End.
assert(Adr:eval st0 Yps=Some(ValWord(keys+n2w 1*n2w 24)%w)).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(n2w 1*n2w 24+n2w 0))%w)=Some(ValWord(keys+n2w 1*n2w 24)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(S0:Yf4p st0 tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(Yf4p(Yj st0)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite F0;exact State).
change(memory last a=memory(Yj s)a);rewrite<-F0.
apply(Yf5F st0 last tab keys nodes ord parent(keys+n2w 1*n2w 24)%w key value ret Region Fr S0(YI _ entry _ _ Call M)).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- exact Adr.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact L.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- exact End.
- exact Out.
Qed.
End QbAJ.
Module QbAK.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH Qiy Qt2 QvH Qbg Q7p QaP QeQ Qa33.
Import QaAj QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdH Qiy Qt2 QvH Qbg Q7p QaP QeQ Qa33.
Import QVX QTv Qjj Q12 QaA Qa1 QaL QBn Qab.
  Definition Yrr {F} (s:state 64 F)nodes bits(live:word 64->Prop) (tag:word 64->word 64) :=forall i,live i ->YkV s nodes i 24(tag i) /\ w2n(tag i)<=w2n bits/\ (tag i<>bits ->exists l h,YkV s nodes i 8 l/\ YkV s nodes i 16 h/\ live l/\ live h).
Lemma Yf5H {F} (s t:state 64 F)nodes bits live tag i:Yrr s nodes bits live tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->Ya s(strlit "n")i ->live i ->evaluate(YCF,s)=(None,t) ->exists leaf,Ya t(strlit "n")leaf/\ live leaf/\ (leaf=n2w 0 \/tag leaf=bits).
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->O B K I Live Run.
change YCF with(While(YDR(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YDR eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as<-;exists(n2w 0);auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:Ykh res=true ->exists child,live child/\ Ya u(strlit "n")child/\ Yrr u nodes bits live tag/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "keybits")bits).
{ intro Rep;destruct(O _ Live)as(Tag&_&Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- destruct(YaYS(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff&_);contradiction.
- destruct(Edges Ne)as(l&h&L&H&VL&VH).
destruct(YaYS(dec_clock s)u nodes i bits(tag i)l h res B I K Tag ltac:(auto)E Rep)as(_& [->| ->]).
all:lazymatch goal with|-context[set_var _(ValWord ?child)_]=>exists child end;split;[assumption|split;[apply YaS|split;[exact O|split;apply Yat;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child&Valid&J&O' &B' &K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as<-;exists i;split;[unfold Ya;rewrite(YbXb _ _(strlit "n")ltac:(discriminate)E);exact I|split;[exact Live|right;exact(YbY0(dec_clock s)u nodes i bits(tag i)B I K(proj1(O _ Live))E)]].
Qed.
Theorem Yf5I {F} (s t:state 64 F)tab bytes nodes root live tag ret:Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->Yan s tab 56 root ->Yrr s nodes(bytes*n2w 8)%w live tag ->live root ->evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->exists i,ret=ValWord i/\ live i/\ (i=n2w 0 \/tag i=(bytes*n2w 8)%w).
Proof.
intros T[D0 H0] [D40 H40] [D56 H56]O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&last&Read&Body& ->).
change(eval s YaYZ=Some bits)in Read;unfold YaYZ in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite(YdB s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as<-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&mid&Read&Tail& ->).
change(eval one(Ye9 40)=Some ptr)in Read;rewrite(YdB one tab 40 nodes ltac:(apply Yat;[discriminate|exact T])D40 H40)in Read;injection Read as<-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in*.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i&fin&Read&Run& ->).
change(eval two(Ye9 56)=Some i)in Read;rewrite(YdB two tab 56 root ltac:(repeat(apply Yat;[discriminate|]);exact T)D56 H56)in Read;injection Read as<-.
set(entry:=set_var(strlit "n")(ValWord root)two)in*.
destruct(YdO YCF(panLang.Return(Var Local(strlit "n")))entry fin ret ltac:(intros a b w R;exact(proj2(Y4M(strlit "t")YCF eq_refl a b _ R)))Run)as(u&Loop&End).
destruct(Yf5H entry u nodes(bytes*n2w 8)%w live tag root O ltac:(apply Yat;[discriminate|apply YaS])ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]) (YaS _ _ _)Live Loop)as(leaf&L&Valid&Terminal).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as<- _;exists leaf;auto|discriminate End].
Qed.
Theorem Yf5J {F} (s t:state 64 F)nodes bits live tag d:Yrr s nodes bits live tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "d")d ->w2n d<=w2n bits ->YbZ4 s live ->evaluate(YsN,s)=(None,t) ->YbZ4 t live.
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->O B D Cut(i&p&I&Live&P&Parent)Run;rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YDR(strlit "n")))as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run;[|injection Run as<-;exists i,p;auto].
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(YLc,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:Ykh res=true ->YbZ4 u live/\ Yrr u nodes bits live tag/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "d")d).
{ intro Rep;destruct(O _ Live)as(Tag&Width&Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- exfalso;destruct(YabA(dec_clock s)u nodes i d(tag i)i i res B I D Tag ltac:(rewrite Eq;lia)E Rep)as(Lt&_);rewrite Eq in Lt;lia.
- destruct(Edges Ne)as(l&h&L&H&VL&VH).
destruct(YabA(dec_clock s)u nodes i d(tag i)l h res B I D Tag ltac:(auto)E Rep)as(_& [->| ->]).
all:split;[lazymatch goal with|-YbZ4(set_var _(ValWord ?child)_)_=>exists child,i end;split;[apply YaS|split;[assumption|split;[apply Yat;[discriminate|apply YaS]|auto]]]|].
all:split;[exact O|split];repeat(apply Yat;[discriminate|]);assumption. }
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try(destruct(Repeat eq_refl)as(Positions&Ou&Bu&Du);exact(IH _ Step u eq_refl Ou Bu Du Cut Positions Run)).
injection Run as<-;exists i,p;split;[|split;[exact Live|split;[|exact Parent]]].
- unfold Ya;rewrite(YbZ3 _ _(strlit "n")ltac:(discriminate)E);exact I.
- unfold Ya;rewrite(YbZ3 _ _(strlit "p")ltac:(discriminate)E);exact P.
Qed.
Theorem Yf5K {F} (s t:state 64 F)tail nodes root bits live tag d ret:Yrr s nodes bits live tag ->live root ->Ya s(strlit "d")d ->w2n d<=w2n bits ->eval s(Yve 40)=Some(ValWord nodes) ->eval s(Yve 56)=Some(ValWord root) ->evaluate(YE7 tail,s)=(Some(panSem.Return ret),t) ->exists u fin,YbZ4 u live/\ Yj u=Yj s/\ (forall key,walk_preserves key YsN=true ->key<>strlit "nodes" ->key<>strlit "n" ->key<>strlit "p" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\ evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ Yj fin=Yj t.
Proof.
intros O Live D Cut Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(Yve 40)=Some v)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(zero&next& [= <-] &More& ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i&fin&Read&E& ->).
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (Yve 56)=eval s(Yve 56))by(unfold Yve;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=Y87 s nodes root)in*.
destruct(YdO _ _ _ _ _(@Yacj F)E)as(u&Loop&Tail).
assert(Pos:YbZ4 entry live).
{ exists root,(n2w 0);split;[apply YaS|split;[exact Live|split;[apply Yat;[discriminate|apply YaS]|auto]]]. }
exists u,fin;split.
- exact(Yf5J entry u nodes bits live tag d O ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]])ltac:(repeat(apply Yat;[discriminate|]);exact D)Cut Pos Loop).
- pose proof(proj1(Y4M(strlit "t")YsN eq_refl entry u _ Loop)I)as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros key Safe Ns N P;pose proof(proj1(Y4M key YsN Safe entry u _ Loop)I)as Keep.
pose proof(f_equal snd Keep)as K;change(FLOOKUP(locals u)key=FLOOKUP(locals entry)key)in K.
rewrite K;unfold entry,Y87;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QbAK.
Module QbAL.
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
Import QU QBQ QQ Qjj.
Import QiF Qa1 QN QT Qt2 Qa7 Qbg QaZ Qap Qbe QgI QeE QAI Qfg QaL Qy1 QsX Qab QEB Qe6 QbX QZ0 Qaz3 QaQ Qax.
Import Parameters.
Import Q5a Q6I QaAc QD6 Qaz4 QeE QBn Qab QaCC QaBz QQO QOC QsX Qy1 Qe6 QbAK.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma Yf5L {F}(s t:state 64 F)(tab keys nodes ord ni nl n p a:word 64)stride cap ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->Ya s(strlit "t")tab ->eval s(Ye9 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yvo,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros(R&_&Rn&_)(S&_&Sn&_)BI BL BN BP T Ns I Lf N P Run.
destruct(YbYW s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w&_&In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off[0;8;16;24] ->a<>Yb6 nodes i(n2w off)).
{ intros i off B O;apply(Yf4u a nodes i cap off B ltac:(cbn in O;lia)Rn Sn). }
assert(Header:a<>(tab+n2w 56)%w)by exact(Yf4t a tab 56 ltac:(lia)R S).
unfold YTo in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try(symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=Yb6 nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption)ltac:(cbn;auto 6)Eq)end].
Qed.
Lemma Yf5M {F}(s t:state 64 F)(tab keys nodes ord ni nl n p bit a cw:word 64)stride cap ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->YeUj tab nodes ord cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n ni<=w2n cw ->YEg s tab ni cw ->Yan s tab 40 nodes ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Dist BI BL BN BP Bw Head Ns Code T Bit L N P Run.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbXG entry z tab nodes ni cw bit id Code eq_refl eq_refl Head Bw Ns Call)as(-> &Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Keep:forall c,c<>(tab+n2w 64)%w ->~YY0 nodes ni c ->memory z c=memory s c).
{ intros c D Out;rewrite Words,YXg by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye9 40)=Some(ValWord nodes)).
{ apply(YdB _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply YdI in Eq;[discriminate|reflexivity|reflexivity].
- intros(off&In&Eq);apply(proj1(YeUk _ _ _ _ ni ni Dist BI BI)40(n2w off)ltac:(lia));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf5L pre fin tab keys nodes ord ni nl n p a stride cap ret Room Ap BI BL BN BP Tp Read(YaS _ _ _));try exact Tail;try(apply Yat;[discriminate|assumption]).
- change(memory z a=memory s a);destruct Room as(R&_&Rn&_);destruct Ap as(S&_&Sn&_).
apply Keep;[exact(Yf4t a tab 64 ltac:(lia)R S)|exact(Yf4v a nodes ni cap BI Rn Sn)].
Qed.
  Lemma Yf5N {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit a:word 64)size stride cap value ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->cap<dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Bn Bp Small M T Bit V N P Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
destruct(YeUr entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_&_& -> &_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Alloc:YEg pre tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Layout as(Dist&_&_&_&_&_&_&_&_&Ns&_).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf5M pre fin tab keys nodes ord(next+n2w 1)%w next n p bit a(n2w cap)stride cap ret Room Ap Dist);try(rewrite Ni;lia);try lia;try exact Alloc;try exact Ns;try exact Tail;try apply YaS;try(apply Yat;[discriminate|assumption]).
+rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia.
+exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- exact(Yf4x entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call Room Ap).
Qed.
  Lemma Yf5O {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit a:word 64)live tag size stride cap value ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->Yrr s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->eval s(Yve 40)=Some(ValWord nodes) ->eval s(Yve 56)=Some(ValWord root) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Small O Live B Cut Nodes Root M T D V Run.
destruct(Yf5K s t YjD nodes root bits live tag d ret O Live D Cut Nodes Root Run)as(u&fin& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
assert(Layu:Yn7 u tab keys nodes ord pos size stride cap)by(change(Yn7(Yj u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:Ydd u tab(n2w 0)next cap stride)by(change(Ydd(Yj u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
refine(Yf5N u fin tab keys nodes ord pos next i p d a size stride cap value ret Room Ap Layu Headu Nx Ps(B i Li)Bp Small Mu _ _ _ I P Tail).
- unfold Ya;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold Ya;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.
    Lemma Yf5P {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka a:word 64)live tag size stride cap value ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->cap<dimword 64 ->size*8<dimword 64 ->Yrr s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->Yan s tab 40 nodes ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Yps=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->w2n leaf<=cap ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a \/(~(w2n next+1<=cap/\w2n pos<cap) /\exists f g d fin,w2n d<size*8/\evaluate(YE7 YjD,set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\Yj t=Yj fin).
Proof.
intros Room Ap Lay Head Small Bsz O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(YbcC s t ka b size ret M K A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&Dsm&New&Frame)]; [left;change(memory(Yj t)a=memory s a);rewrite Frame;change(memory fin a=memory s a)|].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Ybbk pre fin nodes leaf value ret(YdB _ _ _ _ Tp(proj1 Ns)(proj2 Ns))ltac:(apply Yat;[discriminate|exact L])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up)as(_&Keep).
destruct Room as(_&_&Rn&_);destruct Ap as(_&_&Sn&_).
exact(Keep a(Yf4u a nodes leaf cap 8 Bl ltac:(lia)Rn Sn)).
- destruct(classic(w2n next+1<=cap/\w2n pos<cap))as[(Nx&Ps)|No];[left|right;split;[exact No|exists f,g,d,fin;split;[exact Dsm|split;[exact New|exact Frame]]]].
change(memory(Yj t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:Yj pre=Yj s)by reflexivity.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':Yn7 pre tab keys nodes ord pos size stride cap)by(change(Yn7(Yj pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':Ydd pre tab(n2w 0)next cap stride)by(change(Ydd(Yj pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':Yrr pre nodes(n2w size*n2w 8)%w live tag)by(change(Yrr(Yj pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(Yf5O pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d a live tag size stride cap value ret Room Ap Lay' Head' Nx Ps Small O' Live B ltac:(rewrite Bits;lia)(YdB _ _ _ _ Tp(proj1 Ns)(proj2 Ns)) (YdB _ _ _ _ Tp(proj1 Rs)(proj2 Rs))Mp Tp _ _ New).
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
Theorem Yf5Q {F}(s t:state 64 F)(tab keys nodes ord pos next root b a:word 64)live tag size stride cap value ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->Yrr s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a \/~(w2n next+1<=cap/\w2n pos<cap).
Proof.
intros Room Ap Lay Head Small Bsz Width O Live B NZ Rs M T K V Run.
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf5I entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Live Call)as(leaf& -> &Valid&_).
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body YmZ eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yq4,st0)=(Some(panSem.Return ret),last))in End.
assert(Same:memory st0 a=memory s a)by(change(memory(Yj st0)a=memory(Yj s)a);rewrite F0;reflexivity).
change(memory last a=memory s a \/~(w2n next+1<=cap/\w2n pos<cap));rewrite<-Same.
assert(Adr:eval st0 Yps=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yj st0));rewrite F0;exact M).
refine(match Yf5P st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w a live tag size stride cap value ret Room Ap ltac:(change(Yn7(Yj st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydd(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)Small Bsz ltac:(change(Yrr(Yj st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Live B ltac:(change(Yan(Yj st0)tab 40 nodes);rewrite F0;exact Ns)ltac:(change(Yan(Yj st0)tab 56 root);rewrite F0;exact Rs)Mst _ _ Adr _ Width Lf(B leaf Valid)_ End with|or_introl Kept=>or_introl Kept|or_intror(conj No _)=>or_intror No end).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End QbAL.
Module QbAM.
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
Import QT QU QN Qax Qtu Qd1 QQ Qjj QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QaK QaO Qa1 QaA Qam QN QT Qix Qt2 QaZ Qap Qeu Ql3 Qbe QbAL QAI Qaz4 QZ0 QBn Qab QQO QOC QsX Qy1 Qe6 QbAK QTh QaCJ QEB Qr4 QaL QqT QaDn QeE Qbg Qa7 Qaa.
Import QaDo QpR QD6 Qix Qbe QaK.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition Yf5R {F}(s:state 64 F)tab heap cap stride:=code s=Yi/\Ya s(strlit "t")tab/\YyP s cap stride/\ Ya s(strlit "ncap")(n2w(2*cap)) /\Yn s heap/\w2n heap<=w2n Yy.
Lemma Yf5S {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64)ret:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off+8<=88 ->(forall s:state 64 F,YyP s cap stride ->eval s width=Some(ValWord(n2w d))) -> (2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->Yf5R s tab heap cap stride ->evaluate(YaaN key off width q,s)=(Some(panSem.Return ret),t) ->exists next(w fin:state 64 F),Yf5R w tab next cap stride/\ (forall a,w2n Yy<=w2n a ->a<>(tab+n2w off)%w ->memory w a=memory s a) /\ memory w(tab+n2w off)%w=panSem.Word heap/\w2n heap+(2*cap+1)*d<=w2n next/\ evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code&T&Loc&N&Hp&Limit)E.
destruct(YaZE key _ _ s t heap _ ret Code Hp Limit(Yabv _ _ _ _ _ N(Width _ Loc))E)as(u&fin&next&Lu&Mu&Cu&Hu&Space&Lim&Run&Result).
assert(U:Ya u(strlit "t")tab/\YyP u cap stride/\Ya u(strlit "ncap")(n2w(2*cap)) /\Ya u key heap).
{ destruct Loc as(Old&Str);unfold YyP,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu&Locu&Nu&Dest).
destruct(YdO _ _ _ _ _(YnG(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(Ye9 off)_ heap((cap+1)*d)Cu Dest(YaaU _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv&Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YC2(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(Yc4 _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbT _ _ _(Var Local key)_ _(Ybj v _ _(n2w off)Tv)Dv Put)as(_&Slot&Other).
destruct(Ybr _ _ _ _ Put)as(Lw&Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:YyP w cap stride)by(unfold YyP,Ya in*;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap")(n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yn w next)by(unfold Yn;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[exact(conj Cw(conj Tw(conj Locw(conj Nw(conj Hw Lim)))))|split;[|split;[exact Slot|split;[exact Space|split;[exact End|exact Result]]]]].
intros a High Apart;rewrite Other,Outside,Mu;[reflexivity|right;lia|exact Apart].
Qed.
Definition Yf5T {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->Yf5R s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->(forall off,YIr off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma Yf5U {F} key off width q cap stride d:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off+8<=88 ->YIr off ->(forall s:state 64 F,YyP s cap stride ->eval s width=Some(ValWord(n2w d))) -> (2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 -> @Yf5T F cap stride q ->@Yf5T F cap stride(YaaN key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(Yf5S key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)as(next&w&fin&Ew&Keep&_&_&End&Result).
rewrite<-Result,(Rest w fin tab next ret Rt Ew End a High Apart);exact(Keep a High(Apart off Ho)).
Qed.
Lemma Yf5V {F}(s t:state 64 F)tab heap cap stride ret:Yf5R s tab heap cap stride ->evaluate(YaaO,s)=(Some(panSem.Return ret),t) ->forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory t a=memory s a.
Proof.
intros(_&T&_&N&_)E a A16 A80.
destruct(Yc4 _ _ _ _ _ _ E)as(u&First&Tail).
destruct(Yvb _ _ _ _ First)as(v&V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(Ye9 16))as[[[w]| | ]|];try discriminate V;injection V as<-;eauto. }
destruct Word as(w& ->).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _(n2w 16)T)V First)as(_&_&Other1).
destruct(Ybr _ _ _ _ First)as(Lu&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(Yc4 _ _ _ _ _ _ Tail)as(z&Put&Ret).
destruct(YbT _ _ _(Var Local(strlit "ncap"))_ _(Ybj _ _ _(n2w 80)Tu)Nu Put)as(_&_&Other2).
rewrite(Yqg _ _ _ Ret);cbn[memory empty_locals set_locals].
rewrite Other2,Other1;[reflexivity|exact A16|exact A80].
Qed.
Lemma Yf5W {F}(s t:state 64 F)tab heap cap stride ret:Yf5R s tab heap cap stride ->evaluate(YaaO,s)=(Some(panSem.Return ret),t) ->memory t(tab+n2w 80)%w=panSem.Word(n2w(2*cap)).
Proof.
intros(_&T&_&N&_)E.
destruct(Yc4 _ _ _ _ _ _ E)as(u&First&Tail).
destruct(Yvb _ _ _ _ First)as(v&V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(Ye9 16))as[[[w]| | ]|];try discriminate V;injection V as<-;eauto. }
destruct Word as(w& ->).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _(n2w 16)T)V First)as(_&_&Other1).
destruct(Ybr _ _ _ _ First)as(Lu&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(Yc4 _ _ _ _ _ _ Tail)as(z&Put&Ret).
destruct(YbT _ _ _(Var Local(strlit "ncap"))_ _(Ybj _ _ _(n2w 80)Tu)Nu Put)as(_&Stored&_).
rewrite(Yqg _ _ _ Ret);cbn[memory empty_locals set_locals].
exact Stored.
Qed.
Lemma Yf5X {F} cap stride:@Yf5T F cap stride YaaO.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(Yf5V s t tab heap cap stride ret Entry E a);apply Apart;unfold YIr;lia.
Qed.
  Theorem Yf5Y {F}(s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n tab+88<=dimword 64 ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->(forall off,YIr off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert(Post:@Yf5T F cap stride YSU).
{ unfold YSU;apply(Yf5U _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold YIr;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(Yf5U _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold YIr;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(Yf5U _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold YIr;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply Yf5X. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(YdB _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(YdB pre tab 8 _ Tp Ds S)in R;injection R as<-.
intros a High Apart.
lazymatch type of End with evaluate(_,?st)=_=>refine(Post st last tab heap ret Rt _ End a High Apart)end.
unfold Yf5R,YyP,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto.
Qed.
  Lemma Yf5Z {F}(s t:state 64 F)tab heap cap stride idx:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Yan s tab 80(n2w cap) ->Yan s tab 8(n2w stride) ->Yan s tab 64 idx ->Yjl cap stride ->YjV cap stride ->evaluate(Yub,s)=(None,t) ->Yan t tab 64 idx/\(forall cell,w2n Yy<=w2n cell -> (forall off,YIr off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt(Dc&Cap) (Ds&Str) (Dn&Idx)Fit Large E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(Yf5Y en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc Cap Ds Str Fit Large Body)as Keep.
split;[split|exact Keep].
- change(memaddrs mid(tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn.
- change(memory mid(tab+n2w 64)%w=panSem.Word idx);rewrite Keep;[exact Idx|rewrite Yq by lia;lia|].
intros off O Eq;apply YdI in Eq;unfold YIr in O;try lia;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem Yf5a {F}(s t:state 64 F)tab heap cap stride next ret:code s=Yi ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)next cap stride ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->forall cell,w2n Yy<=w2n cell -> (forall off,(YIr off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Lim Hi Rt Small Fit Large Run cell Above Apart.
assert(Dist:cell<>(tab+n2w 64)%w)by(apply Apart;right;reflexivity).
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(YdB _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YHJ=Some(ValWord(n2w 0)))by(unfold one;cbn[YHJ eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaYy _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye9 64)=Some n)in Read;rewrite(YdB _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdO _ _ _ _ _(fun a b r R=>QcL.YiM(If YzQ Yub panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(Test:eval two YzQ=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold YzQ;cbn[eval];rewrite(YdB two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next))as[Grow|No].
- change(evaluate(Yub,two)=(None,u))in Guard.
destruct(Yf5Z two u tab heap cap stride next Code T2 Hp Lim Hi Rt(conj Dc C) (conj Ds S) (conj Dn Nv)Fit Large Guard)as(Slot&Frame).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Guard));exact T2).
exact(eq_trans(YbkO u finish tab next ret Tu Slot End cell Dist)(Frame cell Above(fun off H=>Apart off(or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u))in Guard;rewrite evaluate_eqn in Guard;injection Guard as<-.
exact(YbkO two finish tab next ret T2(conj Dn Nv)End cell Dist).
Qed.
  Theorem Yf5b {F}(s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->exists ns,memory t(tab+n2w 40)%w=panSem.Word ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yy.
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(YdB _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(YdB pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st)in End end.
assert(E0:Yf5R e0 tab heap cap stride).
{ unfold Yf5R,YyP,Ya,e0,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold YSU in End.
destruct(Yf5S(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl))Rt E0 End)as(n1&w1&f1&E1&_&_&S1&End1&R1).
destruct(Yf5S(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl)))Rt E1 End1)as(n2&w2&f2&E2&_&Slot&S2&End2&R2).
exists n1;split;[|split;[lia|]].
- change(memory last(tab+n2w 40)%w=panSem.Word n1);rewrite<-R1,<-R2.
assert(Hi40:w2n Yy<=w2n(tab+n2w 40)%w)by(rewrite Yq by lia;lia).
assert(Off:forall off,YIr off ->off<>40 ->(tab+n2w 40)%w<>(tab+n2w off)%w).
{ intros off O Ne Eq;apply YdI in Eq;[lia|reflexivity|unfold YIr in O;change(dimword 64)with 18446744073709551616;lia]. }
destruct(Yf5S(strlit "order")48(Const(n2w 8))YaaO cap stride 8 w2 f2 tab n2 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl)))Rt E2 End2)as(n3&w3&f3&E3&K3&_&_&End3&R3).
rewrite<-R3,(Yf5V w3 f3 tab n3 cap stride ret E3 End3);[rewrite K3;[exact Slot|exact Hi40|apply Off;unfold YIr;lia]|apply Off;unfold YIr;lia|apply Off;unfold YIr;lia].
- destruct E2 as(_&_&_&_&_&L2);lia.
Qed.
  Theorem Yf5c {F}(s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->Yl t tab 80=panSem.Word(n2w(2*cap)) /\ (forall off,(off=0 \/off=8 \/off=24 \/off=56 \/off=64 \/off=72) ->Yl t tab off=Yl s tab off).
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
split.
2:{ intros off O;unfold Yl;apply(Yf5Y s t tab heap cap stride ret Code T Hp Lim Rt D C Ds S Fits Large E).
- rewrite Yq by lia;lia.
- intros o G Eq;apply YdI in Eq;unfold YIr in G;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(YdB _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(YdB pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st)in End end.
assert(E0:Yf5R e0 tab heap cap stride).
{ unfold Yf5R,YyP,Ya,e0,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold YSU in End.
destruct(Yf5S(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl))Rt E0 End)as(n1&w1&f1&E1&_&_&_&End1&R1).
destruct(Yf5S(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl)))Rt E1 End1)as(n2&w2&f2&E2&_&_&_&End2&R2).
destruct(Yf5S(strlit "order")48(Const(n2w 8))YaaO cap stride 8 w2 f2 tab n2 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl)))Rt E2 End2)as(n3&w3&f3&E3&_&_&_&End3&R3).
unfold Yl;change(memory last(tab+n2w 80)%w=panSem.Word(n2w(2*cap)));rewrite<-R1,<-R2,<-R3.
exact(Yf5W w3 f3 tab n3 cap stride ret E3 End3).
Qed.
Lemma Yf5d {F}(s t:state 64 F)tab heap cap stride next:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Ydd s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yjl cap stride ->YjV cap stride ->evaluate(Yub,s)=(None,t) ->Ya t(strlit "t")tab/\Ydd t tab(n2w 0)next(2*cap)stride/\ (exists ns,Yan t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yy) /\ (forall cell,w2n Yy<=w2n cell ->(forall off,YIr off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt Head D40 Fit Large E.
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(proj1(evaluate_invariants _ _ _ _ Body))as Dom.
destruct(Yf5c en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(Cap&Keep).
destruct(Yf5b en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(ns&Ns&Lo&Up).
split;[unfold Ya;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(Yf5Y en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w/\Yl mid tab off=panSem.Word w);rewrite Dom.
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+rewrite(Keep 72 ltac:(lia));exact(Head 72 _(or_introl eq_refl)).
+rewrite(Keep 64 ltac:(lia));exact(Head 64 _(or_intror(or_introl eq_refl))).
+exact(conj Dc Cap).
+rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.
  Theorem Yf5e {F}(s t:state 64 F)tab heap cap stride next ret:code s=Yi ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Ydd t tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\ (exists ns,Yan t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yy) /\ (forall cell,w2n Yy<=w2n cell ->(forall off,(YIr off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Head D40 Hp Lim Hi Rt Small Grow Fit Large Run.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(YdB _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YHJ=Some(ValWord(n2w 0)))by(unfold one;cbn[YHJ eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaYy _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye9 64)=Some n)in Read;rewrite(YdB _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdO _ _ _ _ _(fun a b r R=>QcL.YiM(If YzQ Yub panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
assert(Test:eval two YzQ=Some(ValWord(n2w 1))).
{ unfold YzQ;cbn[eval];rewrite(YdB two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
change(evaluate(Yub,two)=(None,u))in Guard.
destruct(Yf5d two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)as(Tu&Hu& (ns& (Du&Su) &Lo&Up) &Frame).
destruct(Yac9 u finish tab next(2*cap)stride ret Tu Hu End)as(Ret&Hf).
pose proof(YbkO u finish tab next ret Tu(Hu 64 _(or_intror(or_introl eq_refl)))End)as Fin.
split;[exact Ret|split;[exact Hf|split]].
- exists ns;split;[split|split;[exact Lo|exact Up]].
+change(memaddrs finish(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Du.
+change(memory finish(tab+n2w 40)%w=panSem.Word ns);rewrite Fin;[exact Su|].
intro Eq;apply YdI in Eq;[discriminate|reflexivity|reflexivity].
- intros cell Above Apart.
change(memory finish cell=memory s cell);rewrite Fin by(apply Apart;right;reflexivity).
exact(Frame cell Above(fun off H=>Apart off(or_introl H))).
Qed.
  Theorem Yf5f {F}(s t:state 64 F)tab heap cap stride next bit ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydd s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->w2n next<=2*cap ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\(exists ns,Yan t tab 40 ns/\w2n ns+(2*cap+1)*32<=w2n Yy) /\ (forall cell,w2n Yy<=w2n cell ->Yuk cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5y,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Yf5e entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)as(-> &_& (ns&Ns&_&Up) &Keep).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Nsp:Yan pre tab 40 ns)by exact Ns.
destruct(YbcK pre fin tab ns next bit ret Tp(YaS _ _ _)Bp Nsp Tail)as(Id&_&Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Out:forall cell,w2n Yy<=w2n cell ->~YY0 ns next cell).
{ intros cell High;apply(Yf4v cell ns next(2*cap)Bound Rn);right;lia. }
assert(Hi40:w2n Yy<=w2n(tab+n2w 40)%w)by(rewrite Yq by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact Up].
+change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,YXg by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell High Apart;change(memory fin cell=memory s cell).
rewrite Writes,YXg by exact(Out _ High).
change(memory z cell=memory s cell);apply Keep;[exact High|].
intros off O;apply Yf4t;[unfold YIr in O;lia|exact Rt|exact Apart].
Qed.
  Theorem Yf5g {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64)cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydd s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->Yjl cap stride ->YjV cap stride ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->w2n Yy<=w2n a ->Yuk a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run High Apart.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf5f entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)as(-> & (ns&Ns&Up) &Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye9 40)=Some(ValWord ns))by exact(YdB _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Room:Yf4s tab ns ns ns 32(2*cap))by(unfold Yf4s;repeat split;lia).
assert(Ap:YGl a tab ns ns ns 32(2*cap))by(unfold YGl,Yuk;repeat split;[exact Apart|right;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf5L pre fin tab ns ns ns ni nl n p a 32(2*cap)ret Room Ap BI BL BN BP Tp Read(YaS _ _ _));try exact Tail;try(apply Yat;[discriminate|assumption]).
- exact(Keep a High Apart).
Qed.
  Theorem Yf5h {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64)size stride cap value ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yjl cap stride ->YjV cap stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run High.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
destruct(YeUr entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_&_& -> &Gz&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
destruct Room as(Rt&Rk&Rn&Ro);destruct Ap as(St&Sk&Sn&So).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf5g pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact High;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;try(rewrite Ni;lia);try lia;try apply YaS;try(apply Yat;[discriminate|assumption]).
+exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+exact Next.
+exact(proj1 Ns).
+unfold Yn;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(Yf4x entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.
Lemma Yf5i {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64)live tag size stride cap value ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yjl cap stride ->YjV cap stride ->Yrr s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->eval s(Yve 40)=Some(ValWord nodes) ->eval s(Yve 56)=Some(ValWord root) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run High.
destruct(Yf5K s t YjD nodes root bits live tag d ret O Live D Cut Nodes Root Run)as(u&fin& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
assert(Layu:Yn7 u tab keys nodes ord pos size stride cap)by(change(Yn7(Yj u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:Ydd u tab(n2w 0)next cap stride)by(change(Ydd(Yj u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
assert(Hpu:Yn u heap)by(unfold Yn;change(FLOOKUP(globals(Yj u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
refine(Yf5h u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li)Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail High).
- unfold Ya;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold Ya;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.
Theorem Yf5j {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64)live tag size stride cap value ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yjl cap stride ->YjV cap stride ->w2n Yy<=w2n a ->Yrr s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->Yan s tab 40 nodes ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Yps=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->w2n leaf<=cap ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large High O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(Yf5P s t tab keys nodes ord pos next root leaf b ka a live tag size stride cap value ret Room Ap Lay Head ltac:(lia)Bsz O Live B Ns Rs M T K A Len Width L Bl V Run)as[Kept|(No&f&g&d&fin&Dsm&New&Frame)];[exact Kept|].
assert(Eqc:w2n next=cap)by lia.
change(memory(Yj t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:Yj pre=Yj s)by reflexivity.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':Yn7 pre tab keys nodes ord pos size stride cap)by(change(Yn7(Yj pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':Ydd pre tab(n2w 0)next cap stride)by(change(Ydd(Yj pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':Yrr pre nodes(n2w size*n2w 8)%w live tag)by(change(Yrr(Yj pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Hpp:Yn pre heap)by exact Hp.
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(Yf5i pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(YdB _ _ _ _ Tp(proj1 Ns)(proj2 Ns)) (YdB _ _ _ _ Tp(proj1 Rs)(proj2 Rs))Mp Tp _ _ New High).
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
Theorem Yf5k {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64)live tag size stride cap value ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yjl cap stride ->YjV cap stride ->w2n Yy<=w2n a ->Yrr s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large High O Live B NZ Rs M T K V Run.
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf5I entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Live Call)as(leaf& -> &Valid&_).
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body YmZ eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yq4,st0)=(Some(panSem.Return ret),last))in End.
assert(Same:memory st0 a=memory s a)by(change(memory(Yj st0)a=memory(Yj s)a);rewrite F0;reflexivity).
change(memory last a=memory s a);rewrite<-Same.
assert(Hpst:Yn st0 heap)by(unfold Yn;change(FLOOKUP(globals(Yj st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
assert(Adr:eval st0 Yps=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yj st0));rewrite F0;exact M).
refine(Yf5j st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap ltac:(change(Yn7(Yj st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydd(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large High ltac:(change(Yrr(Yj st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Live B ltac:(change(Yan(Yj st0)tab 40 nodes);rewrite F0;exact Ns)ltac:(change(Yan(Yj st0)tab 56 root);rewrite F0;exact Rs)Mst _ _ Adr _ Width Lf(B leaf Valid)_ End).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End QbAM.
Module Q4b.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import finite_map.
Import words.
Import lemmas.
Import string.
Import Base Classical.
Import Ast.
Import Qax QQ Qjj QZ QiF Qa1 Qt2 QaZ Qap Qbe QT QN Qfg Qbg Qiy QaAt QaAs QaAu QRn QbAK QAI Qaa Qa7 QbAA Qaz3 QZ0 Qau Qe6 QEB QeE QaAc QaAV QTh QBQ QDj QaL Qaz4 QaBz QQO QaCC QOC Qab QsX Qy1 Qdr QaK Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma Yf5l(nodes i j:word 64)cap x y:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->Yb6 nodes i(n2w x)=Yb6 nodes j(n2w y) ->i=j/\x=y.
Proof.
intros Room I J X Y E;apply(f_equal w2n)in E.
assert(Small:forall off,off<32 ->w2n(n2w off:word 64)=off)by(intros off Bound;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(YsI nodes i(n2w x)cap),(YsI nodes j(n2w y)cap)in E;try rewrite Small by assumption;try lia.
rewrite !Small in E by assumption;assert(A:w2n i=w2n j)by lia;split;[rewrite<-(n2w_w2n i),<-(n2w_w2n j),A;reflexivity|lia].
Qed.
Lemma Yf5m path(m:word 64->word_lab 64)c:replay_links path m c=m c \/exists w,replay_links path m c=panSem.Word w/\List.In(c,w)path.
Proof.
revert m;induction path as[|(dst,w)tl IH];intros m;cbn[replay_links];[left;reflexivity|].
destruct(IH(YbYC dst w m))as[E|(v&E&In)];[|right;exists v;split;[exact E|right;exact In]].
rewrite E;unfold YbYC;destruct(decide(c=dst))as[->|_];[right;exists w;split;[reflexivity|left;reflexivity]|left;reflexivity].
Qed.
Ltac refute_field NoAlias Hdr:=match goal with|E:Yb6 ?nodes ?a(n2w ?x)=Yb6 ?nodes ?b(n2w ?y) |- _=>exact(NoAlias a b x y ltac:(assumption)ltac:(assumption)ltac:(lia)ltac:(lia)ltac:(first[right;lia|left;congruence|left;let Q:=fresh in intro Q;rewrite Q in*;contradiction])E) |E:(?tab+n2w 56)%w=Yb6 ?nodes ?b(n2w ?y) |- _=>exact(Hdr b y ltac:(assumption)ltac:(lia)E)end.
Theorem Yf5n {F}(s t:state 64 F)tab nodes cap ni nl n p d bits live tag ret:Yw4 tab nodes cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->ni<>nl ->ni<>n ->nl<>n ->ni<>p ->~live ni ->~live nl ->live n ->(forall i,live i ->w2n i<=cap) ->d<>bits ->w2n d<=w2n bits ->Yrr s nodes bits live tag ->YkV s nodes ni 24 d ->YkV s nodes nl 24 bits ->memaddrs s(Yb6 nodes ni(n2w 8)) ->memaddrs s(Yb6 nodes ni(n2w 16)) ->Ya s(strlit "t")tab ->eval s(Ye9 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yvo,s)=(Some(panSem.Return ret),t) ->Yrr t nodes bits(Ylh live ni nl)(YmI tag ni nl d bits).
Proof.
intros Sep BI BL BN BP D1 D2 D3 D4 Fi Fl Ln Bound Dn Dw O Vi Vl Mi8 Mi16 T R I L S P Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(YbYO _ _ _ _ _ _ _ _ _ T R I L S P Run)as(lo&hi&dst&Pair&Target&Mem).
pose proof Sep as(Rt&Rn&HS).
assert(NoAlias:forall i j x y,w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->(i<>j \/x<>y) ->Yb6 nodes i(n2w x)<>Yb6 nodes j(n2w y)).
{ intros i j x y Bi Bj Bx By Diff Eq;destruct(Yf5l nodes i j cap x y Rn Bi Bj Bx By Eq);tauto. }
assert(Hdr:forall i x,w2n i<=cap ->x<32 ->(tab+n2w 56)%w<>Yb6 nodes i(n2w x)).
{ intros i x B X;apply(YBb tab nodes cap i(n2w x)56 Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|lia]. }
assert(Cell:forall c,memory t c=memory s c \/exists w,memory t c=panSem.Word w/\List.In(c,w) [(Yb6 nodes ni(n2w 0),p);(Yb6 nodes nl(n2w 0),ni);(Yb6 nodes n(n2w 0),ni); (Yb6 nodes ni(n2w 8),lo);(Yb6 nodes ni(n2w 16),hi);(dst,ni)])by(intros c;rewrite Mem;apply Yf5m).
assert(LoHi:(lo=nl \/lo=n) /\(hi=nl \/hi=n))by(destruct Pair as[(-> & ->)|(-> & ->)];auto).
assert(Keep24:forall j,w2n j<=cap ->j<>p \/True ->memory t(Yb6 nodes j(n2w 24))=memory s(Yb6 nodes j(n2w 24))).
{ intros j Bj _;destruct(Cell(Yb6 nodes j(n2w 24)))as[E|(w&_&In)];[exact E|exfalso].
cbn[List.In]in In;repeat destruct In as[E|In];try contradiction;apply(f_equal fst)in E;cbn[fst]in E;destruct Target as[->|[->| ->]];refute_field NoAlias Hdr. }
assert(Ni8:memory t(Yb6 nodes ni(n2w 8))=panSem.Word lo/\memory t(Yb6 nodes ni(n2w 16))=panSem.Word hi).
{ rewrite Mem;cbn[replay_links];unfold YbYC.
destruct Target as[->|[->| ->]];split;repeat match goal with|-context[if decide(?a= ?b)then _ else _]=>first[constr_eq a b;destruct(decide(a=b));[|contradiction] |let D:=fresh in assert(D:a<>b)by(intro;refute_field NoAlias Hdr||(symmetry in H;refute_field NoAlias Hdr));destruct(decide(a=b));[contradiction|clear D]]end;reflexivity. }
intros i Live;unfold YmI.
destruct(decide(i=ni))as[->|Nni];[|destruct(decide(i=nl))as[->|Nnl]].
- split;[split;[unfold YfZ;rewrite Keep24 by auto;exact(proj1 Vi)|rewrite Dom;exact(proj2 Vi)]|split;[exact Dw|intros _]].
exists lo,hi;split;[split;[exact(proj1 Ni8)|rewrite Dom;exact Mi8]|split;[split;[exact(proj2 Ni8)|rewrite Dom;exact Mi16]|]].
unfold Ylh;destruct LoHi as[[-> | ->][-> | ->]];split;auto.
- split;[split;[unfold YfZ;rewrite Keep24 by auto;exact(proj1 Vl)|rewrite Dom;exact(proj2 Vl)]|split;[lia|intros Ne;contradiction]].
- destruct Live as[Lv|[E|E]];[|contradiction|contradiction].
assert(Bi:w2n i<=cap)by exact(Bound i Lv).
destruct(O i Lv)as(Vt&W&Edges).
split;[split;[unfold YfZ;rewrite Keep24 by auto;exact(proj1 Vt)|rewrite Dom;exact(proj2 Vt)]|split;[exact W|intros Ne]].
destruct(Edges Ne)as(l&h&Vl8&Vh16&Ll&Lh).
assert(Child:forall k c,(k=8 \/k=16) ->YfZ s nodes i k c ->YfZ t nodes i k c \/YfZ t nodes i k ni).
{ intros k c K Old;unfold YfZ in*;destruct(Cell(Yb6 nodes i(n2w k)))as[E|(w&E&In)];[left;rewrite E;exact Old|right;rewrite E].
cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;pose proof(f_equal snd Eq)as Ev;apply(f_equal fst)in Eq;cbn[fst snd]in Eq,Ev;subst w;try reflexivity;exfalso;destruct K as[->| ->];destruct Target as[->|[->| ->]];try refute_field NoAlias Hdr. }
destruct(Child 8 l(or_introl eq_refl)(proj1 Vl8))as[C8|C8];destruct(Child 16 h(or_intror eq_refl)(proj1 Vh16))as[C16|C16]; [exists l,h|exists l,ni|exists ni,h|exists ni,ni]; (split;[split;[assumption|rewrite Dom;exact(proj2 Vl8)]|split;[split;[assumption|rewrite Dom;exact(proj2 Vh16)]|]]);unfold Ylh;auto.
Qed.
Lemma Yf5o {F}(s t:state 64 F)nodes bits live tag:memaddrs t=memaddrs s -> (forall j k,live j ->(k=8 \/k=16 \/k=24) ->memory t(Yb6 nodes j(n2w k))=memory s(Yb6 nodes j(n2w k))) ->Yrr s nodes bits live tag ->Yrr t nodes bits live tag.
Proof.
intros Dom Keep O i L;destruct(O i L)as((V&M) &W&E).
split;[split;[unfold YfZ;rewrite Keep by auto;exact V|rewrite Dom;exact M]|split;[exact W|intros Ne]].
destruct(E Ne)as(l&h& (Vl&Ml) & (Vh&Mh) &Ll&Lh);exists l,h.
split;[split;[unfold YfZ;rewrite Keep by auto;exact Vl|rewrite Dom;exact Ml]|split;[split;[unfold YfZ;rewrite Keep by auto;exact Vh|rewrite Dom;exact Mh]|auto]].
Qed.
  Lemma Yf5p {F}(s t:state 64 F)tab next size stride keys nodes order pos cap value ret bits live tag:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->Yn7 s tab keys nodes order pos size stride cap ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i,live i ->w2n i<=cap/\i<>next) ->Yrr s nodes bits live tag ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->Yrr t nodes bits live tag.
Proof.
intros M T V Head B P Lay KN Live O Run.
pose proof Lay as(Dist&_&Pos&Width&_&Rk&_).
pose proof Dist as(Rt&Rn&Ro&_).
apply(Yf5o s t);[exact(proj1(evaluate_invariants _ _ _ _ Run))| |exact O].
intros j k Lj K;destruct(Live j Lj)as(Bj&Nj).
assert(Kb:k<32)by lia.
assert(Fw:w2n(Yb6 nodes j(n2w k))=w2n nodes+w2n j*32+k).
{ rewrite(YsI nodes j(n2w k)cap Rn Bj);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]]. }
destruct(YeUk tab nodes order cap j pos Dist Bj ltac:(lia))as(Hd&_&Od).
assert(Kw:w2n(n2w k:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]).
apply(Yf4i s t tab next size stride keys nodes order pos cap value ret M T V Head B P Lay Run).
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
unfold YU in KN;destruct KN as[KN|KN];[right|left];nia.
- intros(off&In&Eq);destruct(Yf5l nodes j next cap k off Rn Bj B Kb ltac:(cbn in In;lia)Eq)as(Ej&_);exact(Nj Ej).
- exact(Od _ Kw).
- intro Eq;exact(Hd 24 _ ltac:(lia)Kw(eq_sym Eq)).
- intro Eq;exact(Hd 64 _ ltac:(lia)Kw(eq_sym Eq)).
Qed.
  Lemma Yf5q {F}(s t:state 64 F)(tab nodes next cw bit:word 64)cap ret bits live tag:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->YEg s tab next cw ->w2n next<=w2n cw ->Yan s tab 40 nodes ->Yw4 tab nodes cap ->w2n next<=cap ->(forall i,live i ->w2n i<=cap/\i<>next) ->memaddrs s(Yb6 nodes next(n2w 24)) ->Yrr s nodes bits live tag ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Yrr t nodes bits live tag/\YkV t nodes next 24 bit.
Proof.
intros C T Bit Head B Ns Sep Bn Live M24 O Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(YbXG s t tab nodes next cw bit ret C T Bit Head B Ns Run)as(Ret&Words).
pose proof Sep as(Rt&Rn&_).
split;[exact Ret|split].
- apply(Yf5o s t);[exact Dom| |exact O].
intros j k Lj K;destruct(Live j Lj)as(Bj&Nj).
assert(Kb:k<32)by lia.
rewrite Words,YXg.
+destruct(decide _)as[E|_];[exfalso|reflexivity].
apply(YBb tab nodes cap j(n2w k)64 Sep Bj);[rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]|lia|symmetry;exact E].
+intros(off&In&Eq);destruct(Yf5l nodes j next cap k off Rn Bj Bn Kb ltac:(cbn in In;lia)Eq)as(Ej&_);exact(Nj Ej).
- split;[unfold YfZ;rewrite Words;unfold initialized_word,YbWd|rewrite Dom;exact M24].
destruct(decide(_=Yb6 nodes next(n2w 24)))as[_|Ne];[reflexivity|contradiction].
Qed.
Lemma Yf5r {F}(s t:state 64 F)tab nodes cap ni nl n p ret:Yw4 tab nodes cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->Ya s(strlit "t")tab ->eval s(Ye9 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yvo,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\(forall off,off<88 ->off<>56 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\ (memory t(tab+n2w 56)%w=memory s(tab+n2w 56)%w \/memory t(tab+n2w 56)%w=panSem.Word ni).
Proof.
intros Sep BI BL BN BP T R I L S P Run.
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
destruct(YbYO _ _ _ _ _ _ _ _ _ T R I L S P Run)as(lo&hi&dst&Pair&Target&Mem).
assert(Node:forall i x off,w2n i<=cap ->x<32 ->off<88 ->(tab+n2w off)%w<>Yb6 nodes i(n2w x)).
{ intros i x off B X O;apply(YBb tab nodes cap i(n2w x)off Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|exact O]. }
pose proof Sep as(Rt&_).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply YdI in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
split.
- intros off O N56;rewrite Mem;match goal with|-replay_links ?path _ _=_=>destruct(Yf5m path(memory s)(tab+n2w off)%w)as[E|(w&_&In)];[exact E|exfalso]end.
cbn[List.In]in In;repeat destruct In as[E|In];try contradiction;apply(f_equal fst)in E;cbn[fst]in E;destruct Target as[->|[->| ->]];lazymatch type of E with|Yb6 nodes ?i(n2w ?x)=_=>exact(Node i x off ltac:(assumption)ltac:(lia)O(eq_sym E)) |(tab+n2w 56)%w=_=>exact(Off 56 off ltac:(lia)O ltac:(lia)E)end.
- destruct Target as[->|[->| ->]];[right|left|left];rewrite Mem;cbn[replay_links];unfold YbYC.
+destruct(decide((tab+n2w 56)%w=(tab+n2w 56)%w));[reflexivity|contradiction].
+repeat match goal with|-context[if decide(?a= ?b)then _ else _]=>let D:=fresh in assert(D:a<>b)by(lazymatch b with Yb6 nodes ?i(n2w ?x)=>intro E;exact(Node i x 56 ltac:(assumption)ltac:(lia)ltac:(lia)E)end);destruct(decide(a=b));[contradiction|clear D]end;reflexivity.
+repeat match goal with|-context[if decide(?a= ?b)then _ else _]=>let D:=fresh in assert(D:a<>b)by(lazymatch b with Yb6 nodes ?i(n2w ?x)=>intro E;exact(Node i x 56 ltac:(assumption)ltac:(lia)ltac:(lia)E)end);destruct(decide(a=b));[contradiction|clear D]end;reflexivity.
Qed.
Lemma Yf5s {F}(s t:state 64 F)tab keys nodes ord pos size stride cap:memaddrs t=memaddrs s -> (forall off,List.In off[0;8;24;32;40;48] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->Yn7 s tab keys nodes ord pos size stride cap ->Yn7 t tab keys nodes ord pos size stride cap.
Proof.
intros D K(A&B&C&E&G&H&L0&L8&L32&L40&L24&L48).
assert(Tr:forall off w,List.In off[0;8;24;32;40;48] ->Yan s tab off w ->Yan t tab off w).
{ intros off w In(Dm&V);split;[rewrite D;exact Dm|unfold Yl;rewrite K by exact In;exact V]. }
refine(conj A(conj B(conj C(conj E(conj G(conj H(conj(Tr 0 _ _ L0) (conj(Tr 8 _ _ L8) (conj(Tr 32 _ _ L32) (conj(Tr 40 _ _ L40) (conj(Tr 24 _ _ L24) (Tr 48 _ _ L48))))))))))));cbn;auto 7.
Qed.
Lemma header_transfer {F}(s t:state 64 F)tab free next cap stride:memaddrs t=memaddrs s -> (forall off,List.In off[72;64;80;8] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->Ydd s tab free next cap stride ->Ydd t tab free next cap stride.
Proof.
intros D K H off w Cases;destruct(H off w Cases)as(Dm&V);split;[rewrite D;exact Dm|unfold Yl;rewrite K;[exact V|]].
destruct Cases as[E|[E|[E|E]]];injection E as ->_;cbn;auto 5.
Qed.
  Theorem Yf5t {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit root:word 64)size stride cap value ret live tag:Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(Yb6 nodes i(n2w k))) ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->Yrr s nodes(n2w size*n2w 8)%w live tag ->live n ->(p=n2w 0 \/live p) ->w2n bit<w2n(n2w size*n2w 8:word 64) ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->Yrr t nodes(n2w size*n2w 8)%w(Ylh live(next+n2w 1)%w next)(YmI tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\ Ydd t tab(n2w 0)(next+n2w 1+n2w 1)%w cap stride/\Yn7 t tab keys nodes ord(pos+n2w 1)%w size stride cap/\ (Yan t tab 56 root \/Yan t tab 56(next+n2w 1)%w) /\memaddrs t=memaddrs s.
Proof.
intros Lay Head KN Mapped Nx Ps Small Live O Ln Lp Bb Root M T Bit V N P Run.
pose proof Lay as(Dist&KH&_&Width&_&Rk&_&_&_&Ns&_).
pose proof Dist as(Rt&Rn&Ro&NH&OH&NO).
assert(Sep:Yw4 tab nodes cap)by(unfold Yw4;unfold YU in NH;lia).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply YdI in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Bits:w2n bit<=w2n(n2w size*n2w 8:word 64))by lia.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
assert(LiveB:forall i,live i ->w2n i<=cap/\i<>next)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
pose proof(Yf5p entry z tab next size stride keys nodes ord pos cap value id _ live tag M eq_refl eq_refl Head B Ps Lay KN LiveB O Call)as Lz.
destruct(YeUr entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(V24&_& -> &Gz&Next&Layout).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dz.
destruct(YeUk tab nodes ord cap next pos Dist B ltac:(lia))as(Hd&Ho&_).
assert(R56:Yan z tab 56 root).
{ split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dz;exact(proj1 Root)|].
unfold Yl;rewrite(Yf4i entry z tab next size stride keys nodes ord pos cap value(ValWord next)M eq_refl eq_refl Head B Ps Lay Call);[exact(proj2 Root)| | | | |].
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
rewrite Yq by lia;unfold YU in KH;destruct KH as[KH|KH];[left;lia|right;nia].
- intros(off&In&Eq);refine(Hd 56(n2w off)ltac:(lia)_ Eq);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(off<18446744073709551616);cbn in In;lia].
- exact(Ho 56 ltac:(lia)).
- exact(Off 56 24 ltac:(lia)ltac:(lia)ltac:(lia)).
- exact(Off 56 64 ltac:(lia)ltac:(lia)ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs2&pc2&ls2&sh2&id2&z2&fin2&Args2&Look2&Call2&Tail2& ->).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")bit)by(apply Yat;[discriminate|exact Bit]).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tp,Dp in Args2;injection Args2 as<-.
assert(Fn2:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
assert(Cp:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
unfold lookup_code in Look2;rewrite Cp,Fn2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(entry2:=st)in*end.
assert(Head2:YEg entry2 tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Layout as(_&_&_&_&_&_&_&_&_&Nsz&_).
assert(Ns2:Yan entry2 tab 40 nodes)by exact Nsz.
assert(Bw:w2n(next+n2w 1)%w<=w2n(n2w cap:word 64))by(rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia).
destruct(YbXG entry2 z2 tab nodes(next+n2w 1)%w(n2w cap)bit id2 Cp eq_refl eq_refl Head2 Bw Ns2 Call2)as(-> &Words).
pose proof(proj1(evaluate_invariants _ _ _ _ Call2))as Dz2.
assert(LiveB2:forall i,live i ->w2n i<=cap/\i<>(next+n2w 1)%w)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
destruct(Yf5q entry2 z2 tab nodes(next+n2w 1)%w(n2w cap)bit cap _ _ live tag Cp eq_refl eq_refl Head2 Bw Ns2 Sep ltac:(lia)LiveB2 ltac:(change(memaddrs z(Yb6 nodes(next+n2w 1)%w(n2w 24)));rewrite Dz;exact(Mapped(next+n2w 1)%w 24 ltac:(lia)ltac:(cbn;auto 6)))Lz Call2)as(_&Lz2&Vni).
assert(HdrKeep:forall off,off<88 ->off<>64 ->memory z2(tab+n2w off)%w=memory z(tab+n2w off)%w).
{ intros off Oo D;rewrite Words,YXg.
- destruct(decide _)as[E|_];[exfalso;exact(Off off 64 Oo ltac:(lia)D E)|reflexivity].
- intros(k&In&E);destruct(YeUk tab nodes ord cap(next+n2w 1)%w pos Dist ltac:(lia)ltac:(lia))as(Hd1&_&_).
refine(Hd1 off(n2w k)Oo _ E);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]. }
assert(N64:memory z2(tab+n2w 64)%w=panSem.Word(next+n2w 1+n2w 1)%w).
{ rewrite Words,YXg;[destruct(decide _)as[_|Ne];[reflexivity|contradiction]|].
intros(k&In&E);destruct(YeUk tab nodes ord cap(next+n2w 1)%w pos Dist ltac:(lia)ltac:(lia))as(Hd1&_&_).
refine(Hd1 64(n2w k)ltac:(lia)_ E);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]. }
assert(Vnl:YkV z2 nodes next 24(n2w size*n2w 8)%w).
{ destruct V24 as(V24&M24);split;[unfold YfZ;rewrite Words,YXg|change(memaddrs z2(Yb6 nodes next(n2w 24)));rewrite Dz2;exact M24].
- destruct(decide _)as[E|_];[exfalso;exact(Hd 64(n2w 24)ltac:(lia)ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(24<18446744073709551616);lia])(eq_sym E))|exact V24].
- intros(k&In&E);destruct(Yf5l nodes next(next+n2w 1)%w cap 24 k Rn B ltac:(lia)ltac:(lia)ltac:(cbn in In;lia)E)as(Ej&_).
apply(f_equal w2n)in Ej;lia. }
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in*end.
assert(Tp2:Ya pre2(strlit "t")tab)by(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ns3:Yan pre2 tab 40 nodes).
{ split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2;exact(proj1 Ns2)|unfold Yl;change(memory z2(tab+n2w 40)%w=panSem.Word nodes);rewrite HdrKeep by lia;exact(proj2 Ns2)]. }
assert(Bn:w2n n<=cap)by(destruct(Live n Ln);lia).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|destruct(Live p L);lia]).
assert(Mi:forall k,List.In k[0;8;16;24] ->memaddrs pre2(Yb6 nodes(next+n2w 1)%w(n2w k))).
{ intros k In;change(memaddrs z2(Yb6 nodes(next+n2w 1)%w(n2w k)));rewrite Dz2;change(memaddrs z(Yb6 nodes(next+n2w 1)%w(n2w k)));rewrite Dz;exact(Mapped(next+n2w 1)%w k ltac:(lia)In). }
assert(NiNl:(next+n2w 1)%w<>next)by(intro E;apply(f_equal w2n)in E;lia).
assert(NiN:(next+n2w 1)%w<>n)by(intro E;destruct(Live n Ln);apply(f_equal w2n)in E;lia).
assert(NlN:next<>n)by(intro E;destruct(Live n Ln);subst;lia).
assert(NiP:(next+n2w 1)%w<>p)by(intro E;destruct Lp as[->|L];apply(f_equal w2n)in E;[change(w2n(n2w 0:word 64))with 0 in E;lia|destruct(Live p L);lia]).
assert(FNi:~live(next+n2w 1)%w)by(intro L;destruct(Live _ L);lia).
assert(FNl:~live next)by(intro L;destruct(Live _ L);lia).
assert(LzP:Yrr pre2 nodes(n2w size*n2w 8)%w live tag)by exact Lz2.
assert(VniP:YkV pre2 nodes(next+n2w 1)%w 24 bit)by exact Vni.
assert(VnlP:YkV pre2 nodes next 24(n2w size*n2w 8)%w)by exact Vnl.
pose proof(Yf5n pre2 fin2 tab nodes cap(next+n2w 1)%w next n p bit(n2w size*n2w 8)%w live tag ret Sep ltac:(lia)B Bn Bp NiNl NiN NlN NiP FNi FNl Ln(fun i L=>proj1(LiveB i L))ltac:(intro E;rewrite E in Bb;lia)Bits LzP VniP VnlP(Mi 8 ltac:(cbn;auto))(Mi 16 ltac:(cbn;auto))Tp2(YdB _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaS _ _ _)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as Lfin.
destruct(Yf5r pre2 fin2 tab nodes cap(next+n2w 1)%w next n p ret Sep ltac:(lia)B Bn Bp Tp2(YdB _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaS _ _ _)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as(Dfin&Hkeep&R56').
assert(Dall:memaddrs fin2=memaddrs s)by(rewrite Dfin;change(memaddrs z2=memaddrs s);rewrite Dz2;exact Dz).
split;[exact Lfin|split;[|split;[|split;[|exact Dall]]]].
- apply(header_transfer z2 fin2);[rewrite Dfin;reflexivity|intros off In;rewrite Hkeep;[reflexivity|cbn in In;lia|cbn in In;lia]|].
intros off w Cases;split;[change(memaddrs z2(tab+n2w off)%w);rewrite Dz2;destruct Cases as[E|[E|[E|E]]];injection E as ->_;first[exact(proj1(Next 72 _(or_introl eq_refl)))|exact(proj1(Next 64 _(or_intror(or_introl eq_refl))))|exact(proj1(Next 80 _(or_intror(or_intror(or_introl eq_refl)))))|exact(proj1(Next 8 _(or_intror(or_intror(or_intror eq_refl)))))]|].
unfold Yl;destruct Cases as[E|[E|[E|E]]];injection E as -> ->.
+rewrite HdrKeep by lia;exact(proj2(Next 72 _(or_introl eq_refl))).
+exact N64.
+rewrite HdrKeep by lia;exact(proj2(Next 80 _(or_intror(or_intror(or_introl eq_refl))))).
+rewrite HdrKeep by lia;exact(proj2(Next 8 _(or_intror(or_intror(or_intror eq_refl))))).
- apply(Yf5s z fin2);[exact(eq_trans Dfin Dz2)|intros off In;rewrite Hkeep by(cbn in In;lia);change(memory z2(tab+n2w off)%w=memory z(tab+n2w off)%w);apply HdrKeep;cbn in In;lia|exact Layout].
- destruct R56' as[E|E];[left|right];(split;[change(memaddrs fin2(tab+n2w 56)%w);rewrite Dall;exact(proj1 Root)|unfold Yl]).
+change(memory fin2(tab+n2w 56)%w=panSem.Word root);rewrite E;change(memory z2(tab+n2w 56)%w=panSem.Word root);rewrite HdrKeep by lia;exact(proj2 R56).
+change(memory fin2(tab+n2w 56)%w=panSem.Word(next+n2w 1)%w);exact E.
Qed.
  Lemma Yf5u {F}(s t:state 64 F)(tab nodes leaf:word 64)cap value ret bits live tag:Yw4 tab nodes cap ->(forall i,live i ->w2n i<=cap) ->live leaf ->tag leaf=bits ->eval s(Ye9 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")leaf ->eval s(Var Local(strlit "value"))=Some(Val value) ->Yrr s nodes bits live tag ->evaluate(YQf,s)=(Some(panSem.Return ret),t) ->Yrr t nodes bits live tag/\memaddrs t=memaddrs s/\(forall off,off<88 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
Proof.
intros Sep Bound Ll Tl Ns L V O Run.
destruct(Ybbk s t nodes leaf value ret Ns L V Run)as(Dom&Keep).
pose proof Sep as(_&Rn&_).
split;[|split;[exact Dom|intros off Oo;apply Keep;intro E;exact(YBb tab nodes cap leaf(n2w 8)off Sep(Bound _ Ll)ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(8<18446744073709551616);lia])Oo E)]].
intros i Li;destruct(O i Li)as((V24&M24) &W&E).
assert(Bi:w2n i<=cap)by exact(Bound i Li).
assert(K24:memory t(Yb6 nodes i(n2w 24))=memory s(Yb6 nodes i(n2w 24))).
{ apply Keep;intro Eq;destruct(Yf5l nodes i leaf cap 24 8 Rn Bi(Bound _ Ll)ltac:(lia)ltac:(lia)Eq)as(_&X);discriminate X. }
split;[split;[unfold YfZ;rewrite K24;exact V24|rewrite Dom;exact M24]|split;[exact W|intros Ne]].
assert(Ni:i<>leaf)by(intro;subst;contradiction).
destruct(E Ne)as(l&h& (Vl&Ml) & (Vh&Mh) &L1&L2);exists l,h.
assert(Kk:forall k,k<32 ->memory t(Yb6 nodes i(n2w k))=memory s(Yb6 nodes i(n2w k))).
{ intros k Kb;apply Keep;intro Eq;destruct(Yf5l nodes i leaf cap k 8 Rn Bi(Bound _ Ll)Kb ltac:(lia)Eq)as(X&_);exact(Ni X). }
split;[split;[unfold YfZ;rewrite Kk by lia;exact Vl|rewrite Dom;exact Ml]|split;[split;[unfold YfZ;rewrite Kk by lia;exact Vh|rewrite Dom;exact Mh]|auto]].
Qed.
Definition Yf5v {F}(t:state 64 F)tab keys nodes ord pos next root size stride cap live tag:=Yrr t nodes(n2w size*n2w 8)%w live tag/\Ydd t tab(n2w 0)next cap stride/\ Yn7 t tab keys nodes ord pos size stride cap/\Yan t tab 56 root.
  Lemma Yf5w {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka:word 64)live tag size stride cap value ret:Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(Yb6 nodes i(n2w k))) ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->Yrr s nodes(n2w size*n2w 8)%w live tag ->live root ->Yan s tab 56 root ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Yps=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\ (Yf5v t tab keys nodes ord pos next root size stride cap live tag \/exists bit root',w2n bit<size*8/\(root'=root \/root'=(next+n2w 1)%w) /\ Yf5v t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride cap(Ylh live(next+n2w 1)%w next)(YmI tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Live O Lr Rs Ll Tl M T K A Len Width L V Run.
pose proof Lay as(Dist&_&_&_&_&_&_&_&_&Ns&_).
pose proof Dist as(Rt&Rn&_&NH&_).
assert(Sep:Yw4 tab nodes cap)by(unfold Yw4;unfold YU in NH;lia).
assert(Bound:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
destruct(YbcC s t ka b size ret M K A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&Dsm&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Yf5u pre fin tab nodes leaf cap value ret _ live tag Sep Bound Ll Tl(YdB _ _ _ _ Tp(proj1 Ns)(proj2 Ns))ltac:(apply Yat;[discriminate|exact L])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)O Up)as(Lf&Df&Hf).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yj t)=memaddrs s);rewrite Frame;exact Df).
split;[exact Dt|left].
change(Yf5v(Yj t)tab keys nodes ord pos next root size stride cap live tag);rewrite Frame.
split;[exact Lf|split;[|split]].
+apply(header_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Head].
+apply(Yf5s pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Lay].
+split;[change(memaddrs fin(tab+n2w 56)%w);rewrite Df;exact(proj1 Rs)|unfold Yl;change(memory fin(tab+n2w 56)%w=panSem.Word root);rewrite Hf by lia;exact(proj2 Rs)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(Yf5K pre fin YjD nodes root(n2w size*n2w 8)%w live tag d ret O Lr ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Bits;lia) (YdB _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(YdB _ _ _ _ Tp(proj1 Rs)(proj2 Rs))New)as(u&fin2& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
destruct(Yf5t u fin2 tab keys nodes ord pos next i p d root size stride cap value ret live tag ltac:(change(Yn7(Yj u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)ltac:(change(Ydd(Yj u)tab(n2w 0)next cap stride);rewrite Fr;exact Head)KN ltac:(intros j k Bj In;change(memaddrs(Yj u)(Yb6 nodes j(n2w k)));rewrite Fr;exact(Mapped j k Bj In))Nx Ps Small Live ltac:(change(Yrr(Yj u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)Li Lp ltac:(rewrite Bits;lia)ltac:(change(Yan(Yj u)tab 56 root);rewrite Fr;exact Rs)Mu Tu Du Vu I P Tail)as(Lf&Hf&Yf&Rf&Df).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yj t)=memaddrs s);rewrite Frame,<-End;change(memaddrs fin2=memaddrs s);rewrite Df;change(memaddrs(Yj u)=memaddrs(Yj s));rewrite Fr;reflexivity).
split;[exact Dt|right].
destruct Rf as[Rf|Rf];[exists d,root|exists d,(next+n2w 1)%w];(split;[exact Dsm|split;[auto|]]).
+change(Yf5v(Yj t)tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root size stride cap(Ylh live(next+n2w 1)%w next)(YmI tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;exact(conj Lf(conj Hf(conj Yf Rf))).
+change(Yf5v(Yj t)tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w(next+n2w 1)%w size stride cap(Ylh live(next+n2w 1)%w next)(YmI tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;exact(conj Lf(conj Hf(conj Yf Rf))).
Qed.
Theorem Yf5x {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64)live tag size stride cap value ret:Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(Yb6 nodes i(n2w k))) ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) -> (forall i,live i ->0<w2n i<w2n next) ->Yrr s nodes(n2w size*n2w 8)%w live tag ->live root ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\ (Yf5v t tab keys nodes ord pos next root size stride cap live tag \/exists bit root',w2n bit<size*8/\(root'=root \/root'=(next+n2w 1)%w) /\ Yf5v t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride cap(Ylh live(next+n2w 1)%w next)(YmI tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Width Live O Lr Rs M T K V Run.
assert(B:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i Li E;destruct(Live i Li);subst;change(w2n(n2w 0:word 64))with 0 in*;lia).
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf5I entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Lr Call)as(leaf& -> &Valid&Tag).
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body YmZ eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yq4,st0)=(Some(panSem.Return ret),last))in End.
assert(Adr:eval st0 Yps=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yj st0));rewrite F0;exact M).
assert(Tg:tag leaf=(n2w size*n2w 8)%w)by(destruct Tag as[E|E];[exfalso;exact(NZ leaf Valid E)|exact E]).
assert(Ds0:memaddrs st0=memaddrs s)by(change(memaddrs(Yj st0)=memaddrs(Yj s));rewrite F0;reflexivity).
destruct(Yf5w st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w live tag size stride cap value ret ltac:(change(Yn7(Yj st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydd(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)KN ltac:(intros j k Bj In;rewrite Ds0;exact(Mapped j k Bj In))Nx Ps Small Bsz Live ltac:(change(Yrr(Yj st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Lr ltac:(change(Yan(Yj st0)tab 56 root);rewrite F0;exact Rs)Valid Tg Mst ltac:(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl)ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K)Adr ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)Width Lf ltac:(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V)End)as(Dl&Post).
split;[change(memaddrs last=memaddrs s);rewrite Dl;exact Ds0|exact Post].
Qed.
  Lemma Yf5y {F}(s t:state 64 F)(tab next keys nodes ord pos:word 64)size stride cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->Yn7 s tab keys nodes ord pos size stride cap ->evaluate(Yqr,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\ Yf5v t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1)%w next size stride cap(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w).
Proof.
intros M T V Head Ix Bound Layout Run.
pose proof Layout as(Dist&_).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YeUr entry z tab next size stride keys nodes ord pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(V24&_& -> &_&Next&Lay1).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(Yc4 _ _ _ _ _ _ Tail)as(post&Put&End).
destruct(YbT pre post _(Var Local(strlit "nl"))_ _(Ybj pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(D56&Slot&Else).
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dp.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
destruct(YeUk tab nodes ord cap next pos Dist Ix ltac:(lia))as(Hd&_&_).
pose proof Dist as(Rt&_).
assert(Off:forall a,a<88 ->a<>56 ->(tab+n2w a)%w<>(tab+n2w 56)%w).
{ intros a Aa D E;apply YdI in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(Dall:memaddrs post=memaddrs s)by(rewrite Dp;exact Dz).
change(memaddrs post=memaddrs s/\Yf5v post tab keys nodes ord(pos+n2w 1)%w(next+n2w 1)%w next size stride cap(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)).
split;[exact Dall|split;[|split;[|split]]].
- intros i ->;split;[split;[unfold YfZ;rewrite Else;[exact(proj1 V24)|exact(fun E=>Hd 56(n2w 24)ltac:(lia)ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(24<18446744073709551616);lia])(eq_sym E))]|rewrite Dp;exact(proj2 V24)]|split;[lia|intros Ne;contradiction]].
- apply(header_transfer z post);[exact Dp|intros off In;apply Else;apply Off;cbn in In;lia|exact Next].
- apply(Yf5s z post);[exact Dp|intros off In;apply Else;apply Off;cbn in In;lia|exact Lay1].
- split;[change(memaddrs post(tab+n2w 56)%w);rewrite Dp;exact D56|exact Slot].
Qed.
Theorem Yf5z {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YeB s tab ->Ydd s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->Yn7 s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\ Yf5v t tab keys nodes order(pos+n2w 1)%w(idx+n2w 1)%w idx size stride cap(fun i=>i=idx)(fun _=>(n2w size*n2w 8)%w).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZC entry z tab val eq_refl Empty Call)as ->.
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 YmZ=Some(ValWord(n2w 1)))by(cbn[YmZ eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If YmZ Yqr panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(Yqr,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaI st0 finish R))].
assert(Head0:Ydd st0 tab(n2w 0)idx cap stride)by(unfold Ydd,Yl;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:Yn7 st0 tab keys nodes order pos size stride cap)by(change(Yn7 z tab keys nodes order pos size stride cap);unfold Yn7,Yan,Yl;rewrite Dom,Mem;exact Layout).
destruct(Yf5y st0 fin tab idx keys nodes order pos size stride cap value ret(YI _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R)as(Df&Post).
split;[change(memaddrs fin=memaddrs s);rewrite Df;exact Dom|exact Post].
Qed.
Lemma Yf60 {F}(s:state 64 F)nodes bits live live' tag tag': (forall i,live' i<->live i) ->(forall i,live i ->tag' i=tag i) ->Yrr s nodes bits live tag ->Yrr s nodes bits live' tag'.
Proof.
intros Eq Tg O i L';apply Eq in L';destruct(O i L')as(V&W&E);rewrite Tg by exact L'.
split;[exact V|split;[exact W|intros Ne;destruct(E Ne)as(l&h&A&B&C&D);exists l,h;exact(conj A(conj B(conj(proj2(Eq l)C)(proj2(Eq h)D))))]].
Qed.
  Definition Yf61 {F}(s:state 64 F)tab keys nodes ord size stride cap:=exists pos next root tag,Yf5v s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag/\ YU keys((cap+1)*stride)nodes((cap+1)*32) /\ (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(Yb6 nodes i(n2w k))) /\ ((w2n next=1/\root=n2w 0/\w2n pos=0) \/(0<w2n root<w2n next/\w2n next=2*w2n pos)) /\ w2n next<=cap/\N.Even cap/\cap<dimword 64/\size*8<dimword 64/\(size=20 \/size=52).
Lemma Yf62(w:word 64)n:w2n w+1<n ->n<=dimword 64 ->w2n(w+n2w 1)%w=w2n w+1.
Proof. intros B D;rewrite<-(n2w_w2n w)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. Qed.
Lemma word_eq_w2n(a b:word 64):w2n a=w2n b ->a=b.
Proof. intros E;rewrite<-(n2w_w2n a),<-(n2w_w2n b),E;reflexivity. Qed.
  Theorem Yf63 {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64)tag size stride cap value ret:Yf5v s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(Yb6 nodes i(n2w k))) -> ((w2n next=1/\root=n2w 0/\w2n pos=0) \/(0<w2n root<w2n next/\w2n next=2*w2n pos)) ->w2n next<cap ->N.Even cap ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\Yf61 t tab keys nodes ord size stride cap.
Proof.
intros(O&Head&Lay&Rs)KN Mapped Shape Below Ev Small Bsz Width M T K V Run.
destruct Ev as(h&Ch).
assert(Mt:forall u:state 64 F,memaddrs u=memaddrs s ->forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs u(Yb6 nodes i(n2w k)))by(intros u D i k Bi In;rewrite D;exact(Mapped i k Bi In)).
destruct Shape as[(N1&R0&P0)|(Rr&Np)].
- subst root.
assert(Pc:w2n pos<cap)by lia.
destruct(Yf5z s t tab next size stride keys nodes ord pos cap value ret M T V(proj2 Rs)Head ltac:(lia)Pc Lay Run)as(Dt&Post).
split;[exact Dt|].
assert(Nx:w2n(next+n2w 1)%w=2)by(rewrite Yf62 with(n:=dimword 64);lia).
assert(Px:w2n(pos+n2w 1)%w=1)by(rewrite Yf62 with(n:=dimword 64);lia).
exists(pos+n2w 1)%w,(next+n2w 1)%w,next,(fun _=>(n2w size*n2w 8)%w).
destruct Post as(Ot&Ht&Lt&St).
split;[split;[|exact(conj Ht(conj Lt St))]|].
+apply(Yf60 t nodes _(fun i=>i=next)_(fun _=>(n2w size*n2w 8)%w));[|reflexivity|exact Ot].
intros i;rewrite Nx;split;[intros B;apply word_eq_w2n;lia|intros ->;lia].
+split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[lia|lia]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]].
- assert(Nx1:w2n next+1<=cap)by lia.
assert(Pc:w2n pos<cap)by lia.
destruct(Yf5x s t tab keys nodes ord pos next root b(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Nx1 Pc Small Bsz Width ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Same|(bit&root' &Bb&Rr' &Post)]);split;try exact Dt.
+exists pos,next,root,tag;split;[exact Same|split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[exact Rr|exact Np]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]]].
+assert(Even2:w2n next+2<=cap)by lia.
assert(N1:w2n(next+n2w 1)%w=w2n next+1)by(apply Yf62 with(n:=dimword 64);lia).
assert(N2:w2n(next+n2w 1+n2w 1)%w=w2n next+2)by(rewrite Yf62 with(n:=dimword 64);try rewrite N1;lia).
assert(Px:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yf62 with(n:=dimword 64);lia).
exists(pos+n2w 1)%w,(next+n2w 1+n2w 1)%w,root',(YmI tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w).
destruct Post as(Ot&Ht&Lt&St).
split;[split;[|exact(conj Ht(conj Lt St))]|].
*apply(Yf60 t nodes _(Ylh(fun i=>0<w2n i<w2n next)(next+n2w 1)%w next)_(YmI tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w));[|reflexivity|exact Ot].
intros i;unfold Ylh;rewrite N2;split.
{ intros B;destruct(N.lt_ge_cases(w2n i)(w2n next))as[Lt'|Ge];[left;lia|right].
destruct(N.eq_dec(w2n i)(w2n next))as[E|Ne];[right;exact(word_eq_w2n _ _ E)|left;apply word_eq_w2n;lia]. }
{ intros[B|[->| ->]];lia. }
*split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[destruct Rr' as[->| ->];lia|lia]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]].
Qed.
End Q4b.
Module Q99.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qam Qap Qab Qa1 Qax Qjj.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QsX QdH QZ QaK QcL.
Import asm.
Import QaO QmZ Qfg Qbg QQ QaP Qf0 QpE QJ.
Import alignment.
Import QaBV QaBU Qbg Qae Qad Qd1 QpR QbAM Qix Qbe QaK QaO Qam QU QaA Qap Qeu Ql3 QaL Qau QZ Qa7 Qaa Qt2 Qa1 QN QT QHE QnC QQ QbAK Qiy Qfg.
Import Parameters SourceSemantics.
Import Qtu QqT QaDn Qr4 QeE QaZ.
Import QaDo QTh QaCJ QEB QaAV Q4b QZ0 Qaz3 QbAA Qaz4 QAI Qbg QRn QeE QQ Qe6 QaCC QQO QOC Qab QsX Qy1.
  Lemma Yf64 blocks(src dst:word 64):w2n dst+32*blocks<=w2n src ->w2n src+32*blocks<=dimword 64 ->YbaS blocks src dst.
Proof.
intros Before Room j k J K Same;apply(f_equal w2n)in Same;rewrite !Yq in Same by lia;lia.
Qed.
Lemma Yf65 {F}(s t:state 64 F)de se ne(src dst:word 64)blocks:code s=Yi ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->eval s ne=Some(ValWord(n2w(32*blocks))) ->32*blocks+32<dimword 64 ->aligned 3 src ->aligned 3 dst ->YbaS blocks src dst ->w2n dst+32*blocks<dimword 64 ->evaluate(copy_call de se ne,s)=(None,t) ->forall i lane,w2n i<blocks ->lane<4 ->memory t(Yb6 dst i(n2w(8*lane)))=memory s(Yb6 src i(n2w(8*lane))).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(YbP _ _ _ _ _ Run I)as(vs&pc&ls&sh&rv&u&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite D,S,N in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(YbaY blocks Size entry u src dst rv eq_refl eq_refl eq_refl As Ad Apart Room Call)as(_&Target).
intros i lane I L;change(memory u(Yb6 dst i(n2w(8*lane)))=memory s(Yb6 src i(n2w(8*lane)))).
rewrite !YbaZ,Target by lia;reflexivity.
Qed.
Lemma Yf66 {F} k e q(s t:state 64 F)p bytes ret:code s=Yi ->Yn s p ->w2n p<=w2n Yy ->eval s e=Some(ValWord bytes) ->evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)next,next=Yac p bytes/\locals entry=locals s|+ (k,ValWord p) /\ memory entry=memory s/\ code entry=Yi/\ Yn entry next/\ w2n p+w2n bytes<=w2n next/\ w2n next<=w2n Yy/\ evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t/\globals final=globals t/\memaddrs entry=memaddrs s.
Proof.
intros C Hp Fit V E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&final&A&L&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(Yd8 st z bytes val C ltac:(reflexivity)Alloc)as(base&Start&Room&Lim& -> &Mem&G)end.
change(Yn s base)in Start;unfold Yn in Start,Hp;rewrite Hp in Start;injection Start as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yac p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
- exact(proj1(evaluate_invariants _ _ _ _ Alloc)).
Qed.
  Lemma Yf67 {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64)ret:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off+8<=88 ->(forall s:state 64 F,YyP s cap stride ->eval s width=Some(ValWord(n2w d))) -> (2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->Yf5R s tab heap cap stride ->evaluate(YaaN key off width q,s)=(Some(panSem.Return ret),t) ->exists next(u v w fin:state 64 F),Yf5R w tab next cap stride/\next=Yac heap(n2w((2*cap+1)*d)) /\ w2n heap+(2*cap+1)*d<=w2n next/\memory u=memory s/\Ya u key heap/\Ya u(strlit "t")tab/\code u=Yi/\YyP u cap stride/\ evaluate(copy_call(Var Local key)(Ye9 off)(YaaM(strlit "nodecap")width),u)=(None,v) /\ (forall a,a<>(tab+n2w off)%w ->memory w a=memory v a) /\memory w(tab+n2w off)%w=panSem.Word heap/\ Yeh u v(w2n heap)((cap+1)*d) /\memaddrs u=memaddrs s/\memaddrs w=memaddrs s/\ evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t/\globals fin=globals t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code&T&Loc&N&Hp&Limit)E.
destruct(Yf66 key _ _ s t heap _ ret Code Hp Limit(Yabv _ _ _ _ _ N(Width _ Loc))E)as(u&fin&next&Nx&Lu&Mu&Cu&Hu&Space&Lim&Run&Result&Gres&Du).
assert(U:Ya u(strlit "t")tab/\YyP u cap stride/\Ya u(strlit "ncap")(n2w(2*cap)) /\Ya u key heap).
{ destruct Loc as(Old&Str);unfold YyP,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu&Locu&Nu&Dest).
destruct(YdO _ _ _ _ _(YnG(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(Ye9 off)_ heap((cap+1)*d)Cu Dest(YaaU _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv&Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YC2(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(Yc4 _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbT _ _ _(Var Local key)_ _(Ybj v _ _(n2w off)Tv)Dv Put)as(_&Slot&Other).
destruct(Ybr _ _ _ _ Put)as(Lw&Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:YyP w cap stride)by(unfold YyP,Ya in*;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap")(n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yn w next)by(unfold Yn;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Dw:memaddrs w=memaddrs s)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put)),(proj1(evaluate_invariants _ _ _ _ Copy));exact Du).
exists next,u,v,w,fin.
exact(conj(conj Cw(conj Tw(conj Locw(conj Nw(conj Hw Lim))))) (conj Nx(conj Space(conj Mu(conj Dest(conj Tu(conj Cu(conj Locu(conj Copy(conj Other(conj Slot(conj Outside(conj Du(conj Dw(conj End(conj Result Gres)))))))))))))))).
Qed.
Lemma Yf68 {F}(s t:state 64 F)ret:evaluate(YaaO,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros E;destruct(Yc4 _ _ _ _ _ _ E)as(u&First&Tail).
destruct(Yc4 _ _ _ _ _ _ Tail)as(z&Put&Ret).
rewrite(Yqg _ _ _ Ret);cbn[globals empty_locals set_locals].
rewrite(proj2(Ybr _ _ _ _ Put)),(proj2(Ybr _ _ _ _ First));reflexivity.
Qed.
  Theorem Yf69 {F}(s t:state 64 F)(tab heap nodes:word 64)cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Yan s tab 80(n2w cap) ->Yan s tab 8(n2w stride) ->Yan s tab 40 nodes ->aligned 3 nodes ->YU tab 88 nodes((cap+1)*32) -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->exists ns os hp,memory t(tab+n2w 32)%w=panSem.Word heap/\memory t(tab+n2w 40)%w=panSem.Word ns/\memory t(tab+n2w 48)%w=panSem.Word os/\ w2n heap+(2*cap+1)*stride<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n os/\w2n os+(2*cap+1)*8<=w2n hp/\w2n hp<=w2n Yy/\ aligned 3 ns/\aligned 3 os/\aligned 3 hp/\Yn t hp/\ (forall i lane,w2n i<=cap ->lane<4 ->memory t(Yb6 ns i(n2w(8*lane)))=memory s(Yb6 nodes i(n2w(8*lane)))).
Proof.
intros Code T Hp Lim Hi Rt(D80&C80)(D8&C8)(D40&C40)An NH Place Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(YdB _ _ _ _ T D80 C80)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(YdB pre tab 8 _ Tp D8 C8)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st)in End end.
assert(E0:Yf5R e0 tab heap cap stride).
{ unfold Yf5R,YyP,Ya,e0,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold YSU in End.
destruct(Yf67(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl))Rt E0 End)as(n1&u1&v1&w1&f1&E1&Nx1&Sp1&Mu1&Dk1&Tu1&Cu1&Lu1&Cp1&Oth1&Sl1&Out1&Du1&Dw1&End1&R1&G1).
destruct(Yf67(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl)))Rt E1 End1)as(n2&u2&v2&w2&f2&E2&Nx2&Sp2&Mu2&Dk2&Tu2&Cu2&Lu2&Cp2&Oth2&Sl2&Out2&Du2&Dw2&End2&R2&G2).
destruct(Yf67(strlit "order")48(panLang.Const(n2w 8))YaaO cap stride 8 w2 f2 tab n2 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl)))Rt E2 End2)as(n3&u3&v3&w3&f3&E3&Nx3&Sp3&Mu3&Dk3&Tu3&Cu3&Lu3&Cp3&Oth3&Sl3&Out3&Du3&Dw3&End3&R3&G3).
pose proof E3 as(_&_&_&_&Hp3&Lim3).
pose proof E2 as(_&_&_&_&_&Lim2).
pose proof E1 as(_&_&_&_&_&Lim1).
assert(An1:aligned 3 n1)by(rewrite Nx1;apply aligned_align).
assert(An2:aligned 3 n2)by(rewrite Nx2;apply aligned_align).
assert(An3:aligned 3 n3)by(rewrite Nx3;apply aligned_align).
assert(Rn:w2n nodes+(cap+1)*32<=dimword 64)by(destruct Place as[[_ P]|P];[exact P|pose proof(w2n_lt heap);lia]).
assert(Fw:forall i lane,w2n i<=cap ->lane<4 ->forall base:word 64,w2n base+(cap+1)*32<=dimword 64 ->w2n(Yb6 base i(n2w(8*lane)))=w2n base+w2n i*32+8*lane).
{ intros i lane I L base B;rewrite(YsI base i(n2w(8*lane))cap B I);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(8*lane<18446744073709551616);lia]|rewrite w2n_n2w,N.mod_small;[lia|change(8*lane<18446744073709551616);lia]]. }
assert(Src:forall i lane,w2n i<=cap ->lane<4 ->memory w1(Yb6 nodes i(n2w(8*lane)))=memory s(Yb6 nodes i(n2w(8*lane)))).
{ intros i lane I L;pose proof(Fw i lane I L nodes Rn)as W.
rewrite Oth1,Out1,Mu1;[reflexivity| |].
- destruct Place as[[P _]|P];[right|left];lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite W,Yq in Eq by lia;unfold YU in NH;lia. }
assert(Disj:YbaS(cap+1)nodes n1).
{ destruct Place as[[P _]|P].
- apply Yf64;lia.
- apply Ybaa;[lia|pose proof(w2n_lt Yy);lia]. }
clear Place NH.
assert(Fin:forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory last a=memory w3 a).
{ intros a A16 A80;rewrite<-R1,<-R2,<-R3;exact(Yf5V w3 f3 tab n3 cap stride ret E3 End3 a A16 A80). }
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D Eq;apply YdI in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(High:forall off,off<88 ->w2n Yy<=w2n(tab+n2w off)%w)by(intros off O;rewrite Yq by lia;lia).
assert(Read40:eval u2(Ye9 40)=Some(ValWord nodes)).
{ apply(YdB u2 tab 40 nodes Tu2);[rewrite Du2,Dw1;exact D40|].
pose proof(High 40 ltac:(lia)).
unfold Yl;rewrite Mu2;rewrite Oth1 by(apply Off;lia);rewrite Out1 by lia;rewrite Mu1;exact C40. }
assert(Amount:eval u2(YaaM(strlit "nodecap")(panLang.Const(n2w 32)))=Some(ValWord(n2w(32*(cap+1))))).
{ rewrite N.mul_comm;exact(YaaU u2(panLang.Const(n2w 32))cap 32(proj1 Lu2)eq_refl). }
pose proof(Yf65 u2 v2(Var Local(strlit "nodes"))(Ye9 40)_ nodes n1(cap+1)Cu2 Dk2 Read40 Amount ltac:(pose proof(Fits 32(or_intror(or_introl eq_refl)));lia)An An1 Disj ltac:(pose proof(w2n_lt Yy);lia)Cp2)as Copied.
exists n1,n2,n3.
split;[|split;[|split;[|split;[lia|split;[lia|split;[lia|split;[exact Lim3|split;[exact An1|split;[exact An2|split;[exact An3|split]]]]]]]]]].
- pose proof(High 32 ltac:(lia));change(memory last(tab+n2w 32)%w=panSem.Word heap).
rewrite Fin by(apply Off;lia);rewrite Oth3 by(apply Off;lia);rewrite Out3 by lia;rewrite Mu3;rewrite Oth2 by(apply Off;lia);rewrite Out2 by lia;rewrite Mu2;exact Sl1.
- pose proof(High 40 ltac:(lia));change(memory last(tab+n2w 40)%w=panSem.Word n1).
rewrite Fin by(apply Off;lia);rewrite Oth3 by(apply Off;lia);rewrite Out3 by lia;rewrite Mu3;exact Sl2.
- change(memory last(tab+n2w 48)%w=panSem.Word n2);rewrite Fin by(apply Off;lia);exact Sl3.
- unfold Yn;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord n3)).
rewrite<-G1,<-G2,<-G3,(Yf68 w3 f3 ret End3);exact Hp3.
- intros i lane I L;pose proof(Fw i lane I L n1 ltac:(pose proof(w2n_lt Yy);lia))as W.
assert(Ne:forall off,off<88 ->Yb6 n1 i(n2w(8*lane))<>(tab+n2w off)%w)by(intros off O Eq;apply(f_equal w2n)in Eq;rewrite W,Yq in Eq by lia;lia).
change(memory last(Yb6 n1 i(n2w(8*lane)))=memory s(Yb6 nodes i(n2w(8*lane)))).
rewrite Fin by(apply Ne;lia);rewrite Oth3 by(apply Ne;lia);rewrite Out3 by lia;rewrite Mu3;rewrite Oth2 by(apply Ne;lia).
rewrite(Copied i lane ltac:(lia)L),Mu2;exact(Src i lane I L).
Qed.
  Lemma Yf6A(nodes i:word 64)cap k:sourceBase<=w2n nodes ->w2n nodes+(cap+1)*32<=2952790016 ->aligned 3 nodes=true ->w2n i<=cap ->List.In k[0;8;16;24] ->ordinaryDomain(Yb6 nodes i(n2w k)).
Proof.
intros Lo Hi Al Ix K.
assert(Kb:k<32)by(cbn in K;lia).
assert(W:w2n(Yb6 nodes i(n2w k))=w2n nodes+w2n i*32+k).
{ rewrite(YsI nodes i(n2w k)cap);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]|change(dimword 64)with 18446744073709551616;lia|exact Ix|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]]. }
apply Y7L;[rewrite W;lia|rewrite W,YeUx;lia|].
apply aligned_iff;rewrite W;apply aligned_iff in Al;change(w2n nodes mod 8=0)in Al;change((w2n nodes+w2n i*32+k)mod 8=0).
assert(K8:k mod 8=0)by(cbn in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
rewrite N.Div0.add_mod,(N.Div0.add_mod(w2n nodes)),Al,K8,N.add_0_l.
replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity.
Qed.
  Lemma Yf6B {F}(s t:state 64 F)nodes ns bits live tag: (forall j k,live j ->(k=8 \/k=16 \/k=24) ->memory t(Yb6 ns j(n2w k))=memory s(Yb6 nodes j(n2w k))) -> (forall j k,live j ->(k=8 \/k=16 \/k=24) ->memaddrs t(Yb6 ns j(n2w k))) ->Yrr s nodes bits live tag ->Yrr t ns bits live tag.
Proof.
intros Keep Dom O i L;destruct(O i L)as((V&_) &W&E).
split;[split;[unfold YfZ;rewrite Keep by auto;exact V|apply Dom;auto]|split;[exact W|intros Ne]].
destruct(E Ne)as(l&h& (Vl&_) & (Vh&_) &Ll&Lh);exists l,h.
split;[split;[unfold YfZ;rewrite Keep by auto;exact Vl|apply Dom;auto]|split;[split;[unfold YfZ;rewrite Keep by auto;exact Vh|apply Dom;auto]|auto]].
Qed.
Definition Yf6C {F}(t:state 64 F)(tab heap ns os hp:word 64)cap stride:=memory t(tab+n2w 32)%w=panSem.Word heap/\memory t(tab+n2w 40)%w=panSem.Word ns/\memory t(tab+n2w 48)%w=panSem.Word os/\ w2n heap+(2*cap+1)*stride<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n os/\w2n os+(2*cap+1)*8<=w2n hp/\w2n hp<=w2n Yy/\ aligned 3 ns/\aligned 3 os/\aligned 3 hp/\Yn t hp.
Lemma Yf6D {F}(s t:state 64 F)(tab heap nodes:word 64)cap stride:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Yan s tab 80(n2w cap) ->Yan s tab 8(n2w stride) ->Yan s tab 40 nodes ->aligned 3 nodes ->YU tab 88 nodes((cap+1)*32) -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yjl cap stride ->YjV cap stride ->evaluate(Yub,s)=(None,t) ->exists ns os hp,Yf6C t tab heap ns os hp cap stride/\ (forall i lane,w2n i<=cap ->lane<4 ->memory t(Yb6 ns i(n2w(8*lane)))=memory s(Yb6 nodes i(n2w(8*lane)))).
Proof.
intros Code T Hp Lim Hi Rt S80 S8 S40 An NH Place Fit Large E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Yf69 en mid tab heap nodes cap stride ret Code eq_refl Hp Lim Hi Rt S80 S8 S40 An NH Place Fit Large Body)as(ns&os&hp&A&B&C&D&G&H&I&J&K&L&M&Copy).
exists ns,os,hp;exact(conj(conj A(conj B(conj C(conj D(conj G(conj H(conj I(conj J(conj K(conj L M))))))))))Copy).
Qed.
Lemma Yf6E {F}(s t:state 64 F)r:code s=Yi ->evaluate(YabW,s)=(r,t) ->globals t=globals s.
Proof. intros C E;exact(globals_check_sound _ YC2 YabW eq_refl s t _ C E). Qed.
  Theorem Yf6F {F}(s t:state 64 F)(tab heap nodes next:word 64)cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)next cap stride ->Yan s tab 40 nodes ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->aligned 3 nodes ->YU tab 88 nodes((cap+1)*32) -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Ydd t tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\memaddrs t=memaddrs s/\ (forall off,List.In off[0;24;56] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\ exists ns os hp,Yf6C t tab heap ns os hp cap stride/\ (forall i lane,w2n i<=cap ->lane<4 ->memory t(Yb6 ns i(n2w(8*lane)))=memory s(Yb6 nodes i(n2w(8*lane)))).
Proof.
intros Code T Head S40 Hp Lim Hi Rt Small Grow An NH Place Fit Large Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dall.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(YdB _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YHJ=Some(ValWord(n2w 0)))by(unfold one;cbn[YHJ eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaYy _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye9 64)=Some n)in Read;rewrite(YdB _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdO _ _ _ _ _(fun a b r R=>QcL.YiM(If YzQ Yub panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(Test:eval two YzQ=Some(ValWord(n2w 1))).
{ unfold YzQ;cbn[eval];rewrite(YdB two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
change(evaluate(Yub,two)=(None,u))in Guard.
destruct(Yf5d two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head(proj1 S40)Fit Large Guard)as(Tu&Hu&_&Frame).
destruct(Yf6D two u tab heap nodes cap stride Code T2 Hp Lim Hi Rt(conj Dc C)(conj Ds S)S40 An NH Place Fit Large Guard)as(ns&os&hp&Arr&Copy).
destruct(Yac9 u finish tab next(2*cap)stride ret Tu Hu End)as(Ret&Hf).
pose proof(YbkO u finish tab next ret Tu(Hu 64 _(or_intror(or_introl eq_refl)))End)as Fin.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)Code).
pose proof(Yf6E u finish _ Cu End)as Gf.
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D Eq;apply YdI in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
pose proof Arr as(A32&A40&A48&B1&B2&B3&B4&Al1&Al2&Al3&Hpu).
change(ret=ValWord next/\Ydd finish tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\memaddrs finish=memaddrs s/\ (forall off,List.In off[0;24;56] ->memory finish(tab+n2w off)%w=memory s(tab+n2w off)%w) /\ exists ns os hp,Yf6C finish tab heap ns os hp cap stride/\ (forall i lane,w2n i<=cap ->lane<4 ->memory finish(Yb6 ns i(n2w(8*lane)))=memory s(Yb6 nodes i(n2w(8*lane))))).
split;[exact Ret|split;[exact Hf|split;[exact Dall|split]]].
- intros off In;rewrite Fin by(apply Off;cbn in In;lia).
change(memory u(tab+n2w off)%w=memory two(tab+n2w off)%w);apply Frame;[rewrite Yq by(cbn in In;lia);lia|].
intros o O;apply Off;unfold YIr in O;cbn in In;lia.
- exists ns,os,hp;split.
+refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _)))))))))).
*rewrite Fin by(apply Off;lia);exact A32.
*rewrite Fin by(apply Off;lia);exact A40.
*rewrite Fin by(apply Off;lia);exact A48.
*unfold Yn;rewrite Gf;exact Hpu.
+intros i lane I L;rewrite Fin;[exact(Copy i lane I L)|].
intro Eq;apply(f_equal w2n)in Eq.
rewrite(YsI ns i(n2w(8*lane))(2*cap))in Eq;[|pose proof(w2n_lt Yy);lia|lia|rewrite w2n_n2w,N.mod_small;[lia|change(8*lane<18446744073709551616);lia]].
rewrite Yq in Eq by lia;rewrite w2n_n2w,N.mod_small in Eq by(change(8*lane<18446744073709551616);lia);pose proof(w2n_lt Yy);lia.
Qed.
  Theorem Yf6G {F}(s t:state 64 F)(tab heap nodes next bit:word 64)cap stride ret bits live tag:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydd s tab(n2w 0)next cap stride ->Yan s tab 40 nodes ->Yn s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<w2n next ->w2n next<=2*cap ->2*cap<dimword 64 ->aligned 3 nodes ->YU tab 88 nodes((cap+1)*32) -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yjl cap stride ->YjV cap stride -> (forall i,live i ->w2n i<=cap) ->Yrr s nodes bits live tag ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Ydd t tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\memaddrs t=memaddrs s/\ (forall off,List.In off[0;24;56] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\ exists ns os hp,Yf6C t tab heap ns os hp cap stride/\Yrr t ns bits live tag/\ YkV t ns next 24 bit/\(forall k,List.In k[0;8;16;24] ->memaddrs t(Yb6 ns next(n2w k))).
Proof.
intros M T Bit Head S40 Hp Base Lim Hi Rt Grow Bn Small An NH Place Fit Large Bound O Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5y,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Yf6F entry z tab heap nodes next cap stride id(proj1 M)eq_refl Head S40 Hp Lim Hi Rt ltac:(lia)Grow An NH Place Fit Large Node)as(-> &Hz&Dz&Kz&ns&os&hp&Arr&Copy).
pose proof Arr as(A32&A40&A48&B1&B2&B3&B4&Al1&Al2&Al3&Hpz).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Nsp:Yan pre tab 40 ns).
{ split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact(proj1 S40)|exact A40]. }
destruct(YbcK pre fin tab ns next bit ret Tp(YaS _ _ _)Bp Nsp Tail)as(Id&Doms&Writes).
pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Dfin.
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Out:forall c,w2n Yy<=w2n c ->~YY0 ns next c).
{ intros c High(k&In&E);subst c;rewrite(YsI ns next(n2w k)(2*cap)Rn Bn)in High; [rewrite w2n_n2w,N.mod_small in High;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]|rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]]. }
assert(Hfield:forall off,off<88 ->w2n Yy<=w2n(tab+n2w off)%w)by(intros off Oo;rewrite Yq by lia;lia).
assert(Dall:memaddrs fin=memaddrs s)by(rewrite Dfin;exact Dz).
change(ret=ValWord next/\Ydd fin tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\memaddrs fin=memaddrs s/\ (forall off,List.In off[0;24;56] ->memory fin(tab+n2w off)%w=memory s(tab+n2w off)%w) /\ exists ns os hp,Yf6C fin tab heap ns os hp cap stride/\Yrr fin ns bits live tag/\ YkV fin ns next 24 bit/\(forall k,List.In k[0;8;16;24] ->memaddrs fin(Yb6 ns next(n2w k)))).
assert(HK:forall off,off<88 ->memory fin(tab+n2w off)%w=memory z(tab+n2w off)%w)by(intros off Oo;rewrite Writes,YXg by exact(Out _(Hfield off Oo));reflexivity).
split;[exact Id|split;[|split;[exact Dall|split]]].
- apply(header_transfer z fin);[exact Dfin|intros off In;apply HK;cbn in In;lia|exact Hz].
- intros off In;rewrite HK by(cbn in In;lia);exact(Kz off In).
- assert(Cp:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Node)(proj1 M)).
pose proof(globals_check_sound _ YC2 Y5y eq_refl pre fin _ Cp Tail)as Gfin.
exists ns,os,hp;split;[|split;[|split]].
+refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _)))))))))); [rewrite HK by lia;exact A32|rewrite HK by lia;exact A40|rewrite HK by lia;exact A48|unfold Yn;rewrite Gfin;exact Hpz].
+apply(Yf6B s fin nodes ns bits live tag);[|intros j k Lj K|exact O].
*intros j k Lj K.
assert(Bj:w2n j<=cap)by exact(Bound j Lj).
assert(Nj:~YY0 ns next(Yb6 ns j(n2w k))).
{ intros(o&In&E);destruct(Yf5l ns j next(2*cap)k o Rn ltac:(lia)Bn ltac:(lia)ltac:(cbn in In;lia)E)as(Ej&_);subst j;lia. }
rewrite Writes,YXg by exact Nj.
change(memory z(Yb6 ns j(n2w k))=memory s(Yb6 nodes j(n2w k))).
destruct K as[->|[->| ->]];[exact(Copy j 1 Bj ltac:(lia))|exact(Copy j 2 Bj ltac:(lia))|exact(Copy j 3 Bj ltac:(lia))].
*rewrite Dall,(proj2 M);apply(Yf6A ns j(2*cap)k);[lia|rewrite<-YGa;lia|exact Al1|pose proof(Bound j Lj);lia|destruct K as[->|[->| ->]];cbn;auto].
+split;[unfold YfZ;rewrite Writes;unfold initialized_word,YbWd|rewrite Dfin;exact(Doms 24 ltac:(cbn;auto 5))].
destruct(decide(_=Yb6 ns next(n2w 24)))as[_|Ne];[reflexivity|contradiction].
+intros k In;rewrite Dfin;exact(Doms k In).
Qed.
  Theorem Yf6H {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit root heap:word 64)size stride cap value ret live tag:Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) ->w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->Yn s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->aligned 3 nodes -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yjl cap stride ->YjV cap stride -> (forall i,live i ->0<w2n i<w2n next) ->Yrr s nodes(n2w size*n2w 8)%w live tag ->live n ->(p=n2w 0 \/live p) ->w2n bit<w2n(n2w size*n2w 8:word 64) ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->exists ns os hp,Yf6C t tab heap ns os hp cap stride/\ Yrr t ns(n2w size*n2w 8)%w(Ylh live(next+n2w 1)%w next)(YmI tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\ Ydd t tab(n2w 0)(next+n2w 1+n2w 1)%w(2*cap)stride/\Yn7 t tab heap ns os(pos+n2w 1)%w size stride(2*cap) /\ (Yan t tab 56 root \/Yan t tab 56(next+n2w 1)%w) /\memaddrs t=memaddrs s.
Proof.
intros Lay Head KN Nx Cap1 Ps Small Hp Base Lim Hi An Place Fit Large Live O Ln Lp Bb Root M T Bit V N P Run.
pose proof Lay as(Dist&KH&_&Width&_&Rk&_&_&_&Ns&_).
pose proof Dist as(Rt&Rn&Ro&NH&OH&NO).
assert(Sep:Yw4 tab nodes cap)by(unfold Yw4;unfold YU in NH;lia).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply YdI in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Bits:w2n bit<=w2n(n2w size*n2w 8:word 64))by lia.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
assert(LiveB:forall i,live i ->w2n i<=cap/\i<>next)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
pose proof(Yf5p entry z tab next size stride keys nodes ord pos cap value id _ live tag M eq_refl eq_refl Head B Ps Lay KN LiveB O Call)as Lz.
destruct(YeUr entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(V24&_& -> &Gz&Next&Layout).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dz.
destruct(YeUk tab nodes ord cap next pos Dist B ltac:(lia))as(Hd&Ho&_).
assert(R56:Yan z tab 56 root).
{ split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dz;exact(proj1 Root)|].
unfold Yl;rewrite(Yf4i entry z tab next size stride keys nodes ord pos cap value(ValWord next)M eq_refl eq_refl Head B Ps Lay Call);[exact(proj2 Root)| | | | |].
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
rewrite Yq by lia;unfold YU in KH;destruct KH as[KH|KH];[left;lia|right;nia].
- intros(off&In&Eq);refine(Hd 56(n2w off)ltac:(lia)_ Eq);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(off<18446744073709551616);cbn in In;lia].
- exact(Ho 56 ltac:(lia)).
- exact(Off 56 24 ltac:(lia)ltac:(lia)ltac:(lia)).
- exact(Off 56 64 ltac:(lia)ltac:(lia)ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs2&pc2&ls2&sh2&id2&z2&fin2&Args2&Look2&Call2&Tail2& ->).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")bit)by(apply Yat;[discriminate|exact Bit]).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tp,Dp in Args2;injection Args2 as<-.
assert(Fn2:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
assert(Cp:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
unfold lookup_code in Look2;rewrite Cp,Fn2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(entry2:=st)in*end.
pose proof Layout as(_&_&_&_&_&_&L0z&L8z&L32z&Nsz&L24z&L48z).
assert(M2:mapped entry2)by exact(YI _ entry _ _ Call M).
assert(Hp2:Yn entry2 heap)by(unfold Yn;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp).
assert(Bd:forall i,live i ->w2n i<=cap)by(intros i L;destruct(Live i L);lia).
assert(Gr:cap<w2n(next+n2w 1)%w)by lia.
destruct(Yf6G entry2 z2 tab heap nodes(next+n2w 1)%w bit cap stride id2(n2w size*n2w 8)%w live tag M2 eq_refl eq_refl Next Nsz Hp2 Base Lim Hi Rt Gr ltac:(lia)Small An NH Place Fit Large Bd Lz Call2)as(-> &Hz2&Dz2&Kz2&ns&os&hp&Arr&Lns&Vni&Dni).
assert(Lone:Yrr z nodes(n2w size*n2w 8)%w(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)).
{ intros i ->;split;[exact V24|split;[lia|intros Ne;contradiction]]. }
destruct(Yf6G entry2 z2 tab heap nodes(next+n2w 1)%w bit cap stride(ValWord(next+n2w 1)%w)(n2w size*n2w 8)%w(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)M2 eq_refl eq_refl Next Nsz Hp2 Base Lim Hi Rt Gr ltac:(lia)Small An NH Place Fit Large ltac:(intros i ->;lia)Lone Call2)as(_&_&_&_&ns' &os' &hp' &Arr' &Lnl&_&_).
assert(Ens:ns'=ns)by(pose proof(proj1(proj2 Arr))as X;pose proof(proj1(proj2 Arr'))as Y;rewrite X in Y;injection Y as ->;reflexivity).
subst ns'.
assert(Vnl:YkV z2 ns next 24(n2w size*n2w 8)%w)by exact(proj1(Lnl next eq_refl)).
pose proof Arr as(A32&A40&A48&B1&B2&B3&B4&Al1&Al2&Al3&Hpz).
pose proof(proj1(evaluate_invariants _ _ _ _ Call2))as Dz2'.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in*end.
assert(Tp2:Ya pre2(strlit "t")tab)by(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ns3:Yan pre2 tab 40 ns).
{ split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2;change(memaddrs entry2(tab+n2w 40)%w);exact(proj1 Nsz)|exact A40]. }
assert(Sep2:Yw4 tab ns(2*cap))by(unfold Yw4;pose proof(w2n_lt Yy);lia).
assert(Bn:w2n n<=cap)by(destruct(Live n Ln);lia).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|destruct(Live p L);lia]).
assert(NiNl:(next+n2w 1)%w<>next)by(intro E;apply(f_equal w2n)in E;lia).
assert(NiN:(next+n2w 1)%w<>n)by(intro E;destruct(Live n Ln);apply(f_equal w2n)in E;lia).
assert(NlN:next<>n)by(intro E;destruct(Live n Ln);subst;lia).
assert(NiP:(next+n2w 1)%w<>p)by(intro E;destruct Lp as[->|L];apply(f_equal w2n)in E;[change(w2n(n2w 0:word 64))with 0 in E;lia|destruct(Live p L);lia]).
assert(FNi:~live(next+n2w 1)%w)by(intro L;destruct(Live _ L);lia).
assert(FNl:~live next)by(intro L;destruct(Live _ L);lia).
assert(LzP:Yrr pre2 ns(n2w size*n2w 8)%w live tag)by exact Lns.
assert(VniP:YkV pre2 ns(next+n2w 1)%w 24 bit)by exact Vni.
assert(VnlP:YkV pre2 ns next 24(n2w size*n2w 8)%w)by exact Vnl.
pose proof(Yf5n pre2 fin2 tab ns(2*cap)(next+n2w 1)%w next n p bit(n2w size*n2w 8)%w live tag ret Sep2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)NiNl NiN NlN NiP FNi FNl Ln(fun i L=>ltac:(pose proof(Bd i L);lia))ltac:(intro E;rewrite E in Bb;lia)Bits LzP VniP VnlP(Dni 8 ltac:(cbn;auto))(Dni 16 ltac:(cbn;auto))Tp2(YdB _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaS _ _ _)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as Lfin.
destruct(Yf5r pre2 fin2 tab ns(2*cap)(next+n2w 1)%w next n p ret Sep2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Tp2(YdB _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaS _ _ _)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as(Dfin&Hkeep&R56').
assert(Cz2:code pre2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call2)Cp).
pose proof(globals_check_sound _ YC2 Yvo eq_refl pre2 fin2 _ Cz2 Tail2)as Gfin.
assert(Dall:memaddrs fin2=memaddrs s)by(rewrite Dfin;change(memaddrs z2=memaddrs s);rewrite Dz2;exact Dz).
assert(Dz2s:memaddrs z2=memaddrs z)by(rewrite Dz2;reflexivity).
assert(HK:forall off,off<88 ->off<>56 ->memory fin2(tab+n2w off)%w=memory z2(tab+n2w off)%w)by(intros off O1 O2;exact(Hkeep off O1 O2)).
change(exists ns0 os0 hp0,Yf6C fin2 tab heap ns0 os0 hp0 cap stride/\ Yrr fin2 ns0(n2w size*n2w 8)%w(Ylh live(next+n2w 1)%w next)(YmI tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\ Ydd fin2 tab(n2w 0)(next+n2w 1+n2w 1)%w(2*cap)stride/\Yn7 fin2 tab heap ns0 os0(pos+n2w 1)%w size stride(2*cap) /\ (Yan fin2 tab 56 root \/Yan fin2 tab 56(next+n2w 1)%w) /\memaddrs fin2=memaddrs s).
exists ns,os,hp;split;[|split;[exact Lfin|split;[|split;[|split;[|exact Dall]]]]].
- refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _)))))))))); [rewrite HK by lia;exact A32|rewrite HK by lia;exact A40|rewrite HK by lia;exact A48|unfold Yn;rewrite Gfin;exact Hpz].
- apply(header_transfer z2 fin2);[exact Dfin|intros off In;apply HK;cbn in In;lia|exact Hz2].
- pose proof Lay as(_&_&Pos0&Wd&Sz&_).
assert(Slot:forall off w,off<88 ->off<>56 ->Yan z2 tab off w ->Yan fin2 tab off w).
{ intros off w O1 O2(Dm&Vm);split;[rewrite Dfin;exact Dm|unfold Yl;rewrite HK by lia;exact Vm]. }
assert(SlotZ:forall off w,List.In off[0;24] ->Yan z tab off w ->Yan z2 tab off w).
{ intros off w In(Dm&Vm);split;[rewrite Dz2s;exact Dm|unfold Yl;change(memory z2(tab+n2w off)%w=panSem.Word w);rewrite(Kz2 off ltac:(cbn in In|-*;tauto));exact Vm]. }
refine(conj _(conj _(conj Pos0(conj Wd(conj Sz(conj _(conj _(conj _(conj _(conj _(conj _ _))))))))))).
+unfold YeUj,YU;pose proof(w2n_lt Yy);lia.
+unfold YU;lia.
+pose proof(w2n_lt Yy);lia.
+apply Slot;[lia|lia|exact(SlotZ 0 _ ltac:(cbn;auto)L0z)].
+apply Slot;[lia|lia|exact(Hz2 8 _(or_intror(or_intror(or_intror eq_refl))))].
+apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 32)%w);rewrite Dz2s;exact(proj1 L32z)|exact A32]].
+apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2s;exact(proj1 Nsz)|exact A40]].
+apply Slot;[lia|lia|exact(SlotZ 24 _ ltac:(cbn;auto)L24z)].
+apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 48)%w);rewrite Dz2s;exact(proj1 L48z)|exact A48]].
- assert(R56z2:Yan z2 tab 56 root).
{ split;[change(memaddrs z2(tab+n2w 56)%w);rewrite Dz2s;exact(proj1 R56)|unfold Yl;change(memory z2(tab+n2w 56)%w=panSem.Word root);rewrite(Kz2 56 ltac:(cbn;tauto));exact(proj2 R56)]. }
destruct R56' as[E|E];[left|right];(split;[change(memaddrs fin2(tab+n2w 56)%w);rewrite Dfin;exact(proj1 R56z2)|unfold Yl]).
+change(memory fin2(tab+n2w 56)%w=panSem.Word root);rewrite E;exact(proj2 R56z2).
+change(memory fin2(tab+n2w 56)%w=panSem.Word(next+n2w 1)%w);exact E.
Qed.
Lemma Yf6I {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap:word 64)live tag size stride cap value ret:Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(Yb6 nodes i(n2w k))) ->w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->Yn s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->aligned 3 nodes -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yjl cap stride ->YjV cap stride -> (forall i,live i ->0<w2n i<w2n next) ->Yrr s nodes(n2w size*n2w 8)%w live tag ->live root ->Yan s tab 56 root ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Yps=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\ (Yf5v t tab keys nodes ord pos next root size stride cap live tag \/exists bit root' ns os hp,w2n bit<size*8/\(root'=root \/root'=(next+n2w 1)%w) /\Yf6C t tab heap ns os hp cap stride/\ Yf5v t tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride(2*cap) (Ylh live(next+n2w 1)%w next)(YmI tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Hp Base Lim Hi An Place Fit Large Live O Lr Rs Ll Tl M T K A Len Width L V Run.
pose proof Lay as(Dist&_&_&_&_&_&_&_&_&Ns&_).
pose proof Dist as(Rt&Rn&_&NH&_).
assert(Sep:Yw4 tab nodes cap)by(unfold Yw4;unfold YU in NH;lia).
assert(Bound:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
destruct(YbcC s t ka b size ret M K A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&Dsm&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Yf5u pre fin tab nodes leaf cap value ret _ live tag Sep Bound Ll Tl(YdB _ _ _ _ Tp(proj1 Ns)(proj2 Ns))ltac:(apply Yat;[discriminate|exact L])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)O Up)as(Lf&Df&Hf).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yj t)=memaddrs s);rewrite Frame;exact Df).
split;[exact Dt|left].
change(Yf5v(Yj t)tab keys nodes ord pos next root size stride cap live tag);rewrite Frame.
split;[exact Lf|split;[|split]].
+apply(header_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Head].
+apply(Yf5s pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Lay].
+split;[change(memaddrs fin(tab+n2w 56)%w);rewrite Df;exact(proj1 Rs)|unfold Yl;change(memory fin(tab+n2w 56)%w=panSem.Word root);rewrite Hf by lia;exact(proj2 Rs)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(Yf5K pre fin YjD nodes root(n2w size*n2w 8)%w live tag d ret O Lr ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Bits;lia) (YdB _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(YdB _ _ _ _ Tp(proj1 Rs)(proj2 Rs))New)as(u&fin2& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Hpu:Yn u heap)by(unfold Yn;change(FLOOKUP(globals(Yj u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
destruct(Yf6H u fin2 tab keys nodes ord pos next i p d root heap size stride cap value ret live tag ltac:(change(Yn7(Yj u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)ltac:(change(Ydd(Yj u)tab(n2w 0)next cap stride);rewrite Fr;exact Head)KN Nx Cap1 Ps Small Hpu Base Lim Hi An Place Fit Large Live ltac:(change(Yrr(Yj u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)Li Lp ltac:(rewrite Bits;lia)ltac:(change(Yan(Yj u)tab 56 root);rewrite Fr;exact Rs)Mu Tu Du Vu I P Tail)as(ns&os&hp&Arr&Lf&Hf&Yf&Rf&Df).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yj t)=memaddrs s);rewrite Frame,<-End;change(memaddrs fin2=memaddrs s);rewrite Df;change(memaddrs(Yj u)=memaddrs(Yj s));rewrite Fr;reflexivity).
split;[exact Dt|right].
assert(ArrT:Yf6C t tab heap ns os hp cap stride)by(change(Yf6C(Yj t)tab heap ns os hp cap stride);rewrite Frame,<-End;exact Arr).
destruct Rf as[Rf|Rf];[exists d,root,ns,os,hp|exists d,(next+n2w 1)%w,ns,os,hp];(split;[exact Dsm|split;[auto|split;[exact ArrT|]]]).
+change(Yf5v(Yj t)tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root size stride(2*cap) (Ylh live(next+n2w 1)%w next)(YmI tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;exact(conj Lf(conj Hf(conj Yf Rf))).
+change(Yf5v(Yj t)tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w(next+n2w 1)%w size stride(2*cap) (Ylh live(next+n2w 1)%w next)(YmI tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;exact(conj Lf(conj Hf(conj Yf Rf))).
Qed.
Theorem Yf6J {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap:word 64)live tag size stride cap value ret:Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(Yb6 nodes i(n2w k))) ->w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->Yn s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->aligned 3 nodes -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yjl cap stride ->YjV cap stride -> (forall i,live i ->0<w2n i<w2n next) ->Yrr s nodes(n2w size*n2w 8)%w live tag ->live root ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\ (Yf5v t tab keys nodes ord pos next root size stride cap live tag \/exists bit root' ns os hp,w2n bit<size*8/\(root'=root \/root'=(next+n2w 1)%w) /\Yf6C t tab heap ns os hp cap stride/\ Yf5v t tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride(2*cap) (Ylh live(next+n2w 1)%w next)(YmI tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Width Hp Base Lim Hi An Place Fit Large Live O Lr Rs M T K V Run.
assert(B:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i Li E;destruct(Live i Li);subst;change(w2n(n2w 0:word 64))with 0 in*;lia).
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf5I entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Lr Call)as(leaf& -> &Valid&Tag).
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body YmZ eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yq4,st0)=(Some(panSem.Return ret),last))in End.
assert(Adr:eval st0 Yps=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yj st0));rewrite F0;exact M).
assert(Tg:tag leaf=(n2w size*n2w 8)%w)by(destruct Tag as[E|E];[exfalso;exact(NZ leaf Valid E)|exact E]).
assert(Ds0:memaddrs st0=memaddrs s)by(change(memaddrs(Yj st0)=memaddrs(Yj s));rewrite F0;reflexivity).
assert(Hp0:Yn st0 heap)by(unfold Yn;change(FLOOKUP(globals(Yj st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
destruct(Yf6I st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap live tag size stride cap value ret ltac:(change(Yn7(Yj st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydd(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)KN ltac:(intros j k Bj In;rewrite Ds0;exact(Mapped j k Bj In))Nx Cap1 Ps Small Bsz Hp0 Base Lim Hi An Place Fit Large Live ltac:(change(Yrr(Yj st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Lr ltac:(change(Yan(Yj st0)tab 56 root);rewrite F0;exact Rs)Valid Tg Mst ltac:(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl)ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K)Adr ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)Width Lf ltac:(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V)End)as(Dl&Post).
split;[change(memaddrs last=memaddrs s);rewrite Dl;exact Ds0|exact Post].
Qed.
End Q99.
Module QE1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ Qfg QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qad Qd1 QpR QbAM Qbe QU Qap QaL Qau QZ QD6 Qa7 Qaa QN QT QnC QQ Qfg.
Import Parameters SourceSemantics.
Import QaZ.
Import QRn QQ Qab.
Import Q99 Q4b Qo8 QaS QbAB Qdr QD6 QbAM QmI QVb Qac QDa QP5.
Import SourceAllocation.
  Definition Yf6K(cap:N):Prop:=exists k,cap=4*2^k.
Lemma Yf6L cap:Yf6K cap ->N.Even cap.
Proof. intros(k& ->);exists(2*2^k);lia. Qed.
Coercion Yf6L:Yf6K>->N.Even.
Lemma Yf6M cap:Yf6K cap ->Yf6K(2*cap).
Proof. intros(k& ->);exists(k+1);rewrite N.pow_add_r;change(2^1)with 2;lia. Qed.
Lemma Yf6N:Yf6K 4.
Proof. exists 0;reflexivity. Qed.
  Definition YnX {F}(s:state 64 F)(tab okeys onodes oord:word 64)ocap size stride:=exists keys nodes ord pos next root tag cap,Yf5v s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag/\ YU keys((cap+1)*stride)nodes((cap+1)*32) /\ (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(Yb6 nodes i(n2w k))) /\ ((w2n next=1/\root=n2w 0/\w2n pos=0) \/(0<w2n root<w2n next/\w2n next=2*w2n pos)) /\ w2n next<=cap/\Yf6K cap/\2<=cap/\cap<134217728/\stride<1048576/\size*8<dimword 64/\(size=20 \/size=52) /\ aligned 3 nodes/\w2n Yy<=w2n tab/\YaJ sourceBase(globals s) /\ ((keys=okeys/\nodes=onodes/\ord=oord/\cap=ocap/\w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/ (sourceBase<=w2n keys/\w2n keys+(cap+1)*stride<=w2n nodes/\w2n nodes+(cap+1)*32<=w2n ord/\YaJ(w2n ord+(cap+1)*8)(globals s))).
Lemma Yf6O cap stride:cap<134217728 ->stride<1048576 ->Yjl cap stride/\YjV cap stride.
Proof.
intros C S;split;intros w[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia.
Qed.
Lemma Yf6P(live:word 64->Prop)(next:word 64)i:0<w2n next ->w2n next+2<dimword 64 ->(forall j,live j<->0<w2n j<w2n next) ->Ylh live(next+n2w 1)%w next i<->0<w2n i<w2n next+2.
Proof.
intros Z B L;unfold Ylh;rewrite L.
assert(N1:w2n(next+n2w 1)%w=w2n next+1)by(apply Yf62 with(n:=dimword 64);lia).
split;[intros[H|[->| ->]];lia|intros H].
destruct(N.lt_ge_cases(w2n i)(w2n next))as[Lt|Ge];[left;lia|right].
destruct(N.eq_dec(w2n i)(w2n next))as[E|Ne];[right;exact(word_eq_w2n _ _ E)|left;apply word_eq_w2n;lia].
Qed.
  Theorem Yf6Q {F}(s t:state 64 F)(tab okeys onodes oord b:word 64)ocap size stride value ret:YnX s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YnX t tab okeys onodes oord ocap size stride/\memaddrs t=memaddrs s.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run.
destruct(Yf6O cap stride Cb Sb)as(Fit&Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Run':=Run).
pose proof(Y4D s t(Yh guestFn_htab_set)_ sourceBase ltac:(vm_compute;reflexivity)M Floor Run(or_intror(ex_intro _ _ eq_refl)))as Floor'.
assert(PlaceT:(keys=okeys/\nodes=onodes/\ord=oord/\cap=ocap/\w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/ (sourceBase<=w2n keys/\w2n keys+(cap+1)*stride<=w2n nodes/\w2n nodes+(cap+1)*32<=w2n ord/\YaJ(w2n ord+(cap+1)*8)(globals t))).
{ destruct Place as[Orig|(Sk&KE&NO&Ford)];[left;exact Orig|right;split;[exact Sk|split;[exact KE|split;[exact NO|]]]].
exact(Y4D s t(Yh guestFn_htab_set)_ _ ltac:(vm_compute;reflexivity)M Ford Run(or_intror(ex_intro _ _ eq_refl))). }
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(Yf63 s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)as(Dt& (pos' &next' &root' &tag' &Post' &KN' &Mapped' &Shape' &Nc' &Ev' &_&_&_)).
split;[|exact Dt].
exists keys,nodes,ord,pos',next',root',tag',cap.
repeat(split;[eassumption|]);exact PlaceT.
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1&_&_)|(Rr&Np)];[lia|].
destruct Post as(O&Head&Lay&Rs).
destruct Floor as(hp&Hpg&Lo&Up).
assert(PlaceX:(w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_&_&_&_&P1&P2)|(_&_&NO& (hp2&Hpg2&L2&_))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as<-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf6J s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Same|(bit&root' &ns&os&hp' &Bb&Rr' &Arr&Post')]);split;try exact Dt.
+exists keys,nodes,ord,pos,next,root,tag,cap.
split;[exact Same|split;[exact KN|split;[intros i k Bi In;rewrite Dt;exact(Mapped i k Bi In)|split;[right;exact(conj Rr Np)|]]]].
repeat(split;[eassumption|]);exact PlaceT.
+pose proof Arr as(A32&A40&A48&B1&B2&B3&B4&Al1&Al2&Al3&Hpz).
assert(Lim:w2n Yy=2952790016)by exact YGa.
assert(N2:w2n(next+n2w 1+n2w 1)%w=w2n next+2)by(rewrite Yf62 with(n:=dimword 64);try rewrite Yf62 with(n:=dimword 64);lia).
assert(Px:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yf62 with(n:=dimword 64);lia).
exists hp,ns,os,(pos+n2w 1)%w,(next+n2w 1+n2w 1)%w,root',(YmI tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w),(2*cap).
destruct Post' as(O' &H' &L' &R').
split;[split;[|exact(conj H'(conj L' R'))]|].
{ apply(Yf60 t ns _(Ylh(fun i=>0<w2n i<w2n next)(next+n2w 1)%w next)_(YmI tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w));[|reflexivity|exact O'].
intros i;rewrite N2;symmetry;apply Yf6P;[lia|lia|reflexivity]. }
split;[unfold YU;lia|].
split;[intros i k Bi In;rewrite(proj2 Mt);apply(Yf6A ns i(2*cap)k);[lia|lia|exact Al1|exact Bi|exact In]|].
split;[right;split;[destruct Rr' as[-> | ->];[lia|rewrite Yf62 with(n:=dimword 64);lia]|lia]|].
split;[lia|split;[exact(Yf6M cap Ev)|split;[lia|split;[lia|split;[exact Sb|split;[exact Bsz|split;[exact Width|split;[exact Al1|split;[exact Hi|split;[exact Floor'|]]]]]]]]]].
right;split;[lia|split;[lia|split;[lia|exists hp';split;[exact Hpz|lia]]]].
Qed.
  Theorem Yf6R {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:YnX s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->w2n Yy<=w2n a ->YGl a tab okeys onodes oord stride ocap ->memory t a=memory s a.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run High Apart.
destruct(Yf6O cap stride Cb Sb)as(Fit&Large).
destruct Post as(O&Head&Lay&Rs).
pose proof Lay as(Dist&KH&Pos0&Wd&Sz&Rk&_).
pose proof Dist as(Rt&Rn&Ro&_).
assert(Room:Yf4s tab keys nodes ord stride cap)by(unfold Yf4s;lia).
destruct Floor as(hp&Hpg&Lo&Up).
assert(Ap:YGl a tab keys nodes ord stride cap).
{ destruct Place as[(-> & -> & -> & -> &_)|(_&KE&NO& (hp2&Hpg2&L2&U2))];[exact Apart|].
rewrite Hpg in Hpg2;injection Hpg2 as<-.
destruct Apart as(St&_);unfold YGl,Yuk;split;[exact St|lia]. }
destruct Shape as[(N1& -> &P0)|(Rr&Np)].
- assert(Empty:YeB s tab)by exact(proj2 Rs).
pose proof(Yf4l s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia)ltac:(lia)Lay Run)as W.
apply W;destruct Ap as(St&Sk&Sn&So);destruct Room as(R1&R2&R3&R4).
intros[Key|[Int|[Ord|(i&In&E)]]].
+unfold Yuk in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+exact(Yf4v a nodes next cap ltac:(lia)R3 Sn Int).
+exact(Yf4w a ord pos cap ltac:(lia)R4 So Ord).
+cbn in In;subst a;apply(Yf4t _ tab i ltac:(lia)R1 St);reflexivity.
- apply(Yf5k s t tab keys nodes ord pos next root b hp a(fun i=>0<w2n i<w2n next)tag size stride cap value ret Room Ap Lay Head Nc ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Bsz Width Hpg Up Hi Fit Large High O Rr ltac:(intros i L;cbv beta in L;lia)ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia)Rs M T K V Run).
Qed.
Definition Yf6S {F}(start:state 64 F)tab okeys onodes oord ocap size stride(u:state 64 F):=YnX u tab okeys onodes oord ocap size stride/\memaddrs u=memaddrs start/\ forall a,w2n Yy<=w2n a ->YGl a tab okeys onodes oord stride ocap ->memory u a=memory start a.
  Theorem Yf6T {F}(start t:state 64 F)(tab okeys onodes oord:word 64)ocap size stride rv:mapped start ->Ya start(strlit "dst")tab ->YnX start tab okeys onodes oord ocap size stride ->evaluate(Yh guestFn_htab_union_into,start)=(Some(panSem.Return rv),t) ->Yf6S start tab okeys onodes oord ocap size stride t.
Proof.
intros M Dst Ready Run.
change(Yf6S start tab okeys onodes oord ocap size stride(Yj t)).
refine(YblH start(Yf6S start tab okeys onodes oord ocap size stride)(proj1 M)_ t rv Run _).
- intros entry finish v At Set_(R&D&Keep).
destruct(YblN start entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_&_).
assert(Me:mapped entry)by exact(path_mapped _ _ _ _ M At).
assert(Re:YnX entry tab okeys onodes oord ocap size stride)by exact R.
destruct(Yf6Q entry finish tab okeys onodes oord key ocap size stride(Word val)v Re Me T K V Set_)as(R' &D').
split;[exact R'|split;[change(memaddrs finish=memaddrs start);rewrite D';exact D|]].
intros a High Ap;change(memory finish a=memory start a).
rewrite(Yf6R entry finish tab okeys onodes oord key a ocap size stride(Word val)v Re Me T K V Set_ High Ap);exact(Keep a High Ap).
- split;[exact Ready|split;[reflexivity|intros;reflexivity]].
Qed.
Lemma Yf6U(base:word 64)off:aligned 3 base=true ->off mod 8=0 ->scratchStart<=w2n base ->w2n base+off+8<=scratchEnd ->scratchEnd<=dimword 64 ->ordinaryDomain(base+n2w off)%w.
Proof.
intros Al O Lo Hi D.
apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
assert(W:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;lia).
apply scratch_in_ordinaryDomain;rewrite W;[rewrite N.Div0.add_mod,Al,O;reflexivity|lia].
Qed.
  Theorem Yf6V {F}(s:state 64 F)(tab keys nodes ord parent:word 64):mapped s ->YsR tab keys nodes ord parent 24 4 -> (forall i w,List.In(i,w)(Y7r keys nodes ord) ->Yl s tab i=panSem.Word w) ->aligned 3 tab=true ->aligned 3 nodes=true ->w2n parent<=scratchEnd ->YaJ sourceBase(globals s) ->YnX s tab keys nodes ord 4 20 24.
Proof.
intros M Ord H At An Pe Floor.
pose proof Ord as(Lo&ON&NK&KT&TP).
destruct(Yf4m tab keys nodes ord parent 24 4 Ord)as(Dist&KH).
assert(SE:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(SS:w2n Yy=scratchStart)by(rewrite YGa,YeUx;reflexivity).
assert(HD:forall off,off<88 ->off mod 8=0 ->memaddrs s(tab+n2w off)%w).
{ intros off O8 Om;rewrite(proj2 M);apply Yf6U;[exact At|exact Om|lia|lia|exact SE]. }
assert(Slot:forall off w,off<88 ->off mod 8=0 ->List.In(off,w)(Y7r keys nodes ord) ->Yan s tab off w).
{ intros off w O8 Om In;split;[exact(HD off O8 Om)|exact(H off w In)]. }
exists keys,nodes,ord,(n2w 0),(n2w 1),(n2w 0),(fun _=>n2w 0),4.
split;[split;[|split;[|split]]|].
- intros i L;cbv beta in L;change(w2n(n2w 1:word 64))with 1 in L;lia.
- intros off w Cases;destruct Cases as[E|[E|[E|E]]];injection E as -> ->; (split;[apply HD;reflexivity|apply H;cbn;tauto]).
- refine(conj Dist(conj KH(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))))))));try(apply Slot;[lia|reflexivity|cbn;tauto]);try lia;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt parent);lia.
- apply Slot;[lia|reflexivity|cbn;tauto].
- split;[unfold YU;lia|].
split;[intros i k Bi In;rewrite(proj2 M);assert(Kb:k<32)by(cbn in In;lia);assert(Fw:w2n(Yb6 nodes i(n2w k))=w2n nodes+w2n i*32+k)by(rewrite(YsI nodes i(n2w k)4);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);cbn in In;lia]|pose proof(w2n_lt parent);lia|exact Bi|rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]]);apply scratch_in_ordinaryDomain;rewrite Fw;[|lia];apply aligned_iff in An;change(w2n nodes mod 8=0)in An;assert(K8:k mod 8=0)by(cbn in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity);rewrite N.Div0.add_mod,(N.Div0.add_mod(w2n nodes)),An,K8,N.add_0_l;replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity|].
split;[left;split;[reflexivity|split;[reflexivity|reflexivity]]|].
split;[change(w2n(n2w 1:word 64))with 1;lia|split;[exact Yf6N|split;[lia|split;[lia|split;[lia|split;[change(dimword 64)with 18446744073709551616;lia|split;[left;reflexivity|split;[exact An|split;[lia|split;[exact Floor|]]]]]]]]]].
left;repeat split;try reflexivity;[lia|pose proof(w2n_lt parent);lia].
Qed.
      End QE1.
Module QbAN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae.
Import Qdu QaV Qnw QnV QZ Qaa QEN Qka Qhi QadS QuH Qes Qap Qa7 QSt QUO QeR Qfa Q7x.
Lemma Yf6W {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:YAa s ev bs pl rows n bo arr tx log builder msg fence first -> (forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) -> (forall i,List.In i[144;216] ->Yl t ev i=Yl s ev i) ->YAa t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros[Z|(hp&old&fresh&warm&dst&cap&Layout&Dst&Cap&Size&Sep)]Keys Dom Byte Words Slots.
- left;rewrite Slots by(cbn;auto);exact Z.
- right;exists hp,old,fresh,warm,dst,cap;split;[|rewrite(Slots 144 ltac:(cbn;auto)),(Slots 216 ltac:(cbn;auto));tauto].
pose proof(proj1 Layout)as(H&Al&Lim&_).
apply(Ydet s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption.
+unfold Yn;rewrite Keys by(cbn;auto);exact H.
+lia.
+apply Keys;cbn;auto.
+apply Keys;cbn;auto.
+intros a Live;apply Words;pose proof(YuH s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout)a Live);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Theorem Yf6X {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YF s ev ->Yhs s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->YAa t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Stack Width Valid Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cells:forall addr,(w2n addr+8<=scratchStart \/w2n ev<=w2n addr) ->YdBw ev addr ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Side Away;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[destruct Side;[left|right];lia|apply Away;cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct Side as[L|H].
-- exact(Yd9C s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr L).
-- exact(proj1(YdC1 s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)addr ltac:(lia)Away).
*destruct(YbVC s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s). }
apply(Yf6W s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k In;exact(globals_check_sound k _(Yuj k 6)_((proj1(forallb_forall _ _))push_table_keys k In)s t _(proj1 M)Run).
- intros addr Small;apply Cells;[auto|intros i I;apply Yrv;try exact Fr;destruct I as[<-|[<-|[<-|[]]]];lia].
- intros i I;apply Cells;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
+right;destruct I as[<-|[<-|[]]];rewrite Yq by lia;lia.
+intros j J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia.
Qed.
Import QAJ QvD QzB Q7x QDD QXw QaY QrX Qct QCd.
Lemma Yf6Y {F}(s t:state 64 F)args ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya9 s ev rec ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YAa t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Valid Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YFr s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
assert(Ven:YAa en ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(Yf6W s en ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);intros;reflexivity. }
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
pose proof(Yf6X en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body Logic.I)as Vz.
eapply(Yf6W z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
pose proof(Yf6X en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body eq_refl)as Vz.
eapply(Yf6W z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
Qed.
Theorem Yf6Z {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YAM \/p=YuE) ->mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first/\YAa t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Ydfa s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu&Vu).
pose proof(YI _ _ _ _ SetData M)as Mu.
split.
- apply(Ysa(YBg p)u t ev rec 1 r _ _ _ _ _ _ _ _ _ _ _ _(YdfJ _ Q)Mu Fr Iu Push).
destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity].
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[Y1K 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[Y1K 1],u)=(r,t))in Push];eapply(Yf6Y u t _ ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Mu Fr(proj1 Iu)Vu);eassumption.
Qed.
End QbAN.
Module QV7.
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
Import QT QN QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import Qaa QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW QaG Qdu.
Import FrameIterationWork.
Import Qaa QAJ Qcf QUj Qa4 QbI QDD QbAN QSt.
Definition Yf6a(offsets:list N):=forallb(fun i=>(i<?280) &&negb(i=?144) &&negb(i=?216))offsets.
Lemma Yf6b {F}(s t:state 64 F)p r ev names offsets bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YF s ev ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->forallb(YbOV(Ydz names)offsets)names=true ->forallb(preserves_key(strlit "ev")4)names=true ->bound_frame_writes(Ydz names)offsets p=true ->YqZ p=true ->Yf6a offsets=true ->forallb(fun k=>call_global_check k(preserves_key k 6)p)Ynv=true ->evaluate(p,s)=(r,t) ->YAa t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Low&Roof&_)Ev Valid Calls EvChecks Writes Check Off Keys Run.
change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Keep:forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a Dist;pose proof(YbOU _ _ _ _ _ _(proj1 M)Ev(YA1 _ _ EvChecks)(YbOW _ _ Calls)Writes Dist)as Sep.
exact(Yh0 p s a(proj1 M)Sep(p,s)(reached_root _ _)Check r t Run). }
assert(Allowed:forall i,List.In i offsets ->i<280/\i<>144/\i<>216).
{ intros i I;pose proof(proj1(forallb_forall _ _)Off i I)as B;repeat rewrite andb_true_iff in B;destruct B as((A&B) &C);apply N.ltb_lt in A;apply Bool.negb_true_iff,N.eqb_neq in B,C;auto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yf6W s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k I;exact(YbU k _(YbM k 6)p(proj1(forallb_forall _ _)Keys k I)s t r(proj1 M)Run).
- intros a L;apply Keep;intros i I Eq;specialize(Allowed i I);subst a;rewrite Yq in L by lia;lia.
- intros i I;apply Keep;intros j J Eq;specialize(Allowed j J);apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !Yq in Eq by lia;lia.
Qed.
Corollary Yf6c {F}(s t:state 64 F)r ev bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YF s ev ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yo9,s)=(r,t) ->YAa t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev V Run;apply(Yf6b s t Yo9 r ev YdfK accounting_slots _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev V);try exact Run;vm_compute;reflexivity.
Qed.
End QV7.
Module QbAO.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qao Qay Qa7 QmZ.
Local Opaque evaluate.
Import QZ Qaa QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW Qj6 QaG.
Import FrameIterationWork.
Import QrX Qaa QAJ Qmt QZ Q89 QaMq QaQ QkZ QPS.
Theorem Yf6d {F}(s t:state 64 F)child ev rec logs tab bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->YH ev ->w2n child+280<=w2n ev ->w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->holds(YcOE child 88 logs 8)(memory s) ->holds(YcOE child 136 tab 24)(memory s) ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydt,s)=(None,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch(FloorEv&Limit&_)Gap LogFit TabFit Logs Table((Ev&Cur& (empty&Empty) &base&sp&cap&fp&top&A&B&C&Height&Cap&Floor&Roof&Top&Fp&Low&Ord&High) &Ix)Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(Yaz YA Ydt s)as(k&W).
destruct(YCb _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YeuG en z ev child logs tab rv(proj1 M)Ev eq_refl ltac:(lia)Gap LogFit TabFit Logs Table Call)as(G&Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,YC9 ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
assert(Cells:forall i,List.In i[8;16;232] ->Yl t ev i=Yl s ev i).
{ intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia. }
split.
- split;[unfold YF;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YVZ s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+intros;now rewrite Keys.
+intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Lo by lia;lia.
Qed.
End QbAO.
Module QUf.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW.
Import FrameIterationWork.
Import QAJ QCR QaQ QaMq.
Definition Yf6e {F}(s:state 64 F)child:=YKQ(memory s)child 168 264/\ YKQ(memory s)child 176 272.
Definition Yf6f {F}(s:state 64 F) (child parent:word 64):=w2n child+280<=w2n parent/\ exists logs tab,w2n logs+24<=w2n child/\w2n tab+88<=w2n child/\ holds(YcOE child 88 logs 8)(memory s) /\holds(YcOE child 136 tab 24)(memory s).
End QUf.
Module QbAP.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qao Qay Qa7 QmZ.
Local Opaque evaluate.
Import Qaa QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW QaG.
Import FrameIterationWork.
Import Qaa QAJ QvD Qmt Q89 QaQ QkZ QPS QSt QbAN QCR QUf.
Lemma Yf6g {F}(s t:state 64 F)ev child bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->Yf6e s child ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YiJ,s)=(None,t) ->YAa t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch(Ac&St)V Run;destruct(Yaz YA YiJ s)as(k&W).
destruct(YeX5 s t child k M Ch Ac St Run W)as(_&Cells&Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yf6W s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);auto;intros;apply Cells.
Qed.
Lemma Yf6h {F}(s t:state 64 F)ev child bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YF s ev ->Ya s(strlit "child")child ->Yf6f s child ev ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydt,s)=(None,t) ->YAa t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(FloorEv&Limit&_)Ev Ch(Gap&logs&tab&LogFit&TabFit&Logs&Table)V Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(Yaz YA Ydt s)as(k&W).
destruct(YCb _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YeuG en z ev child logs tab rv(proj1 M)Ev eq_refl ltac:(lia)Gap LogFit TabFit Logs Table Call)as(G&Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,YC9 ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yf6W s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);try assumption.
- intros;now rewrite Keys.
- intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Lo by lia;lia.
- intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia.
Qed.
End QbAP.
Module QbAQ.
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
Import QT QN QZ Qap QQ Qao Qay Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Qaa Q8u QgM Qad QCd Qby.
Import alignment.
Import QrX QaQ Qat QSY Qpy QJ QUR QSt QdU QbD QU4 Qakt Q8u.
Lemma Yf6i {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yqd,s)=(None,t) -> (forall i,Yn8 i ->Yl t ev i=Yl s ev i) /\(Yad s ev ->Yad t ev).
Proof.
intros M Fr(Stack&Ix)Valid Run;pose proof Stack as(Ev&Cur& (empty&Empty) &Pl).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,Yn8 i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i[->|[->| ->]];apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(Away:forall i,Yn8 i ->forall j,List.In j[144;152;216] ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros i[->|[->| ->]]j[<-|[<-|[<-|[]]]]E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
lazymatch goal with|- ?goal=>assert(Enough:(FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") /\(forall i,Yn8 i ->Yl t ev i=Yl s ev i)) ->goal)end.
{ intros(Key&Fields);exact(conj Fields(YjP s t ev Key Fields)). }
apply Enough;destruct(YdfP s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNn s t ev empty(proj1 M)Len Ev Empty Run)as(Gl&Keep);split;[now rewrite Gl|intros i I;apply Keep;exact(Away i I)].
- destruct(Yl s ev 216)as[cap]eqn:Capacity.
pose proof(YWg s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+destruct Ix as(((hp&old&fresh&warm&Ptr&Al&Hi&_) &_) &_).
destruct(Ydeg s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys&Span&_&_&_&Keep).
split;[rewrite Keys,FLOOKUP_UPDATE;reflexivity|].
intros i I;apply Keep;[right;rewrite(Off i I);change(w2n Yy)with scratchStart in Span;lia|exact(Away i I)].
+destruct(YdfX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp&old&fresh&warm&dst&cap' &Layout&Dst&Cap' &Bound&_).
rewrite Capacity in Cap';injection Cap' as<-;pose proof(proj1 Layout)as(_&_&Hi&_);change(w2n hp<=scratchStart)in Hi.
destruct(Yaz YA Yqd s)as(k&W).
destruct(YdeY s t ev dst cap len k(proj1 M)Ev Len Cap(YWg s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);lia)Run W)as(_&Keys&_&Keep).
split;[apply Keys|intros i I;apply Keep;[right;rewrite(Off i I);lia|apply(Away i I);cbn;auto]].
Qed.
End QbAQ.
Module QW8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qa4 QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV Qnw QnV QZ Qaa Qhi QadS QuH Qes Qap Qa7 QbD QAJ QvD QzB QDD QXw QaY QrX Qct QCd Qfa QdU QbAQ QSt.
Lemma Yf6j {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Yhs s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r -> (forall i,Yn8 i ->Yl t ev i=Yl s ev i) /\(Yad s ev ->Yad t ev).
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
assert(Off:forall i,Yn8 i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold Yn8 in I;rewrite Yq by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,Yn8 i ->YdBw ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;unfold Yn8 in I;apply YdI in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Key:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ refine(YbU _ _(YbM _ 6) (Yh guestFn_stack_push)_ s t _(proj1 M)Run);vm_compute;reflexivity. }
enough(Fields:forall i,Yn8 i ->Yl t ev i=Yl s ev i)by exact(conj Fields(YjP s t ev Key Fields)).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold Yl;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdC1 s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
*destruct(YbVC s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Yf6k {F}(s t:state 64 F)args ev rec r:mapped s ->YH ev ->Ya9 s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall i,Yn8 i ->Yl t ev i=Yl s ev i) /\(Yad s ev ->Yad t ev).
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YFr s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(Yf6j en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(Yf6j en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Theorem Yf6l {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YAM \/p=YuE) ->mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) -> (forall i,Yn8 i ->Yl t ev i=Yl s ev i) /\(Yad s ev ->Yad t ev).
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Ydfa s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu&Vu).
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Yf6i s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(SetFields&SetBuffer).
enough(Pushed:(forall i,Yn8 i ->Yl t ev i=Yl u ev i) /\(Yad u ev ->Yad t ev)).
{ destruct Pushed as(Fields&Pl);split;[intros i Off;rewrite(Fields i Off);apply SetFields;exact Off|auto]. }
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[Y1K 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[Y1K 1],u)=(r,t))in Push];eapply(Yf6k u t _ ev rec r Mu Fr(proj1 Iu));eassumption.
Qed.
End QW8.
Module QgA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaG QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qfx Qap FrameIterationWork Qfa.
Import Parameters.
Import QNh Qbp Qa3 QaG QaP Qfx QdE QjI.
Section ActiveDriver.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Definition Ym3(s:state 64 F):Prop:=exists ev rec a b,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\ Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Lemma Yoz(s t:state 64 F):Yj t=Yj s ->Ym3 s ->Ym3 t.
Proof.
intros Eq(ev&rec&a&b&Fr&Lo&Gap&L);exists ev,rec,a,b;exact(conj Fr(conj Lo(conj Gap(YgQ s t ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq L)))).
Qed.
Lemma Yf6m(s:state 64 F)child:YF s child ->Ym3 s ->YBh s child.
Proof.
intros Active(ev&rec&a&b&Fr&Lo&Gap&Stack&Tables& (hp&Rows) &Links).
pose proof(proj1 Stack)as E;unfold YF in E,Active;rewrite Active in E;injection E as<-.
exists hp,a,b;split;[destruct Fr as(_&Max&_);change(w2n child+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia|exact Rows].
Qed.
Definition Yf6n(s:state 64 F)(op:word 8):Prop:=YdCg s op \/Yyl YcN 3(w2w op)=true.
End ActiveDriver.
End QgA.
Module QbAR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QJA QgA.
Section Combined.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@Ym3 F bs pl rows n bo arr tx log builder msg fence first).
Definition Yf6o(x:state 64 F):=W x/\YIh x.
Lemma Yf6p(x y:state 64 F):Yj y=Yj x ->Yf6o x ->Yf6o y.
Proof.
intros E(A&B);exact(conj(Yoz bs pl rows n bo arr tx log builder msg fence first x y E A) (Ydcw x y E B)).
Qed.
End Combined.
End QbAR.
Module QoL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QgA QbAR QTa QeU.
Section Joint.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@Ym3 F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation WB:= (@Yf6o F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 F=>Yff x bs pl rows n bo arr tx log builder msg fence first).
Definition YfD(x:state 64 F):=Ix x/\WB x.
Lemma YpY(x y:state 64 F):Yj y=Yj x ->YfD x ->YfD y.
Proof.
intros E(I&B);split;[exact(YNW x y _ _ _ _ _ _ _ _ _ _ _ _ E I)|exact(Yf6p bs pl rows n bo arr tx log builder msg fence first x y E B)].
Qed.
End Joint.
End QoL.
Module QbAS.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9 Qbv QadB QjU Qap.
Lemma Yf6q {F}(s:state 64 F)hp msg child other:YdB6 s hp msg other ->YH child ->w2n hp<=w2n Yy ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->exists a b,YfF s hp child a b.
Proof.
intros G Fr Limit A B;destruct(YdB7 s hp msg child other G A B)as(a&b&Pa&Pb&Wa&Wb&Ra&Rb&Apart).
destruct Fr as(Low&_);change(w2n Yy<=w2n child)in Low.
exists a,b;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb(conj Apart(conj(YdB9 s hp a child(proj1 Ra)ltac:(lia))(YdB9 s hp b child(proj1 Rb)ltac:(lia)))))))))).
Qed.
End QbAS.
Module Qg7.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI QbY Qab Qat QfS Qa9 Qsd QcU QaD QaJ QadB Qap QbAS QcF Qb2 QmL.
  Definition YbO {F}(s:state 64 F)msg off:=exists hp r,Yl s msg off=Word(Yo r) /\YaT s hp r.
Lemma Yf6r {F}(s:state 64 F)msg off hp r:YbO s msg off ->Yl s msg off=Word(Yo r) ->Ybl s hp r ->YEv s r.
Proof.
intros(top&a&WordA&Ready&Linked)WordR R.
rewrite WordR in WordA;injection WordA as E.
rewrite(Yba s hp top r a R Ready E);exact Linked.
Qed.
Lemma Yf6s {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->YH ev ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Tables Fr Links A B.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&_&_&_&_&_&_&_&_&_&W&Group&Unique&_).
assert(Access:YdB6 s hp msg(old++fresh)).
{ unfold message_access_rows in W.
inversion W as[|a0 a l0 m0 R0 W1];subst;inversion W1 as[|a1 b l1 m1 R1 W2];subst;inversion W2;subst.
exists a,b;split;[exact W|split].
- apply(Yf6r s msg 152 hp a A(proj2(proj1 R0))).
apply(proj1(proj1 Group a ltac:(apply in_or_app;right;cbn;auto))).
- split.
+apply(Yf6r s msg 160 hp b B(proj2(proj1 R1))).
apply(proj1(proj1 Group b ltac:(apply in_or_app;right;cbn;auto))).
+eexists;exact(conj Group Unique). }
destruct(Yf6q s hp msg ev _ Access Fr Limit(proj1 Links)(proj2 Links))as(a&b&Pair).
exists a,b;exact(conj Tables(conj(ex_intro _ hp Pair)Links)).
Qed.
End Qg7.
Module QbAT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QaJ QeU Qajt Qbv QakT Qaku Qby QaG QaQ Qau Qakx QazG QjU Qb2 QCR QvD Q6o Qay Qao Qct Qap QazI QUO QEo Qg7 QoL Qs6 QdU QbD Qco.
  Theorem Yf6t {F}(s t:state 64 F)child floor account storage parent previous k bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->YH child ->YfF s floor child account storage ->Ybi s child msg ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->YjK s parent previous ->Yff s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YiJ,s)=(None,t) ->source_work YA YiJ s=Some k ->k<=2+paired_access_quote(memory s)child/\YfD bs pl rows n bo arr tx log builder msg fence first t/\ (forall a,scratchStart<=w2n a ->memory t a=memory s a) /\ (forall v,YH v ->Ybi s v msg ->Ybi t v msg).
Proof.
intros M Ch(Low&Roof&_)Access Links Fp Prev Gap Parent(Stack&Buffer)Ix E W.
destruct(YCH s bs pl rows n bo arr tx log builder msg fence first Ix)as(hp&old&fresh&warm&Layout& ((_&Cache&Idx) &Order)).
pose proof Layout as(H&Al&Hi&_&_&_&Msg&Top&_&_&_&_&Warm&Gr&_).
destruct(YWl s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> &AR&SR).
destruct Access as(A&B&A20&S52&_&_&Away&_).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(YeX7 s t child hp account storage k M Ch ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)A B A20 S52 AR SR Away E W)as(Price&AT&ST&Write).
pose proof(fun key=>YeX3 s t None key(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
destruct(YeXD s t bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage Layout Keys Dom Byte Write AT ST)as(New&Keep).
assert(Ptr:Yn t hp)by(unfold Yn;rewrite Keys;exact H).
destruct(Ydep s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh[account;storage]Layout H Ptr(N.le_refl _)Cache Idx Dom Byte Keep)as(Ct&It).
assert(Slots:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Fit;unfold load_table;rewrite Keep;[reflexivity|right;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(High:forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
{ intros addr Above;apply Write;intros[In|In];[apply(YeX8 s hp account AR)in In|apply(YeX8 s hp storage SR)in In];lia. }
assert(Fields:forall i,i<=272 ->Yl t parent i=Yl s parent i).
{ intros i Small;unfold Yl;apply High;destruct Fp as(Base&Fit&_).
change(w2n parent+280<=2965299200)in Fit;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(St:Ya9 t parent previous).
{ destruct Stack as(Ev&Cur& (e&Empty) &base&h&cap&fp&top&Facts).
split;[unfold YF;now rewrite Keys|split;[now rewrite Keys|split;[exists e;now rewrite Keys|]]].
exists base,h,cap,fp,top;rewrite(Fields 8 ltac:(lia)),(Fields 16 ltac:(lia)),(Fields 232 ltac:(lia)),!Keys;exact Facts. }
assert(Bt:Yad t parent).
{ apply(YjP s t parent(Keys _));[intros i I;apply Fields;unfold Yn8 in I;lia|exact Buffer]. }
assert(Pt:Ybi t parent msg).
{ destruct Parent as(PA&PK);unfold Ybi;rewrite !Slots by lia.
split;unfold load_table in*;unfold Yl in Fields;rewrite Fields by lia;assumption. }
assert(T:Yak t bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,[account;storage];exact New).
destruct Links as(AA&AK).
assert(LA:YbO t msg 152).
{ exists hp,account;split;[rewrite Ybx,Slots by lia;now rewrite A,AA|exact AT]. }
assert(LK:YbO t msg 160).
{ exists hp,storage;split;[rewrite Ybx,Slots by lia;now rewrite B,AK|exact ST]. }
destruct(Yf6s t parent bs pl rows n bo arr tx log builder msg fence first T Fp Pt LA LK)as(a&b&G).
split;[exact Price|split].
2:{ split;[exact High|].
intros v(Base&Fit&_) (Va&Vk).
change(w2n v+280<=2965299200)in Fit.
unfold Ybi;rewrite !Slots by lia.
split;unfold load_table in*;rewrite High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);assumption. }
split;[split;[exact(conj T(conj Ct It))|unfold ordered_message_handles in*;now rewrite !Slots by lia]|split].
- exists parent,previous,a,b;exact(conj Fp(conj Prev(conj Gap(conj St G)))).
- exists parent,previous;exact(conj Fp(conj Gap(conj St Bt))).
Qed.
  End QbAT.
Module QVK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU.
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
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QrX QaG QaQ Qakx QjU Qb2 QvD Q6o Qay Qao Qap QazI QUO QEo QoL QbD QbAT QSt QcU.
  Theorem Yf6u {F}(s u z:state 64 F)child parent previous k bs pl rows n bo arr tx log builder msg fence first:YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YAa u parent bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YiJ,u)=(None,z) ->source_work YA YiJ u=Some k ->k<=2+paired_access_quote(memory u)child/\YfD bs pl rows n bo arr tx log builder msg fence first z/\ YeN z parent previous bs pl rows n bo arr tx log builder msg fence first/\ YAa z parent bs pl rows n bo arr tx log builder msg fence first/\ (forall a,scratchStart<=w2n a ->memory z a=memory s a) /\ (forall v,YH v ->Ybi s v msg ->Ybi z v msg).
Proof.
intros(_& (ev&rec&a&b&Fc&_&_& (Ev&_) &_& (floor&Rows) &Links) &_)Ch Fp Low Gap Parent M Name Active Buf Valid View Call W.
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Mem:memory u=memory s)by exact(f_equal(fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:YfF u floor child a b).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YfF;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yh6 s u floor a Mem Dom Byte Ra)(conj(Yh6 s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(YoC s u child msg Mem Links)as Lu.
destruct(Yf6t u z child floor a b parent previous k bs pl rows n bo arr tx log builder msg fence first M Name Fc Ru Lu Fp Low Gap(YoC s u parent msg Mem Parent) (conj(proj1 Active)Buf) (proj2 Active)Call W)as(Price&Joint&High&Frames).
destruct(YeXF u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first M Name Fc Fp Ru Lu Active Valid Call)as(Post&Vz).
split;[exact Price|split;[exact Joint|split;[exact Post|split;[exact Vz|split]]]].
- intros addr Hi;rewrite High by exact Hi;now rewrite Mem.
- intros v Fr L;exact(Frames v Fr(YoC s u v msg Mem L)).
Qed.
End QVK.
Module QbAU.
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
Import QT QN QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QZ QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW QaG.
Import FrameIterationWork.
Import QzB QrX QCd QAJ QvD Qmt QZ QSt QV7 QDD QdU QbD QW8.
Definition Yf6v {F}(s t:state 64 F)ev:= (forall i,Yn8 i ->Yl t ev i=Yl s ev i) /\(Yad s ev ->Yad t ev).
Lemma Yf6w {F}(s u t:state 64 F)ev:Yf6v s u ev ->Yf6v u t ev ->Yf6v s t ev.
Proof. intros(A&P)(B&Q);split;[intros i I;now rewrite(B i I),(A i I)|auto]. Qed.
Lemma Yf6x {F}(s t:state 64 F)ev r:mapped s ->YF s ev ->evaluate(Yo9,s)=(r,t) ->Yf6v s t ev.
Proof.
intros M Ev E;assert(Fields:forall i,Yn8 i ->Yl t ev i=Yl s ev i).
{ intros i I;apply(YNQ s t ev r(proj1 M)Ev E);intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->|[->| ->]],J as[<-|[<-|[<-|[<-|[]]]]];discriminate Eq. }
split;[exact Fields|apply(YjP s t ev);[apply(Y7A s t r _(proj1 M)E)|exact Fields]].
Qed.
Theorem Yf6y {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YjW \/p=YlG) ->mapped s ->YH ev -> (forall f u,(f=YiJ \/f=Ydt) ->evaluate(f,s)=(None,u) ->YeN u ev rec bs pl rows n bo arr tx log builder msg fence first/\YAa u ev bs pl rows n bo arr tx log builder msg fence first/\Yf6v s u ev) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yf6v s t ev.
Proof.
intros Which M Fr Prefix Run Flow;destruct Which as[->| ->].
- rewrite failed_message_code in Run.
destruct(Yqn YiJ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(Prefix _ _(or_introl eq_refl)Roll)as(Ia&Va&Pa);pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqn YVq _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqn YqQ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YdfL a c ev rec None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf6c a c None ev _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
apply(Yf6w s a t ev Pa);apply(Yf6w a c t ev(Yf6x a c ev None Ma(proj1(proj1 Ia))Account)).
exact(Yf6l c t YAM ev rec r _ _ _ _ _ _ _ _ _ _ _ _(or_introl eq_refl)(YI _ _ _ _ Account Ma)Fr Ic Vc End Flow).
- destruct(Yqn Ydt _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Merge&End).
destruct(Prefix _ _(or_intror eq_refl)Merge)as(Ia&Va&Pa);apply(Yf6w s a t ev Pa).
exact(Yf6l a t YuE ev rec r _ _ _ _ _ _ _ _ _ _ _ _(or_intror eq_refl)(YI _ _ _ _ Merge M)Fr Ia Va End Flow).
Qed.
End QbAU.
Module QbAV.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW.
Import FrameIterationWork.
Import QrX QAJ QoL QdJ Qb2.
Import QaQ QHG QjU QcU.
Lemma Yf6z {F}(s u:state 64 F)parent previous bs pl rows n bo arr tx log builder msg fence first:YfD bs pl rows n bo arr tx log builder msg fence first s ->YH parent ->Ybi s parent msg ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->exists a b,Ydk u bs pl rows n bo arr tx log builder msg fence first parent a b.
Proof.
intros(_& (ev&rec&a&b&_&_&_&_&G) &_)Fr Links Active View.
destruct(YdDb s _ _ _ _ _ _ _ _ _ _ _ _ ev parent a b G Fr Links)as(_& (floor&A&B&Wa&Wb&Ra&Rb&Sep) &_).
assert(Mem:memory u=memory s)by exact(f_equal(fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
exists a,b;split;[exact(proj1(proj1(proj2 Active)))|split;[|exact(YoC s u parent msg Mem Links)]].
exists floor;unfold YfF;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yh6 s u floor a Mem Dom Byte Ra)(conj(Yh6 s u floor b Mem Dom Byte Rb)Sep)))))).
Qed.
End QbAV.
Module QbAW.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import Qa2 QJ Qap QaQ.
Import ProtectedGlobal Qmt.
Import Qa4.
Lemma Yf70 {F}(s t:state 64 F)r key:List.In key(map strlit["bs";"ts";"ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr"]) ->code s=Yi ->evaluate(Ydt,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intro In;apply(YbU key _(YbM key 12)Ydt).
repeat destruct In as[<-|In];try contradiction;vm_compute;reflexivity.
Qed.
End QbAW.
Module QbAX.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qbq Qc6 QaS Qfs Qad QjR Qmt Qae QQ QJ.
Import alignment.
Import finite_map.
Open Scope N_scope.
Definition Yf71:=map strlit["incorporate_child_on_error";"memcpy";"lst_push";"log_append";"htab_item";"htab_find_leaf";"htab_grow";"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set";"htab_union_into";"incorporate_child_on_success"].
Definition Yf72:=fold_left YrI Yf71 YPq.
Example success_heap_checked:arena_check Yf72 Ydt=true.
Proof. vm_compute;reflexivity. Qed.
Import Qg2.
Lemma Yf73 {F} p(s t:state 64 F)hp r:arena_check Yf72 p=true ->mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(r,t) ->successful r ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy.
Proof.
intros Checked M Ptr Al Limit E Good.
assert(Frontier:@Yb6z(YaJ(w2n hp))F p).
{ refine(Yqo _(Yts(w2n hp))_ _ _ Checked).
exact(Yp4 YrI(@YtF(YaJ(w2n hp))F) (@YE3(YaJ(w2n hp))(Yts(w2n hp))F)Yf71 YPq(YbJn(w2n hp))). }
assert(Alignment:@Yb6z YDl F p).
{ refine(Yqo _ Ybl1 _ _ _ Checked).
exact(Yp4 YrI(@YtF YDl F) (@YE3 YDl Ybl1 F)Yf71 YPq Ybl2). }
destruct(Frontier s t r M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))E Good)as(stop&End&Span).
destruct(Alignment s t r M(ex_intro _ hp(conj Ptr Al))E Good)as(w&W&Alw);rewrite End in W;injection W as<-.
exists stop;auto.
Qed.
Lemma Yf74 {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Ydt,s)=(None,t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy.
Proof. intros M H A L E;exact(Yf73 _ s t hp None success_heap_checked M H A L E Logic.I). Qed.
End QbAX.
Module Q74.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qaa.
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
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QeR QaQ Qakx Qap QazI QUO QPS Q89.
Definition YB3:list N:=[8;16;24;32;40;144;216;232].
Definition Yf75 bs tx msg items parent a:=Yi1 bs tx msg items a \/exists i,List.In i YB3/\a=(parent+n2w i)%w.
Lemma Yf76 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YH parent ->forall a,Yf75 bs tx msg((old++fresh)++warm)parent a ->YC9 parent a/\a<>(parent+n2w 96)%w.
Proof.
intros Layout(Floor&Roof&_)a[I|(i&In& ->)];change(w2n parent+280<=2965299200)in Roof.
- pose proof(YuH s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a I)as Low.
pose proof Layout as(_&_&Limit&_);change(w2n hp<=scratchStart)in Limit.
split;[apply below_refund;[change(dimword 64)with 18446744073709551616;lia|lia]|].
intro E;subst a;rewrite Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold YB3 in In;split.
+intros j J E;apply WORD_EQ_ADD_LCANCEL in E;repeat destruct In as[<-|In];try contradiction;repeat destruct J as[<-|J];try contradiction;discriminate E.
+intro E;apply WORD_EQ_ADD_LCANCEL in E;repeat destruct In as[<-|In];try contradiction;discriminate E.
Qed.
End Q74.
Module QNj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab.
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
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QaQ Qakx Qap QazI QUO Q74.
Definition YPQ(l data:word 64)cap:footprint:=fun a=> (exists i,List.In i[0;8;16] /\a=(l+n2w i)%w) \/ (w2n data<=w2n a/\w2n a<w2n data+8*cap).
End QNj.
Module QbAY.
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
Import QN QT QU Qam QZ QaK Qny Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QvO QQ Qae Qad Qbe Qr7 Qaa QaA Qgw Qax QaQ.
Theorem Yf77 {F}(s t:state 64 F)ev entry l data hp count cap rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n Yy<=w2n l ->0<cap ->count<=cap ->w2n data+8*cap<=w2n l ->w2n l+24<=dimword 64 ->16*cap<dimword 64 ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Yl s ev 88=panSem.Word l ->YeR s l data count cap ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in YeR t l base(count+1)capacity/\count+1<=capacity/\w2n base+8*capacity<=w2n l/\ Yl t base(count*8)=panSem.Word entry/\(spare=false ->w2n hp+16*cap<=w2n Yy).
Proof.
intros M H Limit Floor Pos Fit Old Room Size E Lg List Words Run;cbn zeta.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&slot&z&last&Args&Look&Call&Body& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YsQ s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(evaluate(Yh guestFn_lst_push,YN1 s l)=(Some(panSem.Return slot),z))in Call.
destruct(YdUl s z l data hp count cap slot M H Limit Size Fit Words Call)as(-> &Header&Span).
set(base:=if count<?cap then data else hp)in*;set(capacity:=if count<?cap then cap else 2*cap)in*.
set(ptr:=(base+n2w count*n2w 8)%w)in*.
assert(Bounds:count+1<=capacity/\w2n base+8*capacity<=w2n l).
{ unfold base,capacity;destruct(count<?cap)eqn:Small;[apply N.ltb_lt in Small;lia|specialize(Span eq_refl);lia]. }
assert(Addr:w2n ptr=w2n base+count*8)by(unfold ptr;rewrite word_mul_n2w,Yq by lia;reflexivity).
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Put&End);apply Yqg in End;subst last.
lazymatch type of Put with evaluate(_,?st0)=_=>assert(S:Ya st0(strlit "slot")ptr)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(L:Ya st0(strlit "log")entry)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg)end.
destruct(YbT _ u(Var Local(strlit "slot")) (Var Local(strlit "log"))_ _ S L Put)as(_&Stored&Frame).
split;[|split;[exact(proj1 Bounds)|split;[exact(proj2 Bounds)|]]].
- destruct Header as(B&N&Cap);unfold YeR,Yl;change(memory u(l+n2w 0)%w=panSem.Word base/\memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)) /\memory u(l+n2w 16)%w=panSem.Word(n2w capacity)).
rewrite !Frame;[auto| | |];intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
- split;[unfold Yl;change(memory u(base+n2w(count*8))%w=panSem.Word entry);rewrite<-word_mul_n2w;exact Stored|exact Span].
Qed.
End QbAY.
Module QCn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU Qaa QZ.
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
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QaQ Qakx Qap QazI QUO Q74 Qad QNj QbAY Qgw QQK QvO.
Definition YjJ {F}(s:state 64 F)parent(P:footprint):=exists l data count cap,Yl s parent 88=panSem.Word l/\YeR s l data count cap/\ scratchStart<=w2n l/\w2n l+24<=w2n parent/\0<cap/\count<=cap/\w2n data+8*cap<=w2n l/\ YiR P(YPQ l data cap).
Theorem Yf78 {F}(s t:state 64 F)parent entry cursor rv(P:footprint):mapped s ->YH parent ->Yn s cursor ->w2n cursor<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n cursor \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->YjJ s parent P ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YjJ t parent P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr H Hi Band PubP(l&data&count&cap&Pub&Words&Floor&Head&Pos&Fit&Top&Sep)E Log Run.
pose proof Fr as(Parent&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf77 s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log Pub Words Run)as(Header&Count&End&Stored&Grew).
destruct Words as(Base&N&Cap).
assert(Slot:YcNj s l P).
{ apply(YdUk s l data cursor count cap P M H Hi Size Fit Base N Cap).
- intros Room a Read[A|A];apply(Sep a Read);[left;exists 8;split;[cbn;auto|exact A]|].
right;rewrite A,word_mul_n2w,Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros ->Span a Read[Hdr|[RL RH]];[apply(Sep a Read);now left|];destruct(Band a Read);change(w2n cursor+16*cap<=scratchStart)in Span;lia. }
pose proof(YcNk s t parent entry l rv P(proj1 M)E Log Pub Slot Run)as Keep.
split;[|exact Keep].
exists l,(if count<?cap then data else cursor),(count+1),(if count<?cap then cap else 2*cap).
split;[unfold Yl;rewrite Keep by exact PubP;exact Pub|split;[exact Header|]].
split;[exact Floor|split;[exact Head|split;[destruct(count<?cap);lia|split;[exact Count|split;[exact End|]]]]].
destruct(count<?cap)eqn:Room;[exact Sep|specialize(Grew eq_refl);change(w2n cursor+16*cap<=scratchStart)in Grew].
intros a Read[Hdr|Range];[apply(Sep a Read);now left|destruct(Band a Read);lia].
Qed.
End QCn.
Module QbAZ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qad Qmt Qae QQ QJ.
Import alignment.
Import finite_map.
Open Scope N_scope.
Import Qaq Qdc Qqp Qfd Qav QJ.
Definition Yf79(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push") |Dec k _ _(Dec j _ _ _)=> (bool_decide(k=strlit "klen") &&bool_decide(j=strlit "stride")) || (bool_decide(k=strlit "cap") &&bool_decide(j=strlit "i")) |_=>false end.
Example collection_observers:Yf79(Yh guestFn_log_append)=true/\Yf79(Yh guestFn_htab_set)=true/\Yf79(Yh guestFn_htab_union_into)=true/\ forallb(YaD Yf79 writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yf7A {F}(s u:state 64 F)p hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->reached Ydt s p u ->Yf79 p=true ->exists cursor,Yn u cursor/\w2n hp<=w2n cursor<=w2n Yy.
Proof.
intros M Ptr Limit At Mark.
refine(Yom Ydt s(w2n hp) (proj1 M)_ Yf79(proj2(proj2(proj2 collection_observers)))eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))p u At Mark).
intros q z args Site Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)Ydt s q z(proj1 M)eq_refl Site)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
Qed.
End QbAZ.
Module Q1g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 Qaj Qaf Qac QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QaG QaQ Qakx Qap QazI QUO QaMn Qmt Q74 Qad QNj Qgw.
Import QCn QbAZ Qny QbK Qd0 Qaj Qmx QaMg Qag Qcu ProtectedGlobal.
Lemma Yf7B {F}(s t:state 64 F)parent P:memory t=memory s ->YjJ s parent P ->YjJ t parent P.
Proof. intro Same;unfold YjJ,YeR,Yl;now rewrite Same. Qed.
Theorem Yf7C {F}(start s t:state 64 F)parent hp(P:footprint):mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->reached Ydt start YoK s ->YjJ s parent P ->evaluate(YoK,s)=(None,t) ->YjJ t parent P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Run.
set(I:=fun u:state 64 F=>YjJ u parent P/\forall a,P a ->memory u a=memory s a).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->I x ->I y).
{ intros x y Data(Owned&Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem;split;[exact(Yf7B x y parent P Mem Owned)|now rewrite Mem]. }
refine(YbNK Ydt start I Yaah YMi Same eq_refl _ s None t At(conj Initial(fun _ _=>eq_refl))Run Logic.I).
unfold YMi,Yaag;cbn[fst snd];apply YbND.
- apply YbNH;[exact Same|reflexivity|].
intros x body ls rt r z Site(Owned&Keep)Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs&Args&Look&Tick).
assert(Check:keeps_key(strlit "ev")YnL Ydt=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydt start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf7A start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yf78 en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post&Cells).
split;[exact Post|intros a Read;rewrite(Cells a Read);apply Keep;exact Read].
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v&_&Def&_);rewrite(proj1 Mx)in Def.
exact(Yn9 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YCM F _ Yx(fun _=>false)_ _ _ x z r(YN _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Q1g.
Module Q8g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qaa QZ.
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
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QeR QaQ Qakx Qap QazI QUO QPS Q74 QNj Qgw QCn.
Definition Yf7D bs tx msg items parent:footprint:=fun a=>Yf75 bs tx msg items parent a \/a=(parent+n2w 88)%w.
Lemma Yf7E {F}(start:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent:Yhe start bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YH parent ->forall a,Yf7D bs tx msg((old++fresh)++warm)parent a ->w2n a+8<=w2n hp \/w2n parent<=w2n a.
Proof.
intros Layout(_&Roof&_)a[[Low|(i&In& ->)]| ->];[left;exact(YuH start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Low)| |];right;change(w2n parent+280<=2965299200)in Roof.
- assert(i<=232)by(unfold YB3 in In;repeat destruct In as[<-|In];try contradiction;lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yf7F {F}(s t:state 64 F)parent P:YH parent -> (forall a,YC9 parent a ->memory t a=memory s a) ->YjJ s parent P ->YjJ t parent P.
Proof.
intros(_&Roof&_)Keep(l&data&count&cap&Pub& (B&N&C) &Floor&Head&Rest).
change(w2n parent+280<=2965299200)in Roof;assert(Big:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Fields:forall i,List.In i[0;8;16] ->Yl t l i=Yl s l i).
{ intros i In;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia. }
exists l,data,count,cap;split.
- unfold Yl;rewrite Keep;[exact Pub|intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate].
- split;[unfold YeR;rewrite !Fields by(cbn;auto);auto|tauto].
Qed.
End Q8g.
Module QbAa.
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
Import QT QN QU Qa1 QZ Qny QaA.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDz Qdo QaN Qd0.
Definition Yf7G:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")).
Theorem Yf7H {F}(s t:state 64 F)src dst rv:Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yl s src 24=panSem.Word(n2w 1) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->exists x y:state 64 F,memory x=memory s/\code x=code s/\memaddrs x=memaddrs s/\Ya x(strlit "dst")dst/\ evaluate(YCg,x)=(None,y) /\memory t=memory y.
Proof.
intros Src Dst Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap&z&Read&Body& ->).
pose proof(YsQ s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(Seq(While ?g ?b)_,?en)=_=>set(entry:=en)in Run end.
change(evaluate(Seq(While Yf7G YCg)(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return rv),last))in Run.
assert(J:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(C:Ya entry(strlit "cap")(n2w 1))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval entry Yf7G=Some(ValWord(n2w 1)))by(unfold Yf7G;cbn[eval];rewrite J,C;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord bool_decide]in Run.
destruct(clock entry=?0)eqn:Tick;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YCg,dec_clock entry))as[[r|]y]eqn:Row.
- pose proof(YfU YCg eq_refl _ _ _ Row)as Flow;destruct r;try contradiction;discriminate Run.
- pose proof(YhI(strlit "i")YCg 1 eq_refl(dec_clock entry)(n2w 0)J)as Next;rewrite Row in Next.
assert(Cy:Ya y(strlit "cap")(n2w 1))by(unfold Ya;rewrite(Ybg(strlit "cap")YCg eq_refl _ _ _ Row Logic.I);exact C).
assert(Gy:eval y Yf7G=Some(ValWord(n2w 0)))by(unfold Yf7G;cbn[eval];rewrite Next,Cy;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Gy in Run;cbn iota in Run.
apply Yqg in Run;subst last.
exists(dec_clock entry),y;repeat split;try reflexivity;try exact Row.
unfold entry,Ya;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dst.
Qed.
End QbAa.
Module QbAb.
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
Import QT QN QU QZ QaA QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDz QaZ QbAa QaC Qkl Qef QVb QLZ.
Import Parameters.
Definition Yf7I {F}(s t:state 64 F)dst:Prop:=memory t=memory s \/exists(en fin:state 64 F)key value rv,mapped en/\memory en=memory s/\Ya en(strlit "t")dst/\Ya en(strlit "key")key/\ Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\memory t=memory fin.
Lemma Yf7J {F}(s t x y:state 64 F)dst:memory s=memory x ->memory t=memory y ->Yf7I x y dst ->Yf7I s t dst.
Proof. intros A B;unfold Yf7I;now rewrite A,B. Qed.
Lemma Yf7K {F}(s t:state 64 F)dst:mapped s ->Ya s(strlit "dst")dst ->evaluate(YJA,s)=(None,t) ->Yf7I s t dst.
Proof.
intros M Dst Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Y2u _ _ _ Look)as(tab&key&val& -> &T&K&V).
cbn[YblI extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "dst"))=Some(ValWord dst))in Dst;rewrite Dst in Args.
destruct(eval s(RField 1(Var Local(strlit "s"))));[|discriminate Args].
destruct(eval s(RField 2(Var Local(strlit "s"))));[injection Args as<-|discriminate Args].
right;exists(set_locals ls(dec_clock s)),z,key,val,rv;split;[exact M|split;[reflexivity|split;[exact T|split;[exact K|split;[exact V|split;[exact Exec|reflexivity]]]]]].
Qed.
Theorem Yf7L {F}(x y:state 64 F)dst:mapped x ->Ya x(strlit "dst")dst ->evaluate(YCg,x)=(None,y) ->Yf7I x y dst.
Proof.
intros M D Body.
rewrite YblS in Body;destruct(Yhn _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&item&z&u&Args&Look&Exec&Tail& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_item).
assert(Mz:memory z=memory x).
{ extensionality a;exact(YbgE(Yh guestFn_htab_item) (set_locals ls(dec_clock x))z _ a(proj1 M)eq_refl(f_equal fst table_reader_effects)Exec). }
set(en:=set_var(strlit "s")item(set_locals(locals x)z))in Tail.
rewrite YblT in Tail;destruct(Ya5 _ _ _ _ Tail)as(mid&Guard&Advance).
pose proof(proj1(Yb8z YblR eq_refl _ _ Advance))as Same.
apply(Yf7J x _ en mid dst);[exact(eq_sym Mz)|exact Same|].
rewrite guard_shape,evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval en item_guard)as[[[w]| |]|]eqn:G;try discriminate Guard.
destruct(bool_decide(w=n2w 0))eqn:Zero;cbn[negb]in Guard.
- rewrite evaluate_eqn in Guard;injection Guard as<-;left;reflexivity.
- apply(Yf7K en mid dst);[exact(YI _ _ _ _ Exec M)| |exact Guard].
unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D.
Qed.
Theorem Yf7M {F}(s t:state 64 F)src dst rv:mapped s ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yl s src 24=panSem.Word(n2w 1) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->Yf7I s t dst.
Proof.
intros M Src Dst One Run.
destruct(Yf7H s t src dst rv Src Dst One Run)as(x&y&Mx&Cx&Ax&D&Body&End).
apply(Yf7J s t x y dst(eq_sym Mx)End);apply(Yf7L x y dst);[split;[exact(eq_trans Cx(proj1 M))|exact(eq_trans Ax(proj2 M))]|exact D|exact Body].
Qed.
End QbAb.
Module QbAc.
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
Import QiF QN QT Qa7 QaZ Qap Qbe QgI QaL Qab QbX QZ0 QaQ.
Import Parameters.
Import QOI QP5 QDa Qbr Qap.
Import alignment.
Import Q4M QbAC.
Theorem Yf7N {F}(s t:state 64 F)parent tab key value ret:mapped s ->YH parent ->Yf5A s tab parent ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists keys nodes ord,YsR tab keys nodes ord parent 24 4/\ Yf4p t tab(n2w 1)20 24 keys nodes ord(n2w 0)4.
Proof.
intros M Fr(keys&nodes&ord&Layout&Cells)T K V Run.
exists keys,nodes,ord;split;[exact Layout|].
assert(Ftab:YH tab).
{ pose proof(Yf5B s t tab ret M T Run)as Al;destruct Fr as(_&Roof&_);destruct Layout as(Lo&A&B&C&End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(Y7r keys nodes ord) ->Yan s tab i w).
{ intros i w Small Div In;exact(conj(Ycr s tab i M Ftab ltac:(lia)Div)(Cells i w In)). }
apply(Yf4r s t tab(n2w 1)20 24 keys nodes ord(n2w 0)4(panSem.Word value)ret M T V);try exact Run.
{ apply Cells;cbn;auto 12. }
{ intros off w[Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
destruct(Yf4m _ _ _ _ _ _ _ Layout)as(Ranges&Apart);pose proof Layout as(_&_&_&Kroom&_).
unfold Yn7;repeat first[exact Ranges|exact Apart|solve[apply Slots;try reflexivity;cbn;auto 12]|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End QbAc.
Module QbAd.
Import Qiy.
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
Import QT QN QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qbg Qap Qbe QgI QeE QaL Qab QbX QZ0 QaQ.
Import Parameters.
Import QOI QP5 QDa Qap.
Import alignment.
Import Q4M QbAC QbAb.
Definition Yf7O {F}(s:state 64 F)tab parent:=exists keys nodes ord,YsR tab keys nodes ord parent 24 4/\ Yf4p s tab(n2w 1)20 24 keys nodes ord(n2w 0)4.
Lemma Yf7P {F}(s t:state 64 F)tab parent:memaddrs t=memaddrs s ->memory t=memory s ->Yf7O s tab parent ->Yf7O t tab parent.
Proof.
intros Dom Mem;unfold Yf7O,Yf4p,Yn7,Ydd,YkV,YfZ,Yan,Yl;now rewrite Dom,Mem.
Qed.
Import QbAc.
Theorem Yf7Q {F}(s t:state 64 F)tab parent(P:footprint):mapped t ->YH parent ->Yf5A s tab parent ->Yf7I s t tab -> (forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) -> (Yf5A t tab parent \/Yf7O t tab parent) /\ forall a,P a ->memory t a=memory s a.
Proof.
intros Mt Fr Fresh[Mem|(en&fin&key&value&rv&Map&Mem&T&K&V&Run&Out)]Region.
- split;[left;unfold Yf5A,Yl;now rewrite Mem|now rewrite Mem].
- assert(Fen:Yf5A en tab parent)by(unfold Yf5A,Yl;rewrite Mem;exact Fresh).
pose proof(YI _ _ _ _ Run Map)as Mf.
split;[right;eapply(Yf7P fin t);[exact(eq_trans(proj2 Mt)(eq_sym(proj2 Mf)))|exact Out|exact(Yf7N en fin parent tab key value rv Map Fr Fen T K V Run)]|].
destruct(Yf5C en fin parent tab key value rv P Map Fr Fen T K V Run Region)as(W&Sep&Write).
intros a A;rewrite Out,<-Mem;exact(Write a(Sep a A)).
Qed.
End QbAd.
Module QbAe.
Import lemmas.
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
Import QT QN QU Qa1 QZ Qny QaA QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDz Qdo QaN Qd0 QbAa QbAb QcQ.
Inductive union_rounds {F}(dst:word 64):nat->state 64 F->state 64 F->Prop:= |rounds_done(s t:state 64 F):memory t=memory s ->union_rounds dst O s t|rounds_more n(s u t:state 64 F):mapped u ->Yf7I s u dst ->union_rounds dst n u t ->union_rounds dst(S n)s t.
Lemma Yf7R {F} dst n(s t x y:state 64 F):union_rounds dst n s t ->memory x=memory s ->memory y=memory t ->union_rounds dst n x y.
Proof.
intros Path;revert x y;induction Path as[s t Same|n s u t Mu Step Tail IH];intros x y A B.
- constructor;rewrite B,Same,A;reflexivity.
- econstructor;[exact Mu|apply(Yf7J x u s u dst A eq_refl Step)|apply(IH u y eq_refl B)].
Qed.
Lemma Yf7S {F}(s t:state 64 F)dst i cap:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "i")i ->Ya s(strlit "cap")cap ->evaluate(While Yf7G YCg,s)=(None,t) ->union_rounds dst(N.to_nat(YeS cap-YeS i))s t.
Proof.
remember(YeS cap-YeS i)as fuel;revert s i Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i ->M D J C Run.
assert(G:eval st Yf7G=Some(ValWord(if Z.ltb(Zs i)(Zs cap)then n2w 1 else n2w 0))).
{ unfold Yf7G;cbn[eval];rewrite J,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;destruct(Z.ltb _ _);reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;destruct(Z.ltb_spec(Zs i)(Zs cap))as[Less|Ge].
- cbn[ValWord bool_decide]in Run;destruct(clock st=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YCg,dec_clock st))as[[r|]u]eqn:Row.
+pose proof(YfU YCg eq_refl _ _ _ Row)as Flow;destruct r;try contradiction;discriminate Run.
+assert(Lt:YeS i<YeS cap)by(pose proof(signed_index_Z i);pose proof(signed_index_Z cap);lia).
pose proof(YO9 i 1(YeS cap)Lt ltac:(rewrite N.add_0_r;unfold YeS;apply N.mod_lt;discriminate))as Step.
assert(Count:N.to_nat(YeS cap-YeS i)=S(N.to_nat(YeS cap-YeS(i+n2w 1)%w)))by lia.
rewrite Count;econstructor;[exact(YI _ _ _ _ Row M)|exact(Yf7L(dec_clock st)u dst M D Row)|].
apply(IH(YeS cap-YeS(i+n2w 1)%w)ltac:(lia)u(i+n2w 1)%w eq_refl(YI _ _ _ _ Row M));try exact Run.
*unfold Ya;rewrite(Ybg(strlit "dst")YCg eq_refl _ _ _ Row Logic.I);exact D.
*pose proof(YhI(strlit "i")YCg 1 eq_refl(dec_clock st)i J)as Next;now rewrite Row in Next.
*unfold Ya;rewrite(Ybg(strlit "cap")YCg eq_refl _ _ _ Row Logic.I);exact C.
- injection Run as<-;replace(N.to_nat(YeS cap-YeS i))with O by(pose proof(signed_index_Z i);pose proof(signed_index_Z cap);lia);constructor;reflexivity.
Qed.
Theorem Yf7T {F}(s t:state 64 F)src dst cap rv:mapped s ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yl s src 24=panSem.Word cap ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->union_rounds dst(N.to_nat(YD3 cap))s t.
Proof.
intros M Src Dst Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&z&Read&Body& ->).
pose proof(YsQ s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(Seq(While ?g ?b)_,?en)=_=>set(entry:=en)in Run end.
change(evaluate(Seq(While Yf7G YCg)(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return rv),last))in Run.
assert(J:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(C:Ya entry(strlit "cap")cap)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YdO _ _ _ _ _ ltac:(intros a b v RunW;exact(YfU(While Yf7G YCg)eq_refl a b _ RunW))Run)as(mid&Loop&End).
apply Yqg in End;subst last.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dst).
eapply(Yf7R dst _ entry mid);[exact(Yf7S entry mid dst(n2w 0)cap M D J C Loop)|reflexivity|reflexivity].
Qed.
End QbAe.
Module QbAf.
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
Import QT QU QN QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI Qab QbX QaQ.
Import Parameters.
Import QOI QP5 Qap.
Import alignment.
Import QbAb QbAJ QbAd QbAD QbAe.
Lemma Yf7U {F}(s t:state 64 F)tab parent(P:footprint):mapped s ->YH parent ->Yf7O s tab parent ->Yf7I s t tab -> (forall a,P a ->Yf4y parent a) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr State[Mem|(en&fin&key&value&rv&Map&Mem&T&K&V&Run&Out)]Region a A;[now rewrite Mem|].
destruct(Yf7P s en tab parent(eq_trans(proj2 Map)(eq_sym(proj2 M)))Mem State)as(keys&nodes&ord&Layout&Cells).
rewrite Out,<-Mem;exact(Yf5G en fin tab keys nodes ord parent key(panSem.Word value)rv Layout Fr Cells Map T K V Run a(Region a A)).
Qed.
Theorem Yf7V {F}(s t:state 64 F)src dst parent rv(P:footprint):mapped s ->YH parent ->Yf5A s dst parent ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Yl s src 24=panSem.Word(n2w 2) -> (forall a,P a ->Yf4y parent a) ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Fresh Src Dst Count Region Run.
pose proof(Yf7T s t src dst(n2w 2)rv M Src Dst Count Run)as Path.
change(union_rounds dst 2%nat s t)in Path.
inversion Path as[|n st u last Mu I1 Tail];subst.
inversion Tail as[|n st z last Mz I2 End];subst.
inversion End as[st last Mem|];subst.
destruct(Yf7Q s u dst parent P Mu Fr Fresh I1 Region)as([Empty|Singleton] &Keep).
- intros a A;rewrite Mem,(proj2(Yf7Q u z dst parent P Mz Fr Empty I2 Region)a A);exact(Keep a A).
- intros a A;rewrite Mem,(Yf7U u z dst parent P Mu Fr Singleton I2 Region a A);exact(Keep a A).
Qed.
Definition Yf7W {F}(s:state 64 F)dst src parent:= (Yl s src 24=panSem.Word(n2w 1) /\ (Yf5A s dst parent \/Yf7O s dst parent)) \/ (Yl s src 24=panSem.Word(n2w 2) /\Yf5A s dst parent).
Theorem Yf7X {F}(s t:state 64 F)src dst parent rv(P:footprint):mapped s ->YH parent ->Yf7W s dst src parent ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst -> (forall a,P a ->Yf4y parent a) ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr[(One& [Fresh|Singleton])|(Two&Fresh)]Src Dst Band Run.
- exact(proj2(Yf7Q s t dst parent P(YI _ _ _ _ Run M)Fr Fresh(Yf7M s t src dst rv M Src Dst One Run)Band)).
- exact(Yf7U s t dst parent P M Fr Singleton(Yf7M s t src dst rv M Src Dst One Run)Band).
- exact(Yf7V s t src dst parent rv P M Fr Fresh Src Dst Two Band Run).
Qed.
End QbAf.
Module QRk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 Qaf Qac QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QaG QaQ Qakx Qay Qap QazI QUO Qjf QaMn Qmt Q74 Qad QNj.
Import QCn Qny Qd0 Qag Qcu ProtectedGlobal.
Import Qam Qao Q1g Q8g Que QaMm Q4h Q9S QaB QaA QkZ.
Import Parameters.
Import QbAf QE1 QD6.
Local Definition union_site:=match Yu2 with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Definition Yws {F}(start:state 64 F)(P:footprint):=forall en dst src,reached Ydt start(Yh guestFn_htab_union_into)en ->Ya en(strlit "dst")dst ->Ya en(strlit "src")src ->Yl en src 24=panSem.Word(n2w 0) \/YcNf en dst P \/ (exists ceiling,YH ceiling/\Yf7W en dst src ceiling/\ forall a,P a ->w2n a+8<=scratchStart \/w2n ceiling<=w2n a) \/ (exists okeys onodes oord ocap size stride,YnX en dst okeys onodes oord ocap size stride/\ forall a,P a ->w2n Yy<=w2n a/\YGl a dst okeys onodes oord stride ocap).
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Theorem Yf7Y {F}(start s t:state 64 F)parent hp rv(P:footprint):mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w -> (forall a,P a ->a<>(parent+n2w 96)%w) ->Yws start P ->reached Ydt start YYl s ->YjJ s parent P ->evaluate(YYl,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Hi Band Pub Away Union At Own Run.
destruct(YbO9 _ _ _ _ _ _ _ _ _ At Run)as(v1&u1&_&A1&B1&Mt).
destruct(YbO9 _ _ _ _ _ _ _ _ _ A1 B1)as(v2&u2&_&A2&B2&M1).
destruct(YbO9 _ _ _ _ _ _ _ _ _ A2 B2)as(v3&u3&_&A3&B3&M2).
destruct(YbO9 _ _ _ _ _ _ _ _ _ A3 B3)as(v4&u4&_&A4&B4&M3).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq YoK Yu2,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydt start(Seq YoK Yu2)entry)in A4.
destruct(YdO YoK Yu2 _ _ _ ltac:(intros a b v E;exact(YfU YoK eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
destruct(Yf7C start entry mid parent hp P M Fr Ev Hp Hi Band Pub ALoop Own Loop)as(_&Keep).
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(Yc4 _ _ _ _ _ _ Tail)as(b&Store&Next).
assert(Check:keeps_key(strlit "ev")YnL Ydt=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL1 _ _ _ _ _ _(YdQ mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaG union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply Yqg in End;subst u4.
destruct(Yaz YA union_site b)as(j&W).
destruct(YCb _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YN _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&S).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydt start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Words:forall a,P a ->memory fin a=memory en a).
{ destruct(Union en dst src AUbody D S)as[Empty|[Sets|[(ceiling&Record&Small&Region)|(okeys&onodes&oord&ocap&size&stride&Ready&Inside)]]].
- rewrite(YcNO en fin src val S Empty Body);auto.
- exact(YcNg en fin dst val P(path_mapped _ _ _ _ M AUbody)D Sets Body).
- exact(Yf7X en fin src dst ceiling val P(path_mapped _ _ _ _ M AUbody)Record Small S D Region Body).
- intros a Pa;destruct(Inside a Pa)as(High&Ap).
destruct(Yf6T en fin dst okeys onodes oord ocap size stride val(path_mapped _ _ _ _ M AUbody)D Ready Body)as(_&_&Keep').
exact(Keep' a High Ap). }
intros a Read;rewrite Mt,M1,M2,M3;change(memory fin a=memory s a);rewrite(Words a Read);change(memory b a=memory s a);rewrite Cell by exact(Away a Read);exact(Keep a Read).
Qed.
End QRk.
Module QbAg.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qao Qay Qa7 QmZ.
Local Opaque evaluate.
Import QZ.
Import Qa2 QJ QY Qap Qaa QaQ QPS.
Import QkZ Qac QCo Qbr ProtectedGlobal QaG Qmt.
Import Qae Qad QRk Q8g QCn.
Theorem Yf7Z {F}(s en z:state 64 F)parent child hp rv(P:footprint):mapped s ->reached Ydt s(Yh guestFn_incorporate_child_on_success)en ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->YF en parent ->Ya en(strlit "child")child ->Yn s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->YC9 parent a/\a<>(parent+n2w 96)%w) ->YjJ en parent P ->Yws s P ->evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory en a.
Proof.
intros M Visit Fr Gap Ev Evc Ch Hp Hi Band Pub Away Own Union Call.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLB parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YbO5 en z parent child rv(proj1 Me)Evc Ch Sep)as(u&last&Cut&Back&Cu&Credit&At&Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycr en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yf7F en u parent P Fr Prefix Own)as Owned.
pose proof(Yf7Y s u last parent hp rv P M Fr Ev Hp Hi Band Pub(fun a I=>proj2(Away a I))Union(reached_trans _ _ _ _ _ _ Visit At)Owned Cut)as Keep.
intros a A;rewrite Back,(Keep a A),(Prefix a(proj1(Away a A)));reflexivity.
Qed.
Theorem Yf7a {F}(s t:state 64 F)parent child hp(P:footprint):mapped s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->Yn s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->YC9 parent a/\a<>(parent+n2w 96)%w) ->YjJ s parent P ->Yws s P ->evaluate(Ydt,s)=(None,t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(YbOB Ydt s s t child None(proj1 M)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(Yaz YA Ydt s)as(k&W).
destruct(YCb _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(en:=YaxT s child)in*;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
exact(Yf7Z s en z parent child hp rv P M Visit Fr Gap Ev Ev eq_refl Hp Hi Band Pub Away Own Union Call).
Qed.
End QbAg.
Module QbAh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU QZ.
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
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QaG QaQ Qakx Qct Qap QazI QUO QbAW QbAX QPS Qmt QbD Q74 QbAg Q8g QCn QRk.
Definition Yf7b {F}(s:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:=forall hp old fresh warm,YZ9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yf7D bs tx msg((old++fresh)++warm)parent in YjJ s parent P/\Yws s P.
Theorem Yf7c {F} (s t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Ya9 s parent previous ->YZ9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm -> (YjJ s parent(Yf7D bs tx msg((old++fresh)++warm)parent) /\Yws s(Yf7D bs tx msg((old++fresh)++warm)parent)) ->evaluate(Ydt,s)=(None,t) ->exists stop,w2n hp<=w2n stop/\YZ9 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm/\ Ya9 t parent previous/\(forall i,List.In i YB3 ->Yl t parent i=Yl s parent i) /\ (Yad s parent ->Yad t parent).
Proof.
intros M Fr Gap Ch Stack L(Own&Union)E;pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_).
destruct(Yf74 s t hp M Ptr Al Limit E)as(stop&P&A&Span).
pose proof(Yf76 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Away:forall a,Yf7D bs tx msg((old++fresh)++warm)parent a ->YC9 parent a/\a<>(parent+n2w 96)%w).
{ intros a[Read| ->];[exact(Apart a Read)|split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate]. }
pose proof(Yf7a s t parent child hp _ M Fr Gap(proj1 Stack)Ch Ptr Limit(Yf7E s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr) (or_intror eq_refl)Away Own Union E)as All.
assert(Keep:forall a,Yf75 bs tx msg((old++fresh)++warm)parent a ->memory t a=memory s a)by(intros a Read;apply All;now left).
assert(Fields:forall i,List.In i YB3 ->Yl t parent i=Yl s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>Yf70 s t None key I(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exists stop;split;[exact(proj1 Span)|split].
- apply(Ydet s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P A Span);try assumption;[apply Keys;cbn;auto|apply Keys;cbn;auto|intros a I;apply Keep;now left].
- split;[|split;[exact Fields|]].
+destruct Stack as(Ev&Cur& (e&Empty) &base&h&cap&fp&top&Facts).
split;[unfold YF;rewrite(Keys(strlit "ev")ltac:(cbn;auto));exact Ev|split;[rewrite(Keys(strlit "cur_cont")ltac:(cbn;auto));exact Cur|split;[exists e;rewrite(Keys(strlit "evm_empty")ltac:(cbn;auto 8));exact Empty|]]].
exists base,h,cap,fp,top;rewrite(Fields 8 ltac:(cbn;auto)),(Fields 16 ltac:(cbn;auto)),(Fields 232 ltac:(cbn;auto 10)),(Keys(strlit "scratch_ptr")ltac:(cbn;auto 10)),(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto 10));exact Facts.
+unfold Yad;intros(fp&Fkey&Lo&Size&High);exists fp;rewrite(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto 10));split;[exact Fkey|].
change(scratchStart<=w2n(theWord(Yl t parent 24)) /\w2n(theWord(Yl t parent 32))<=w2n(theWord(Yl t parent 40)) /\w2n(theWord(Yl t parent 24))+w2n(theWord(Yl t parent 40))<=w2n fp).
rewrite(Fields 24 ltac:(cbn;auto)),(Fields 32 ltac:(cbn;auto)),(Fields 40 ltac:(cbn;auto 8));auto.
Qed.
End QbAh.
Module QbAi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X Qbv QakT Qaku QdJ Qby QrX QaG QeR QaQ Qau Qakx QjU Qb2 Qap QazI QUO QPS Qmt Q74 QbAg Q8g QCn QRk QbAh QNj QEo QcU Qfu.
Definition Yf7d(ev:word 64):footprint:=fun a=>exists i,List.In i[88;168;176] /\a=(ev+n2w i)%w.
Lemma Yf7e ev a:YH ev ->Yf7d ev a ->w2n ev<=w2n a.
Proof.
intros(_&Fit&_)(i&I& ->);change(w2n ev+280<=2965299200)in Fit.
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma Yf7f {F}(s:state 64 F)ev P:YH ev ->YjJ s ev P ->YjJ s ev(Yf7d ev).
Proof.
intros Fr(l&data&count&cap&L&V&Low&High&Pos&Fit&Room&_).
exists l,data,count,cap;split;[exact L|split;[exact V|split;[exact Low|split;[exact High|split;[exact Pos|split;[exact Fit|split;[exact Room|]]]]]]].
intros a Cell Hit;pose proof(Yf7e ev a Fr Cell)as Bound.
destruct Hit as[(i&I&Eq)|Range];[rewrite Eq in Bound|lia].
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma Yf7g {F}(s t:state 64 F)ev child hp P:mapped s ->YH ev ->w2n child+280<=w2n ev ->YF s ev ->Ya s(strlit "child")child ->Yn s hp ->w2n hp<=w2n Yy ->YjJ s ev P ->Yws s(Yf7d ev) ->evaluate(Ydt,s)=(None,t) ->forall i,i=168 \/i=176 ->Yl t ev i=Yl s ev i.
Proof.
intros M Fr Gap Ev Ch Ptr Limit Own Sites Run.
assert(Band:forall a,Yf7d ev a ->w2n a+8<=w2n hp \/w2n ev<=w2n a).
{ intros a H;right;exact(Yf7e ev a Fr H). }
assert(Away:forall a,Yf7d ev a ->YC9 ev a/\a<>(ev+n2w 96)%w).
{ intros a(i&I& ->);split;[intros j J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate Eq. }
intros i I;apply(Yf7a s t ev child hp _ M Fr Gap Ev Ch Ptr Limit Band ltac:(exists 88;cbn;auto)Away(Yf7f s ev P Fr Own)Sites Run).
exists i;split;[cbn;intuition congruence|reflexivity].
Qed.
Lemma Yf7h {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->YeN s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first parent a b ->Yf7b s parent bs pl rows n bo arr tx log builder msg fence first ->Yws s(Yf7d parent) ->evaluate(Ydt,s)=(None,t) ->Ydk t bs pl rows n bo arr tx log builder msg fence first parent a b.
Proof.
intros M Fr Gap Ch(Stack&Ix) (_& (floor&R) &Links)Sites Extra E.
destruct(YCH s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
destruct(Yf7c s t child parent previous bs pl rows n bo arr tx log builder msg fence first hp old fresh warm M Fr Gap Ch Stack L(Sites _ _ _ _ L)E)as(stop&_& (_&It) &_).
split;[exact(proj1(proj1 It))|].
destruct(Sites hp old fresh warm L)as(Own&Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_).
pose proof(Yf7g s t parent child hp _ M Fr Gap(proj1 Stack)Ch Ptr Limit Own Extra E)as Slots.
pose proof(Yf76 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Away:forall a,Yf7D bs tx msg((old++fresh)++warm)parent a ->YC9 parent a/\a<>(parent+n2w 96)%w).
{ intros x[Read| ->];[exact(Apart x Read)|split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate]. }
pose proof(Yf7a s t parent child hp _ M Fr Gap(proj1 Stack)Ch Ptr Limit(Yf7E s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr) (or_intror eq_refl)Away Own Union E)as All.
assert(Keep:forall x,Yi1 bs tx msg((old++fresh)++warm)x ->memory t x=memory s x)by(intros x Read;apply All;left;now left).
destruct Layout as(_&_&_&_&_&_&Top&First&_&_&_&_&Warm&Group&_).
destruct(YWl s hp floor parent msg old fresh warm a b _ Warm Group R Links)as(-> &_).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(P:forall r,List.In r[a;b] ->YaT s floor r ->YaT t floor r).
{ intros r Member Row;apply(Yfc s t floor r Row Dom Byte);intros base len addr Seg Cell.
apply Keep;right;right;right;exists r,base,len;split;[apply in_or_app;right;exact Member|auto]. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)parent i=load_table(memory s)parent i)by(intros i J;unfold load_table;f_equal;exact(Slots i J)).
assert(H:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i J;unfold load_table;f_equal;apply Keep;right;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(Pa&Pb&Wa&Wb&Ra&Rb&Sep).
split;[exists floor;unfold YfF;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a ltac:(cbn;auto)Ra)(conj(P b ltac:(cbn;auto)Rb)Sep))))))|].
unfold Ybi in*;rewrite !C,!H by auto;exact Links.
Qed.
End QbAi.
Module Q2I.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QZ Qgw.
Open Scope N_scope.
Definition Y4o {F}(s:state 64 F)parent lower:=exists l data count cap,Yl s parent 88=panSem.Word l/\YeR s l data count cap/\ 0<cap/\count<=cap/\lower<=w2n data/\w2n data+8*cap<=w2n l/\w2n l+24<=w2n parent.
Lemma Yf7i {F}(s:state 64 F)parent lower smaller:smaller<=lower ->Y4o s parent lower ->Y4o s parent smaller.
Proof.
intros Le(l&data&n&cap&Slot&Vec&Pos&Fit&Low&Span&End).
exists l,data,n,cap;exact(conj Slot(conj Vec(conj Pos(conj Fit(conj(N.le_trans _ _ _ Le Low)(conj Span End)))))).
Qed.
Lemma Yf7j {F}(s t:state 64 F)parent lower:memory t=memory s ->Y4o s parent lower ->Y4o t parent lower.
Proof.
intros Same(l&data&n&cap&Field&Vec&Rest);exists l,data,n,cap.
unfold YeR,Yl in Field,Vec|-*;rewrite Same;exact(conj Field(conj Vec Rest)).
Qed.
Definition Yf7k {F}(s:state 64 F)parent:=exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\ Y4o s parent(w2n rec+104).
End Q2I.
Module QbAj.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QZ QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW.
Import FrameIterationWork.
Import QAJ Qmt QZ.
Import QaQ QRk Q8g QeR QbAf QDa QaMm QE1.
Definition Yf7l {F}(en:state 64 F)dst(P:footprint):=forall u key val,reached(Yh guestFn_htab_union_into)en(Yh guestFn_htab_set)u ->Ya u(strlit "t")dst ->Ya u(strlit "key")key ->Ya u(strlit "value")val ->forall z rv,evaluate(Yh guestFn_htab_set,u)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory u a.
Lemma Yf7m {F}(en:state 64 F)dst(P Q:footprint): (forall a,P a ->Q a) ->Yf7l en dst Q ->YcNf en dst P.
Proof.
intros Incl Keep u key val Visit T K V;right;intros z rv Run.
exists(fun a=>memory z a<>memory u a);split.
- intros a A Diff;exact(Diff(Keep u key val Visit T K V z rv Run a(Incl a A))).
- intros a H;destruct(classic(memory z a=memory u a));tauto.
Qed.
Definition parent_deletion_sites {F}(s:state 64 F)bs tx msg items parent:=forall en dst src,reached Ydt s(Yh guestFn_htab_union_into)en ->Ya en(strlit "dst")dst ->Ya en(strlit "src")src ->Yl en src 24=panSem.Word(n2w 0) \/Yf7W en dst src parent \/ (Yf7l en dst(fun a=>Yi1 bs tx msg items a \/w2n parent<=w2n a)) \/ (YcNf en dst(Yf7D bs tx msg items parent) /\ exists keys nodes ord cap size stride,YnX en dst keys nodes ord cap size stride/\ YsR dst keys nodes ord parent stride cap).
End QbAj.
Module Q6u.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe QU Qap QZ QD6 Qa7 QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab QbAL.
Import Q4b QbAB Qdr QD6 QmI QVb Qac QDa QP5.
Import SourceAllocation.
Import QE1 QbAj.
Definition YOJ {F}(s:state 64 F)tab stride a:=forall keys nodes ord cap,Yl s tab 32=panSem.Word keys ->Yl s tab 40=panSem.Word nodes ->Yl s tab 48=panSem.Word ord ->Yl s tab 80=panSem.Word(n2w cap) ->cap<134217728 ->Yuk a keys((cap+1)*stride) /\Yuk a nodes((cap+1)*32) /\Yuk a ord((cap+1)*8).
Theorem Yf7n {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:YnX s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->w2n a+8<=scratchStart ->YOJ s tab stride a ->memory t a=memory s a \/Yl s tab 64=Yl s tab 80.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run Low Clear.
destruct Post as(O&Head&Lay&Rs).
pose proof Lay as(Dist&KH&Pos0&Wd&Sz&Rk&_).
pose proof Dist as(Rt&Rn&Ro&_).
assert(Room:Yf4s tab keys nodes ord stride cap)by(unfold Yf4s;lia).
assert(Ap:YGl a tab keys nodes ord stride cap).
{ split;[left;change(scratchStart<=w2n tab)in Hi;lia|].
destruct Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
exact(Clear keys nodes ord cap(proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))Cb). }
destruct Shape as[(N1& -> &P0)|(Rr&Np)].
- left;assert(Empty:YeB s tab)by exact(proj2 Rs).
pose proof(Yf4l s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia)ltac:(lia)Lay Run)as W.
apply W;destruct Ap as(St&Sk&Sn&So);destruct Room as(R1&R2&R3&R4).
intros[Key|[Int|[Ord|(i&In&E)]]].
+unfold Yuk in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+exact(Yf4v a nodes next cap ltac:(lia)R3 Sn Int).
+exact(Yf4w a ord pos cap ltac:(lia)R4 So Ord).
+cbn in In;subst a;apply(Yf4t _ tab i ltac:(lia)R1 St);reflexivity.
- destruct(Yf5Q s t tab keys nodes ord pos next root b a(fun i=>0<w2n i<w2n next)tag size stride cap value ret Room Ap Lay Head ltac:(change(dimword 64)with 18446744073709551616;lia)Bsz Width O Rr ltac:(intros i L;cbv beta in L;lia)ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia)Rs M T K V Run)as[Keep|Full].
+now left.
+right;assert(N:w2n next=cap)by lia.
rewrite(proj2(Head 64 next ltac:(auto))),(proj2(Head 80(n2w cap)ltac:(auto))).
now rewrite<-N,n2w_w2n.
Qed.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation set_body:= (Yh guestFn_htab_set).
Lemma Yf7o {F}(en u:state 64 F)tab keys nodes ord cap size stride:mapped en ->Ya en(strlit "dst")tab ->YnX en tab keys nodes ord cap size stride ->reached union_body en set_body u ->YnX u tab keys nodes ord cap size stride.
Proof.
intros M Dst Ready Hit.
destruct(YblN en u tab(proj1 M)Dst Hit)as(c&k&v&Site&_&_&_&_&Eq).
change(YnX(Yj u)tab keys nodes ord cap size stride);rewrite Eq.
refine(YblG en(fun st=>YnX st tab keys nodes ord cap size stride) (proj1 M)_ YJA c Ready Site eq_refl).
intros entry finish rv At Set_ R.
destruct(YblN en entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
exact(proj1(Yf6Q entry finish tab keys nodes ord key cap size stride(Word val)rv R(path_mapped _ _ _ _ M At)T K V Set_)).
Qed.
Import QaQ.
Definition Yf7p {F}(en:state 64 F)tab stride(P:footprint):=forall u key val,reached union_body en set_body u ->Ya u(strlit "t")tab ->Ya u(strlit "key")key ->Ya u(strlit "value")val ->forall a,P a ->YOJ u tab stride a/\ (Yl u tab 64=Yl u tab 80 ->forall z rv,evaluate(set_body,u)=(Some(panSem.Return rv),z) ->memory z a=memory u a).
Theorem Yf7q {F}(en:state 64 F)tab keys nodes ord cap size stride parent(P:footprint):mapped en ->Ya en(strlit "dst")tab ->YnX en tab keys nodes ord cap size stride ->YsR tab keys nodes ord parent stride cap -> (forall a,P a ->w2n a+8<=scratchStart) ->Yf7p en tab stride P ->Yf7l en tab(fun a=>P a \/w2n parent<=w2n a).
Proof.
intros M Dst Ready Order Low Sites u key val At T K V z rv Run a[A|Above];pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof(Yf7o en u tab keys nodes ord cap size stride M Dst Ready At)as R.
- destruct(Sites u key val At T K V a A)as(Clear&Crossing).
destruct(Yf7n u z tab keys nodes ord key a cap size stride(Word val)rv R Mu T K V Run(Low a A)Clear)as[Keep|Full].
+exact Keep.
+exact(Crossing Full z rv Run).
- destruct Order as(Lo&ON&NK&KT&TP).
apply(Yf6R u z tab keys nodes ord key a cap size stride(Word val)rv R Mu T K V Run).
+change(scratchStart<=w2n a);lia.
+unfold YGl,Yuk;lia.
Qed.
End Q6u.
Module QbAk.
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
Import QT QU QN Qtu Qd1 Qjj QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad Qa1 QaA QN QT Qt2 QaZ Qap Qbe Qab Qr4 QaL QqT QaDn QeE Qbg Qa7.
Import QaDo QpR Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbAM Q99.
Definition Yf7r {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->Yf5R s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n heap ->(forall off,YIr off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma Yf7s {F} key off width q cap stride d:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off+8<=88 ->YIr off ->(forall s:state 64 F,YyP s cap stride ->eval s width=Some(ValWord(n2w d))) -> (2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 -> @Yf7r F cap stride q ->@Yf7r F cap stride(YaaN key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(Yf67 key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)as(next&u&v&w&fin&Ew&_&Space&Mu&_&_&_&_&_&Keep&_&Copy&_&_&End&Result&_).
rewrite<-Result,(Rest w fin tab next ret Rt Ew End a ltac:(lia)Apart),(Keep a(Apart off Ho)),(Copy a(or_introl High)),Mu;reflexivity.
Qed.
Lemma Yf7t {F} cap stride:@Yf7r F cap stride YaaO.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(Yf5V s t tab heap cap stride ret Entry E a);apply Apart;unfold YIr;lia.
Qed.
Theorem Yf7u {F}(s t:state 64 F)tab heap cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n tab+88<=dimword 64 ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w stride) ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n heap ->(forall off,YIr off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert(Post:@Yf7r F cap stride YSU).
{ unfold YSU;apply(Yf7s _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold YIr;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(Yf7s _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold YIr;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(Yf7s _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold YIr;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply Yf7t. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(YdB _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(YdB pre tab 8 _ Tp Ds S)in R;injection R as<-.
intros a High Apart.
lazymatch type of End with evaluate(_,?st)=_=>refine(Post st last tab heap ret Rt _ End a High Apart)end.
unfold Yf5R,YyP,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto.
Qed.
Lemma Yf7v {F}(s t:state 64 F)tab heap cap stride next:code s=Yi ->Ya s(strlit "t")tab ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Ydd s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yjl cap stride ->YjV cap stride ->evaluate(Yub,s)=(None,t) ->Ya t(strlit "t")tab/\Ydd t tab(n2w 0)next(2*cap)stride/\ (exists ns,Yan t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yy) /\ (forall cell,w2n cell+8<=w2n heap ->(forall off,YIr off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt Head D40 Fit Large E.
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(proj1(evaluate_invariants _ _ _ _ Body))as Dom.
destruct(Yf5c en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(Cap&Keep).
destruct(Yf5b en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(ns&Ns&Lo&Up).
split;[unfold Ya;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(Yf7u en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w/\Yl mid tab off=panSem.Word w);rewrite Dom.
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+rewrite(Keep 72 ltac:(lia));exact(Head 72 _(or_introl eq_refl)).
+rewrite(Keep 64 ltac:(lia));exact(Head 64 _(or_intror(or_introl eq_refl))).
+exact(conj Dc Cap).
+rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.
Theorem Yf7w {F}(s t:state 64 F)tab heap cap stride next ret:code s=Yi ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Ydd t tab(n2w 0)(next+n2w 1)%w(2*cap)stride/\ (exists ns,Yan t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yy) /\ (forall cell,w2n cell+8<=w2n heap ->(forall off,(YIr off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Head D40 Hp Lim Hi Rt Small Grow Fit Large Run.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(YdB _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YHJ=Some(ValWord(n2w 0)))by(unfold one;cbn[YHJ eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaYy _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Ye9 64)=Some n)in Read;rewrite(YdB _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(YdO _ _ _ _ _(fun a b r R=>QcL.YiM(If YzQ Yub panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
assert(Test:eval two YzQ=Some(ValWord(n2w 1))).
{ unfold YzQ;cbn[eval];rewrite(YdB two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
change(evaluate(Yub,two)=(None,u))in Guard.
destruct(Yf7v two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)as(Tu&Hu& (ns& (Du&Su) &Lo&Up) &Frame).
destruct(Yac9 u finish tab next(2*cap)stride ret Tu Hu End)as(Ret&Hf).
pose proof(YbkO u finish tab next ret Tu(Hu 64 _(or_intror(or_introl eq_refl)))End)as Fin.
split;[exact Ret|split;[exact Hf|split]].
- exists ns;split;[split|split;[exact Lo|exact Up]].
+change(memaddrs finish(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Du.
+change(memory finish(tab+n2w 40)%w=panSem.Word ns);rewrite Fin;[exact Su|].
intro Eq;apply YdI in Eq;[discriminate|reflexivity|reflexivity].
- intros cell Above Apart.
change(memory finish cell=memory s cell);rewrite Fin by(apply Apart;right;reflexivity).
exact(Frame cell Above(fun off H=>Apart off(or_introl H))).
Qed.
End QbAk.
Module QbAl.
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
Import QT QU QN Qax Qd1 QQ Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad Qa1 QN QT Qt2 QaZ Qap Qbe QbAL QAI Qaz4 QZ0 QBn Qab QQO QOC QsX Qy1 Qe6 QbAK QTh QaCJ QEB QaL QeE Qbg Qa7 Qaa.
Import QaDo QpR QD6 Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbAk.
Theorem Yf7x {F}(s t:state 64 F)tab heap cap stride next bit ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydd s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->w2n next<=2*cap ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\(exists ns,Yan t tab 40 ns/\w2n heap<=w2n ns/\w2n ns+(2*cap+1)*32<=w2n Yy) /\ (forall cell,w2n cell+8<=w2n heap ->Yuk cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5y,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(Yf7w entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)as(-> &_& (ns&Ns&Lo&Up) &Keep).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Nsp:Yan pre tab 40 ns)by exact Ns.
destruct(YbcK pre fin tab ns next bit ret Tp(YaS _ _ _)Bp Nsp Tail)as(Id&_&Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Out:forall cell,w2n Yy<=w2n cell ->~YY0 ns next cell).
{ intros cell High;apply(Yf4v cell ns next(2*cap)Bound Rn);right;lia. }
assert(Hi40:w2n Yy<=w2n(tab+n2w 40)%w)by(rewrite Yq by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact(conj Lo Up)].
+change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,YXg by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell Low Apart;change(memory fin cell=memory s cell).
rewrite Writes,YXg by(apply(Yf4v cell ns next(2*cap)Bound Rn);left;lia).
change(memory z cell=memory s cell);apply Keep;[exact Low|].
intros off O;apply Yf4t;[unfold YIr in O;lia|exact Rt|exact Apart].
Qed.
Theorem Yf7y {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64)cap stride ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydd s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->Yjl cap stride ->YjV cap stride ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->Yuk a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run Low Apart.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf7x entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)as(-> & (ns&Ns&Lo&Up) &Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye9 40)=Some(ValWord ns))by exact(YdB _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Room:Yf4s tab ns ns ns 32(2*cap))by(unfold Yf4s;repeat split;lia).
assert(Ap:YGl a tab ns ns ns 32(2*cap))by(unfold YGl,Yuk;repeat split;[exact Apart|left;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf5L pre fin tab ns ns ns ni nl n p a 32(2*cap)ret Room Ap BI BL BN BP Tp Read(YaS _ _ _));try exact Tail;try(apply Yat;[discriminate|assumption]).
- exact(Keep a Low Apart).
Qed.
Theorem Yf7z {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64)size stride cap value ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yjl cap stride ->YjV cap stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run Low.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:w2n next<=cap)by lia.
destruct(YeUr entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_&_& -> &Gz&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
destruct Room as(Rt&Rk&Rn&Ro);destruct Ap as(St&Sk&Sn&So).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yf7y pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact Low;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;try(rewrite Ni;lia);try lia;try apply YaS;try(apply Yat;[discriminate|assumption]).
+exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+exact Next.
+exact(proj1 Ns).
+unfold Yn;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(Yf4x entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.
Lemma Yf80 {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64)live tag size stride cap value ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yjl cap stride ->YjV cap stride ->Yrr s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->eval s(Yve 40)=Some(ValWord nodes) ->eval s(Yve 56)=Some(ValWord root) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run Low.
destruct(Yf5K s t YjD nodes root bits live tag d ret O Live D Cut Nodes Root Run)as(u&fin& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
assert(Layu:Yn7 u tab keys nodes ord pos size stride cap)by(change(Yn7(Yj u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:Ydd u tab(n2w 0)next cap stride)by(change(Ydd(Yj u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
assert(Hpu:Yn u heap)by(unfold Yn;change(FLOOKUP(globals(Yj u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
refine(Yf7z u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li)Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail Low).
- unfold Ya;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold Ya;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.
Theorem Yf81 {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64)live tag size stride cap value ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yjl cap stride ->YjV cap stride ->w2n a+8<=w2n heap ->Yrr s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->Yan s tab 40 nodes ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s Yps=Some(ValWord ka) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->w2n leaf<=cap ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large Low O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(Yf5P s t tab keys nodes ord pos next root leaf b ka a live tag size stride cap value ret Room Ap Lay Head ltac:(lia)Bsz O Live B Ns Rs M T K A Len Width L Bl V Run)as[Kept|(No&f&g&d&fin&Dsm&New&Frame)];[exact Kept|].
assert(Eqc:w2n next=cap)by lia.
change(memory(Yj t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:Yj pre=Yj s)by reflexivity.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':Yn7 pre tab keys nodes ord pos size stride cap)by(change(Yn7(Yj pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':Ydd pre tab(n2w 0)next cap stride)by(change(Ydd(Yj pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':Yrr pre nodes(n2w size*n2w 8)%w live tag)by(change(Yrr(Yj pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Hpp:Yn pre heap)by exact Hp.
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(Yf80 pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(YdB _ _ _ _ Tp(proj1 Ns)(proj2 Ns)) (YdB _ _ _ _ Tp(proj1 Rs)(proj2 Rs))Mp Tp _ _ New Low).
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
Theorem Yf82 {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64)live tag size stride cap value ret:Yf4s tab keys nodes ord stride cap ->YGl a tab keys nodes ord stride cap ->Yn7 s tab keys nodes ord pos size stride cap ->Ydd s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->Yn s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->Yjl cap stride ->YjV cap stride ->w2n a+8<=w2n heap ->Yrr s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->Yan s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large Low O Live B NZ Rs M T K V Run.
pose proof Lay as(_&_&_&_&_&_&Len&Str&Ks&Ns&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&bd&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yf5I entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Live Call)as(leaf& -> &Valid&_).
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body YmZ eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Yq4,st0)=(Some(panSem.Return ret),last))in End.
assert(Same:memory st0 a=memory s a)by(change(memory(Yj st0)a=memory(Yj s)a);rewrite F0;reflexivity).
change(memory last a=memory s a);rewrite<-Same.
assert(Hpst:Yn st0 heap)by(unfold Yn;change(FLOOKUP(globals(Yj st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
assert(Adr:eval st0 Yps=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yj st0));rewrite F0;exact M).
refine(Yf81 st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap ltac:(change(Yn7(Yj st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)ltac:(change(Ydd(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large Low ltac:(change(Yrr(Yj st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Live B ltac:(change(Yan(Yj st0)tab 40 nodes);rewrite F0;exact Ns)ltac:(change(Yan(Yj st0)tab 56 root);rewrite F0;exact Rs)Mst _ _ Adr _ Width Lf(B leaf Valid)_ End).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End QbAl.
Module QbAm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe QU Qap QD6 Qa7 QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab.
Import Q4b Qo8 QaS QbAB Qdr QD6 QmI QVb Qac QP5.
Import SourceAllocation.
Import QE1 Q6u QbAl.
Theorem Yf83 {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:YnX s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaJ(w2n a+8)(globals s) ->YOJ s tab stride a ->memory t a=memory s a.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run(hp&Hpg&Low&Up)Clear.
destruct(Yf6O cap stride Cb Sb)as(Fit&Large).
destruct Post as(O&Head&Lay&Rs).
pose proof Lay as(Dist&KH&Pos0&Wd&Sz&Rk&_).
pose proof Dist as(Rt&Rn&Ro&_).
assert(Room:Yf4s tab keys nodes ord stride cap)by(unfold Yf4s;lia).
assert(Ap:YGl a tab keys nodes ord stride cap).
{ split;[left;lia|].
destruct Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
exact(Clear keys nodes ord cap(proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))Cb). }
destruct Shape as[(N1& -> &P0)|(Rr&Np)].
- assert(Empty:YeB s tab)by exact(proj2 Rs).
pose proof(Yf4l s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia)ltac:(lia)Lay Run)as W.
apply W;destruct Ap as(St&Sk&Sn&So);destruct Room as(R1&R2&R3&R4).
intros[Key|[Int|[Ord|(i&In&E)]]].
+unfold Yuk in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+exact(Yf4v a nodes next cap ltac:(lia)R3 Sn Int).
+exact(Yf4w a ord pos cap ltac:(lia)R4 So Ord).
+cbn in In;subst a;apply(Yf4t _ tab i ltac:(lia)R1 St);reflexivity.
- apply(Yf82 s t tab keys nodes ord pos next root b hp a(fun i=>0<w2n i<w2n next)tag size stride cap value ret Room Ap Lay Head Nc ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Bsz Width Hpg Up Hi Fit Large Low O Rr ltac:(intros i L;cbv beta in L;lia)ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia)Rs M T K V Run).
Qed.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation set_body:= (Yh guestFn_htab_set).
Lemma Yf84 {F}(en u:state 64 F)tab low:mapped en ->Ya en(strlit "dst")tab ->YaJ low(globals en) ->reached union_body en set_body u ->YaJ low(globals u).
Proof.
intros M Dst Floor Hit.
destruct(YblN en u tab(proj1 M)Dst Hit)as(c&k&v&Site&_&_&_&_&Eq).
change(YaJ low(globals(Yj u)));rewrite Eq.
refine(YblG en(fun st=>YaJ low(globals st)) (proj1 M)_ YJA c Floor Site eq_refl).
intros entry finish rv At Set_ R.
exact(Y4D entry finish set_body _ low ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M At)R Set_(or_intror(ex_intro _ rv eq_refl))).
Qed.
Import QaQ.
Lemma Yf85 {F}(en:state 64 F)tab keys nodes ord cap size stride(P:footprint):mapped en ->Ya en(strlit "dst")tab ->YnX en tab keys nodes ord cap size stride -> (forall a,P a ->YaJ(w2n a+8)(globals en)) -> (forall u,reached union_body en set_body u ->forall a,P a ->YOJ u tab stride a) ->Yf7p en tab stride P.
Proof.
intros M Dst Ready Floor Arrays u key val Hit T K V a A.
pose proof(Arrays u Hit a A)as Clear;split;[exact Clear|intros _ z rv Run].
exact(Yf83 u z tab keys nodes ord key a cap size stride(Word val)rv(Yf7o en u tab keys nodes ord cap size stride M Dst Ready Hit) (path_mapped _ _ _ _ M Hit)T K V Run(Yf84 en u tab _ M Dst(Floor a A)Hit)Clear).
Qed.
End QbAm.
Module QbAn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qad Qbe QU Qap QZ QD6 Qa7 QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab.
Import Q99 Q4b QaS QD6 QmI QVb Qac QDa QP5.
Import SourceAllocation.
Import QE1 Q6u QbAm.
Lemma Yf86 {F}(s:state 64 F)tab keys nodes ord pos next root size stride cap live tag a:Yf5v s tab keys nodes ord pos next root size stride cap live tag ->cap<dimword 64 ->Yuk a keys((cap+1)*stride) /\Yuk a nodes((cap+1)*32) /\Yuk a ord((cap+1)*8) ->YOJ s tab stride a.
Proof.
intros(_&Head& (_&_&_&_&_&_&_&_&Ks&Ns&_&Os) &_)Small Apart k n o c K N O C Limit.
rewrite(proj2 Ks)in K;rewrite(proj2 Ns)in N;rewrite(proj2 Os)in O.
rewrite(proj2(Head 80(n2w cap)ltac:(auto)))in C.
injection K as<-;injection N as<-;injection O as<-;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia).
now subst c.
Qed.
Theorem Yf87 {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:YnX s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaJ(w2n a+8)(globals s) ->YOJ s tab stride a ->YOJ t tab stride a.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run(base&Base&Low&_)Clear.
destruct(Yf6O cap stride Cb Sb)as(Fit&Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Apart:Yuk a keys((cap+1)*stride) /\Yuk a nodes((cap+1)*32) /\Yuk a ord((cap+1)*8)).
{ destruct Post as(_&Head& (_&_&_&_&_&_&_&_&Ks&Ns&_&Os) &_).
exact(Clear keys nodes ord cap(proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))Cb). }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(Yf63 s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)as(Dt& (pos' &next' &root' &tag' &Post' &KN' &Mapped' &Shape' &Nc' &Ev' &_&_&_)).
exact(Yf86 t tab keys nodes ord pos' next' root' size stride cap _ _ a Post' Small Apart).
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1&_&_)|(Rr&Np)];[lia|].
destruct Post as(O&Head&Lay&Rs).
destruct Floor as(hp&Hpg&Lo&Up).
assert(PlaceX:(w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_&_&_&_&P1&P2)|(_&_&NO& (hp2&Hpg2&L2&_))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as<-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf6J s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Same|(bit&root' &ns&os&hp' &Bb&Rr' &Arr&Post')]).
+exact(Yf86 t tab keys nodes ord pos next root size stride cap _ _ a Same Small Apart).
+destruct Arr as(_&_&_&B1&B2&_).
rewrite Hpg in Base;injection Base as<-.
apply(Yf86 t tab hp ns os _ _ root' size stride(2*cap)_ _ a Post' Small2).
unfold Yuk;repeat split;left;lia.
Qed.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation set_body:= (Yh guestFn_htab_set).
Theorem Yf88 {F}(en u:state 64 F)tab keys nodes ord cap size stride a:mapped en ->Ya en(strlit "dst")tab ->YnX en tab keys nodes ord cap size stride ->YaJ(w2n a+8)(globals en) ->YOJ en tab stride a ->reached union_body en set_body u ->YOJ u tab stride a.
Proof.
intros M Dst Ready Floor Init Hit.
destruct(YblN en u tab(proj1 M)Dst Hit)as(c&k&v&Site&_&_&_&_&Eq).
change(YOJ(Yj u)tab stride a);rewrite Eq.
refine(YblG en(fun st=>YOJ st tab stride a) (proj1 M)_ YJA c Init Site eq_refl).
intros entry finish rv At Set_ R.
destruct(YblN en entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
exact(Yf87 entry finish tab keys nodes ord key a cap size stride(Word val)rv(Yf7o en entry tab keys nodes ord cap size stride M Dst Ready At) (path_mapped _ _ _ _ M At)T K V Set_(Yf84 en entry tab _ M Dst Floor At)R).
Qed.
Lemma Yf89 {F}(en:state 64 F)tab keys nodes ord cap size stride parent a:YnX en tab keys nodes ord cap size stride ->YsR tab keys nodes ord parent stride cap ->w2n a+8<=scratchStart -> (forall ns,Yl en tab 40=panSem.Word ns ->w2n ns<scratchStart ->YOJ en tab stride a) ->YOJ en tab stride a.
Proof.
intros(k&n&o&pos&next&root&tag&c&Post&_&_&_&_&_&_&Cb&_&_&_&_&_&_&Place) (Lo&ON&NK&KT&TP)Low Heap.
destruct Place as[(-> & -> & -> & -> &_)|(_&_&NO& (hp&_&End&Hi))].
- apply(Yf86 en tab keys nodes ord pos next root size stride cap _ _ a Post ltac:(change(dimword 64)with 18446744073709551616;lia)).
unfold Yuk;repeat split;left;lia.
- destruct Post as(_&_& (_&_&_&_&_&_&_&_&_&Ns&_) &_).
apply(Heap n(proj2 Ns));change(w2n hp<=scratchStart)in Hi;lia.
Qed.
End QbAn.
Module Q4G.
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
Import QT QN QU Qa1 Qax Qsk QgI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QSc QZ Qam.
Import Parameters.
Import QDa QaK QaO Qa7 QiF.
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
Import QN QU Qa1 QkU Qax QgI QaK.
Import alignment.
Import Qsk QP5 QkU.
Lemma Yf8A {F} name expr tail(s t:state 64 F)fp sp ret:code s=Yi ->FLOOKUP(globals s)YCE=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->YavX expr=true ->evaluate(DecCall name One(strlit "scratch_alloc") [expr]tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F)ptr bytes,eval s expr=Some(ValWord bytes) /\ locals u=locals s|+ (name,ValWord ptr) /\ memory u=memory s/\ code u=Yi/\ globals u=globals s|+ (scratch_key,ValWord ptr) /\ w2n fp<=w2n ptr/\ w2n ptr+w2n bytes<=w2n sp/\ aligned 3 ptr=true/\ memory t=memory last/\ globals t=globals last/\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C Fp Sp Order Arg E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&A&L&Alloc&Run& ->).
cbn[extra.OPT_MMAP]in A;destruct(eval s expr)as[v|]eqn:V in A;try discriminate A;injection A as<-.
destruct(YavY _ _ _ Arg V)as[bytes ->];unfold lookup_code in L;rewrite C,YAx in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YzG bytes _ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&S0&F0&Low&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)scratch_key=Some(ValWord p))in S0;rewrite Sp in S0;injection S0 as<-.
change(FLOOKUP(globals s)YCE=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
lazymatch type of Run with evaluate(_,?st)=_=>exists st,last,(Yp9 bytes sp),bytes end.
repeat split;try assumption;try reflexivity;[exact(eq_trans Cz C)|apply Room,Order|].
unfold Yp9;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align.
Qed.
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:Ya s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->forall i,i<88 ->off<88 ->Yl u tab i=if N.eq_dec i off then panSem.Word val else Yl s tab i.
Proof.
intros T V E i Small Off;destruct(YbT _ _ _ _ _ _(Ybj _ _ _ _ T)V E)as(_&New&Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply YdI in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold Ya in*;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_|-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _|-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_|-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _|-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in destruct(Yc4 _ _ _ _ _ _ run)as(next&put&tail);lazymatch type of put with evaluate(Store _ ?rhs,?st)=_=>pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local)ltac:(resolve_local)put)as effect end;destruct(Ybr _ _ _ _ put)as(loc&gl);pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put)previous_code)as new_code.
Theorem Yf8B {F}(s t:state 64 F)tab fp parent ret:code s=Yi ->scratchStart<=w2n fp ->w2n fp<=w2n tab ->w2n tab+88<=w2n parent ->FLOOKUP(globals s)YCE=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord tab) ->Ya s(strlit "t")tab ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "stride")(n2w 24) ->Ya s(strlit "cap")(n2w 4) ->Ya s(strlit "ncap")(n2w 4) ->evaluate(QSc.table_fields,s)=(Some(panSem.Return ret),t) ->exists keys nodes ord,ret=ValWord tab/\YsR tab keys nodes ord parent 24 4/\aligned 3 nodes=true/\ (forall i w,List.In(i,w)(Y7r keys nodes ord) ->Yl t tab i=panSem.Word w) /\ FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof.
intros Code Floor Order Roof Fp Sp T KL Str Cap Ncap Run;cbv[QSc.table_fields YawS Yh guestFn_htab_new_scratch body]in Run.
record_field tab 0(n2w 20:word 64)Run Code s0 R0 C0 Field0.
record_field tab 8(n2w 24:word 64)R0 C0 s1 R1 C1 Field1.
record_field tab 16(n2w 4:word 64)R1 C1 s2 R2 C2 Field2.
record_field tab 24(n2w 0:word 64)R2 C2 s3 R3 C3 Field3.
lazymatch type of R3 with evaluate(DecCall ?key One _[?e] ?tail,_)=_=>destruct(Yf8A key e tail s3 t fp tab ret C3 ltac:(resolve_global)ltac:(resolve_global)ltac:(lia)eq_refl R3)as(s4&last4&keys&bytes4&Value4&Loc4&Mem4&C4&Gl4&Low4&Span4&Al4&Back4&Gb4&R4);assert(E4:eval s3 e=Some(ValWord(n2w 120)))by resolve_local end.
rewrite E4 in Value4;injection Value4 as<-;change(w2n keys+120<=w2n tab)in Span4.
assert(Field4:forall i,Yl s4 tab i=Yl s3 tab i)by(unfold Yl;now rewrite Mem4).
record_field tab 32(keys)R4 C4 s5 R5 C5 Field5.
lazymatch type of R5 with evaluate(DecCall ?key One _[?e] ?tail,_)=_=>destruct(Yf8A key e tail s5 last4 fp keys ret C5 ltac:(resolve_global)ltac:(resolve_global)ltac:(lia)eq_refl R5)as(s6&last6&nodes&bytes6&Value6&Loc6&Mem6&C6&Gl6&Low6&Span6&Al6&Back6&Gb6&R6);assert(E6:eval s5 e=Some(ValWord(n2w 160)))by resolve_local end.
rewrite E6 in Value6;injection Value6 as<-;change(w2n nodes+160<=w2n keys)in Span6.
assert(Field6:forall i,Yl s6 tab i=Yl s5 tab i)by(unfold Yl;now rewrite Mem6).
record_field tab 40(nodes)R6 C6 s7 R7 C7 Field7.
lazymatch type of R7 with evaluate(DecCall ?key One _[?e] ?tail,_)=_=>destruct(Yf8A key e tail s7 last6 fp nodes ret C7 ltac:(resolve_global)ltac:(resolve_global)ltac:(lia)eq_refl R7)as(s8&last8&ord&bytes8&Value8&Loc8&Mem8&C8&Gl8&Low8&Span8&Al8&Back8&Gb8&R8);assert(E8:eval s7 e=Some(ValWord(n2w 40)))by resolve_local end.
rewrite E8 in Value8;injection Value8 as<-;change(w2n ord+40<=w2n nodes)in Span8.
assert(Field8:forall i,Yl s8 tab i=Yl s7 tab i)by(unfold Yl;now rewrite Mem8).
record_field tab 48(ord)R8 C8 s9 R9 C9 Field9.
record_field tab 56(n2w 0:word 64)R9 C9 s10 R10 C10 Field10.
record_field tab 64(n2w 1:word 64)R10 C10 s11 R11 C11 Field11.
record_field tab 72(n2w 0:word 64)R11 C11 s12 R12 C12 Field12.
record_field tab 80(n2w 4:word 64)R12 C12 s13 R13 C13 Field13.
assert(LastT:Ya s13(strlit "t")tab)by resolve_local.
rewrite evaluate_eqn in R13;cbn[evaluate_body eval]in R13;rewrite LastT in R13;destruct(_<=?_)in R13;[injection R13 as<- <-|discriminate R13].
exists keys,nodes,ord;split;[reflexivity|split;[unfold YsR;change((4+1)*8)with 40;change((4+1)*32)with 160;change((4+1)*24)with 120;lia|split;[exact Al6|]]].
split;[|split;[rewrite Gb4,Gb6,Gb8;change(FLOOKUP(globals s13)scratch_key=Some(ValWord ord));resolve_global|lia]].
intros i w In;unfold Yl;rewrite Back4,Back6,Back8;change(Yl s13 tab i=panSem.Word w).
assert(Small:i<88).
{ clear - In;unfold Y7r in In;repeat destruct In as[In|In]; [..|contradiction];injection In as<- <-;reflexivity. }
rewrite(Field13 i Small eq_refl),(Field12 i Small eq_refl),(Field11 i Small eq_refl), (Field10 i Small eq_refl),(Field9 i Small eq_refl),(Field8 i),(Field7 i Small eq_refl), (Field6 i),(Field5 i Small eq_refl),(Field4 i),(Field3 i Small eq_refl), (Field2 i Small eq_refl),(Field1 i Small eq_refl),(Field0 i Small eq_refl).
clear - In;unfold Y7r in In;repeat destruct In as[In|In]; [..|contradiction];injection In as<- <-;reflexivity.
Qed.
Theorem Yf8C {F}(s t:state 64 F)fp sp ret:code s=Yi ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->FLOOKUP(globals s)YCE=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 4) ->evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->exists tab keys nodes ord,ret=ValWord tab/\aligned 3 tab=true/\aligned 3 nodes=true/\YsR tab keys nodes ord sp 24 4/\ (forall i w,List.In(i,w)(Y7r keys nodes ord) ->Yl t tab i=panSem.Word w) /\ FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof.
intros C Floor Order Fp Sp Key Cap Run.
destruct(Yf8A(strlit "t")(panLang.Const(n2w 88))YawS s t fp sp ret C Fp Sp Order eq_refl Run)as(entry&last&tab&bytes&Val&L&_&Ce&G&Low&Ext&At&Mt&Gt&Tail).
injection Val as<-;change(w2n tab+88<=w2n sp)in Ext.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(stride&u&Str&T& ->).
assert(Str24:stride=ValWord(n2w 24)).
{ cbn[eval extra.OPT_MMAP]in Str;rewrite L,FLOOKUP_UPDATE,Key in Str;injection Str as<-;vm_compute;reflexivity. }
subst stride;destruct(returned_decl _ _ _ _ _ _ _ T)as(cap&z&Value&Guard& ->).
cbn[eval set_var set_locals locals]in Value;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Value;injection Value as<-.
lazymatch type of Guard with evaluate(_,?en)=_=>set(st:=en)in Guard end.
assert(Ncap:Ya st(strlit "ncap")(n2w 4))by reflexivity.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard;rewrite(evaluate_eqn panLang.Skip)in Guard;cbn[evaluate_body]in Guard.
assert(Tb:Ya st(strlit "t")tab/\Ya st(strlit "key_len")(n2w 20) /\Ya st(strlit "stride")(n2w 24) /\Ya st(strlit "cap")(n2w 4)).
{ unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,!FLOOKUP_UPDATE;auto. }
destruct Tb as(Tb&K&S&P).
destruct(Yf8B st z tab fp sp ret Ce Floor Low Ext ltac:(change(FLOOKUP(globals entry)YCE=Some(ValWord fp));rewrite G,FLOOKUP_UPDATE;exact Fp)ltac:(change(FLOOKUP(globals entry)scratch_key=Some(ValWord tab));rewrite G,FLOOKUP_UPDATE;reflexivity)Tb K S P Ncap Guard)as(keys&nodes&ord& -> &Layout&An&Fields&Cur&Fo).
exists tab,keys,nodes,ord;split;[reflexivity|split;[exact At|split;[exact An|split;[exact Layout|split;[intros i w In;unfold Yl;rewrite Mt;exact(Fields i w In)|split;[rewrite Gt;exact Cur|exact Fo]]]]]].
Qed.
Theorem Yf8D {F}(s t:state 64 F)fp sp ret:code s=Yi ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->FLOOKUP(globals s)YCE=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 4) ->evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->exists tab keys nodes ord,ret=ValWord tab/\aligned 3 tab=true/\aligned 3 nodes=true/\YsR tab keys nodes ord sp 24 4/\ (forall i w,List.In(i,w)(Y7r keys nodes ord) ->Yl t tab i=panSem.Word w).
Proof.
intros C Floor Order Fp Sp Key Cap Run.
destruct(Yf8C s t fp sp ret C Floor Order Fp Sp Key Cap Run)as(tab&keys&nodes&ord&Ret&At&An&Layout&Fields&_).
exists tab,keys,nodes,ord;exact(conj Ret(conj At(conj An(conj Layout Fields)))).
Qed.
End Q4G.
Module Q4Y.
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
Import QT QN QU Qa1 Qax Qsk QgI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QSc QbAG QZ.
Theorem Yf8E {F} (s t:state 64 F)fp sp keylen cap ret:code s=Yi ->Ya s(strlit "key_len")keylen ->Ya s(strlit "cap")cap ->FLOOKUP(globals s)YCE=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->exists tab,ret=ValWord tab/\Yl t tab 24=panSem.Word(n2w 0).
Proof.
intros C Key Cap Fp Sp Ord E.
destruct(YavZ(strlit "t")(panLang.Const(n2w 88))YawS s t fp sp ret C Fp Sp Ord eq_refl E)as(entry&last&base&bytes&Vbytes&L&M&Cu&Gu&Low&Ext&Mt&Gt&Tail).
injection Vbytes as<-.
assert(A:YavW entry(globals s)fp base)by exact(conj Gu(conj Fp Low)).
assert(Room:w2n base+88<=dimword 64)by(change(w2n base+88<=w2n sp)in Ext;pose proof(w2n_lt sp);lia).
unfold Yl;rewrite Mt.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&V&T& ->).
destruct(Yyk _ _ _ _ V)as(stride& ->).
destruct(returned_decl _ _ _ _ _ _ _ T)as(v&z&Vc&Guard& ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as<-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")cap)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord]in Guard.
assert(Fields:exists(st:state 64 F),code st=code entry/\ globals st=globals entry/\ memory st=memory entry/\ Ya st(strlit "t")base/\ YAw table_names st/\ evaluate(table_fields,st)=(Some(panSem.Return ret),z)).
{ lazymatch type of Guard with context[if negb ?b then _ else _]=>destruct(negb b)in Guard end.
- rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
lazymatch type of Guard with evaluate(_,?st)=_=>exists st end.
repeat split;try reflexivity;try exact Guard.
+unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+intros key In;cbn[table_names List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;unfold before;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;eexists;first[reflexivity|exact Key|exact Cap].
- rewrite(evaluate_eqn panLang.Skip)in Guard.
exists before;repeat split;try reflexivity;try exact Guard.
+unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+intros key In;cbn[table_names List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;unfold before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;eexists;first[reflexivity|exact Key|exact Cap]. }
destruct Fields as(st&Cst&Gst&Mst&Base&Scalars&Done).
assert(Ast:YavW st(globals s)fp base)by(unfold YavW;rewrite Gst;exact A).
pose proof(Yavc _ _ _ _ YawT st z _ _ _ _ _(eq_trans Cst Cu)Ast Base Scalars Room Done)as(Ret&_).
exists base;split;[exact Ret|].
assert(Cursors:Yf53 st fp base).
{ unfold Yf53;rewrite Gst,Gu,!FLOOKUP_UPDATE;auto. }
exact(Yf59 st z base fp base ret(eq_trans Cst Cu)Cursors Base Scalars ltac:(discriminate)Done).
Qed.
End Q4Y.
Module Q1Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Q2Z Qax QW4 QaK QaO Qam QQ Qa7 Qap Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QSc Q4Y Q3Q QbQ Qch Q1H QcS ProtectedGlobal Qa4 Qab.
Import QP5 QDa.
Import Parameters.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Import QoT Qax Qam QaK QaO Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap QIY Qch QcS QbQ Qax.
Import Qa4 ProtectedGlobal Q1H QW4.
Import QP5 QDa Q4G QE1 QQ.
Definition Yf8F {F}(t:state 64 F)(child:word 64):=exists tab fp,scratch_below t fp tab/\w2n tab+88<=w2n child/\ (scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true/\aligned 3 nodes=true/\YsR tab keys nodes ord child 24 4/\ forall i w,List.In(i,w)(Y7r keys nodes ord) ->Yl t tab i=panSem.Word w) /\ (empty_word t ->Yl t child 136=panSem.Word tab).
Lemma Yf8G {F}:YcO7(@Yf8F F)YczY.
Proof.
intros s t child msg ret M(fp&sp&Fp&Sp&Ord)E Msg Room Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&rv&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in Call end.
destruct(Yf8E entry z fp sp(n2w 20)(n2w 4)rv(proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(tab& -> &Count).
destruct(YawU entry z fp sp(n2w 20)(n2w 4)(ValWord tab) (proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(base&low& [= <-] &Lo&Hi&Ext&G&_).
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(pre:=st)in Put end.
assert(Ew:Ya pre(strlit "e")child/\Ya pre(strlit "del")tab/\Ya pre(strlit "msg")msg)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew&Dw&Mw).
destruct(YbT pre u _(Var Local(strlit "del"))_ _(Ybj pre _ child(n2w 136)Ew)Dw Put)as(_&Pub&Other).
destruct(Ybr _ _ _ _ Put)as(L&Gu).
assert(Eu:Ya u(strlit "e")child)by(unfold Ya;rewrite L;exact Ew).
assert(Mu:mapped u)by exact(YI _ _ _ _ Put(YI _ _ _ _ Call M)).
assert(Au:scratch_below u fp tab).
{ exists low;rewrite Gu;change(globals pre)with(globals z);rewrite G,!FLOOKUP_UPDATE;auto. }
assert(Band:w2n tab<=w2n(tab+n2w 24)%w<w2n child+96)by(rewrite Yq by lia;lia).
destruct(Yczb u last fp tab child(tab+n2w 24)%w ret Mu Au Eu Room Band Tail)as(Last&Kept).
exists tab,fp;split;[exact Last|split;[lia|split]].
- intro Floor;destruct(Yf8D entry z fp sp(ValWord tab) (proj1 M)Floor(proj1 Ord)Fp Sp eq_refl eq_refl Call)as(tab' &keys&nodes&ord& [= <-] &At&An&Layout&Fields).
exists keys,nodes,ord;split;[exact At|split;[exact An|]];split.
+unfold YsR in*;intuition lia.
+intros i w In;pose proof In as Bound;assert(i<=80)by(unfold Y7r in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as<- <-;lia).
change(memory last(tab+n2w i)%w=panSem.Word w).
destruct(Yczb u last fp tab child(tab+n2w i)%w ret Mu Au Eu Room ltac:(rewrite Yq by lia;lia)Tail)as(_&Keep).
rewrite Keep,Other;[exact(Fields i w In)|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
- intros(w&End).
assert(Gempty:FLOOKUP(globals last)(strlit "evm_empty")=FLOOKUP(globals u)(strlit "evm_empty")).
{ refine(YbU _ _(YbM _ 1)YczZ _ u last _(proj1 Mu)Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals last)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
assert(Ar:scratch_below u fp child)by(destruct Au as(x&X&Y&H);exists x;split;[exact X|split;[exact Y|lia]]).
change(memory last(child+n2w 136)%w=panSem.Word tab).
rewrite(Ycza u last fp child(child+n2w 136)%w ret Mu Ar(ex_intro _ w End)Eu).
+exact Pub.
+intros k[<-|[]];exists msg;unfold Ya;rewrite L;exact Mw.
+split;[rewrite Yq by lia;lia|reflexivity].
+exact Tail.
Qed.
Theorem Yf8H {F}(s t:state 64 F)msg ret:mapped s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\YeK(w2n child)(globals t) /\Yer child/\Yf8F t child.
Proof.
apply(YcO9 Yf8F).
apply(YcO8 _ 4 after_bitmap eq_refl eq_refl).
exact Yf8G.
Qed.
  End Q1Y.
Module Q5k.
Import Parameters.
Import Qap.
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
Import QAw.
Open Scope N_scope.
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QaQ QP5.
Definition Yf8I(tab keys nodes ord:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(Y7r keys nodes ord) /\a=(tab+n2w i)%w;holds:=fun m=>forall i w,List.In(i,w)(Y7r keys nodes ord) ->m(tab+n2w i)%w=panSem.Word w|}.
intros m n Same Read i w At;rewrite Same;[exact(Read i w At)|exists i,w;auto].
Defined.
End Q5k.
Module Q46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Q2Z Qax QW4 QaK QaO Qsk Qam QQ Qa7 Qap Qaa QbQ Q3Q Q4n QTy QSc Qa4 Q1H Qch.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition Yf8J {F}(t:state 64 F)(e:word 64):=exists l data tab,Yl t e 88=panSem.Word l/\Yl t l 0=panSem.Word data/\w2n tab+88<=w2n data/\w2n data<=w2n l/\ (empty_word t ->Yl t e 136=panSem.Word tab).
Theorem Yf8K {F}(s t:state 64 F)fp e msg rv:mapped s ->scratch_below s fp e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->w2n e+280<=dimword 64 ->evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->Yf8J t e.
Proof.
intros M(sp&Fp&Sp&Ord&Ceiling)Ev Mg Room Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&ret&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YcNx en z fp sp ret(proj1 M)eq_refl eq_refl Fp Sp Ord Call)as(l&data& -> &Floor&Buf&Header&Fz&Sz&D&N&Cap)end.
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Store&Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:Ya entry(strlit "e")e/\Ya entry(strlit "logs")l/\Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base&Logs&Mge).
destruct(YbT entry u _(Var Local(strlit "logs"))_ _(Ybj entry _ e(n2w 88)Base)Logs Store)as(_&Pub&Other).
destruct(Ybr _ _ _ _ Store)as(Loc&Gl).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor(N.le_refl _))))).
assert(Mu:mapped u)by(exact(YI _ _ _ _ Store(YI _ _ _ _ Call M))).
assert(Fr:forall a,w2n data<=w2n a<w2n e+96 ->memory last a=memory u a).
{ intros a Range;exact(proj2(YcO4 u last fp data e a rv Mu Au Eu Room Range Tail)). }
assert(Fields:forall i,i<=16 ->Yl last l i=Yl z l i).
{ intros i I;unfold Yl;rewrite Fr.
- apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- rewrite Yq by lia;lia. }
  destruct(Yc4 _ _ _ _ _ _ Tail)as(u1&Put1&Tail1).
destruct(Ybr _ _ _ _ Put1)as(L1&G1).
destruct(Yc4 _ _ _ _ _ _ Tail1)as(u2&Put2&Tail2).
destruct(Ybr _ _ _ _ Put2)as(L2&G2).
assert(M2:mapped u2)by exact(YI _ _ _ _ Put2(YI _ _ _ _ Put1 Mu)).
assert(Fp2:FLOOKUP(globals u2)YCE=Some(ValWord fp))by(rewrite G2,G1,Gl;exact Fz).
assert(Sp2:FLOOKUP(globals u2)scratch_key=Some(ValWord data))by(rewrite G2,G1,Gl;exact Sz).
assert(E2:Ya u2(strlit "e")e)by(unfold Ya;rewrite L2,L1;exact Eu).
assert(Mg2:Ya u2(strlit "msg")msg)by(unfold Ya;rewrite L2,L1,Loc;exact Mge).
change(evaluate(YczY,u2)=(Some(panSem.Return rv),last))in Tail2.
destruct(Ybd _ _ _ _ _ _ _ _ Tail2)as(args2&b2&ls2&sh2&rv2&z2&last2& [= <-] &Look2&Call2&Body2&Elast).
assert(Fn2:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite(proj1 M2),Fn2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?en)=_=>set(entry2:=en)in Call2 end.
destruct(YawU entry2 z2 fp data(n2w 20)(n2w 4)rv2(proj1 M2)eq_refl eq_refl Fp2 Sp2 Floor Call2)as(tab&low& -> &Lo&Hi&Ext&G&_).
destruct(Yc4 _ _ _ _ _ _ Body2)as(u3&Put3&Tail3).
lazymatch type of Put3 with evaluate(_,?st)=_=>set(pre:=st)in Put3 end.
assert(Ew:Ya pre(strlit "e")e/\Ya pre(strlit "del")tab/\Ya pre(strlit "msg")msg)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew&Dw&Mw).
destruct(YbT pre u3 _(Var Local(strlit "del"))_ _(Ybj pre _ e(n2w 136)Ew)Dw Put3)as(_&Pub3&_).
destruct(Ybr _ _ _ _ Put3)as(L3&G3).
assert(E3:Ya u3(strlit "e")e)by(unfold Ya;rewrite L3;exact Ew).
assert(M3:mapped u3)by exact(YI _ _ _ _ Put3(YI _ _ _ _ Call2 M2)).
assert(A3:scratch_below u3 fp e).
{ exists low;rewrite G3;change(globals pre)with(globals z2);rewrite G,!FLOOKUP_UPDATE;split;[exact Fp2|split;[reflexivity|lia]]. }
change(Yf8J last e).
exists l,data,tab;split;[|split;[|split;[lia|split;[lia|]]]].
- unfold Yl;rewrite Fr;[exact Pub|rewrite Yq by lia;lia].
- rewrite Fields by lia;exact D.
- intros(w&End).
assert(Gempty:FLOOKUP(globals last2)(strlit "evm_empty")=FLOOKUP(globals u3)(strlit "evm_empty")).
{ refine(YbU _ _(YbM _ 1)YczZ _ u3 last2 _(proj1 M3)Tail3);vm_compute;reflexivity. }
subst last.
change(FLOOKUP(globals last2)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
change(memory last2(e+n2w 136)%w=panSem.Word tab).
rewrite(Ycza u3 last2 fp e(e+n2w 136)%w rv M3 A3(ex_intro _ w End)E3).
+exact Pub3.
+intros k[<-|[]];exists msg;unfold Ya;rewrite L3;exact Mw.
+split;[rewrite Yq by lia;lia|reflexivity].
+exact Tail3.
Qed.
Lemma Yf8L {F}:YcO7(fun(t:state 64 F)e=>Yf8J t e)after_bitmap.
Proof.
intros s t child msg ret M(fp&sp&Fp&Sp&Ord)E Msg Room Run.
exact(Yf8K s t fp child msg ret M(ex_intro _ sp(conj Fp(conj Sp Ord)))E Msg Room Run).
Qed.
  Theorem Yf8M {F}(s t:state 64 F)msg ret:mapped s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\Yer child/\Yf8J t child.
Proof.
intros M Msg Run.
destruct(YcO9(fun(x:state 64 F)e=>Yf8J x e)s t msg ret Yf8L M Msg Run)as(child& -> &_&Cells&P).
exists child;split;[reflexivity|split;[exact Cells|exact P]].
Qed.
  Definition Yf8N {F}(s:state 64 F)(parent:word 64):=exists l data tab,Yl s parent 88=panSem.Word l/\Yl s l 0=panSem.Word data/\Yl s parent 136=panSem.Word tab/\w2n tab+88<=w2n data.
End Q46.
Module QKh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ Qfg QaP Qf0 QpE QJ.
Import alignment.
Import Qbe Qap QZ Qa7 Qaa QN QT QnC Qfg.
Import Parameters SourceSemantics.
Import QaZ.
Import Qab.
Import Q4b QaS QP5.
Import SourceAllocation.
Import QE1.
Definition YTO {F}(s:state 64 F)(tab a:word 64):= (w2n tab<=w2n a/\w2n a<w2n tab+88) \/exists nodes cap,cap<134217728/\Yl s tab 40=panSem.Word nodes/\Yl s tab 80=panSem.Word(n2w cap) /\w2n nodes<=w2n a/\w2n a<w2n nodes+(cap+1)*32.
  Theorem YWM {F}(s t:state 64 F)(tab okeys onodes oord:word 64)ocap size stride:YnX s tab okeys onodes oord ocap size stride ->memaddrs t=memaddrs s -> (forall low,YaJ low(globals s) ->YaJ low(globals t)) -> (forall a,YTO s tab a ->memory t a=memory s a) ->YnX t tab okeys onodes oord ocap size stride.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)Dom Mono Keep.
pose proof Lay as(Dist&_&_&_&_&_&_&_&_& (D40&V40) &_).
pose proof Dist as(Rt&Rn&_).
assert(V80:Yl s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
assert(Hd:forall off,off<88 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Oo;apply Keep;left;rewrite Yq by lia;lia. }
assert(Nd:forall j k,w2n j<=cap ->k<32 ->memory t(Yb6 nodes j(n2w k))=memory s(Yb6 nodes j(n2w k))).
{ intros j k Bj Kb;apply Keep;right;exists nodes,cap;split;[exact Cb|];split;[exact V40|split;[exact V80|]].
rewrite(YsI nodes j(n2w k)cap Rn Bj);[|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]].
rewrite w2n_n2w,N.mod_small by(change(k<18446744073709551616);lia);lia. }
assert(Bd:forall i:word 64,0<w2n i<w2n next ->w2n i<=cap)by(intros i L;lia).
exists keys,nodes,ord,pos,next,root,tag,cap.
split;[split;[|split;[|split]]|].
- apply(Yf5o s t);[exact Dom| |exact O].
intros j k Lj K;apply Nd;[exact(Bd j Lj)|lia].
- apply(header_transfer s t);[exact Dom|intros off In;apply Hd;cbn in In;lia|exact Head].
- apply(Yf5s s t);[exact Dom|intros off In;apply Hd;cbn in In;lia|exact Lay].
- split;[rewrite Dom;exact(proj1 Rs)|unfold Yl;rewrite Hd by lia;exact(proj2 Rs)].
- split;[exact KN|split;[intros i k Bi In;rewrite Dom;exact(Mapped i k Bi In)|]].
repeat(split;[eassumption|]).
split;[exact(Mono _ Floor)|].
destruct Place as[Orig|(Sk&KE&NO&Fo)];[left;exact Orig|right;exact(conj Sk(conj KE(conj NO(Mono _ Fo))))].
Qed.
End QKh.
Module Q5v.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Import QoT Qa1 Qax Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap Qc8 QIY Qch QbQ Qax.
Import Qa4 ProtectedGlobal Q3t.
Import QP5 QDa Q4G QE1 QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Qax QQ Qa7 Qap Qaa.
Import QbQ Qch ProtectedGlobal Qa4 Qab.
Import QP5 QDa.
Import Parameters.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Import QoT Qa1 Qax Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap Qc8 QQ QIY Qch QbQ Qax.
Import Qa4 ProtectedGlobal Q3t.
Import QP5 QDa Q1Y QE1.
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
Import QAw QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qc8 Qww Qa7 Qa2 Qa3 QJ.
Import Qa4 ProtectedGlobal.
Import QQ QbQ Qaa Qab QaH.
Import SourceSemantics.
Import Qc8 Qch QaQ QbQ QP5 QaS QnC Q1Y Q46 QKh QE1 QDa.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Definition Yf8O {F}(s:state 64 F)(p:word 64):=exists l data tab keys nodes ord cap size stride,Yl s p 88=panSem.Word l/\Yl s l 0=panSem.Word data/\Yl s p 136=panSem.Word tab/\ (scratchStart<=w2n data ->w2n tab+88<=w2n data) /\ YnX s tab keys nodes ord cap size stride/\YsR tab keys nodes ord p stride cap.
  Definition Yf8P {F}(s:state 64 F)(p a:word 64):=a=(p+n2w 88)%w \/a=(p+n2w 136)%w \/(exists l,Yl s p 88=panSem.Word l/\a=(l+n2w 0)%w) \/ (exists tab,Yl s p 136=panSem.Word tab/\YTO s tab a).
Theorem packet_frame {F}(s t:state 64 F)p:Yf8O s p ->memaddrs t=memaddrs s -> (forall low,YaJ low(globals s) ->YaJ low(globals t)) -> (forall a,Yf8P s p a ->memory t a=memory s a) ->Yf8O t p.
Proof.
intros(l&data&tab&keys&nodes&ord&cap&size&stride&P88&L0&P136&Ord&Ready&Order)Dom Mono Keep.
exists l,data,tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yl;rewrite Keep by(left;reflexivity);exact P88|].
split;[unfold Yl;rewrite Keep by(right;right;left;exists l;split;[exact P88|reflexivity]);exact L0|].
split;[unfold Yl;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact Ord|split;[|exact Order]].
apply(YWM s t tab keys nodes ord cap size stride Ready Dom Mono).
intros a A;apply Keep;right;right;right;exists tab;exact(conj P136 A).
Qed.
  Theorem Yf8Q {F} (s t:state 64 F)parent kind msg ret:mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->empty_word t ->exists child,ret=ValWord child/\Yer child/\Yf8N t child.
Proof.
intros Map Ev Cont K Msg E Empty.
destruct(YaXU s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(Yf8H entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&tab&fp& (sp&Fp&Sp&Ord) &Head&Fresh&Pub).
destruct(Yf8M entry u msg(ValWord child)Map eq_refl New)as(c&Eq&_& (l&data&tab' &P88&L0&Ord' &Dl&P136)).
injection Eq as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y2k _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n tab) /\ (forall a,w2n tab<=w2n a ->memory z a=memory u a)).
{ apply(YcOB v z tab child parent kind msg ret Cv(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Ord)))) (YaXS _ _ _ _(Cont:Yrz entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(_&Keep).
destruct Empty as(w&End).
assert(G:FLOOKUP(globals z)(strlit "evm_empty")=FLOOKUP(globals v)(strlit "evm_empty")).
{ refine(YbU _ _(YbM _ 4)YaMZ _ v z _ Cv Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals z)(strlit "evm_empty")=Some(ValWord w))in End;rewrite G in End.
assert(Eu:empty_word u)by(exists w;exact End).
pose proof(Pub Eu)as T1;pose proof(P136 Eu)as T2;rewrite T1 in T2;injection T2 as<-.
pose proof(proj1 Cells)as Room.
assert(Lo:w2n tab<=w2n child)by lia.
exists child;split;[exact Result|split;[exact Cells|]].
exists l,data,tab;split;[|split;[|split;[|lia]]].
- change(memory z(child+n2w 88)%w=panSem.Word l);rewrite Keep;[exact P88|rewrite Yq by lia;lia].
- change(memory z(l+n2w 0)%w=panSem.Word data);rewrite Keep;[exact L0|rewrite Yq by(pose proof(w2n_lt l);lia);lia].
- change(memory z(child+n2w 136)%w=panSem.Word tab);rewrite Keep;[exact T1|rewrite Yq by lia;lia].
Qed.
Local Transparent Yi.
    End Q5v.
Module QY5.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW.
Import FrameIterationWork.
Import QAJ.
Import QaQ QRk QUO Q8g QCn QE1.
  Definition YLj {F}(s:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:=forall(x:state 64 F),memory x=memory s ->forall hp old fresh warm,YZ9 x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YjJ x parent(Yf7D bs tx msg((old++fresh)++warm)parent).
Lemma YXy {F}(s u:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:memory u=memory s ->YLj s parent bs pl rows n bo arr tx log builder msg fence first ->YLj u parent bs pl rows n bo arr tx log builder msg fence first.
Proof. intros Mu Own x Mx;exact(Own x(eq_trans Mx Mu)). Qed.
End QY5.
Module QbAo.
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
Import QT QN QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW.
Import FrameIterationWork.
Import QAJ Qmt.
Import QaQ QRk QUO QE1 QaS QbAZ.
Lemma Yf8R {F}(s en:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:mapped s ->YZ9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->reached Ydt s(Yh guestFn_htab_union_into)en ->YaJ(w2n hp)(globals en).
Proof.
intros M((Ptr&_&Limit&_) &_)Visit.
exact(Yf7A s en _ hp M Ptr Limit Visit(proj1(proj2(proj2 collection_observers)))).
Qed.
End QbAo.
Module Q8e.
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
Import QN QT QJ Qaf Qaq Qav QcT QaW Que QU QbX Qab Qbv.
Open Scope N_scope.
Import Qam Qmt Qcu Qag QaG.
Local Abbreviation root:=Ydt.
Local Abbreviation union:= (Yh guestFn_htab_union_into).
Definition Yf8S:=Call(Some(None,None)) (strlit "htab_union_into") [Ybc(strlit "ev")136;YlN 136].
Definition named_union(f:funname) :=bool_decide(f=strlit "htab_union_into").
Definition union_header(p:prog 64) :=match p with|Dec a One(panLang.Load One(Op Add[Var Local b;_])) (Dec i One _ _) =>bool_decide(a=strlit "cap" /\ b=strlit "src" /\ i=strlit "i") |_=>false end.
Definition Yf8T(p:prog 64) :=match p with|Call _ f _|DecCall _ _ f _ _=>named_union f|_=>false end.
Definition Yf8U(p:prog 64) :=match p with|Call _ f(panLang.Load One(Op Add[Var Global k;_])::_) =>named_union f&&bool_decide(k=strlit "ev") |_=>false end.
Definition outside_merge f:=YnL f&&negb(bool_decide(f=strlit "merge_tx_into_block" \/f=strlit "incorporate_tx_into_block" \/f=strlit "process_withdrawals")).
Example deletion_checks:forallb(Yrq union_header named_union) (functions guestAst)=true/\ forallb(YaD(Yiw union_header(fun _=>false)) (fun _=>true)) (functions guestAst)=true/\ forallb(YaD(fun p=>Yf8T p&&negb(Yf8U p))outside_merge) (functions guestAst)=true/\ Ye1 Yf8U root=[Yf8S] /\ keeps_key(strlit "ev")YnL root=true/\ FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem Yf8V {F}(start en:state 64 F)parent dst:code start=Yi ->YF start parent ->reached root start union en ->Ya en(strlit "dst")dst ->exists caller,reached root start Yf8S caller/\ memory en=memory caller/\ memaddrs caller(parent+n2w 136)%w/\ dst=load_table(memory caller)parent 136.
Proof.
intros Code Ev R D. destruct deletion_checks as(Decl&Parents&Closed&Sites&Check&Fn).
destruct(Ygm union_header(fun _=>false)named_union Decl Parents root start en union Code eq_refl eq_refl R eq_refl)as(site&caller&At&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:Yf8T site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YaR _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(Yc7 _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _ Code Check At))Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals&Args&Lookup&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybc(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller(YlN 136))as[src|]eqn:S;[|discriminate].
injection Args as<-.
unfold Ybc in T;cbn[eval]in T;rewrite(YdQ caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word(memory caller)(parent+n2w 136)%w)in T;injection T as<-.
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ At),Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate].
exists caller;split;[exact At|split;[reflexivity|split;[exact Dom|]]].
unfold Ya in D;cbn[locals set_locals]in D.
change(Some(ValWord(load_table(memory caller)parent 136))=Some(ValWord dst))in D.
now injection D.
Qed.
End Q8e.
Module QbAp.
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
Import QN QT QJ Qav QcT QaW Que QbX Qab.
Open Scope N_scope.
Import Qam Qmt Q8e Qny.
Local Abbreviation root:=Ydt.
Definition Yf8W:=Store(YfP(strlit "ev")96) (Op Add[Ybc(strlit "ev")96;YlN 96]).
Definition Yf8X:=Seq Yf8S(panLang.Return(Const(n2w 0))).
Definition Yf8Y(p:prog 64):=match p with|Seq(Store _ _) (Seq c _) |Seq c(panLang.Return _) =>Yf8U c|_=>Yf8U p end.
Example deletion_tail_checks:forallb(Yrq Yf8Y(fun _=>false)) (functions guestAst)=true/\ forallb(YaD(Yiw Yf8Y(YjT Yf8Y)) (fun _=>true)) (functions guestAst)=true/\ Ye1(YjT Yf8Y)root=[Seq YoK Yu2;Yu2;Yf8X].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Yf8Z {F}(start s:state 64 F)p:code start=Yi ->reached root start p s ->Yf8Y p=true ->exists q u,reached root start q u/\child_run q u p s/\ (q=Seq YoK Yu2 \/q=Yu2 \/q=Yf8X).
Proof.
intros Code R Part. destruct deletion_tail_checks as(Decl&Parents&Sites).
destruct(Ygm Yf8Y(YjT Yf8Y) (fun _=>false)Decl Parents root start s p Code eq_refl eq_refl R Part)as(q&u&At&Edge& [Mark|(f&args&ls&rt&Bad&_)]).
2:discriminate Bad.
pose proof(Yc7 _ _ _ _ _ Code At Mark)as Found.
rewrite Sites in Found;exists q,u;split;[exact At|split;[exact Edge|]].
destruct Found as[<-|[<-|[<-|[]]]];auto.
Qed.
Theorem Yf8a {F}(start caller:state 64 F):code start=Yi ->reached root start Yf8S caller ->exists s mid,reached root start(Seq YoK Yu2)s/\ evaluate(YoK,s)=(None,mid) /\evaluate(Yf8W,mid)=(None,caller).
Proof.
intros C R.
assert(E:reached root start Yf8X caller).
{ destruct(Yf8Z start caller _ C R eq_refl)as(q&u&A&Edge& [->|[->| ->]]);inversion Edge;subst;assumption. }
assert(T:exists mid,reached root start Yu2 mid/\evaluate(Yf8W,mid)=(None,caller)).
{ destruct(Yf8Z start caller _ C E eq_refl)as(q&u&A&Edge& [->|[->| ->]]);inversion Edge;subst;exists u;split;assumption. }
destruct T as(mid&Tail&Store).
destruct(Yf8Z start mid _ C Tail eq_refl)as(q&u&A&Edge& [->|[->| ->]]);inversion Edge;subst;exists u,mid;split;[exact A|split;assumption].
Qed.
End QbAp.
Module QbAq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 Qaj Qaf Qac QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QaG QaQ Qakx Qap QazI QUO QaMn Qmt Q74 Qad QNj QbAY QQK QvO.
Import QCn QbAZ Qny QbK Qd0 Qaj Qmx QaMg Qag Qcu ProtectedGlobal.
Import Q1g.
  Theorem Yf8b {F}(s t:state 64 F)parent entry cursor rv(P:footprint):mapped s ->YH parent ->Yn s cursor ->w2n cursor<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->YjJ s parent P ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YjJ t parent P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr H Hi Band PubP(l&data&count&cap&Pub&Words&Floor&Head&Pos&Fit&Top&Sep)E Log Run.
pose proof Fr as(Parent&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf77 s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log Pub Words Run)as(Header&Count&End&Stored&Grew).
destruct Words as(Base&N&Cap).
assert(Slot:YcNj s l P).
{ apply(YdUk s l data cursor count cap P M H Hi Size Fit Base N Cap).
- intros Room a Read[A|A];apply(Sep a Read);[left;exists 8;split;[cbn;auto|exact A]|].
right;rewrite A,word_mul_n2w,Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros ->Span a Read[Hdr|[RL RH]];[apply(Sep a Read);now left|];destruct(Band a Read);change(w2n cursor+16*cap<=scratchStart)in Span;lia. }
pose proof(YcNk s t parent entry l rv P(proj1 M)E Log Pub Slot Run)as Keep.
split;[|exact Keep].
exists l,(if count<?cap then data else cursor),(count+1),(if count<?cap then cap else 2*cap).
split;[unfold Yl;rewrite Keep by exact PubP;exact Pub|split;[exact Header|]].
split;[exact Floor|split;[exact Head|split;[destruct(count<?cap);lia|split;[exact Count|split;[exact End|]]]]].
destruct(count<?cap)eqn:Room;[exact Sep|specialize(Grew eq_refl);change(w2n cursor+16*cap<=scratchStart)in Grew].
intros a Read[Hdr|Range];[apply(Sep a Read);now left|destruct(Band a Read);lia].
Qed.
Theorem Yf8c {F}(start s t:state 64 F)parent hp(P:footprint):mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->reached Ydt start YoK s ->YjJ s parent P ->evaluate(YoK,s)=(None,t) ->YjJ t parent P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Run.
set(I:=fun u:state 64 F=>YjJ u parent P/\forall a,P a ->memory u a=memory s a).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->I x ->I y).
{ intros x y Data(Owned&Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem;split;[exact(Yf7B x y parent P Mem Owned)|now rewrite Mem]. }
refine(YbNK Ydt start I Yaah YMi Same eq_refl _ s None t At(conj Initial(fun _ _=>eq_refl))Run Logic.I).
unfold YMi,Yaag;cbn[fst snd];apply YbND.
- apply YbNH;[exact Same|reflexivity|].
intros x body ls rt r z Site(Owned&Keep)Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs&Args&Look&Tick).
assert(Check:keeps_key(strlit "ev")YnL Ydt=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydt start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf7A start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yf8b en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post&Cells).
split;[exact Post|intros a Read;rewrite(Cells a Read);apply Keep;exact Read].
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v&_&Def&_);rewrite(proj1 Mx)in Def.
exact(Yn9 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YCM F _ Yx(fun _=>false)_ _ _ x z r(YN _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End QbAq.
Module QIv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qad Qab QZ.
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
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QaQ Qakx Qap QazI QUO Q74 Qad QNj.
Import QCn ProtectedGlobal.
Import Q1g QbAq QKh QE1 QDa.
Lemma Y9S {F}(s:state 64 F)parent hp tab ok onodes oo oc size stride:Yn s hp ->YnX s tab ok onodes oo oc size stride ->YsR tab ok onodes oo parent stride oc ->forall a,YTO s tab a ->w2n a+8<=w2n hp \/ (scratchStart<=w2n a/\ w2n a<w2n tab+88).
Proof.
intros Hp(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place) (Low&OEnd&NEnd&KEnd&Tab)a[Header|(ns&c&Small&V&C&Range)].
- right;change(w2n Yy)with scratchStart in Hi;lia.
- pose proof Lay as(_&_&_&_&_&_&_&_&_& (_&V40) &_).
assert(V80:Yl s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
assert(VN:Yl s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as<-;subst c.
destruct Place as[(_& -> &_& -> &L&_)|(_&_&End&h&H&Bound&_)].
+right;change(w2n Yy)with scratchStart in L;lia.
+left;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as<-;lia.
Qed.
Definition Yzu {F}(s:state 64 F)(tab parent:word 64):footprint:=fun a=>a=(parent+n2w 88)%w \/a=(parent+n2w 136)%w \/YTO s tab a.
End QIv.
Module QbAr.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QZ QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs Qab QPW.
Import FrameIterationWork.
Import QAJ Qmt QZ Qbv.
Import QaQ QRk QeR QDa QE1 QbAj Q6u QKh Q8e.
Definition parent_deletion_sites {F}(s:state 64 F)bs tx msg items parent:=let dst:=load_table(memory s)parent 136 in forall caller,reached Ydt s Yf8S caller ->memaddrs caller(parent+n2w 136)%w ->memory caller(parent+n2w 136)%w=memory s(parent+n2w 136)%w/\ exists keys nodes ord cap size stride,YnX s dst keys nodes ord cap size stride/\ YsR dst keys nodes ord parent stride cap/\ (forall a,YTO s dst a ->memory caller a=memory s a) /\ (forall ns,Yl s dst 40=panSem.Word ns ->w2n ns<scratchStart ->forall a,Yi1 bs tx msg items a ->YOJ s dst stride a).
End QbAr.
Module Q3S.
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
Import QT QN QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qam Qa7 QmZ.
Local Opaque evaluate.
Import Que.
Import QZ Qaa QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL Qcu QF7 Quj QJ Qcs Qab QPW QaG.
Import FrameIterationWork.
Import Qaa QAJ Qag Qmt QZ Qbv.
Import QaQ QPS QRk Q8g QCn QeR QDa QE1 QbAj Q6u QKh Q8e QbAp QIv QbAr Qny Qae Qad QbAq.
  Definition Yf8d {F}(s:state 64 F)bs tx msg items parent:=let dst:=load_table(memory s)parent 136 in YjJ s parent(Yzu s dst parent) /\ (forall entry,reached Ydt s(Seq YoK Yu2)entry ->forall a,YC9 parent a ->memory entry a=memory s a) /\ exists keys nodes ord cap size stride,YnX s dst keys nodes ord cap size stride/\ YsR dst keys nodes ord parent stride cap/\ (forall ns,Yl s dst 40=panSem.Word ns ->w2n ns<scratchStart ->forall a,Yi1 bs tx msg items a ->YOJ s dst stride a).
Lemma Yf8e {F}(start:state 64 F)parent hp bs tx msg items:mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy ->Yf8d start bs tx msg items parent ->parent_deletion_sites start bs tx msg items parent.
Proof.
intros M Fr Ev Hp Lim(Own&Pre&keys&nodes&ord&cap&size&stride&R&Order&Arrays);unfold parent_deletion_sites;intros caller Call Dom.
set(dst:=load_table(memory start)parent 136)in*.
set(P:=Yzu start dst parent).
destruct(Yf8a start caller(proj1 M)Call)as(entry&mid&At&Loop&Store).
pose proof(Pre entry At)as Before.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as AL.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Loop))as AT.
pose proof Fr as(Parent&Roof&_);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n parent)in Parent.
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y9S start parent hp dst keys nodes ord cap size stride Hp R Order)as Band.
change(w2n Yy)with scratchStart in Lim.
pose proof Order as(_&_&_&_&Top).
assert(Low:forall a,YTO start dst a ->w2n a<w2n parent).
{ intros a B;destruct(Band a B)as[H|H];lia. }
assert(Owned:YjJ entry parent P)by exact(Yf7F start entry parent P Fr Before Own).
assert(Bp:forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Band a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf8c start entry mid parent hp P M Fr Ev Hp ltac:(change(w2n hp<=w2n Yy);exact Lim)Bp ltac:(left;reflexivity)AL Owned Loop)as(_&Keep).
assert(Out:forall a,P a ->YC9 parent a).
{ intros a A i I E;cbn in I;assert(Ei:w2n a=w2n parent+i)by(rewrite E,Off by(intuition lia);reflexivity).
destruct A as[->|[->|B]];[rewrite Off in Ei by lia;intuition lia|rewrite Off in Ei by lia;intuition lia|].
pose proof(Low a B);lia. }
destruct deletion_checks as(_&_&_&_&Check&_).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check AT))Ev)as Emid.
pose proof(YaL1 _ _ _ _ _ _(YdQ mid _ parent 96 Emid)Store)as Cell.
assert(All:forall a,P a ->memory caller a=memory start a).
{ intros a A;rewrite Cell,Keep,Before;try reflexivity;try exact A;try exact(Out a A).
destruct A as[->|[->|B]].
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- pose proof(Low a B);intro E;rewrite E,Off in H by lia;lia. }
split;[apply All;right;left;reflexivity|].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|split;[|exact Arrays]]].
intros a A;apply All;now right;right.
Qed.
End Q3S.
Module QwM.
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
Import QT QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap QIY.
Import ProtectedGlobal.
Import QP5 QDa Q4G QE1 QaS.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QZ Qa7 Qap Qaa.
Import ProtectedGlobal Qab.
Import QP5 QDa.
Import Parameters.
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
Import QT QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap QIY.
Import ProtectedGlobal.
Import QP5 QDa QE1.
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
Import QAw QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qaa Qab QaH.
Import SourceSemantics.
Import QP5 QaS QnC QKh QE1 QDa Qbv.
Import Q1g QIv QCn QaQ Qgw.
Open Scope N_scope.
Local Opaque evaluate.
  Definition owned_packet {F}(s:state 64 F)(p:word 64):=exists tab keys nodes ord cap size stride,Yl s p 136=panSem.Word tab/\YnX s tab keys nodes ord cap size stride/\ YsR tab keys nodes ord p stride cap/\YjJ s p(Yzu s tab p).
  Theorem Yf8f {F}(s u:state 64 F)parent:owned_packet s parent ->memory u=memory s ->memaddrs u=memaddrs s -> (forall low,YaJ low(globals s) ->YaJ low(globals u)) ->let dst:=load_table(memory u)parent 136 in YjJ u parent(Yzu u dst parent) /\ exists keys nodes ord cap size stride,YnX u dst keys nodes ord cap size stride/\ YsR dst keys nodes ord parent stride cap.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own)Mem Dom Mono dst.
assert(Dst:dst=tab)by(unfold dst,load_table;rewrite Mem;change(theWord(Yl s parent 136)=tab);rewrite P136;reflexivity).
rewrite Dst;split.
- assert(Cells:Yzu u tab parent=Yzu s tab parent)by(unfold Yzu,YTO,Yl;rewrite Mem;reflexivity).
rewrite Cells;exact(Yf7B s u parent _ Mem Own).
- exists keys,nodes,ord,cap,size,stride;split;[|exact Order].
apply(YWM s u tab keys nodes ord cap size stride R Dom Mono).
intros a _;rewrite Mem;reflexivity.
Qed.
  Definition YeP {F}(s:state 64 F)(p a:word 64):= (exists tab,Yl s p 136=panSem.Word tab/\Yzu s tab p a) \/ (exists l,Yl s p 88=panSem.Word l/\exists i,List.In i[0;8;16] /\a=(l+n2w i)%w).
Lemma Yf8g {F}(s t:state 64 F)tab p:w2n tab+88<=dimword 64 ->(forall a,YTO s tab a ->memory t a=memory s a) ->forall a,Yzu t tab p a<->Yzu s tab p a.
Proof.
intros Room Keep.
assert(H40:Yl t tab 40=Yl s tab 40)by(unfold Yl;apply Keep;left;rewrite Yq by lia;lia).
assert(H80:Yl t tab 80=Yl s tab 80)by(unfold Yl;apply Keep;left;rewrite Yq by lia;lia).
intros a;unfold Yzu,YTO;rewrite H40,H80;tauto.
Qed.
Theorem owned_packet_frame {F}(s t:state 64 F)p:owned_packet s p ->memaddrs t=memaddrs s -> (forall low,YaJ low(globals s) ->YaJ low(globals t)) -> (forall a,YeP s p a ->memory t a=memory s a) ->owned_packet t p.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order& (l&data&count&c&P88& (V0&V8&V16) &Rest))Dom Mono Keep.
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(Del:forall a,Yzu s tab p a ->memory t a=memory s a)by(intros a A;apply Keep;left;exists tab;exact(conj P136 A)).
assert(Bd:forall a,YTO s tab a ->memory t a=memory s a)by(intros a A;apply Del;right;right;exact A).
assert(Hd:forall i,List.In i[0;8;16] ->Yl t l i=Yl s l i)by(intros i I;unfold Yl;apply Keep;right;exists l;split;[exact P88|exists i;split;[exact I|reflexivity]]).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yl;rewrite Del by(right;left;reflexivity);exact P136|].
split;[exact(YWM s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|]].
exists l,data,count,c;split;[unfold Yl;rewrite Del by(left;reflexivity);exact P88|].
split;[unfold YeR;rewrite !Hd by(cbn;auto);exact(conj V0(conj V8 V16))|].
destruct Rest as(Sl&Lp&Pos&Fit&Span&Disj).
repeat(split;[assumption|]).
intros x Px Wx;apply(Disj x);[apply(proj1(Yf8g s t tab p Room Bd x));exact Px|exact Wx].
Qed.
End QwM.
Module QbAs.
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
Import QT QN QU Qsk QgI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ.
Import Parameters.
Import QDa Qa7 QiF.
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
Import QN QU QgI.
Import alignment.
Import Qsk QP5.
Import Q4G.
Theorem Yf8h {F}(s t:state 64 F)fp sp ret:code s=Yi ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->FLOOKUP(globals s)YCE=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 4) ->evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->exists tab keys nodes ord,ret=ValWord tab/\aligned 3 tab=true/\aligned 3 nodes=true/\YsR tab keys nodes ord sp 24 4/\ (forall i w,List.In(i,w)(Y7r keys nodes ord) ->Yl t tab i=panSem.Word w) /\ FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof. exact(Yf8C s t fp sp ret). Qed.
End QbAs.
Module Q3T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Q2Z Qax QW4 QaK QaO Qsk Qam QQ Qa7 Qap Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QSc Q4Y Q3Q QbQ Qch Q1H QcS ProtectedGlobal Qa4 Qab.
Import QP5 QDa.
Import Parameters.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Import QoT Qa1 Qax Qam QaK QaO Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap Qc8 Qsk QIY Qch QcS QbQ Qax.
Import Qa4 ProtectedGlobal Q1H Q3t Qrr QW4.
Import QP5 QDa Q4G QE1 QQ QbAs.
  Definition Yf8i {F}(t:state 64 F)(child:word 64):=exists tab fp,scratch_below t fp tab/\w2n tab+88<=w2n child/\ (scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true/\aligned 3 nodes=true/\YsR tab keys nodes ord child 24 4/\ (forall i w,List.In(i,w)(Y7r keys nodes ord) ->Yl t tab i=panSem.Word w) /\scratch_below t fp ord) /\ (empty_word t ->Yl t child 136=panSem.Word tab).
Lemma Yf8j {F}:YcO7(@Yf8i F)YczY.
Proof.
intros s t child msg ret M(fp&sp&Fp&Sp&Ord)E Msg Room Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&rv&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in Call end.
destruct(Yf8E entry z fp sp(n2w 20)(n2w 4)rv(proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(tab& -> &Count).
destruct(YawU entry z fp sp(n2w 20)(n2w 4)(ValWord tab) (proj1 M)eq_refl eq_refl Fp Sp(proj1 Ord)Call)as(base&low& [= <-] &Lo&Hi&Ext&G&_).
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(pre:=st)in Put end.
assert(Ew:Ya pre(strlit "e")child/\Ya pre(strlit "del")tab/\Ya pre(strlit "msg")msg)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew&Dw&Mw).
destruct(YbT pre u _(Var Local(strlit "del"))_ _(Ybj pre _ child(n2w 136)Ew)Dw Put)as(_&Pub&Other).
destruct(Ybr _ _ _ _ Put)as(L&Gu).
assert(Eu:Ya u(strlit "e")child)by(unfold Ya;rewrite L;exact Ew).
assert(Mu:mapped u)by exact(YI _ _ _ _ Put(YI _ _ _ _ Call M)).
assert(Au:scratch_below u fp tab).
{ exists low;rewrite Gu;change(globals pre)with(globals z);rewrite G,!FLOOKUP_UPDATE;auto. }
assert(Band:w2n tab<=w2n(tab+n2w 24)%w<w2n child+96)by(rewrite Yq by lia;lia).
destruct(Yczb u last fp tab child(tab+n2w 24)%w ret Mu Au Eu Room Band Tail)as(Last&Kept).
exists tab,fp;split;[exact Last|split;[lia|split]].
- intro Floor;destruct(Yf8h entry z fp sp(ValWord tab) (proj1 M)Floor(proj1 Ord)Fp Sp eq_refl eq_refl Call)as(tab' &keys&nodes&ord& [= <-] &At&An&Layout&Fields&Cur&Fo).
exists keys,nodes,ord;split;[exact At|split;[exact An|]];split;[unfold YsR in*;intuition lia|split].
+intros i w In;pose proof In as Bound;assert(i<=80)by(unfold Y7r in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as<- <-;lia).
change(memory last(tab+n2w i)%w=panSem.Word w).
destruct(Yczb u last fp tab child(tab+n2w i)%w ret Mu Au Eu Room ltac:(rewrite Yq by lia;lia)Tail)as(_&Keep).
rewrite Keep,Other;[exact(Fields i w In)|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
+pose proof Layout as(L1&L2&L3&L4&L5);pose proof Ord as(O1&O2);cbn in L2,L3,L4.
assert(Au2:scratch_below u fp ord).
{ exists ord;rewrite Gu;change(globals pre)with(globals z);split;[rewrite G,!FLOOKUP_UPDATE;auto|split;[exact Cur|lia]]. }
destruct(Yczb u last fp ord child tab ret Mu Au2 Eu Room ltac:(lia)Tail)as(Last2&_).
exact Last2.
- intros(w&End).
assert(Gempty:FLOOKUP(globals last)(strlit "evm_empty")=FLOOKUP(globals u)(strlit "evm_empty")).
{ refine(YbU _ _(YbM _ 1)YczZ _ u last _(proj1 Mu)Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals last)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
assert(Ar:scratch_below u fp child)by(destruct Au as(x&X&Y&H);exists x;split;[exact X|split;[exact Y|lia]]).
change(memory last(child+n2w 136)%w=panSem.Word tab).
rewrite(Ycza u last fp child(child+n2w 136)%w ret Mu Ar(ex_intro _ w End)Eu).
+exact Pub.
+intros k[<-|[]];exists msg;unfold Ya;rewrite L;exact Mw.
+split;[rewrite Yq by lia;lia|reflexivity].
+exact Tail.
Qed.
Theorem Yf8k {F}(s t:state 64 F)msg ret:mapped s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\YeK(w2n child)(globals t) /\Yer child/\Yf8i t child.
Proof.
apply(YcO9 Yf8i).
apply(YcO8 _ 4 after_bitmap eq_refl eq_refl).
exact Yf8j.
Qed.
  Theorem Yf8l {F} (s t:state 64 F)parent kind msg ret:mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec tab fp,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ Yer child/\ FLOOKUP(globals t)YCE=Some(ValWord fp) /\w2n tab+88<=w2n child/\(empty_word t ->Yl t child 136=panSem.Word tab) /\ (scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true/\aligned 3 nodes=true/\YsR tab keys nodes ord child 24 4/\ (forall i w,List.In(i,w)(Y7r keys nodes ord) ->Yl t tab i=panSem.Word w) /\w2n rec+104<=w2n ord).
Proof.
intros Map Ev Cont K Msg E.
destruct(YbqZ s t ret(proj1 Map)E)as(_&saved&CurSaved&EndOrder).
destruct(YaXU s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(Yf8k entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&tab&fp& (sp&Fp&Sp&Ord) &Head&Fresh&Pub).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y2k _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Fl:exists fl,(exists sp',FLOOKUP(globals u)YCE=Some(ValWord fp) /\FLOOKUP(globals u)scratch_key=Some(ValWord sp') /\w2n fp<=w2n sp'<=w2n fl) /\ w2n fl<=w2n tab/\(scratchStart<=w2n fp ->exists keys nodes ord,fl=ord/\aligned 3 tab=true/\aligned 3 nodes=true/\YsR tab keys nodes ord child 24 4/\ (forall i w,List.In(i,w)(Y7r keys nodes ord) ->Yl u tab i=panSem.Word w))).
{ destruct(N.le_gt_cases scratchStart(w2n fp))as[Floor|No].
- destruct(Fresh Floor)as(keys&nodes&ord&At&An&Geom&Fields& (sp2&Fp2&Sp2&Ord2)).
exists ord;split;[exists sp2;exact(conj Fp2(conj Sp2 Ord2))|split;[unfold YsR in Geom;cbn in Geom;lia|]].
intros _;exists keys,nodes,ord;auto.
- exists tab;split;[exists sp;exact(conj Fp(conj Sp Ord))|split;[lia|intros H;lia]]. }
destruct Fl as(fl& (sp' &Fpu&Spu&Ordu) &FlTab&FlFresh).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n fl) /\ (forall a,w2n fl<=w2n a ->memory z a=memory u a)).
{ apply(YcOB v z fl child parent kind msg ret Cv(ex_intro _ fp(ex_intro _ sp' (conj Fpu(conj Spu Ordu)))) (YaXS _ _ _ _(Cont:Yrz entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as((ptr&Cur&Gap) &Keep).
change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord saved))in CurSaved.
rewrite Cur in CurSaved;injection CurSaved as<-.
pose proof(proj1 Cells)as Room.
assert(Gfp:FLOOKUP(globals z)YCE=FLOOKUP(globals v)YCE).
{ refine(YbU _ _(YbM _ 4)YaMZ _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child,ptr,tab,fp;split;[exact Result|split;[exact Global|split;[exact Cur|split;[lia|split;[exact Cells|]]]]].
split;[exact(eq_trans Gfp Fp)|split;[exact Head|split]].
- intros(w&End).
assert(G:FLOOKUP(globals z)(strlit "evm_empty")=FLOOKUP(globals v)(strlit "evm_empty")).
{ refine(YbU _ _(YbM _ 4)YaMZ _ v z _ Cv Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals z)(strlit "evm_empty")=Some(ValWord w))in End;rewrite G in End.
change(memory z(child+n2w 136)%w=panSem.Word tab);rewrite Keep;[apply Pub;exists w;exact End|rewrite Yq by lia;lia].
- intros Floor;destruct(FlFresh Floor)as(keys&nodes&ord& -> &At&An&Geom&Fields).
exists keys,nodes,ord;split;[exact At|split;[exact An|split;[exact Geom|split;[|exact Gap]]]].
intros i w In;pose proof In as Bound;assert(i<=80)by(unfold Y7r in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as<- <-;lia).
change(memory z(tab+n2w i)%w=panSem.Word w);rewrite Keep;[exact(Fields i w In)|rewrite Yq by lia;lia].
Qed.
End Q3T.
Module Qgb.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QZ Qaa Qar QkO Qf0.
Import alignment.
Import Qap Qc8 QIY Qch QbQ.
Import ProtectedGlobal.
Import QP5 QDa Q4G QE1 QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ QQ Qa7 Qap Qaa.
Import QbQ Qch ProtectedGlobal Qab.
Import QP5 QDa.
Import Parameters.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QZ Qaa Qar QkO Qf0.
Import alignment.
Import Qap Qc8 QQ QIY Qch QbQ.
Import ProtectedGlobal.
Import QP5 QDa QE1.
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
Import QAw QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qc8 Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ QbQ Qaa Qab QbP QaH Qbb Qaf QG.
Import SourceSemantics.
Import Qah Qc8 Qch QbQ QbP QP5 Qar QaS QnC QKh QE1 QDa.
Import Q5v QOd QIv QCn QaQ Qae.
Import QwM Q3T.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YEa {F}(s:state 64 F)(p r:word 64):=exists tab keys nodes ord cap size stride,Yl s p 136=panSem.Word tab/\YnX s tab keys nodes ord cap size stride/\ YsR tab keys nodes ord p stride cap/\YjJ s p(Yzu s tab p) /\ w2n r+104<=w2n ord/\(forall l,Yl s p 88=panSem.Word l ->w2n tab+88<=w2n l).
Lemma Yf8m {F}(s:state 64 F)p r:YEa s p r ->owned_packet s p.
Proof. intros(tab&keys&nodes&ord&cap&size&stride&A&B&C&D&_&_);exists tab,keys,nodes,ord,cap,size,stride;auto. Qed.
  Local Transparent Yi.
Theorem Yf8n input ctxt s0 k s t kind msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->YZ t ->empty_word t ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yer child/\ (w2n child<=scratchEnd ->YEa t child rec).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=Yi)by(change(code s0=Yi);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(YN _ _ Code _ _ At)|rewrite(YbH _ _ _ _ At);exact(YQ _ _ _ D)]).
assert(Prev:Yrz s)by(apply(Ye8 input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(Ye8 input ctxt s0 k _ _ _(strlit "ev")D At ltac:(cbn;auto))as(parent&Ev).
destruct(Yf8l s t parent kind msg ret M Ev Prev Kind Msg Run)as(child&rec&tab&f& -> &_&Cur&_&Cells&Key&Ext&Pub&Fresh).
destruct(Yf8Q s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run Empty)as(c&Eq&_& (l&data&tab' &L88&L0&L136&Ord)).
injection Eq as<-.
rewrite(Pub Empty)in L136;injection L136 as<-.
destruct(YcOD s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run)as(c&rec' &Eq&_&_&_&_& (l' &data' & (fp' &Below) &D32&L24&G88&G0&G8&G16)).
injection Eq as<-.
rewrite G88 in L88;injection L88 as<-;rewrite G0 in L0;injection L0 as<-.
pose proof Arena as(hp&fp&sp& (Hpg&Fp&Sp) & (Lo&HpHi&Low&_)).
change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord f))in Key;rewrite Fp in Key;injection Key as<-.
destruct Below as(sp' &Fp' &Sp' &Le);change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Fp';rewrite Fp in Fp';injection Fp' as<-.
assert(Heap:YaJ sourceBase(globals t))by(exists hp;split;[exact Hpg|split;[exact Lo|rewrite YGa,<-YeUx;exact HpHi]]).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
exists child,rec;split;[reflexivity|split;[exact Cur|split;[exact Cells|]]].
intros Hi.
destruct(Fresh Low)as(keys&nodes&ord&Al&An&Order&Fields&Rb).
pose proof(Yf6V t tab keys nodes ord child Mt Order Fields Al An Hi Heap)as R.
pose proof(proj1 Cells)as Room.
pose proof(Y9S t child hp tab keys nodes ord 4 20 24 Hpg R Order)as Band.
exists tab,keys,nodes,ord,4,20,24;split;[exact(Pub Empty)|split;[exact R|split;[exact Order|split;[|split;[exact Rb|]]]]].
2:{ intros l2 L2;rewrite G88 in L2;injection L2 as<-;lia. }
exists l',data',0,4;split;[exact G88|split;[exact(conj G0(conj G8 G16))|]].
split;[lia|split;[exact L24|split;[lia|split;[lia|split;[lia|]]]]].
pose proof Ord as Tab.
intros x Px Wx.
assert(Wl:w2n data'<=w2n x).
{ destruct Wx as[(i&I& ->)|(Wl&_)];[|exact Wl].
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia. }
destruct Px as[->|[->|B]].
- rewrite Yq in Wl by lia;destruct Wx as[(i&I&E)|(_&Wh)].
+apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in E by lia;lia.
+rewrite Yq in Wh by lia;lia.
- rewrite Yq in Wl by lia;destruct Wx as[(i&I&E)|(_&Wh)].
+apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in E by lia;lia.
+rewrite Yq in Wh by lia;lia.
- destruct(Band x B)as[H|H];lia.
Qed.
  Lemma Yf8o {F}(s:state 64 F)parent hp tab ok onodes oo oc size stride:Yn s hp ->YnX s tab ok onodes oo oc size stride ->YsR tab ok onodes oo parent stride oc ->forall a,YTO s tab a ->w2n a+8<=w2n hp \/w2n oo<=w2n a.
Proof.
intros Hp(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place) (Low&OEnd&NEnd&KEnd&Tab)a[Header|(ns&c&Small&V&C&Range)].
- right;lia.
- pose proof Lay as(_&_&_&_&_&_&_&_&_& (_&V40) &_).
assert(V80:Yl s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
assert(VN:Yl s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as<-;subst c.
destruct Place as[(_& -> &_& -> &L&_)|(_&_&End&h&H&Bound&_)].
+right;lia.
+left;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as<-;lia.
Qed.
Theorem Yf8p {F}(s:state 64 F)p r hp:YEa s p r ->Yn s hp ->YH p ->forall a,YeP s p a ->w2n a+8<=w2n hp \/w2n r+104<=w2n a.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh)Hp(Pf&Roof&_)a A.
change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
assert(Off:forall i,i<=136 ->w2n(p+n2w i)%w=w2n p+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct A as[(t' &T' &D)|(l&L&i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Yf8o s p hp tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;lia].
- pose proof(Lh l L)as Tl.
destruct Own as(l' &data&count&c&L' &_&Sl&Lp&_).
rewrite L in L';injection L' as<-.
right;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qgb.
Module QbAt.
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
Import QT QU QQ QdH.
Import asm.
Import panLang.
Import Qbq QoT Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap QIY Qbq.
Import ProtectedGlobal.
Import QP5 Q4G QE1 QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QZ QQ Qa7 Qap Qaa.
Import Qbq ProtectedGlobal Qab.
Import QP5.
Import Parameters.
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
Import QT QU QQ QdH.
Import asm.
Import panLang.
Import Qbq QoT Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap QQ QIY Qbq.
Import ProtectedGlobal.
Import QP5 QE1.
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
Import QAw QZ QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaH.
Import SourceSemantics.
Import QP5 QnC QE1.
Import QaQ.
Import QwM Qgb QbAq Qad Qae QIv QKh QCn Qbq Qc6 QaS Qfs.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yf8q:=map strlit["memcpy";"lst_push"].
Definition Yf8r:=fold_left YrI Yf8q YPq.
Example log_heap_checked:arena_check Yf8r(Yh guestFn_log_append)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yf8s {F} low:@Yb6z(YaJ low)F(Yh guestFn_log_append).
Proof.
refine(Yqo _(Yts low)_ _ _ log_heap_checked).
exact(Yp4 YrI(@YtF(YaJ low)F) (@YE3(YaJ low)(Yts low)F)Yf8q YPq(YbJn low)).
Qed.
Lemma Yf8t {F}(s:state 64 F)p(P Q:footprint): (forall a,Q a ->P a) ->YjJ s p P ->YjJ s p Q.
Proof.
intros Sub(l&data&count&cap&A&B&C&D&E&G&H&Disj);exists l,data,count,cap.
repeat(split;[assumption|]);intros x Qx W;exact(Disj x(Sub x Qx)W).
Qed.
  Theorem active_log_packet {F}(s t:state 64 F)ev rec entry cursor rv:YEa s ev rec ->mapped s ->YH ev ->Yn s cursor ->w2n cursor<=w2n Yy ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YEa t ev rec.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh)M Fr Hp Lim E Log Run.
set(P:=Yzu s tab ev).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y9S s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf8b s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(Own' &Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals t))by(intros low A;exact(Yf8s low s t _ M A Run I)).
assert(Bd:forall a,YTO s tab a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;exact A).
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ev);lia).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yl;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact(YWM s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|]]]].
- apply(Yf8t t ev P);[|exact Own'].
intros a A;exact(proj1(Yf8g s t tab ev Room Bd a)A).
- intros l L;apply Lh;unfold Yl in L|-*;rewrite Keep in L by(left;reflexivity);exact L.
Qed.
End QbAt.
Module QNW.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgw QTw QQK QvO QaQ Qae Qad QQ Qaa QaO QaK QZ QT QN Qbg.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YEh {F}(s:state 64 F)l(P:footprint):=exists hp data n cap,Yn s hp/\YeR s l data n cap/\0<cap/\n<=cap/\w2n l+24<=w2n data/\ w2n data+8*cap<=w2n hp<=w2n Yy/\forall a,P a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\ (w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).
Theorem Yf8u {F}(s z t:state 64 F)l P key e rv value:mapped s ->YEh s l P ->evaluate(Yh guestFn_lst_push,YN1 s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->YEh t l P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M(hp&data&n&cap&Heap&Words&Pos&Size&Header& (End&Limit) &Sep)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
assert(Protected:YcNj s l P).
{ apply(YdUk s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_&Head&Buffer);apply(f_equal w2n)in Eq.
+rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off&In&Eq)|(Over&_)];destruct(Sep a A)as(Old&Head&_);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot&Value&Other).
destruct(Ye9I(YN1 s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdUl s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
injection Value as<-.
intros writer Val Write.
destruct(YbT writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_&_&Keep).
assert(Shape:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n(if n<?cap then hp else Yac hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test; [apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' &Size' &Head' &End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt(if n<?cap then hp else Yac hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists(if n<?cap then hp else Yac hp(n2w(8*cap*2))),base,(n+1),capacity;split.
+unfold Yn;rewrite(proj2(Ybr _ _ _ _ Write));exact Frontier.
+split.
*destruct New as(B' &N' &K');unfold YeR,Yl in*.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by(pose proof(w2n_lt base);lia);lia.
*split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&HD&DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away&Before);rewrite(Keep a Away);exact Before.
Qed.
End QNW.
Module QPQ.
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
Import QT QU QQ QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap QIY.
Import ProtectedGlobal.
Import QP5 QDa Q4G QE1 QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QZ QQ Qa7 Qap Qaa.
Import ProtectedGlobal Qab.
Import QP5 QDa.
Import Parameters.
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
Import QT QU QQ QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap QQ QIY.
Import ProtectedGlobal.
Import QP5 QDa QE1.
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
Import QAw QZ QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaH.
Import SourceSemantics.
Import QP5 QDa.
Import QaQ Qgw.
Import Qad Qae QIv QCn QaS QjR.
Import Q6u QbAn QE1 QD6 QnC.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yf8v {F}(s:state 64 F)(p tab:word 64)stride:=forall l data c,Yl s p 88=panSem.Word l ->Yl s l 0=panSem.Word data ->Yl s l 16=panSem.Word(n2w c) ->c<dimword 64 -> (scratchStart<=w2n data ->w2n tab+88<=w2n data) /\ (w2n data<scratchStart ->forall i,i<c ->YaJ(w2n data+8*i+8)(globals s) /\YOJ s tab stride(n2w(w2n data+8*i))).
Lemma Yf8w {F}(s:state 64 F)tab ok on oo oc size stride(a x ns:word 64)c:YnX s tab ok on oo oc size stride ->YOJ s tab stride a ->w2n a<=w2n x<w2n a+8 ->c<134217728 ->Yl s tab 40=panSem.Word ns ->Yl s tab 80=panSem.Word(n2w c) ->w2n ns<=w2n x ->w2n x<w2n ns+(c+1)*32 ->False.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &_)Clear Ax Small N40 C80 Lo Hi.
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&_&_&Os).
destruct(Clear keys ns ord c(proj2 Ks)N40(proj2 Os)C80 Small)as(_&Apart&_).
unfold Yuk in Apart;lia.
Qed.
Lemma ready_heap {F}(s:state 64 F)tab ok on oo oc size stride:YnX s tab ok on oo oc size stride ->exists hp,Yn s hp/\w2n hp<=w2n Yy.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&_&_&_&_&_&_&_&_&_&_&_&_&_& (hp&H&_&B) &_).
exists hp;split;[exact H|exact B].
Qed.
Theorem Yf8x {F}(s t:state 64 F)ev tab keys nodes ord cap size stride b value ret:Yl s ev 136=panSem.Word tab ->YnX s tab keys nodes ord cap size stride ->YsR tab keys nodes ord ev stride cap ->YjJ s ev(Yzu s tab ev) ->(forall l,Yl s ev 88=panSem.Word l ->w2n tab+88<=w2n l) ->Yf8v s ev tab stride ->mapped s ->YH ev ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yl t ev 136=panSem.Word tab/\YnX t tab keys nodes ord cap size stride/\ YjJ t ev(Yzu t tab ev) /\(forall l,Yl t ev 88=panSem.Word l ->w2n tab+88<=w2n l) /\ Yf8v t ev tab stride.
Proof.
intros P136 R Order Own Lh Clear M Fr T K V Run.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(Yf6Q s t tab keys nodes ord b cap size stride value ret R M T K V Run)as(Rt&Dom).
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(w2n_lt ev)as Evb.
change(w2n Yy)with scratchStart in*.
assert(Keep:forall a,w2n tab+88<=w2n a ->memory t a=memory s a).
{ intros a A;apply(Yf6R s t tab keys nodes ord b a cap size stride value ret R M T K V Run).
- change(w2n Yy)with scratchStart;lia.
- unfold YGl,Yuk;repeat split;right;lia. }
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(K88:Yl t ev 88=Yl s ev 88)by(unfold Yl;apply Keep;rewrite Off by lia;lia).
assert(K136:Yl t ev 136=Yl s ev 136)by(unfold Yl;apply Keep;rewrite Off by lia;lia).
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals t))by(intros low A;exact(YIQ low s t _ M A Run I)).
destruct Own as(l&data&count&c&L88& (V0&V8&V16) &Sl&Lp&Pos&Fit&Span&Disj).
pose proof(Lh l L88)as Tl.
assert(KL:forall i,i<=16 ->Yl t l i=Yl s l i)by(intros i I;unfold Yl;apply Keep;rewrite Yq by lia;lia).
assert(ClearT:Yf8v t ev tab stride).
{ intros l' d' c' A88 A0 A16 Cb;rewrite K88 in A88;rewrite L88 in A88;injection A88 as<-.
rewrite KL in A0,A16 by lia.
destruct(Clear l d' c' L88 A0 A16 Cb)as(Sc&Hp);split;[exact Sc|].
intros Low i Ri;destruct(Hp Low i Ri)as(Al&Cl);split;[exact(Mono _ Al)|].
apply(Yf87 s t tab keys nodes ord b _ cap size stride value ret R M T K V Run);[|exact Cl].
rewrite w2n_n2w,N.mod_small;[exact Al|destruct Al as(h&_&Hb&Hl);change(w2n Yy)with 2952790016 in Hl;change(dimword 64)with 18446744073709551616;lia]. }
destruct(ready_heap t tab keys nodes ord cap size stride Rt)as(hp2&Hp2&HpHi).
change(w2n Yy)with scratchStart in HpHi.
split;[unfold Yl in*;rewrite K136;exact P136|split;[exact Rt|split;[|split;[|exact ClearT]]]].
- exists l,data,count,c;split;[rewrite K88;exact L88|split;[unfold YeR;rewrite !KL by lia;exact(conj V0(conj V8 V16))|]].
repeat(split;[assumption|]).
intros x Px Wx.
destruct Px as[->|[->|B]];[exact(Disj _(or_introl eq_refl)Wx)|exact(Disj _(or_intror(or_introl eq_refl))Wx)|].
assert(Lx:w2n tab+88<=w2n x \/(w2n data<scratchStart/\w2n data<=w2n x<w2n data+8*c)).
{ destruct Wx as[(i&I& ->)|(Wl&Wh)].
- left;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
- destruct(N.le_gt_cases scratchStart(w2n data))as[Sd|Hd].
+left;pose proof(proj1(Clear l data c L88 V0 V16 ltac:(change(dimword 64)with 18446744073709551616;lia))Sd);lia.
+right;lia. }
destruct Lx as[Hi|(Hd&Lo&Hi)].
+destruct(Y9S t ev hp2 tab keys nodes ord cap size stride Hp2 Rt Order x B)as[H|H];lia.
+set(i:=(w2n x-w2n data)/8).
assert(Ix:8*i<=w2n x-w2n data<8*i+8)by(unfold i;pose proof(N.div_mod(w2n x-w2n data)8 ltac:(lia));pose proof(N.mod_lt(w2n x-w2n data)8 ltac:(lia));lia).
assert(Ic:i<c)by(unfold i in*;lia).
destruct(proj2(ClearT l data c ltac:(rewrite K88;exact L88)ltac:(rewrite KL by lia;exact V0)ltac:(rewrite KL by lia;exact V16)ltac:(change(dimword 64)with 18446744073709551616;lia))Hd i Ic)as((h&Hh&Hb) &Cl).
change(w2n Yy)with scratchStart in Hb.
assert(Aw:w2n(n2w(w2n data+8*i):word 64)=w2n data+8*i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
destruct B as[Hdr|(ns&c2&Small&N40&C80&Rlo&Rhi)].
*lia.
*apply(Yf8w t tab keys nodes ord cap size stride _ x ns c2 Rt Cl ltac:(rewrite Aw;lia)Small N40 C80 Rlo Rhi).
- intros l' A;rewrite K88 in A;exact(Lh l' A).
Qed.
End QPQ.
Module QbAu.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Import QoT Qax Qam QaO Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap QIY Qax.
Import ProtectedGlobal.
Import QP5 QDa Q4G QE1 QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Qax QaO Qam QQ Qa7 Qap Qaa.
Import ProtectedGlobal Qab.
Import QP5 QDa.
Import Parameters.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Import QoT Qax Qam QaO Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap QQ QIY Qax.
Import ProtectedGlobal.
Import QP5 QDa QE1.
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
Import QAw Qam QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaH QaA.
Import SourceSemantics.
Import QP5 QDa.
Import QaQ.
Import QbAq QIv QCn QaS.
Import QbAt Q6u QE1 QD6 QnC.
Import QN QT QU Qam QZ QaO Qa7 QmZ QvO QaA QQ Qax QTw Qae Qad Qaa Qat QPQ QbAY Qny.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem Yf8y {F}(s t:state 64 F)ev l hp n cap rv:mapped s ->Ya s(strlit "e")ev ->Yl s ev 88=panSem.Word l ->Yl s l 8=panSem.Word(n2w n) ->Yl s l 16=panSem.Word(n2w cap) ->n<=cap ->16*cap<dimword 64 ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->exists stop,Yn t stop/\w2n hp+(if n<?cap then 0 else 16*cap)<=w2n stop<=w2n Yy.
Proof.
intros M E List Len K Fit Size H Limit Run.
pose proof(proj1 M:code s=Yi)as C.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&slot&z&last&Args&Look&Call&Body& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YsQ s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Put&End);apply Yqg in End;subst last.
destruct(Ye9I(YN1 s l)z l hp n cap 8 slot M H Limit ltac:(change(dimword 64)with 18446744073709551616 in*;lia)Fit ltac:(change(dimword 64)with 18446744073709551616 in*;lia)eq_refl eq_refl Len K Call)as(Frontier&Gain).
exists(if n<?cap then hp else Yac hp(n2w(8*cap*2)));split.
- unfold Yn in*;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(if n<?cap then hp else Yac hp(n2w(8*cap*2))))).
rewrite(proj2(Ybr _ _ _ _ Put));exact Frontier.
- destruct(n<?cap);lia.
Qed.
  Lemma Yf8z {F}(s:state 64 F)tab ok on oo oc size stride p hp a:YnX s tab ok on oo oc size stride ->YsR tab ok on oo p stride oc ->Yn s hp ->w2n hp<=w2n a ->w2n a+8<=scratchStart ->YOJ s tab stride a.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place) (S1&S2&S3&S4&S5)Hp Lo Up k n o c Kc Nc' Oc Cc Small.
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
rewrite(proj2 Ks)in Kc;rewrite(proj2 Ns)in Nc';rewrite(proj2 Os)in Oc.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in Cc.
injection Kc as<-;injection Nc' as<-;injection Oc as<-;injection Cc as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia).
subst c;unfold Yuk.
destruct Place as[(Ek&En&Eo&Ec&_&_)|(Sk&KE&NO&h&H&Bound&_)].
- subst;lia.
- change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as<-;lia.
Qed.
Theorem Yf90 {F}(s t:state 64 F)ev tab keys nodes ord cap size stride entry cursor rv:Yl s ev 136=panSem.Word tab ->YnX s tab keys nodes ord cap size stride ->YsR tab keys nodes ord ev stride cap ->YjJ s ev(Yzu s tab ev) ->Yf8v s ev tab stride ->mapped s ->YH ev ->Yn s cursor ->w2n cursor<=w2n Yy ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->Yf8v t ev tab stride.
Proof.
intros P136 R Order Own Clear M Fr Hp Lim E Log Run.
set(P:=Yzu s tab ev).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1&O2&O3&O4&O5).
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y9S s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf8b s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(_&Keep).
assert(Hdr:forall i,i<88 ->Yl t tab i=Yl s tab i).
{ intros i I;unfold Yl;apply Keep;right;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Tr:forall a,YOJ s tab stride a ->YOJ t tab stride a).
{ intros a C k n o c K N O Cc Small;rewrite !Hdr in K,N,O,Cc by lia;exact(C k n o c K N O Cc Small). }
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals t))by(intros low A;exact(Yf8s low s t _ M A Run I)).
destruct Own as(l&data&count&c&L88& (V0&V8&V16) &Sl&Lp&Pos&Fit&Span&Disj).
assert(Size:16*c<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf77 s t ev entry l data cursor count c rv M Hp Lim ltac:(change(w2n Yy)with scratchStart;exact Sl)Pos Fit Span ltac:(change(dimword 64)with 18446744073709551616;lia)Size E Log L88(conj V0(conj V8 V16))Run)as(Header&Count&End&Stored&Grew).
destruct(Yf8y s t ev l cursor count c rv M E L88 V8 V16 Fit Size Hp Lim Run)as(stop&Hs&Gain).
intros l' d' c' A88 A0 A16 Cb.
assert(Ll:l'=l).
{ unfold Yl in A88;rewrite Keep in A88 by(left;reflexivity);change(Yl s ev 88=panSem.Word l')in A88;rewrite L88 in A88;injection A88 as<-;reflexivity. }
subst l'.
destruct Header as(H0&H8&H16).
rewrite H0 in A0;injection A0 as<-.
change(w2n Yy)with scratchStart in*.
destruct(count<?c)eqn:Room.
- assert(H16':Yl t l 16=panSem.Word(n2w c))by exact H16;rewrite H16' in A16.
assert(Ec:(n2w c:word 64)=n2w c')by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in*;lia);subst c'.
destruct(Clear l data c L88 V0 V16 ltac:(change(dimword 64)with 18446744073709551616;lia))as(Sc&Hc);split;[exact Sc|].
intros Low i Ri;destruct(Hc Low i Ri)as(Al&Cl);exact(conj(Mono _ Al)(Tr _ Cl)).
- assert(H16':Yl t l 16=panSem.Word(n2w(2*c)))by exact H16;rewrite H16' in A16.
specialize(Grew eq_refl);change(w2n Yy)with scratchStart in Grew.
assert(Ec:(n2w(2*c):word 64)=n2w c')by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in*;lia);subst c'.
split;[intros Bad;lia|intros _ i Ri].
split.
+exists stop;split;[exact Hs|split;[lia|change(w2n Yy)with scratchStart;lia]].
+apply Tr;apply(Yf8z s tab keys nodes ord cap size stride ev cursor _ R Order Hp);rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbAu.
Module Qs7.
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
Import QT QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import Qap QIY.
Import ProtectedGlobal.
Import QP5 Q4G QE1.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qa7 Qap.
Import ProtectedGlobal Qab.
Import QP5.
Import Parameters.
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
Import QT QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import Qap QIY.
Import ProtectedGlobal.
Import QP5 QE1.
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
Import QAw QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH.
Import SourceSemantics.
Import QP5 QnC QE1.
Import QaQ.
Import Qbu.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Ymh root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->forall p r,List.In(p,r)tail ->w2n ev+280<=w2n r/\YH p.
Proof.
intros N;remember((ev,rec)::tail)as fs eqn:E;revert ev rec tail E.
induction N as[ev0 root Frame Gap|root stack parent prev tail0 child rec0 Old IH Frame Below Gap];intros ev rec tail E;injection E as E1 E2 E3;subst;[intros p r[]|].
pose proof(YaK _ _ _ Old)as((Fp&Pg&_) &_).
intros p r[Eq|In];[injection Eq as<- <-;split;[exact Below|exact Fp]|].
destruct(IH parent prev tail0 eq_refl p r In)as(Hi&Fr);split;[lia|exact Fr].
Qed.
  End Qs7.
Module QfB.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QZ Qaa Qar QkO Qf0.
Import alignment.
Import Qap Qc8 QIY Qch QbQ.
Import ProtectedGlobal.
Import QP5 QDa Q4G QE1 QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ QQ Qa7 Qap Qaa.
Import QbQ Qch ProtectedGlobal Qab.
Import QP5 QDa.
Import Parameters.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QZ Qaa Qar QkO Qf0.
Import alignment.
Import Qap Qc8 QQ QIY Qch QbQ.
Import ProtectedGlobal.
Import QP5 QDa QE1.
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
Import QAw QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qc8 Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ QbQ Qaa Qab QbP QaH Qbb Qaf QG.
Import SourceSemantics.
Import Qah Qc8 Qch QbQ QbP QP5 Qar QDa Qbv.
Import Q5v QOd QaQ Qgw.
Import QwM Qgb QbAq QIv QKh QCn QaS.
Import QbAt Q6u QE1 QnC.
Import QN QT QU QZ Qa7 QmZ QQ Qae Qad Qaa Qat.
Import QPQ QbAu Qs7 Qbu.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YcG {F}(s:state 64 F)(p r:word 64):=exists tab keys nodes ord cap size stride,Yl s p 136=panSem.Word tab/\YnX s tab keys nodes ord cap size stride/\ YsR tab keys nodes ord p stride cap/\YjJ s p(Yzu s tab p) /\ w2n r+104<=w2n ord/\(forall l,Yl s p 88=panSem.Word l ->w2n tab+88<=w2n l) /\Yf8v s p tab stride.
Lemma YfC {F}(s:state 64 F)p r:YcG s p r ->YEa s p r.
Proof. intros(tab&keys&nodes&ord&cap&size&stride&A&B&C&D&E&G&_);exists tab,keys,nodes,ord,cap,size,stride;auto 8. Qed.
Lemma Yf91 {F}(s t:state 64 F)tab stride a: (forall i,i<88 ->Yl t tab i=Yl s tab i) ->YOJ s tab stride a ->YOJ t tab stride a.
Proof. intros Hdr C k n o c K N O Cc Small;rewrite !Hdr in K,N,O,Cc by lia;exact(C k n o c K N O Cc Small). Qed.
Theorem YoF {F}(s t:state 64 F)p r:YcG s p r ->memaddrs t=memaddrs s -> (forall low,YaJ low(globals s) ->YaJ low(globals t)) -> (forall a,YeP s p a ->memory t a=memory s a) ->YcG t p r.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order& (l&data&count&c&P88& (V0&V8&V16) &Rest) &Rb&Lh&Clear)Dom Mono Keep.
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(Del:forall a,Yzu s tab p a ->memory t a=memory s a)by(intros a A;apply Keep;left;exists tab;exact(conj P136 A)).
assert(Bd:forall a,YTO s tab a ->memory t a=memory s a)by(intros a A;apply Del;right;right;exact A).
assert(Hd:forall i,List.In i[0;8;16] ->Yl t l i=Yl s l i)by(intros i I;unfold Yl;apply Keep;right;exists l;split;[exact P88|exists i;split;[exact I|reflexivity]]).
assert(Hdr:forall i,i<88 ->Yl t tab i=Yl s tab i)by(intros i I;unfold Yl;apply Bd;left;rewrite Yq by lia;lia).
assert(K88:Yl t p 88=Yl s p 88)by(unfold Yl;apply Del;left;reflexivity).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yl;rewrite Del by(right;left;reflexivity);exact P136|].
split;[exact(YWM s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|split]]]].
- exists l,data,count,c;split;[rewrite K88;exact P88|].
split;[unfold YeR;rewrite !Hd by(cbn;auto);exact(conj V0(conj V8 V16))|].
destruct Rest as(Sl&Lp&Pos&Fit&Span&Disj).
repeat(split;[assumption|]).
intros x Px Wx;apply(Disj x);[apply(proj1(Yf8g s t tab p Room Bd x));exact Px|exact Wx].
- intros l' L;rewrite K88 in L;exact(Lh l' L).
- intros l' d' c' A88 A0 A16 Cb;rewrite K88,P88 in A88;injection A88 as<-.
rewrite Hd in A0,A16 by(cbn;auto).
destruct(Clear l d' c' P88 A0 A16 Cb)as(Sc&Hc);split;[exact Sc|].
intros Lo i Ri;destruct(Hc Lo i Ri)as(Al&Cl);exact(conj(Mono _ Al)(Yf91 s t tab stride _ Hdr Cl)).
Qed.
  Theorem Yf92 {F}(s t:state 64 F)ev rec entry cursor rv:YcG s ev rec ->mapped s ->YH ev ->Yn s cursor ->w2n cursor<=w2n Yy ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->YcG t ev rec.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Clear)M Fr Hp Lim E Log Run.
pose proof(Yf90 s t ev tab keys nodes ord cap size stride entry cursor rv P136 R Order Own Clear M Fr Hp Lim E Log Run)as ClearT.
set(P:=Yzu s tab ev).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y9S s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf8b s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(Own' &Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals t))by(intros low A;exact(Yf8s low s t _ M A Run I)).
assert(Bd:forall a,YTO s tab a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;exact A).
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ev);lia).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold Yl;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact(YWM s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|split;[|exact ClearT]]]]].
- apply(Yf8t t ev P);[|exact Own'].
intros a A;exact(proj1(Yf8g s t tab ev Room Bd a)A).
- intros l L;apply Lh;unfold Yl in L|-*;rewrite Keep in L by(left;reflexivity);exact L.
Qed.
Theorem Yf93 {F}(s t:state 64 F)ev rec b value ret:YcG s ev rec ->mapped s ->YH ev ->Ya s(strlit "t")(load_table(memory s)ev 136) ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcG t ev rec.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Clear)M Fr T K V Run.
assert(Tt:Ya s(strlit "t")tab)by(unfold load_table in T;change(theWord(Yl s ev 136))with(load_table(memory s)ev 136)in T;unfold load_table in T;change(memory s(ev+n2w 136)%w)with(Yl s ev 136)in T;rewrite P136 in T;exact T).
destruct(Yf8x s t ev tab keys nodes ord cap size stride b value ret P136 R Order Own Lh Clear M Fr Tt K V Run)as(P' &R' &Own' &Lh' &Clear').
exists tab,keys,nodes,ord,cap,size,stride;auto 8.
Qed.
  Local Transparent Yi.
Theorem Yf94 input ctxt s0 k s t kind msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->YZ t ->empty_word t ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yer child/\ (w2n child<=scratchEnd ->YcG t child rec).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=Yi)by(change(code s0=Yi);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(YN _ _ Code _ _ At)|rewrite(YbH _ _ _ _ At);exact(YQ _ _ _ D)]).
assert(Prev:Yrz s)by(apply(Ye8 input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(Ye8 input ctxt s0 k _ _ _(strlit "ev")D At ltac:(cbn;auto))as(parent&Ev).
destruct(Yf8n input ctxt s0 k s t kind msg ret D At Kind Msg Run Arena Empty)as(child&rec& -> &Cur&Cells&Pk).
destruct(Yf8Q s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run Empty)as(c&Eq&_& (l&data&tab' &L88&L0&L136&Ord)).
injection Eq as<-.
destruct(YcOD s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run)as(c&rec' &Eq&_&_&_&_& (l' &data' & (fp' &Below) &D32&L24&G88&G0&G8&G16)).
injection Eq as<-.
rewrite G88 in L88;injection L88 as<-;rewrite G0 in L0;injection L0 as<-.
pose proof Arena as(hp&fp&sp& (Hpg&Fp&Sp) & (Lo&HpHi&Low&_)).
destruct Below as(sp' &Fp' &Sp' &Le);change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Fp';rewrite Fp in Fp';injection Fp' as<-.
exists child,rec;split;[reflexivity|split;[exact Cur|split;[exact Cells|]]].
intros Hi;destruct(Pk Hi)as(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh).
rewrite P136 in L136;injection L136 as<-.
exists tab,keys,nodes,ord,cap,size,stride;split;[exact P136|split;[exact R|split;[exact Order|split;[exact Own|split;[exact Rb|split;[exact Lh|]]]]]].
intros l2 d2 c2 A88 A0 A16 Cb;rewrite G88 in A88;injection A88 as<-;rewrite G0 in A0;injection A0 as<-.
split;[intros _;exact Ord|intros Bad;lia].
Qed.
  Definition YzI {F}(s:state 64 F)(tail:list(word 64*word 64)):=forall p r,List.In(p,r)tail ->YcG s p r.
Theorem Yf95 {F}(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->YzI s tail ->Yn s hp ->memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) -> (forall p r a,List.In(p,r)tail ->YeP s p a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YzI t tail.
Proof.
intros N Pk Hp Dom Mono High Heap p r In.
destruct(Ymh _ _ _ _ _ N p r In)as(Above&Fr).
apply(YoF s t p r(Pk p r In)Dom Mono).
intros a A;destruct(Yf8p s p r hp(YfC s p r(Pk p r In))Hp Fr a A)as[H|H].
- exact(Heap p r a In A H).
- apply High;lia.
Qed.
  Lemma Yf96 {F}(s:state 64 F)ev rec tail:YcG s ev rec ->YzI s tail ->YzI s((ev,rec)::tail).
Proof. intros A T p r[E|In];[injection E as<- <-;exact A|exact(T p r In)]. Qed.
End QfB.
Module Qmi.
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
Import QT QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap QIY.
Import ProtectedGlobal.
Import QP5 Q4G QE1 QaS.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QZ Qa7 Qap Qaa.
Import ProtectedGlobal Qab.
Import QP5.
Import Parameters.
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
Import QT QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import Qap QIY.
Import ProtectedGlobal.
Import QP5 QE1.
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
Import QAw QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qaa Qab QaH.
Import SourceSemantics.
Import QP5.
Import QaQ.
Import QwM Qgb QaS.
Import QE1 QnC.
Import QT QZ Qa7 QmZ Qae Qad Qaa Qat.
Import QPQ Qs7 Qbu.
Import QfB Qau.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YeY {F}(s:state 64 F)(p b:word 64)(len:N):=exists tab keys nodes ord cap,Yl s p 136=panSem.Word tab/\Yl s tab 32=panSem.Word keys/\Yl s tab 40=panSem.Word nodes/\ Yl s tab 48=panSem.Word ord/\Yl s tab 80=panSem.Word(n2w cap) /\cap<134217728/\w2n nodes<scratchStart/\ b=keys/\w2n keys+len=w2n ord+(cap+1)*8.
  Theorem YLi {F}(s:state 64 F)p r hp a:YEa s p r ->YH p ->Yn s hp ->YeP s p a ->w2n a+8<=w2n hp ->exists b len,YeY s p b len/\YD b len a.
Proof.
intros(tab&ok&on&oo&oc&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A Below.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof R as(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Order as(S1&S2&S3&S4&S5).
pose proof(ready_heap s tab ok on oo oc size stride R)as(h&Hh&HhLim).
unfold Yn in Hp,Hh;rewrite Hp in Hh;injection Hh as<-.
change(w2n Yy)with scratchStart in*.
pose proof(w2n_lt p)as Pb.
destruct A as[(t' &T' &D)|(l&L&i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|[Hdr|(ns&c&Small&V&C&Lo&Up)]]].
+exfalso;assert(w2n(p+n2w 88)%w=w2n p+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia);lia.
+exfalso;assert(w2n(p+n2w 136)%w=w2n p+136)by(apply Yq;change(dimword 64)with 18446744073709551616;lia);lia.
+exfalso;lia.
+pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yl s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia).
rewrite(proj2 Ns)in V;injection V as<-;subst c.
destruct Place as[(Ek&En&Eo&Ec&_&_)|(Sk&KE&NO&h2&H2&Bound&_)].
*exfalso;subst;lia.
*unfold Yn in Hp;rewrite Hp in H2;injection H2 as<-.
exists keys,(w2n ord+(cap+1)*8-w2n keys);split.
-- exists tab,keys,nodes,ord,cap;split;[exact P136|split;[exact(proj2 Ks)|split;[exact(proj2 Ns)|split;[exact(proj2 Os)|split;[exact V80|split;[exact Cb|split;[lia|split;[reflexivity|lia]]]]]]]].
-- unfold YD;lia.
- exfalso;destruct Own as(l' &data&count&c&L' &_&Sl&Lp&_).
rewrite L in L';injection L' as<-.
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
  Theorem Yf97 {F}(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->YzI s tail ->Yn s hp ->memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) -> (forall p r b len,List.In(p,r)tail ->YeY s p b len ->forall a,YD b len a ->memory t a=memory s a) ->YzI t tail.
Proof.
intros N Pk Hp Dom Mono High Seg.
apply(Yf95 s t root stack ev rec tail hp N Pk Hp Dom Mono High).
intros p r a In A Below.
destruct(Ymh _ _ _ _ _ N p r In)as(_&Fr).
destruct(YLi s p r hp a(YfC s p r(Pk p r In))Fr Hp A Below)as(b&len&Rs&Cw).
exact(Seg p r b len In Rs a Cw).
Qed.
End Qmi.
Module QbAv.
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
Import QT QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QZ QkO Qf0.
Import alignment.
Import Qap QIY.
Import ProtectedGlobal.
Import QP5 QDa Q4G QE1 QaS.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QZ Qa7 Qap.
Import ProtectedGlobal Qab.
Import QP5 QDa.
Import Parameters.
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
Import QT QdH.
Import asm.
Import panLang.
Import QoT Qa7 QmZ.
Import QZ QkO Qf0.
Import alignment.
Import Qap QIY.
Import ProtectedGlobal.
Import QP5 QDa QE1.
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
Import QAw QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH.
Import SourceSemantics.
Import QP5 QDa.
Import QaQ.
Import QaS.
Import QE1 QD6 QnC.
Import QT QZ Qa7 QmZ Qae Qad.
Import Qbu.
Import Qau Qat.
Import Q6u QeR QaJ.
Import Qmi QbAn Qbh.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem Yf98 {F}(s:state 64 F)(bs tx msg fence first hp:word 64)rows owns(p tab ok on oo:word 64)oc size stride:Ydn s hp owns rows ->Yn s hp ->w2n hp<=w2n Yy ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n fence ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n hp ->Yl s p 136=panSem.Word tab ->YnX s tab ok on oo oc size stride ->YsR tab ok on oo p stride oc -> (forall b len,YeY s p b len ->owns b len/\w2n msg+176<=w2n b) ->forall a,Yi1 bs tx msg rows a ->YaJ(w2n a+8)(globals s) /\YOJ s tab stride a.
Proof.
intros Gr Hp Lim B1 B2 B3 B4 B5 P136 R Order Res a A.
assert(Below:w2n a+8<=w2n hp).
{ destruct A as[Bc|[Tc|[Mc|(r&b&len&I&Seg&W)]]];unfold YD in*;try lia.
destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Limit);lia. }
split;[exists hp;split;[exact Hp|split;[lia|exact Lim]]|].
change(w2n Yy)with scratchStart in Lim.
apply(Yf89 s tab ok on oo oc size stride p a R Order ltac:(lia)).
intros ns N40 Low k n o c K N O C Small.
pose proof R as(keys&nodes&ord&pos&next&root&tag&cap& (O0&Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yl s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite(proj2 Ks)in K;rewrite(proj2 Ns)in N;rewrite(proj2 Os)in O;rewrite V80 in C.
injection K as<-;injection N as<-;injection O as<-;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst c.
rewrite(proj2 Ns)in N40;injection N40 as<-.
destruct Place as[(Ek&En&Eo&Ec&Hl&_)|(Sk&KE&NO&h&H&Bound&_)].
- exfalso;change(w2n Yy)with scratchStart in Hl;lia.
- assert(Seg0:YeY s p keys(w2n ord+(cap+1)*8-w2n keys)).
{ exists tab,keys,nodes,ord,cap;split;[exact P136|split;[exact(proj2 Ks)|split;[exact(proj2 Ns)|split;[exact(proj2 Os)|split;[exact V80|split;[exact Cb|split;[exact Low|split;[reflexivity|lia]]]]]]]]. }
destruct(Res _ _ Seg0)as(Own&Mlow).
destruct A as[Bc|[Tc|[Mc|(r&b&len&I&Seg&W)]]];unfold YD in*;unfold Yuk.
+lia.
+lia.
+lia.
+pose proof(proj2(proj1 Gr r I)keys _ b len Own Seg)as Ap;unfold YU in Ap;lia.
Qed.
  End QbAv.
Module QbAw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaJ Qbh QaR Qat Qau Qa9 QeR Qbm QbE Qdq Qa0 Qae Qad QaT.
Open Scope N_scope.
Theorem Y4d {F}(s t:state 64 F)bs tx msg fence first hp stop owns(after:word 64->N->Prop): (forall b len,after b len ->owns b len \/(w2n hp<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n stop)) ->Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first after.
Proof.
intros Cover(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r&b&n&I&Seg&Cell)]]];apply Write;unfold YD in*;try lia.
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
}
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;destruct(Cover b len O)as[Old|New];[specialize(Bounds b len Old);lia|lia]]].
assert(Owned:Ydn s hp after((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Ready&Places);split;[exact Ready|].
intros b len d size Added Segment;destruct(Cover b len Added)as[Old|Fresh];[now apply Places|].
destruct Ready as(Base&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base Wide d size Segment)as(_&_&End).
unfold YU;right;lia. }
apply(YlZ s t hp stop _ _ Owned(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QbAw.
Module QbAx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaJ Qbh QaR Qat Qau Qa9 QeR Qbi Qbm QbE Qdq Qa0 Qae Qad QaT.
Open Scope N_scope.
Import Qbm QaD Qacp Qbi Qa0 QaR QaJ QeR.
  Theorem Yf99 {F}(s t:state 64 F)bs tx msg fence first hp stop owns(after:word 64->N->Prop): (forall b len,after b len ->owns b len \/(w2n hp<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n stop)) ->Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Y7 t bs tx msg fence first after.
Proof.
intros Cover(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;destruct(Cover b len O)as[Old|New];[specialize(Bounds b len Old);lia|lia]]].
assert(Owned:Ydn s hp after((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Ready&Places);split;[exact Ready|].
intros b len d size Added Segment;destruct(Cover b len Added)as[Old|Fresh];[now apply Places|].
destruct Ready as(Base&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base Wide d size Segment)as(_&_&End).
unfold YU;right;lia. }
apply(YlZ s t hp stop _ _ Owned(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QbAx.
Module QbAy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qae Qad Qbe QU Qap QZ QD6 Qa7 Qaa QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab.
Import Q99 Q4b QD6 QDa QP5.
Import SourceAllocation.
Import QE1 QbAm Q99.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem Yf9A {F}(s t:state 64 F)(tab okeys onodes oord b:word 64)ocap size stride value ret hp:YnX s tab okeys onodes oord ocap size stride ->mapped s ->Yn s hp ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (forall i,List.In i[32;40;48;80] ->Yl t tab i=Yl s tab i) \/exists ns os stop cap,2<=cap/\cap<134217728/\Yl s tab 80=panSem.Word(n2w cap) /\Yf6C t tab hp ns os stop cap stride/\ Yl t tab 80=panSem.Word(n2w(2*cap)).
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M Hp T K V Run.
destruct(Yf6O cap stride Cb Sb)as(Fit&Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Same:forall pos' next' root' live' tag',Yf5v t tab keys nodes ord pos' next' root' size stride cap live' tag' ->forall i,List.In i[32;40;48;80] ->Yl t tab i=Yl s tab i).
{ intros pos' next' root' live' tag' Post' i I.
destruct Post as(_&Head& (_&_&_&_&_&_&_&_&Ks&Ns&_&Os) &_).
destruct Post' as(_&Head' & (_&_&_&_&_&_&_&_&Ks' &Ns' &_&Os') &_).
destruct I as[<-|[<-|[<-|[<-|[]]]]].
- rewrite(proj2 Ks),(proj2 Ks');reflexivity.
- rewrite(proj2 Ns),(proj2 Ns');reflexivity.
- rewrite(proj2 Os),(proj2 Os');reflexivity.
- rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))),(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl)))));reflexivity. }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(Yf63 s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)as(Dt& (pos' &next' &root' &tag' &Post' &_)).
left;exact(Same _ _ _ _ _ Post').
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1&_&_)|(Rr&Np)];[lia|].
pose proof Post as(O&Head&Lay&Rs).
destruct Floor as(h&Hpg&Lo&Up).
unfold Yn in Hp;rewrite Hp in Hpg;injection Hpg as<-.
assert(PlaceX:(w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_&_&_&_&P1&P2)|(_&_&NO& (hp2&Hpg2&L2&_))];[left;exact(conj P1 P2)|right].
rewrite Hp in Hpg2;injection Hpg2 as<-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf6J s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hp Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Post'|(bit&root' &ns&os&hp' &Bb&Rr' &Arr&Post')]).
+left;exact(Same _ _ _ _ _ Post').
+right;exists ns,os,hp',cap;split;[exact C2|split;[exact Cb|]];split;[exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))|split;[exact Arr|]].
destruct Post' as(_&Head' &_).
exact(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl))))).
Qed.
Import QbAv QbAx QsA Qmi QaR QD6.
  Theorem Yf9B {F}(s t:state 64 F)bs tx msg fence first owns p tab keys nodes ord cap size stride b value ret:Y7 s bs tx msg fence first owns ->YH p ->Yl s p 136=panSem.Word tab ->YnX s tab keys nodes ord cap size stride ->YsR tab keys nodes ord p stride cap -> (forall b len,YeY s p b len ->owns b len/\w2n msg+176<=w2n b) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let after:=fun b len=>owns b len \/YeY t p b len in Y7 t bs tx msg fence first after/\ (forall b len,YeY t p b len ->after b len/\w2n msg+176<=w2n b).
Proof.
intros Rt Fr P136 R Order Res M T K V Run after.
pose proof Rt as(hp&_&_&_&H&Ah&Hi&B1&B2&B3&B4&B5&_).
destruct(YqA s t hp ret M H Ah Hi Run)as(G&stop&Hs&As&Span).
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
assert(K136:Yl t p 136=Yl s p 136).
{ unfold Yl;apply(Yf6R s t tab keys nodes ord b _ cap size stride value ret R M T K V Run).
- change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold YGl,Yuk;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat split;right;lia. }
pose proof(Yf9A s t tab keys nodes ord b cap size stride value ret hp R M H T K V Run)as Cls.
assert(Cover:(forall b len,YeY t p b len ->owns b len \/(w2n hp<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n stop)) /\ (forall b len,YeY t p b len ->w2n msg+176<=w2n b)).
{ split;intros b0 len(tab' &k&n&o&c&Q136&K32&N40&O48&C80&Cb&Low& -> &Len);rewrite K136,P136 in Q136;injection Q136 as<-; (destruct Cls as[Same|(ns&os&st&c0&C2&Cb0&C80s&Arr&C80t)]; [assert(Rs:YeY s p k len)by(exists tab,k,n,o,c;rewrite<-!Same by(cbn;auto);auto 12);destruct(Res _ _ Rs)as(Ow&Ml)|]).
- left;exact Ow.
- destruct Arr as(A32&A40&A48&L1&L2&L3&L4&_&_&_&Hst).
change(Yl t tab 32=panSem.Word hp)in A32;change(Yl t tab 48=panSem.Word os)in A48.
rewrite K32 in A32;injection A32 as ->;rewrite O48 in A48;injection A48 as ->.
rewrite C80 in C80t;assert(Ec:(n2w(2*c0):word 64)=n2w c)by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in*;lia);subst c.
unfold Yn in Hst,Hs;rewrite Hs in Hst;injection Hst as<-.
right;lia.
- exact Ml.
- destruct Arr as(A32&_).
change(Yl t tab 32=panSem.Word hp)in A32;rewrite K32 in A32;injection A32 as ->;lia. }
destruct Cover as(Cover&Msg).
split.
- apply(Yf99 s t bs tx msg fence first hp stop owns after); [intros b0 len[Old|New];[now left|exact(Cover b0 len New)]|exact Rt|exact H|exact Hs|exact As|exact Span|exact(G(strlit "bs")(or_introl eq_refl))|exact(G(strlit "ts")(or_intror(or_introl eq_refl))) |exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|].
intros o f w Bo Fo Wo Gr a A.
destruct(Yf98 s bs tx msg fence first hp _ owns p tab keys nodes ord cap size stride Gr H Hi B1 B2 B3 B4 B5 P136 R Order Res a A)as(Al&Cl).
exact(Yf83 s t tab keys nodes ord b a cap size stride value ret R M T K V Run Al Cl).
- intros b0 len S;split;[right;exact S|exact(Msg b0 len S)].
Qed.
End QbAy.
Module QV8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qae Qad Qbe QU Qap Qau QZ QD6 Qa7 Qaa QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab.
Import Q4b QaS QD6 QmI QVb Qac QDa QP5.
Import SourceAllocation.
Import QE1 Q6u QbAm.
Import QbAn Qmi QfB Qgb Qs7 Qbu Qau QjR QD6.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma YJt {F}(s:state 64 F)p r b len a:YEa s p r ->YeY s p b len ->YD b len a ->YaJ(w2n a+8)(globals s).
Proof.
intros(tab&ok&on&oo&oc&size&stride&P136&R&Order&_)(tab' &k&n&o&c&Q136&K32&N40&O48&C80&Cb&Low& -> &Len) (Lo&Hi).
rewrite P136 in Q136;injection Q136 as<-.
destruct R as(keys&nodes&ord&pos&next&root&tag&cap& (O0&Head&Lay&Rs) &_&_&_&_&_&_&Cb' &_&_&_&_&_&_&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
rewrite(proj2 Ns)in N40;injection N40 as<-;rewrite(proj2 Os)in O48;injection O48 as<-.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in C80;injection C80 as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst c.
destruct Place as[(_&_&_&_&Hl&_)|(_&_&_&h&H&Bound&Top)].
- exfalso;change(w2n Yy)with scratchStart in Hl;lia.
- exists h;split;[exact H|split;[lia|exact Top]].
Qed.
  Theorem Yf9C {F}(s t:state 64 F)root stack ev rec tail tab keys nodes ord cap size stride b value ret hp:nested_frames root stack((ev,rec)::tail) ->YzI s tail ->Yn s hp ->YnX s tab keys nodes ord cap size stride ->YsR tab keys nodes ord ev stride cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) -> (forall p r b len,List.In(p,r)tail ->YeY s p b len ->forall a,YD b len a ->YOJ s tab stride a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YzI t tail.
Proof.
intros N Pk Hp R Order M T K V Sep Run.
destruct(Yf6Q s t tab keys nodes ord b cap size stride value ret R M T K V Run)as(_&Dom).
pose proof Order as(O1&O2&O3&O4&O5).
apply(Yf97 s t root stack ev rec tail hp N Pk Hp Dom).
- intros low A;exact(YIQ low s t _ M A Run I).
- intros a A;apply(Yf6R s t tab keys nodes ord b a cap size stride value ret R M T K V Run).
+destruct(YaK _ _ _ N)as((Fe&_) &_);pose proof Fe as(Pf&_);change(w2n Yy)with scratchStart;change(scratchStart<=w2n ev)in Pf;lia.
+unfold YGl,Yuk;repeat split;right;lia.
- intros p r b0 len In Rs a Cw.
exact(Yf83 s t tab keys nodes ord b a cap size stride value ret R M T K V Run(YJt s p r b0 len a(YfC s p r(Pk p r In))Rs Cw) (Sep p r b0 len In Rs a Cw)).
Qed.
  Theorem Yf9D {F}(s t:state 64 F)root stack ev rec tail tab keys nodes ord cap size stride b value ret:nested_frames root stack((ev,rec)::tail) ->YzI s tail ->YnX s tab keys nodes ord cap size stride ->YsR tab keys nodes ord ev stride cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) -> (forall p r b len,List.In(p,r)tail ->YeY s p b len ->forall a,YD b len a ->YOJ s tab stride a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall p r b0 len,List.In(p,r)tail ->YeY t p b0 len ->forall a,YD b0 len a ->YOJ t tab stride a.
Proof.
intros N Pk R Order M T K V Sep Run p r b0 len In Rt a Cw.
pose proof Order as(O1&O2&O3&O4&O5).
destruct(Ymh _ _ _ _ _ N p r In)as(Above&Fr).
pose proof(YfC s p r(Pk p r In))as(tab' &ok&on&oo&oc&size' &stride' &P136&R' &Order' &_&Rb&_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(YaK _ _ _ N)as((Fe0&Gap0&_) &_).
assert(Keep:forall x,w2n ev+280<=w2n x ->w2n x<w2n p+280 ->memory t x=memory s x).
{ intros x A B;apply(Yf6R s t tab keys nodes ord b x cap size stride value ret R M T K V Run).
- destruct(YaK _ _ _ N)as((Fe&_) &_);pose proof Fe as(Pf&_);change(w2n Yy)with scratchStart;change(scratchStart<=w2n ev)in Pf;lia.
- destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
unfold YGl,Yuk;repeat split;right;lia. }
assert(Hdr:forall i,i<=136 ->Yl t tab' i=Yl s tab' i/\Yl t p i=Yl s p i).
{ intros i I;unfold Yl;split;apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:YeY s p b0 len).
{ destruct Rt as(tb&k&n&o&c&Q136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(Hdr 136 ltac:(lia)))in Q136;rewrite P136 in Q136;injection Q136 as<-.
rewrite(proj1(Hdr 32 ltac:(lia)))in K32;rewrite(proj1(Hdr 40 ltac:(lia)))in N40;rewrite(proj1(Hdr 48 ltac:(lia)))in O48;rewrite(proj1(Hdr 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(Yf87 s t tab keys nodes ord b a cap size stride value ret R M T K V Run(YJt s p r b0 len a(YfC s p r(Pk p r In))Rs Cw) (Sep p r b0 len In Rs a Cw)).
Qed.
Import QmI QVb Q6u Qbv.
    Theorem Yf9E {F}(s t:state 64 F)ev rec tab rv:mapped s ->YH ev ->Ya s(strlit "dst")tab ->Yl s ev 136=panSem.Word tab ->YcG s ev rec ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->YcG t ev rec.
Proof.
intros M Fr Dst P136 Pk Run.
set(P:=fun st:state 64 F=>YcG st ev rec/\Yl st ev 136=panSem.Word tab).
enough(H:P(Yj t))by exact(proj1 H).
refine(YblH s P(proj1 M)_ t rv Run(conj Pk P136)).
intros entry finish v At Set_(Pe&Q136).
destruct(YblN s entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Tl:Ya entry(strlit "t")(load_table(memory entry)ev 136)).
{ unfold load_table;change(memory entry(ev+n2w 136)%w)with(Yl(Yj entry)ev 136);rewrite Q136;exact T. }
pose proof(Yf93 entry finish ev rec key(Word val)v Pe Me Fr Tl K V Set_)as Pf.
split;[exact Pf|].
destruct Pf as(tab' &_&_&_&_&_&_&P' &_).
destruct Pe as(tab0&k0&n0&o0&c0&z0&st0&P0&R0&O0&_).
change(Yl entry ev 136=panSem.Word tab)in Q136;change(Yl entry ev 136=panSem.Word tab0)in P0;rewrite Q136 in P0;injection P0 as E0;subst tab0.
destruct(Yf6Q entry finish tab _ _ _ key _ _ _(Word val)v R0 Me T K V Set_)as(_&_).
pose proof O0 as(_&_&_&_&Top).
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
change(memory finish(ev+n2w 136)%w=panSem.Word tab);rewrite(Yf6R entry finish tab _ _ _ key _ _ _ _(Word val)v R0 Me T K V Set_);[exact Q136| |].
- change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);pose proof O0 as(L1&L2&L3&L4&L5);lia.
- unfold YGl,Yuk;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);pose proof O0 as(_&A1&A2&A3&A4);repeat split;right;lia.
Qed.
End QV8.
Module QBh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qae Qad Qbe QU Qap Qau QZ Qa7 Qaa QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab.
Import Q4b QaS QP5.
Import SourceAllocation.
Import QE1 Q6u.
Import Qmi QfB Qgb Qs7 Qbu Qau.
Import QV8 Qa2 QwM QIv.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yf9F {F}(s:state 64 F)tab ok on oo oc size stride:YnX s tab ok on oo oc size stride ->Yl s tab 8=panSem.Word(n2w stride) /\stride<1048576.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (O&Head&_) &_&_&_&_&_&_&_&Sb&_).
split;[exact(proj2(Head 8 _(or_intror(or_intror(or_intror eq_refl)))))|exact Sb].
Qed.
  Definition Yf9G {F}(s:state 64 F)(ev:word 64)(tail:list(word 64*word 64)):=forall tab stride,Yl s ev 136=panSem.Word tab ->Yl s tab 8=panSem.Word(n2w stride) ->stride<1048576 ->forall p r b len,List.In(p,r)tail ->YeY s p b len ->forall a,YD b len a ->YOJ s tab stride a.
Definition YvQ {F}(s:state 64 F)(ev rec:word 64)(tail:list(word 64*word 64)):=YcG s ev rec/\YzI s tail/\Yf9G s ev tail.
Lemma Yf9H {F}(s:state 64 F)ev tail tab keys nodes ord cap size stride:Yf9G s ev tail ->Yl s ev 136=panSem.Word tab ->YnX s tab keys nodes ord cap size stride ->forall p r b len,List.In(p,r)tail ->YeY s p b len ->forall a,YD b len a ->YOJ s tab stride a.
Proof. intros Sep P136 R;destruct(Yf9F s tab keys nodes ord cap size stride R)as(S8&Sb);exact(Sep tab stride P136 S8 Sb). Qed.
  Theorem Yf9I {F}(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) -> (forall a,w2n rec+104<=w2n a ->memory t a=memory s a) -> (forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeY s p b len ->forall a,YD b len a ->memory t a=memory s a) ->YvQ t ev rec tail.
Proof.
intros N(Act&Tl&Sep)Hp Dom Mono High Seg.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
split;[|split].
- apply(YoF s t ev rec Act Dom Mono).
intros a A;destruct(Yf8p s ev rec hp(YfC s ev rec Act)Hp Fe a A)as[H|H].
+destruct(YLi s ev rec hp a(YfC s ev rec Act)Fe Hp A H)as(b&len&Rs&Cw).
exact(Seg ev rec b len(or_introl eq_refl)Rs a Cw).
+exact(High a H).
- apply(Yf97 s t root stack ev rec tail hp N Tl Hp Dom Mono).
+intros a A;apply High;lia.
+intros p r b len In;exact(Seg p r b len(or_intror In)).
- intros tab stride T136 T8 Sb p r b len In Rt a Cw.
destruct(Ymh _ _ _ _ _ N p r In)as(Above&Fr).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&P136&R0&O0&_&Rb&_).
pose proof O0 as(O1&O2&O3&O4&O5).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(E136:Yl t ev 136=Yl s ev 136)by(unfold Yl;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hdr:forall i,i<88 ->Yl t tab0 i=Yl s tab0 i)by(intros i I;unfold Yl;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Hdr in T8 by lia.
pose proof(YfC s p r(Tl p r In))as(tab' &ok&on&oo&oc&size' &stride' &Q136&R' &Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yl t tab' i=Yl s tab' i/\Yl t p i=Yl s p i).
{ intros i I;unfold Yl;split;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:YeY s p b len).
{ destruct Rt as(tb&k&n&o&c&R136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as<-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(Yf91 s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb p r b len In Rs a Cw)).
Qed.
  Theorem YV8 {F}(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) -> (forall a,YeP s ev a ->memory t a=memory s a) -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) -> (forall p r b len,List.In(p,r)tail ->YeY s p b len ->forall a,YD b len a ->memory t a=memory s a) ->YvQ t ev rec tail.
Proof.
intros N(Act&Tl&Sep)Hp Dom Mono Own High Seg.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
split;[exact(YoF s t ev rec Act Dom Mono Own)|split].
- exact(Yf97 s t root stack ev rec tail hp N Tl Hp Dom Mono High Seg).
- intros tab stride T136 T8 Sb p r b len In Rt a Cw.
destruct(Ymh _ _ _ _ _ N p r In)as(Above&Fr).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&P136&R0&O0&_&Rb&_).
pose proof O0 as(O1&O2&O3&O4&O5).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(E136:Yl t ev 136=Yl s ev 136)by(unfold Yl;apply Own;left;exists tab0;split;[exact P136|right;left;reflexivity]).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hdr:forall i,i<88 ->Yl t tab0 i=Yl s tab0 i).
{ intros i I;unfold Yl;apply Own;left;exists tab0;split;[exact P136|right;right;left].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Hdr in T8 by lia.
pose proof(YfC s p r(Tl p r In))as(tab' &ok&on&oo&oc&size' &stride' &Q136&R' &Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yl t tab' i=Yl s tab' i/\Yl t p i=Yl s p i).
{ intros i I;unfold Yl;split;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:YeY s p b len).
{ destruct Rt as(tb&k&n&o&c&R136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as<-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(Yf91 s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb p r b len In Rs a Cw)).
Qed.
Import QIv QPQ Qgb.
  Theorem YVg {F}(s:state 64 F)(ev rec base:word 64)cap(hp:word 64):YEa s ev rec ->YH ev ->Yn s hp ->scratchStart<=w2n base ->w2n base+32*cap<=w2n ev -> (forall l,Yl s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*cap<=w2n rec+104 ->forall a,YeP s ev a ->w2n a+8<=w2n base \/w2n base+32*cap<=w2n a.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp Lo Hi Place a A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
pose proof(Lh l L88)as Tl.
assert(Pl:w2n l+24<=w2n base \/w2n base+32*cap<=w2n rec+104)by(destruct Place as[P|P];[left;exact(P l L88)|right;exact P]).
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yn in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yy)with scratchStart in Hl.
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Y9S s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H].
+left;lia.
+destruct(Yf8o s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];lia.
- rewrite L88 in L';injection L' as<-.
destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Import QMT QdT Qb1.
  Theorem Yf9J {F}(s t:state 64 F)root stack ev rec tail i j sp hp rv:nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->mapped s ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaE s ev rec -> (forall base cap,Yl s ev 8=panSem.Word base ->Yl s ev 232=panSem.Word cap -> (forall l,Yl s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YvQ t ev rec tail.
Proof.
intros N Ps Hp M I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Place Run.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye0s s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
pose proof Ps as(Act&Tl&_).
apply(YV8 s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold YaJ in*;rewrite G;exact A.
- intros a A;apply Keep;unfold Ymy.
destruct(YVg s ev rec b(w2n c)hp(YfC s ev rec Act)Fe Hp Floor Fit(Place b c B C)a A)as[X|X];lia.
- intros a A;apply Keep;unfold Ymy;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold Ymy.
destruct(YJt s p r b0 len a(YfC s p r(Tl p r In))Rs Cw)as(h2&H2&Lo2&Hi2).
change(w2n Yy)with scratchStart in Hi2;left;lia.
Qed.
End QBh.
Module QbAz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Q2Z Qax QW4 QaK QaO Qsk Qam QQ Qa7 Qap Qaa QbQ Q4n QTy Qch.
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
Import QT QN QU Qa1 Qam Qax QkO QbX QdS QZ QtK Qc8 QaO QaK QmZ Qap Qa7.
Import MessageFields QkU Qaa.
Import alignment.
Import QIY.
Import QQ QbQ QW4 QaAJ QaAM Qa5r QaAN.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem Yf9K {F}(s t:state 64 F)fp sp e msg rv:mapped s ->FLOOKUP(globals s)YCE=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->w2n e+280<=dimword 64 ->evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->exists l,Yl t e 88=panSem.Word l/\w2n l+24<=w2n sp.
Proof.
intros M Fp Sp Ord Ceiling Ev Mg Room Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&ret&z&last& [= <-] &Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YcNx en z fp sp ret(proj1 M)eq_refl eq_refl Fp Sp Ord Call)as(l&data& -> &Floor&Buf&Header&Fz&Sz&D&N&Cap)end.
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Store&Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:Ya entry(strlit "e")e/\Ya entry(strlit "logs")l/\Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base&Logs&Mge).
destruct(YbT entry u _(Var Local(strlit "logs"))_ _(Ybj entry _ e(n2w 88)Base)Logs Store)as(_&Pub&Other).
destruct(Ybr _ _ _ _ Store)as(Loc&Gl).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor(N.le_refl _))))).
assert(Mu:mapped u)by(exact(YI _ _ _ _ Store(YI _ _ _ _ Call M))).
exists l;split;[|lia].
change(memory last(e+n2w 88)%w=panSem.Word l);rewrite(proj2(YcO4 u last fp data e(e+n2w 88)%w rv Mu Au Eu Room ltac:(rewrite Yq by lia;lia)Tail)).
exact Pub.
Qed.
  Theorem Yf9L {F}(s t:state 64 F)e msg fp sp ret:mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->evaluate(after_header,s)=(Some(panSem.Return ret),t) ->exists l,Yl t e 88=panSem.Word l/\w2n l+24<=w2n sp.
Proof.
intros Map De Sr Fp Sp Order Below Room E;pose proof(proj1 Map)as C.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybj s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;destruct(memory s(msg+n2w 120)%w)as[len]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
pose proof(YbVX entry z len rv Map eq_refl Call)as Fit.
destruct(Y44 entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)as(bm& -> &Low&Size&Gl&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e/\ Ya next(strlit "msg")msg/\ Ya next(strlit "jd")bm)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(Yc4 _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(Ybr _ _ _ _ Put)as(Lu&Gu).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact En).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite Lu;exact Mn).
assert(MapU:mapped u)by(exact(YI _ _ _ _ Put(YI _ _ _ _ Call Map:mapped next))).
assert(Fu:FLOOKUP(globals u)YCE=Some(ValWord fp)).
{ rewrite Gu;change(globals next)with(globals z);rewrite Gl,FLOOKUP_UPDATE;exact Fp. }
assert(Su:FLOOKUP(globals u)scratch_key=Some(ValWord bm)).
{ rewrite Gu;change(globals next)with(globals z);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(Yf9K u last fp bm e msg ret MapU Fu Su Low ltac:(lia)Eu Mu Room End)as(l&Pl&Hl).
exists l;split;[exact Pl|lia].
Qed.
Import QT QN QU Qa1 Qam Qax QkO QbX QdS QZ QtK Qc8 QaO QaK QmZ Qap Qa7.
Import MessageFields QkU Qaa.
Import QIY QUi QQ QmC Qa63 QbQ QaAN QaAJ QaAO QaAK.
  Theorem Yf9M {F} (s t:state 64 F)e msg sm fm ret:mapped s ->empty_word s ->child_arena s e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->Ya s(strlit "stack_mark")sm ->Ya s(strlit "mem_mark")fm ->aligned 3 e ->w2n e+280<=dimword 64 ->evaluate(YaMU,s)=(Some(panSem.Return ret),t) ->exists base,w2n base+1024<=w2n e/\child_arena t base/\Yl t e 8=panSem.Word base/\Yl t e 16=panSem.Word(n2w 0) /\Yl t e 232=panSem.Word(n2w 32) /\Yl t e 128=panSem.Word(n2w 0) /\ exists l,Yl t e 88=panSem.Word l/\w2n l+24<=w2n base.
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds E;pose proof(proj1 Map)as C.
destruct(YrT _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&A&L&Clear&Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as<-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 2 ltac:(lia))as Fresh;pose proof(Cleared 16 ltac:(lia))as FreshOutput.
destruct(Y9D s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz&Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc2&ls2&sh2&ptr&v&endstate&A2&L2&Alloc&Stores& ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as<-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YAx in L2.
destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(YzG(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi&low&Hi&Low&Avail&Cap& -> &Mem&Gl).
set(stack:=Yp9(n2w 1024)hi)in*.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "stack_mark")sm/\ Ya entry(strlit "stk")stack)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0&Sr0&Fm0&Sm0&Stk).
destruct(Yc4 _ _ _ _ _ _ Stores)as(x&Put&T1).
destruct(Ybr _ _ _ _ Put)as[Lx Gx].
destruct(YbT entry x _(local_arg "stack_mark")_ sm(Ybj _ _ _(n2w 208)De0)Sm0 Put)as(_&W208&Ox).
assert(Kx:Ya x(strlit "e")e/\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(Yc4 _ _ _ _ _ _ T1)as(y&Put8&T2).
destruct(Ybr _ _ _ _ Put8)as(Ly&Gy).
destruct(YbT x y _(local_arg "stk")_ stack(Ybj _ _ _(n2w 8)Ex)Sx Put8)as(_&W8&Oy).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(Yc4 _ _ _ _ _ _ T2)as(w&Put232&Tail).
destruct(Ybr _ _ _ _ Put232)as(Lw&Gw).
destruct(YbT y w _(panLang.Const(n2w 32))_(n2w 32) (Ybj _ _ _(n2w 232)Ey)eq_refl Put232)as(_&W232&Ow).
assert(Keys:Ya w(strlit "e")e/\ Ya w(strlit "msg")msg/\ Ya w(strlit "mem_mark")fm)by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew&Sw&Fw).
assert(Cell:Yl w e 208=panSem.Word sm).
{ unfold Yl;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Cw:code w=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Tail)as Last.
pose proof(evaluate_code_invariant _ _ _ _ Stores)as Earlier.
rewrite Last in Earlier;exact(eq_trans Earlier(eq_trans Cv(eq_trans Cz C))). }
assert(Mw:mapped w)by(exact(Yawo _ _ _ _ Tail(YI _ _ _ _ E Map))).
destruct(YbVQ _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)as(u&last&R208&R224&Keep&MapU&Eu&Mu& (q&sp&Gu&Spw&Order) &Out& -> &End).
assert(Size:w2n stack+1024<=w2n e).
{ destruct Arena as(f&p&Fp&Sp&Ord&Bnd);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low;rewrite Gz,Sp in Hi;rewrite Gz,Fp in Low;injection Hi as<-;injection Low as<-;specialize(Cap Ord);change(w2n stack+1024<=w2n p)in Cap;lia. }
assert(Au:child_arena u e).
{ destruct Arena as(oldfp&oldsp&Gfp&Gsp&Ordered&Below).
change(FLOOKUP(globals z) (strlit "scratch_ptr")=Some(ValWord hi))in Hi.
change(FLOOKUP(globals z) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Gsp in Hi;injection Hi as<-;rewrite Gz,Gfp in Low;injection Low as<-.
specialize(Cap Ordered);change(w2n stack+1024<=w2n oldsp)in Cap.
assert(Gs:globals w=globals z|+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as<-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:empty_word u).
{ destruct Empty as[v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals z);rewrite Gz;exact V0. }
destruct Au as(lowF&hiF&Fptr&Sptr&Ord&Bound).
assert(W16:Yl w e 16=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 16)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
assert(W128:Yl w e 128=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 128)%w=panSem.Word(n2w 0));rewrite Mem;exact FreshOutput|..];intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
pose proof(YbVZ _ _ _ _ _ _ _(MapU Mw)EmptyU Eu Mu Fptr Sptr Ord Bound Bounds End)as[FinalArena K].
assert(SpStack:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord stack)).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
rewrite Sptr in SpStack;injection SpStack as ->.
destruct(Yf9L u last e msg lowF stack ret(MapU Mw)Eu Mu Fptr Sptr Ord Bound Bounds End)as(l&L88&Lb).
exists stack;split;[exact Size|];split;[exists lowF;exact FinalArena|].
change(Yl last e 8=panSem.Word stack/\Yl last e 16=panSem.Word(n2w 0) /\Yl last e 232=panSem.Word(n2w 32) /\Yl last e 128=panSem.Word(n2w 0) /\ exists l,Yl last e 88=panSem.Word l/\w2n l+24<=w2n stack).
cut(Yl last e 8=panSem.Word stack/\Yl last e 16=panSem.Word(n2w 0) /\Yl last e 232=panSem.Word(n2w 32) /\Yl last e 128=panSem.Word(n2w 0)); [intros(A1&A2&A3&A4);exact(conj A1(conj A2(conj A3(conj A4(ex_intro _ l(conj L88 Lb))))))|].
rewrite !K,!Keep by(unfold YbVO;auto).
repeat split;[unfold Yl;rewrite Ow;[exact W8|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq]|exact W16|exact W232|exact W128].
Qed.
Import QT QN QU Qa1 Qam Qax QkO QbX QdS QZ QtK Qc8 QaO QaK QmZ Qap Qa7.
Import MessageFields QkU Qaa.
Import QIY QUi QQ QmC QbQ QaAO Qch Q0j.
  Theorem Yf9N {F} (s t:state 64 F)msg ret:mapped s ->empty_word s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists fp sp child base,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord child/\w2n child+280<=dimword 64/\w2n fp<=w2n child/\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\ w2n base+1024<=w2n child/\child_arena t base/\Yl t child 8=panSem.Word base/\Yl t child 16=panSem.Word(n2w 0) /\Yl t child 232=panSem.Word(n2w 32) /\Yl t child 128=panSem.Word(n2w 0) /\ exists l,Yl t child 88=panSem.Word l/\w2n l+24<=w2n base.
Proof.
intros Map Empty Msg E;pose proof(proj1 Map)as C.
assert(SM:FLOOKUP(code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&m&u&last&Args&Look&M&Tail& ->).
injection Args as<-;destruct(YbVb _ _ _ _ _ _ _ _ SM Look M)as(Gu&Cu&Smark).
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs&pc' &ls' &sh' &m' &v&last' &Args&Look' &M' &Tail' & ->).
injection Args as<-.
lazymatch type of Look' with lookup_code(code ?st)_ _=_=>set(mid:=st)in Look' end.
assert(FM:FLOOKUP(code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(change(code mid)with(code u);rewrite Cu,C;vm_compute;reflexivity).
destruct(YbVb mid _ _ _ _ _ _ _ FM Look' M')as(Gv&Cv&Fmark).
destruct(Ybd _ _ _ _ _ _ _ _ Tail')as(vs&pc'' &ls'' &sh'' &ptr&z&last'' &Args&Look'' &Alloc&Rest& ->).
injection Args as<-;change(code v=code u)in Cv.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YAx in Look''.
destruct(_&&_)%bool in Look'';[injection Look'' as<- <- <-|discriminate Look''].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YzG(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(sp&fp&S0&F0&Above&Room& -> &Mz&Gz).
change(globals v=globals u)in Gv.
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu in S0,F0.
change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some m')in Fmark;rewrite Gu,F0 in Fmark;rewrite S0 in Smark;injection Fmark as<-;injection Smark as<-.
set(e:=Yp9(n2w 280)sp)in*;change(w2n fp<=w2n sp ->w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "stack_mark")sp/\ Ya entry(strlit "mem_mark")fp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De&Sr&Stack&Mark).
assert(Al:aligned 3 e=true)by(unfold e,Yp9;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
assert(Ret:ret=ValWord e)by(eapply(Y2k _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert(A0:child_arena entry e).
{ exists fp,e;change(globals entry)with(globals z);rewrite Gz,!FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption||lia. }
assert(Ma:mapped entry)by(exact(Yawo _ _ _ _ Rest(YI _ _ _ _ E Map))).
assert(Em:empty_word entry).
{ destruct Empty as[w W];exists w;change(globals entry)with(globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;exact W. }
assert(Cells:Yer e).
{ apply YlU.
- exact(YbQA _ _ _(proj1 constructor_required_stores)entry last'' e ret Ma De Rest).
- exact(YbQA _ _ _(proj2 constructor_required_stores)entry last'' e ret Ma De Rest). }
destruct(Yf9M entry last'' e msg sp fp ret Ma Em A0 De Sr Stack Mark Al(proj1 Cells)Rest)as(base&Limit&FinalArena&Slot&Height&Cap&Output&Logs).
pose proof(proj1 Cells)as End;exists fp,sp,e,base.
cut(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord e/\w2n e+280<=dimword 64/\w2n fp<=w2n e/\(w2n fp<=w2n sp ->w2n e+280<=w2n sp) /\ w2n base+1024<=w2n e/\child_arena last'' base/\Yl last'' e 8=panSem.Word base/\Yl last'' e 16=panSem.Word(n2w 0) /\Yl last'' e 232=panSem.Word(n2w 32) /\Yl last'' e 128=panSem.Word(n2w 0)); [intros(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12);exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10(conj A11(conj A12 Logs))))))))))))|].
repeat split;assumption||reflexivity.
Qed.
Import QT QN QU Qa1 Qam Qax QkO QbX QdS QZ QtK QaO QaK QmZ Qap Qa7.
Import MessageFields QkU Qaa.
Import QIY QUi QQ QmC QbQ Qsk Qc8 Q0j QaAP.
  Theorem Yf9O {F} (s t:state 64 F)parent kind msg ret:mapped s ->empty_word s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec base l,ret=ValWord child/\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n base/\ w2n base+1024<=w2n child/\Yl t child 8=panSem.Word base/\Yl t child 88=panSem.Word l/\w2n l+24<=w2n base.
Proof.
intros Map Empty Ev Cont K Msg E.
destruct(YaXU s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(Yf9N entry u msg val Map Empty eq_refl New)as(fp&sp&child&base&Fp&Sp& -> &Room&Low&Gap&Size&Arena&Base&Height&Cap&Output& (l&L88&Lb)).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y2k _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n base/\child_arena z ptr) /\ (forall a,w2n base<=w2n a ->memory z a=memory u a)).
{ apply(YbVd v z child parent kind msg base ret Cv Arena(YaXS _ _ _ _(Cont:Yrz entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as((ptr&Cur&Below&NewArena) &Keep).
exists child,ptr,base,l;split;[exact Result|split;[exact Cur|split;[exact Below|split;[exact Size|split;[|split;[|exact Lb]]]]]].
- change(memory z(child+n2w 8)%w=panSem.Word base);rewrite Keep;[exact Base|rewrite Yq by lia;lia].
- change(memory z(child+n2w 88)%w=panSem.Word l);rewrite Keep;[exact L88|rewrite Yq by lia;lia].
Qed.
End QbAz.
Module QZV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QbQ QnV QZ QaV Qc8 Qhi QTL Qes QuV QuH.
  Definition YEY {F}(s:state 64 F)(ev rec l:word 64):=forall base cap,Yl s ev 8=panSem.Word base ->Yl s ev 232=panSem.Word cap ->w2n l+24<=w2n base \/w2n base+32*w2n cap<=w2n rec+104.
Lemma Yf9P {F}(s t:state 64 F)child rec l r:mapped s ->YH child ->YF s child ->Yhs s child ->Yv8 s child rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->YEY s child rec l ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->YEY t child rec l.
Proof.
intros M Fc Ev(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top) (base' &cap' &top' &B' &C' &Hi' &Below&Apart)Width Place Run Flow.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Hi in Hi';injection Hi' as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+destruct(Ydfg s t child base sp cap fp top rv M Fc Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl&Bt&Ct).
intros b c Bb Cc;rewrite Bt in Bb;injection Bb as<-;rewrite Ct in Cc;injection Cc as<-;exact(Place base cap B C).
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct(YdC1 s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)as(_&New).
destruct(New Top)as(ns&Bn&Height&Cn&NewLow&Span&Fpn&Topn&NewOrder).
assert(Sz:w2n(n2w(YBe cap):word 64)=YBe cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold YBe;change(dimword 64)with 18446744073709551616;lia]).
intros b c Bb Cc;rewrite Bn in Bb;injection Bb as<-;rewrite Cn in Cc;injection Cc as<-;rewrite Sz;right;lia.
*destruct(YbVC s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YSB s t child sp cap ex M Fc Ev S C Size(proj2 Limit)Run)as(_&_&Eq).
intros b c Bb Cc;unfold Yl in Bb,Cc;rewrite(f_equal fst Eq:memory t=memory s)in Bb,Cc;exact(Place b c Bb Cc).
Qed.
Import QbAz.
Theorem Yf9Q {F} (s t:state 64 F)parent kind msg ret:mapped s ->empty_word s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec l,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ Yl t child 88=panSem.Word l/\YEY t child rec l.
Proof.
intros M Em Ev Cont K Msg E.
destruct(Yf9O s t parent kind msg ret M Em Ev Cont K Msg E)as(child&rec&base&l&R&Cur&_&_&B8&L88&Lb).
exists child,rec,l;split;[exact R|split;[exact Cur|split;[exact L88|]]].
intros b c Bb Cc;rewrite B8 in Bb;injection Bb as<-;left;exact Lb.
Qed.
End QZV.
Module QbB0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QbQ Qh6 Qaa.
Import QBh QV8 QfB Qgb Qbu QwM Qae Qad QIv QPQ.
Lemma Yf9R {F}(s:state 64 F)ev rec hp a:YEa s ev rec ->YH ev ->Yn s hp ->YeP s ev a ->w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\forall i,List.In i[8;16;232] ->a<>(ev+n2w i)%w).
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yn in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yy)with scratchStart in Hl.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Below:forall a,w2n a<w2n ev ->forall i,List.In i[8;16;232] ->a<>(ev+n2w i)%w).
{ intros x X i I E;subst x;rewrite Off in X by(destruct I as[<-|[<-|[<-|[]]]];lia);lia. }
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]].
+right;rewrite Off by lia;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[]]]];lia);destruct I as[<-|[<-|[<-|[]]]];lia.
+right;rewrite Off by lia;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[]]]];lia);destruct I as[<-|[<-|[<-|[]]]];lia.
+destruct(Y9S s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(Yf8o s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|].
right;split;[lia|apply Below;lia].
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;rewrite Li;split;[destruct I as[<-|[<-|[<-|[]]]];lia|apply Below;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
    Import QfP QdX Qgp.
Lemma Yf9S {F}(s:state 64 F)ev rec hp a:YEa s ev rec ->YH ev ->Yn s hp ->scratchStart<=w2n rec ->YeP s ev a ->Yfq ev rec a.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp Rlow A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yn in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yy)with scratchStart in Hl.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x/\w2n x<w2n ev)) ->Yfq ev rec x).
{ intros x X;split;[intros i I E;subst x;rewrite Off in X by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);lia|intro E;subst x;rewrite R32 in X;lia]. }
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]].
+split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by lia;lia.
+split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by lia;lia.
+apply Gen;destruct(Y9S s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(Yf8o s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|right;lia].
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
apply Gen;right;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
  Theorem Yf9T {F}(s t:state 64 F)root stack ev rec tail hp err rv:nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->YvQ t ev rec tail.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
destruct(Ypr s t ev rec err rv[strlit "heap_ptr"]ltac:(vm_compute;reflexivity)M Em Ev Cur Fe Gap Err Run)as(Keys&Keep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->Yfq ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(YV8 s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys _(or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(Yf9S s ev rec hp a(YfC s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(YJt s p q b len a(YfC s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb;lia.
Qed.
End QbB0.
Module Qkh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf QbI Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby QQ ProtectedGlobal Qae Qad.
Import Qdu Qfh Qmy Qnw QnV QdT QZ Qaa Qfx Qgu Qak QbK Qaq Qac Qfa Qnh Qbo Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct QuV QEx Qbu Qa2.
Import QTL Qvj QwK QuH QEN Qhi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YvG {F}(s:state 64 F)(ev a:word 64):=forall base cap,Yl s ev 8=panSem.Word base ->Yl s ev 232=panSem.Word cap ->w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a.
Definition Yna(ev rec a:word 64):=(w2n a+8<=scratchStart \/w2n rec+104<=w2n a) /\ forall i,List.In i[0;8;16;64;104;184;232] ->a<>(ev+n2w i)%w.
  Lemma YD9 {F} stmt(s:state 64 F)ev rec a value:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yna ev rec a ->forall site f args,YcN f=true ->YJ site f args ->YcR stmt s(fun x=>Y3b x ev rec/\YvG x ev a/\memory x a=value)site f args.
Proof.
intros M Fr Gap(Lev&Away)site f args Check Here x p ls rt o z At(Words&Ba&Old)Enter Body Good.
split;[exact(YdzO stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite<-Old;destruct Words as((Ex&Cur&Empty&St) &Bank&Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall i,i<280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fd:forall j,List.In j[8;232] ->forall i,List.In i[0;16;64;104;184] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ intros j J i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct J as[<-|[<-|[]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia);destruct J as[<-|[<-|[]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia. }
assert(Transfer:forall y:state 64 F,memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w ->memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w ->YvG y ev a).
{ intros y K8 K232 base cap B C;unfold Yl in B,C;rewrite K8 in B;rewrite K232 in C;exact(Ba base cap B C). }
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
pose proof(Yx9 _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in*.
assert(Keep:forall addr,(forall i,List.In i Yd3l ->addr<>(ev+n2w i)%w) ->memory z addr=memory x addr).
{ intros addr Ap.
pose proof(YDT p en ev _ _ addr(proj1 Mx)Ex(YA1 _ _ Globals) (Yx9 _ _ Calls)Foot Ap)as Safe.
exact(Yh0 p en addr(proj1 Mx)Safe(p,en)(reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body). }
split.
+apply Transfer;apply Keep;intros i I;apply Fd;[cbn;auto|cbn in I|-*;tauto|cbn;auto|cbn in I|-*;tauto].
+apply Keep;intros i I;apply Away;cbn in I|-*;tauto.
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs&_&L&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QJU.YHu L)as ->.
set(en:=set_locals ls(dec_clock x))in*;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YEV en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT en z ev sp rv Ex Read Body)as(_&_&K).
split;[apply Transfer;apply K;[apply(Fd 8 ltac:(cbn;auto)16 ltac:(cbn;auto))|apply(Fd 232 ltac:(cbn;auto)16 ltac:(cbn;auto))]|apply K,Away;cbn;auto 8].
+pose proof(YR8 en z tag ex(proj1 Mx)Body)as Eq.
pose proof(f_equal fst Eq:memory z=memory en)as Mem.
split;[apply Transfer;rewrite Mem;reflexivity|rewrite Mem;reflexivity].
- apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*.
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hp&Lo&Floor&Ordered&Top).
destruct Bank as(base' &cap' &top' &B' &C' &Hp' &Below&Apart).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Hp in Hp';injection Hp' as<-.
pose proof(Ba base cap B C)as Bb.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
*destruct(Ydfg en z ev base sp cap fp top rv Mx Fr Ex B S C Room(proj2 Limit)Low Fit Hp Lo Floor Ordered Top Width Body)as(_&Bt&Ct).
pose proof(Y2j en z ev base cap sp rv Mx Fr Ex B S C Room(proj2 Limit)ltac:(change(dimword 64)with 18446744073709551616;lia)Width Body)as Keep.
split.
-- intros b c Bz Cz;rewrite Bt in Bz;injection Bz as<-;rewrite Ct in Cz;injection Cz as<-;exact Bb.
-- apply Keep;[unfold Ymy;lia|apply Away;cbn;auto].
*destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
-- destruct(YdC1 en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia)ltac:(lia)Width Body)as(Above&New).
pose proof(Yd9C en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia)ltac:(lia)Width Body)as Heap.
destruct(New Top)as(ns&Bn&Height&Cn&NewLow&Span&Fpn&Topn&NewOrder).
split.
++intros b c Bz Cz;rewrite Bn in Bz;injection Bz as<-;rewrite Cn in Cz;injection Cz as<-.
assert(Sz:w2n(n2w(YBe cap):word 64)=YBe cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold YBe;change(dimword 64)with 18446744073709551616;lia]).
rewrite Sz;destruct Lev;lia.
++destruct Lev as[H|H];[exact(Heap a H)|apply Above;[lia|intros i I;apply Away;destruct I as[<-|[<-|[<-|[]]]];cbn;auto 8]].
-- destruct(YbVC en z ev sp cap _ Mx Fr Ex S C Max Full Body)as([Bad|Bad] &_);discriminate Bad.
+change(tag=strlit "EvmErr")in Good;subst tag;destruct(YSB en z ev sp cap ex Mx Fr Ex S C Size(proj2 Limit)Body)as(_&_&Eq).
pose proof(f_equal fst Eq:memory z=memory en)as Mem.
split;[apply Transfer;rewrite Mem;reflexivity|rewrite Mem;reflexivity].
Qed.
Theorem Yf9U {F}stmt(s t:state 64 F)ev rec fuel r a:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y3b s ev rec ->YvG s ev a ->Yna ev rec a ->evaluate(stmt,s)=(r,t) ->YaX r ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Ba Cls Run Flow.
set(P:=fun x:state 64 F=>Y3b x ev rec/\YvG x ev a/\memory x a=memory s a).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack&Bank&Record) &Bx&Old);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(YiU x y ev rec Eq Stack)|split;[exact(Ydfe x y ev rec Eq Bank)|exact(ProofBatch0067.QEx.YdzE x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold Yl in Bb,Cc;rewrite Mem in Bb,Cc;exact(Bx base cap Bb Cc)|now rewrite Mem]. }
exact(proj2(proj2(YvW stmt s P Transfer _(Yqm stmt s P Transfer YcN(YD9 stmt s ev rec a(memory s a)M Fr Gap Cls)M fuel)M stmt Check s r t(reached_root _ _) (conj Live(conj Ba eq_refl))Run Flow))).
Qed.
Import QBh QZV QfB Qgb QV8 QwM Qbu QMy QtD Qdu Qnh QIv QPQ.
Lemma Yf9V {F}(s:state 64 F)ev rec hp a:YEa s ev rec ->YH ev ->Yn s hp ->YeP s ev a ->w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\w2n a<w2n ev) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yn in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yy)with scratchStart in Hl.
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[right;right;left;reflexivity|right;right;right;reflexivity|].
destruct(Y9S s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(Yf8o s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|right;left;lia].
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;left;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
  Theorem Yf9W {F}stmt(s t:state 64 F)root stack ev rec tail l hp fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->Y3b s ev rec ->Yl s ev 88=panSem.Word l ->YEY s ev rec l ->evaluate(stmt,s)=(r,t) ->YaX r ->YvQ t ev rec tail.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
pose proof Live as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(Yt0 stmt s t ev rec fuel r Check M Fe(proj1 Live)Run Flow)as(_&Keys&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YvG s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,Yna ev rec a ->YvG s ev a ->memory t a=memory s a)by(intros a K A;exact(Yf9U stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->Yna ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
apply(YV8 s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YTQ Yd96 Yjt Ynv];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YVg s ev rec base(w2n cap)hp(YfC s ev rec Act)Fe Hp Low Fit ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(Yf9V s ev rec hp a(YfC s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(YJt s p q b len a(YfC s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.
  Lemma Y8o {F} stmt(s:state 64 F)ev rec l:mapped s ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,YcN f=true ->YJ site f args ->YcR stmt s(fun x=>Y3b x ev rec/\YEY x ev rec l/\Yl x ev 88=panSem.Word l)site f args.
Proof.
intros M Fr Gap site f args Check Here x p ls rt o z At(Words&Pl&L88)Enter Body Good.
split;[exact(YdzO stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
pose proof Words as((Ex&Cur&Empty&St) &Bank&Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall i,i<280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fd:forall j,List.In j[8;88;232] ->forall i,List.In i[0;16;64;104;184] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ intros j J i I E;apply(f_equal(@w2n 64))in E;destruct J as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite !Off in E by lia;lia. }
assert(Transfer:forall y:state 64 F,(forall j,List.In j[8;88;232] ->memory y(ev+n2w j)%w=memory x(ev+n2w j)%w) ->YEY y ev rec l/\Yl y ev 88=panSem.Word l).
{ intros y K;split;[intros b c Bb Cc;unfold Yl in Bb,Cc;rewrite K in Bb,Cc by(cbn;auto);exact(Pl b c Bb Cc)|unfold Yl;rewrite K by(cbn;auto);exact L88]. }
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
pose proof(Yx9 _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in*.
apply Transfer;intros j J.
pose proof(YDT p en ev _ _(ev+n2w j)%w(proj1 Mx)Ex(YA1 _ _ Globals) (Yx9 _ _ Calls)Foot ltac:(intros i I;apply Fd;[exact J|cbn in I|-*;tauto]))as Safe.
exact(Yh0 p en _(proj1 Mx)Safe(p,en)(reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs&_&L&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QJU.YHu L)as ->.
set(en:=set_locals ls(dec_clock x))in*;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YEV en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT en z ev sp rv Ex Read Body)as(_&_&K).
apply Transfer;intros j J;apply K;apply(Fd j J 16 ltac:(cbn;auto)).
+pose proof(f_equal fst(YR8 en z tag ex(proj1 Mx)Body):memory z=memory en)as Mem.
apply Transfer;intros j J;rewrite Mem;reflexivity.
- apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yf9P en z ev rec l o Mx Fr Ex St Bank Width Pl Body Good)as Pz.
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hp&Lo&Floor&Ordered&Top).
split;[exact Pz|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
*pose proof(Y2j en z ev base cap sp rv Mx Fr Ex B S C Room(proj2 Limit)ltac:(change(dimword 64)with 18446744073709551616;lia)Width Body)as Keep.
unfold Yl;rewrite Keep;[exact L88|unfold Ymy;rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia].
*destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
-- destruct(YdC1 en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia)ltac:(lia)Width Body)as(Above&_).
unfold Yl;rewrite Above;[exact L88|rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Off in E by lia;lia].
-- destruct(YbVC en z ev sp cap _ Mx Fr Ex S C Max Full Body)as([Bad|Bad] &_);discriminate Bad.
+change(tag=strlit "EvmErr")in Good;subst tag;destruct(YSB en z ev sp cap ex Mx Fr Ex S C Size(proj2 Limit)Body)as(_&_&Eq).
unfold Yl;rewrite(f_equal fst Eq:memory z=memory en);exact L88.
Qed.
Theorem Yf9X {F}stmt(s t:state 64 F)ev rec l fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y3b s ev rec ->YEY s ev rec l ->Yl s ev 88=panSem.Word l ->evaluate(stmt,s)=(r,t) ->YaX r ->YEY t ev rec l/\Yl t ev 88=panSem.Word l.
Proof.
intros Check M Fr Gap Live Pl L88 Run Flow.
set(P:=fun x:state 64 F=>Y3b x ev rec/\YEY x ev rec l/\Yl x ev 88=panSem.Word l).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack&Bank&Record) &Px&Lx);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(YiU x y ev rec Eq Stack)|split;[exact(Ydfe x y ev rec Eq Bank)|exact(ProofBatch0067.QEx.YdzE x y Eq Record)]]|].
split;[intros b c Bb Cc;unfold Yl in Bb,Cc;rewrite Mem in Bb,Cc;exact(Px b c Bb Cc)|unfold Yl in*;now rewrite Mem]. }
exact(proj2(YvW stmt s P Transfer _(Yqm stmt s P Transfer YcN(Y8o stmt s ev rec l M Fr Gap)M fuel)M stmt Check s r t(reached_root _ _) (conj Live(conj Pl L88))Run Flow)).
Qed.
End Qkh.
Module QbB1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qdc QJ QN QT Qad.
Import QtL FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import QE1 Q6u QD6 QZ.
  Lemma Yf9Y {F}(s:state 64 F)tab ok on oo oc size stride a:YnX s tab ok on oo oc size stride -> (forall keys ord cap,Yl s tab 32=panSem.Word keys ->Yl s tab 48=panSem.Word ord ->Yl s tab 80=panSem.Word(n2w cap) ->cap<134217728 ->w2n keys<=w2n ord ->w2n a+8<=w2n keys \/w2n ord+(cap+1)*8<=w2n a) ->forall ns,Yl s tab 40=panSem.Word ns ->w2n ns<scratchStart ->YOJ s tab stride a.
Proof.
intros R Apart ns N40 Heap keys nodes ord cap K N O C Small.
pose proof R as(keys' &nodes' &ord' &pos&next&root&tag&cap' & (O' &Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yl s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as<-.
rewrite(proj2 Ns)in N;injection N as<-.
rewrite(proj2 Os)in O;injection O as<-.
rewrite(proj2 Ns)in N40;injection N40 as<-.
change(w2n Yy)with scratchStart in*.
destruct Place as[(Ek&En&Eo&Ec&Hn&_)|(Sk&KE&NO&_)];[lia|].
destruct(Apart keys' ord' cap'(proj2 Ks)(proj2 Os)V80 Cb ltac:(nia))as[Lo|Hi'];unfold Yuk;repeat split;lia.
Qed.
End QbB1.
Module QbB2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ Qfx Qgu QaV Qfa Qbo Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qmx Qfa QL0 QaY Qc9 Qbr.
Import asm.
Import lemmas.
Import QUv QadE Qct.
Section SwapInvariantMem.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis stack:forall s,P s ->Ya9 s ev rec.
Hypothesis phrase:forall stmt s t fuel r,Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaX r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma Yf9Z(s t:state 64 F)item sp r:mapped s ->YH ev ->Ya s(strlit "item")item ->Yl s ev 16=panSem.Word sp ->w2n item<w2n sp ->P s ->evaluate(swap_call,s)=(r,t) ->YaX r ->P t.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(data u(set_locals(locals s)u)eq_refl eq_refl);exact(positions en u(n2w 0)item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(data s en eq_refl eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem Yf9a(s t:state 64 F)item r:mapped s ->YH ev ->Ya s(strlit "item")item ->P s ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YI _ _ _ _ Charge M)as Mx.
pose proof(stack x Lx)as(V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yil _ _ _ _ Charge);exact Item).
assert(H:eval x(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl x ev _ _ V);[apply(Ycr x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ybc(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(data x(empty_locals x)eq_refl eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Yf9Z x u item sp _ Mx Fr It Height Test Lx Swap Flow).
*pose proof(Yf9Z x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem Yf9b b(s t:state 64 F)r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->P s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdBO b Range)as L.
unfold QUv.routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdBQ(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdBQ;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdBS b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdBT b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(Yf9a en u _ result M Fr A(data s en eq_refl eq_refl Live)Body G)as Lu.
apply(data u t End);[|exact Lu].
rewrite(proj1(evaluate_invariants _ _ _ _ Run)).
exact(eq_sym(proj1(evaluate_invariants _ _ _ _ Body))).
Qed.
End SwapInvariantMem.
End QbB2.
Module QX4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae.
Import QdT QZ Qaa QaV QgH QaF Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QEx Qa2.
Import Qkh QbB2 QR7 QMT QBh QbB0 QZV QPQ Qbu Qb1 QdT QaS Qae QwK Qvj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YUC {F}(x:state 64 F)ev rec tail:YvQ x ev rec tail ->exists hp,Yn x hp.
Proof.
intros((tab&keys&nodes&ord&cap&size&stride&_&R&_) &_).
destruct(ready_heap x tab keys nodes ord cap size stride R)as(hp&H&_);exists hp;exact H.
Qed.
Lemma Yf9c {F}(x y:state 64 F)root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->YvQ x ev rec tail ->YvQ y ev rec tail.
Proof.
intros N D A Px;destruct(YUC x ev rec tail Px)as(hp&Hp).
pose proof(f_equal fst D:memory y=memory x)as Mem;pose proof(f_equal snd D:globals y=globals x)as Gl.
apply(Yf9I x y root stack ev rec tail hp N Px Hp A);[intros low L;unfold YaJ in*;rewrite Gl;exact L|intros;rewrite Mem;reflexivity|intros;rewrite Mem;reflexivity].
Qed.
  Theorem Yf9d {F} b(s t:state 64 F)root stack ev rec tail l r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YaE s ev rec ->YvQ s ev rec tail ->YEY s ev rec l ->Yl s ev 88=panSem.Word l ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YaE t ev rec/\YvQ t ev rec tail/\YEY t ev rec l/\Yl t ev 88=panSem.Word l.
Proof.
intros Range O M N Live Ps Pl L88 Run Flow.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>YaE x ev rec/\YvQ x ev rec tail/\YEY x ev rec l/\Yl x ev 88=panSem.Word l).
change(P t).
refine(Yf9b ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A(Sx&Px&Plx&Lx);pose proof(f_equal fst D:memory y=memory x)as Mem.
split;[exact(YeG x y ev rec D Sx)|split;[exact(Yf9c x y root stack ev rec tail N D A Px)|]].
split;[intros b0 c Bb Cc;unfold Yl in Bb,Cc;rewrite Mem in Bb,Cc;exact(Plx b0 c Bb Cc)|unfold Yl in*;rewrite Mem;exact Lx].
- intros x(Sx&_);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx(Sx&Px&Plx&Lx)E Good.
destruct(YUC x ev rec tail Px)as(hp&Hp).
pose proof Sx as(St&Bk&R).
split;[exact(Y3a stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
split;[exact(Yf9W stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx Lx Plx E Good)|].
exact(Yf9X stmt x y ev rec l fuel rr Checked Mx Fx Gap Sx Plx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj(Sx&Px&Plx&Lx)E.
destruct(YUC x ev rec tail Px)as(hp&Hp).
destruct(Ye0w x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy&_).
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h&c&fp&top&B&Hh&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite H in Hh;injection Hh as<-.
destruct(Ye0s x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G&Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold Ymy;rewrite Off by lia;lia).
split;[exact Sy|split].
+apply(Yf9J x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx);[|exact E].
intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1].
+split;[intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc)|unfold Yl in*;rewrite Fk by lia;exact Lx].
- exact(conj Live(conj Ps(conj Pl L88))).
Qed.
Import QeY QgH QfP QaF Qao Qay.
  Theorem Yf9e {F}(s t:state 64 F)root stack ev rec tail l b:144<=b<=159 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YaE s ev rec ->YvQ s ev rec tail ->YEY s ev rec l ->Yl s ev 88=panSem.Word l ->evaluate(Yz,s)=(None,t) ->YaE t ev rec/\YvQ t ev rec tail/\YEY t ev rec l/\Yl t ev 88=panSem.Word l.
Proof.
intros Range Fetch M N Live Ps Pl L88 Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(en:=Ya2 s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaE z ev rec/\YvQ z ev rec tail/\YEY z ev rec l/\Yl z ev 88=panSem.Word l).
{ intros z r Run Good;exact(Yf9d b en z root stack ev rec tail l r Range eq_refl M N Live Ps Pl L88 Run Good). }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Plz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcS z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 F)End).
assert(Gl:globals t=globals u)by exact(f_equal(@globals 64 F)End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal(@memaddrs 64 F)End).
destruct(YUC z ev rec tail Pz)as(hpz&Hpz).
assert(Pu:YvQ u ev rec tail)by exact(Yf9T entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeG u t ev rec(f_equal(@Yx _)End)(YdzT entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(Yf9c u t root stack ev rec tail N(f_equal(@Yx _)End)Ad Pu)|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End QX4.
Module QbB3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qct Qab Qaj QQ Qbf QT QN Qap QZ Qbo QaV Qfx Qgu Qfa QU QJ QarO QarR QarQ QarX QarT QarW QarV QarU QarS QarP Qa3C Qbc QL0 Qam Qc9 QbX QarZ Qbr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import extra.
Import QQ QaV Qaj Qarb Qct QfQ.
Section ExtendedSwapsMem.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya9 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt[Ye13;Ye1O;Ye1X] ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaX r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yl x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(Ye12 a b,x)=(r,u) ->YaX r ->P u.
Local Lemma Same_mem(s t:state 64 F):Yj t=Yj s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)). Qed.
Theorem Yf9f(x t:state 64 F)key a b i j mx r:mapped x ->YH ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->P x ->evaluate(Ye14 key a b,x)=(r,t) ->Yah r ->P t.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof(Stack x Lx)as(V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)).
assert(H:eval x(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl x ev _ _ V);[apply(Ycr x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(Ye10 key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[Ye10 eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ye11 key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ye11;change(match eval x(Ybc(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(Ye10 key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ye14 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(Same_mem x(empty_locals x)eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(Ye12 a b,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
*pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(Checked Ye13 u t r(or_introl eq_refl) (YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem Yf9g(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->P s ->evaluate(Ye1A,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Ye1A in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(Ye18 en u imm v eq_refl Body)as(idx& -> &Small).
lazymatch type of E with context[evaluate(Ye19,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye19,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with|- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(Yf9f x last(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.
Theorem Yf9h(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Ye1C,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye1C in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(YfI v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Ye1A,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1A,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(Yf9g x last imm res Mu Fr Nval(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.
Theorem Yf9i(s t:state 64 F)i j r:mapped s ->YH ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->P s ->evaluate(Ye1L,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ye1L in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
pose proof(YadY false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ye1K,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1K,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "mx")(YSh false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(Yadc false i j)as Bound;cbn iota in Bound.
match goal with|- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(Yf9f x last(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YSh false i j)res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.
Theorem Yf9j(s t:state 64 F)imm r:mapped s ->YH ev ->w2n imm<256 ->let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->P s ->evaluate(Ye1S,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ye1S in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye1O,s))as[[err|]x]eqn:Branch in Run.
- injection Run as<- <-;exact(Checked Ye1O s x _(or_intror(or_introl eq_refl))M Fr Live Branch Flow).
- pose proof(Ye1R s x _ _ Q R Branch)as Facts.
pose proof(Ye1J imm Small)as Fit;unfold Ye1H in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;destruct Facts as(E&I&J);destruct Fit as(Bi&Bj);exact(Yf9i x t _ _ r(YI _ _ _ _ Branch M)Fr I J Bi Bj(Same_mem s x E Live)Run Flow).
Qed.
Theorem Yf9k(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->evaluate(Ye1U,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ye1U in Run;destruct(Ye1V _ _ _ _ _ _ _ K Run)as(t1&E1&F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(Ye1V _ _ _ _ _ _ _ Q E1)as(t2&E2&F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(Ye1V _ _ _ _ _ _ _ R E2)as(t3&E3&F3).
destruct(Ye1V _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4&E4&F4).
destruct(Ye1V _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5&E5&F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Same_mem t5 t ltac:(congruence)).
exact(Yf9j s5 t5 imm r M Fr Small eq_refl eq_refl(Same_mem s s5 eq_refl Live)E5 Flow).
Qed.
Lemma Yf9l(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->evaluate(Ye1Y,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Imm Small Live E Good;unfold Ye1Y in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye1X,s))as[[err|]x]eqn:G in E.
- injection E as<- <-;exact(Checked Ye1X s x _(or_intror(or_intror(or_introl eq_refl)))M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[Ye1X Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_&&_)%bool in G|];discriminate.
- now injection G. }
exact(Yf9k s t imm r M Fr Imm Small Live E Good).
Qed.
Theorem Yf9m(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Ye1a,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye1a in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq(proj1(evaluate_invariants _ _ _ _ Body))Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye1G en u v Body)as(imm& -> &Small).
lazymatch type of E with context[evaluate(Ye1Y,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1Y,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(Yf9l x last imm res Mu Fr Nval Small(Same_mem u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.
End ExtendedSwapsMem.
Section ChargedExtendedSwapsMem.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya9 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaX r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yl x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(Ye12 a b,x)=(r,u) ->YaX r ->P u.
Local Lemma Yf9n stmt s t r:In stmt[Ye13;Ye1O;Ye1X] ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaX r ->P t.
Proof. intros[<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem Yf9o(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye1C,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(Yf9h ev rec P Stack Data Yf9n Positions x t r(YI _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
Theorem Yf9p(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye1a,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(Yf9m ev rec P Stack Data Yf9n Positions x t r(YI _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End ChargedExtendedSwapsMem.
Lemma Yf9q {F}(s t:state 64 F)op f p(P:state 64 F->Prop)r: (exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->Ya s(strlit "op")op ->mapped s -> (forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->P x ->P y) -> (forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yah out ->P z) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros(cost&Route)Look Op M Move Body Run Flow.
destruct(Yl2 _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Ykv in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Move u);[reflexivity|reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as<- <-;eapply(Move u);[reflexivity|reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End QbB3.
Module QdM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QdT QZ Qaa Qfx Qgu QaV Qfa QgH QaF Qay Qao Qbo Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qkh QBh QbB0 QZV.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import QdT QZ Qaa Qfx Qgu QaV Qfa Qbo Qaj Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3 QMT QR7 Qmx QX4 QbB3 QFI QeY QgH QfP QaF Qao Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition xinv {F}(ev rec:word 64)tail l(x:state 64 F):=YaE x ev rec/\YvQ x ev rec tail/\YEY x ev rec l/\Yl x ev 88=panSem.Word l.
Lemma YfR {F}(x y:state 64 F)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N D A(Sx&Px&Plx&Lx);pose proof(f_equal fst D:memory y=memory x)as Mem.
split;[exact(YeG x y ev rec D Sx)|split;[exact(Yf9c x y root stack ev rec tail N D A Px)|]].
split;[intros b0 c Bb Cc;unfold Yl in Bb,Cc;rewrite Mem in Bb,Cc;exact(Plx b0 c Bb Cc)|unfold Yl in*;rewrite Mem;exact Lx].
Qed.
Lemma Yf9r {F}stmt(x y:state 64 F)root stack ev rec tail l fuel rr:nested_frames root stack((ev,rec)::tail) ->Yeo(effect_function YcN fuel)stmt=true ->mapped x ->xinv ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->YaX rr ->xinv ev rec tail l y.
Proof.
intros N Checked Mx(Sx&Px&Plx&Lx)E Good.
destruct(YaK _ _ _ N)as((Fx&Gap&_) &_).
destruct(YUC x ev rec tail Px)as(hp&Hp).
pose proof Sx as(St&Bk&R).
split;[exact(Y3a stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
split;[exact(Yf9W stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx Lx Plx E Good)|].
exact(Yf9X stmt x y ev rec l fuel rr Checked Mx Fx Gap Sx Plx Lx E Good).
Qed.
Lemma Yf9s {F}(x y:state 64 F)root stack ev rec tail l i j sp rv:nested_frames root stack((ev,rec)::tail) ->mapped x ->Ya x(strlit "i")i ->Ya x(strlit "j")j ->Yl x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinv ev rec tail l x ->evaluate(Yh guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinv ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Sx&Px&Plx&Lx)E.
destruct(YaK _ _ _ N)as((Fx&Gap&_) &_).
pose proof Fx as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(YUC x ev rec tail Px)as(hp&Hp).
destruct(Ye0w x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy&_).
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h&c&fp&top&B&Hh&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite H in Hh;injection Hh as<-.
destruct(Ye0s x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G&Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold Ymy;rewrite Off by lia;lia).
split;[exact Sy|split].
+apply(Yf9J x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx);[|exact E].
intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1].
+split;[intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc)|unfold Yl in*;rewrite Fk by lia;exact Lx].
Qed.
  Lemma Yf9t {F}(s t:state 64 F)root stack ev rec tail l left_arg right_arg i j sp r:nested_frames root stack((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinv ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->xinv ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YfR u(set_locals(locals s)u)root stack ev rec tail l N eq_refl eq_refl).
exact(Yf9s en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
  Theorem Yf9u {F} exchange(s t:state 64 F)root stack ev rec tail l:eval s Yar=Some(ValWord(n2w(YNP exchange))) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(en:=Ya2 s(n2w(YNP exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinv ev rec tail l z).
{ intros z r Run Good;destruct(Ye2B exchange)as(Route&Look).
apply(Yf9q en z _ _ _(xinv ev rec tail l)r Route Look eq_refl M(fun x y D A=>YfR x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:xinv ev rec tail l entry)by exact Live.
destruct exchange; [refine(Yf9p ev rec(xinv ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)|refine(Yf9o ev rec(xinv ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x(w:xinv ev rec tail l x)=>proj1(proj1 w)) |exact(fun x y D A=>YfR x y root stack ev rec tail l N D A) |exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>Yf9t x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl) |exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>Yf9r stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw) |idtac].
}
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(n2w(YNP exchange))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as(Lz&Pz&Plz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcS z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 F)End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal(@memaddrs 64 F)End).
destruct(YUC z ev rec tail Pz)as(hpz&Hpz).
assert(Pu:YvQ u ev rec tail)by exact(Yf9T entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeG u t ev rec(f_equal(@Yx _)End)(YdzT entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(Yf9c u t root stack ev rec tail N(f_equal(@Yx _)End)Ad Pu)|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End QdM.
Module Q4N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ Qag ProtectedGlobal Qad.
Import QZ Qaa Qfx QaV Qfa QgH QaF Qay Qao Qbo Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qkh QbB0.
Import QL0 QEx Qkz Qa2 QPT Qj5 Qbp QaP Qa3 QR7 Qvr QX4 QmM QfP.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby Qag ProtectedGlobal Qad.
Import QZ Qaa Qfx QaV Qfa QgH QaF Qay Qao Qbo Qaj QNU QNX QNm QPk Qa7 QpL QwK Qgp Qvj QdM QeY Qbe QQ Qmi Qau QBh QfB Qgb QV8 Qbu QaS Qb1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YCh {F}(x y:state 64 F):mapped x ->mapped y ->memaddrs y=memaddrs x.
Proof. intros(_&A)(_&B);rewrite A,B;reflexivity. Qed.
  Theorem Yf9v {F}(s t:state 64 F)root stack ev rec tail l hp nbytes r:mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->xinv ev rec tail l s ->evaluate(YSY,s)=(r,t) ->Yah r ->xinv ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(Ls&Ps&Pl&L88).
pose proof(YcS s ev rec Ls)as Low.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBF s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\Yeh x u(w2n hp)(w2n nbytes) /\evaluate(YUk,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBE x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBG x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n Yy)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:YaE u ev rec).
{ apply(Ydzl s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act&Tl&_).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->YeY s p b len ->forall a,YD b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:YEa s p q)by(destruct In as[E|In];[injection E as<- <-;exact(YfC s ev rec Act)|exact(YfC s p q(Tl p q In))]).
destruct(YJt s p q b len a Pp Rs Cw)as(h&H&Lo2&_).
rewrite Hp in H;injection H as<-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(Yf9I s u root stack ev rec tail hp N Ps Hp(YCh s u M Mu)).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a A;apply KeepU;right;lia.
+exact Seg.
- intros b0 c Bb Cc;unfold Yl in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold Yl;rewrite Fk by lia;exact L88. }
assert(Flow:YaX r)by(destruct r;exact Good||exact Logic.I).
pose proof(Yf9r YUk u z root stack ev rec tail l 2 r N immediate_tail_checked Mu Lu Tail Flow)as Lz.
apply(YfR z t root stack ev rec tail l N(eq_trans End Last));[|exact Lz].
apply YCh;[exact(YI _ _ _ _ Tail Mu)|exact(YI _ _ _ _ Run M)].
Qed.
Import QaY Q1t Q20 Q28 Qag QL0 QgH QfP QaF Qao Qay QbB0.
Lemma Yf9w {F}(s t:state 64 F)root stack ev rec tail l hp nbytes r:mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->xinv ev rec tail l s ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->xinv ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(YbVo s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YSY,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Yf9r(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Good).
- pose proof(Yf9r(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yil s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(Yf9v u t root stack ev rec tail l hp nbytes r(YI _ _ _ _ E M)N(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.
Theorem Yf9x {F} b(s t:state 64 F)root stack ev rec tail l hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinv ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->xinv ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(YbuF b Range)as L.
unfold routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbuI b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybub b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(Yf9w en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(YfR u t root stack ev rec tail l N End);[|exact Lu].
apply YCh;[exact(YI _ _ _ _ Body M)|exact(YI _ _ _ _ Run M)].
Qed.
  Lemma Yf9y {F}(z t:state 64 F)root stack ev rec tail l exn:mapped z ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l z ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yxl,z)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Mz N(Lz&Pz&Plz&Lxz)Er Handler.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(Yiv z t exn(proj1 Mz)Er Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock z))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcS z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 F)End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal(@memaddrs 64 F)End).
destruct(YUC z ev rec tail Pz)as(hpz&Hpz).
assert(Pu:YvQ u ev rec tail)by exact(Yf9T entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeG u t ev rec(f_equal(@Yx _)End)(YdzT entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(Yf9c u t root stack ev rec tail N(f_equal(@Yx _)End)Ad Pu)|].
split.
- intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
- unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Theorem Yf9z {F}(s t:state 64 F)root stack ev rec tail l hp b:95<=b<=127 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=Ya2 s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinv ev rec tail l z).
{ intros z r Run Good;exact(Yf9x b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(Yf9y caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
Import Qb1 Qfx QX4 QmM QR7.
  Theorem YfA0 {F}(s t:state 64 F)root stack ev rec tail l op fuel:Yyl YcN fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinv ev rec tail l z).
{ intros z r Run Flow;unfold Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Yf9r leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(Yf9y caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
  Theorem YfA1 {F}(s t:state 64 F)root stack ev rec tail l hp b:YrB b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(Yf9u false s t root stack ev rec tail l Fetch M N Live Call).
+exact(Yf9u true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up.
pose proof Live as(Ls&Ps&Pl&L88).
exact(Yf9e s t root stack ev rec tail l b(conj Lo Up)Fetch M N Ls Ps Pl L88 Call).
+apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
exact(Yf9z s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
*exact(YfA0 s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End Q4N.
Module QbB4.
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
Import QT QN Qa1 QkO QbX QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QA9 QdI Qab QC2 QaMd QJ.
Theorem YW9 {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->exists(entry z before last:state 64 F),Yj entry=Yj s/\code entry=Yi/\ reached(Yh guestFn_frame_start)s prologue entry/\ ((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\FLOOKUP(locals before)(strlit "done")=Some v/\Yj before=Yj z) \/ (exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\ FLOOKUP(locals handler)(strlit "err")=Some err/\Yj handler=Yj z/\code handler=Yi/\evaluate(Y4w,handler)=(None,before))) /\ evaluate(Y8V,before)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_&&_)%bool in B2;[|discriminate B2].
destruct(clock _=?0)eqn:Tick in B2;[discriminate B2|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
assert(Inside:reached(Yh guestFn_frame_start)s prologue entry)by(exact(YcMJ s C Tick)).
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] =>destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[left;exists v;split;[exact Run|split;reflexivity]|auto]]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y4w in B2 end.
destruct(evaluate(Y4w,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(YiM Y4w eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
End QbB4.
Module QSx.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Ast.
Import Qkj Qes Qait Ql4 QZC QZz QcS Qdg Qa4 ProtectedGlobal Qij QN QJ QZ Qap Qaa.
Open Scope N_scope.
Lemma YfA2 {F}(s t:state 64 F)ev:Yhs s ev -> (forall a,YeuJ ev a ->memory t a=memory s a) -> (exists fp top,FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\scratchStart<=w2n fp/\w2n fp<=w2n top<=w2n ev) ->Yhs t ev.
Proof.
intros(base&sp&cap&oldfp&oldtop&B&S&C&Size&Limit&Floor&Fit&_)Cells(fp&top&Fp&Top&Lower&Order&Upper).
assert(W:forall i,List.In i[8;16;232] ->Yl t ev i=Yl s ev i)by(intros i I;apply Cells;exists i;auto).
exists base,sp,cap,fp,top;rewrite !W by(cbn;auto);repeat split;try assumption;lia.
Qed.
Lemma YfA3 {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->Yhs s ev ->globals t=globals s -> (forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a) ->Yhs t ev.
Proof.
intros Fr Gap St G Keep;apply(YfA2 s t ev St).
- intros a W;apply Keep;pose proof(proj2(YeuK ev rec a Fr Gap W))as Above.
intro E;subst a;rewrite Yq in Above by(pose proof(w2n_lt ev);lia);lia.
- destruct St as(b&h&cap&fp&top&_&_&_&_&_&_&_&T&Fp&Lo&Ord&Hi).
exists fp,top;rewrite G;auto.
Qed.
Lemma YfA4 {F}(s t:state 64 F)ev raised v:code s=Yi ->Yhs s ev ->evaluate(Ya4,s)=(YdZ raised v,t) -> (forall a,YeuJ ev a ->memory t a=memory s a) ->Yhs t ev.
Proof.
intros C Stack Run Cells;apply(YfA2 s t ev Stack Cells).
destruct Stack as(b&h&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&Hi).
assert(Initial:YeK(w2n ev)(globals s))by(exists fp,top;auto).
assert(Marks:Ybr3 s(w2n ev)0)by(intros st sh tail R _;exact(YbrA s st _ _ C Initial R eq_refl)).
destruct(Ybr6 s(w2n ev)0 C Marks(Ya4,s)(reached_root _ _)depth_locally_safe _ _ Run ltac:(destruct raised;exact Logic.I)(N.le_0_l _)Initial)as(f&p&Fz&Tz&Bounds).
pose proof(YbU _ _(@Yoh _ _)_ depth_keeps_frame_floor s t _ C Run)as K.
rewrite K,Fp in Fz;injection Fz as<-;exists fp,p;rewrite K;auto.
Qed.
End QSx.
Module QRZ.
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
Import QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaP Qbp Qj5 Qkj QiB.
Definition YfA5 {F}(s t:state 64 F)ev:=forall a,YeuJ ev a ->memory t a=memory s a.
End QRZ.
Module Q3g.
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
Import QT QN Qam QkO QbX QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QaK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QA9 Qab QcO QJ.
Lemma YfA6 {F}(s t:state 64 F)ret:evaluate(Y8V,s)=(Some(panSem.Return ret),t) ->YVK t \/ (FLOOKUP(locals s)(strlit "done")=Some(ValWord(n2w 0)) /\ Yj t=Yj s).
Proof.
intro E;cbv[Y8V Yh guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)(strlit "done"))as[[[w]| |]|]eqn:D in E;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z in E;cbn in E.
- apply bool_decide_spec in Z;subst w;right;split;[exact D|].
change(match evaluate(panLang.Skip,s)with(Some a,u)=>(Some a,u)|(None,u)=>evaluate(panLang.Return(panLang.Const(n2w 0)),u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate E;injection E as _<-;reflexivity.
- rewrite Z in E;cbn in E;left;lazymatch type of E with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[r u]eqn:Put end.
assert(Fall:r=None).
{ destruct r as[out|];[injection E as ->_;lazymatch type of Put with evaluate(?p,_)=_=>exact(False_rect _(YiM p eq_refl _ _ _ Put))end|reflexivity]. }
subst r;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate E;injection E as _<-.
assert(Rec:exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Put as Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval extra.OPT_MMAP]in Check;destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| |]|]eqn:R;try discriminate Check;eexists;reflexivity. }
destruct Rec as(rec&R).
destruct(YbT s u(YfP(strlit "cur_cont")32)(panLang.Const(n2w 1))_(n2w 1)(YdQ _ _ _ _ R)eq_refl Put)as(Dom&Cell&_).
destruct(Ybr _ _ _ _ Put)as(_&G).
change(YVK u);unfold YVK,Ybc;apply(YOd u _(rec+n2w 32)%w _);[apply YdQ;rewrite G;exact R|rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Dom|exact Cell].
Qed.
End Q3g.
Module QbB5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN Qaj QQ QdI QZZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Continuation.
Context {F:Type}.
Definition YfA7(r:option(result 64)) :=match r with|None=>True|Some(panSem.Return v) =>v=ValWord(n2w 0) |_=>False end.
Definition YfA8(p:prog 64):=forall(s t:state 64 F)r,mapped s ->evaluate(p,s)=(r,t) ->YfA7 r ->Yx t=Yx s.
Lemma YfA9 p:YmY YbTD p=true ->YfA8 p.
Proof. intros A s t r M E _;exact(YgH _ YbTF p A s t r(proj1 M)E). Qed.
Lemma zero_seq a b:YfA8 a ->YfA8 b ->YfA8(Seq a b).
Proof.
intros A B s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[x|]u]eqn:H;[injection E as<- <-;exact(A _ _ _ M H Z)|].
exact(eq_trans(B u t r(YI _ _ _ _ H M)E Z)(A s u None M H Logic.I)).
Qed.
Lemma zero_if g a b:YfA8 a ->YfA8 b ->YfA8(If g a b).
Proof.
intros A B s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try solve[injection E as _<-;reflexivity].
destruct(negb _);[exact(A _ _ _ M E Z)|exact(B _ _ _ M E Z)].
Qed.
Lemma zero_dec x sh e p:YfA8 p ->YfA8(Dec x sh e p).
Proof.
intros P s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(bool_decide _)|];try solve[injection E as _<-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;lazymatch type of B with evaluate(_,?st)=_=>exact(P st u o M B Z)end.
Qed.
Lemma zero_bind key sh f args p:YbTD f=true ->YfA8 p ->YfA8(DecCall key sh f args p).
Proof.
intros A P s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as _<-;reflexivity].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as _<-;reflexivity].
destruct(clock s=?0);[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B.
pose proof(YbTF _ A _ _ _ _ L(set_locals ls(dec_clock s))u o(proj1 M)B)as Eq.
destruct o as[res|];[destruct res|];try solve[injection E as _<-;exact Eq].
destruct(_&&_)%bool;[|injection E as _<-;exact Eq].
destruct(evaluate(p,_))as[z y]eqn:Y;injection E as<- <-.
lazymatch type of Y with evaluate(_,?st)=_=>exact(eq_trans(P st y z(YI _ _ _ _ B M)Y Z)Eq)end.
Qed.
Lemma YfAA f args(s t:state 64 F)v:evaluate(Call(Some(None,None))f args,s)<>(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[x|]u];[destruct x|];try discriminate;destruct(negb _);discriminate.
Qed.
Lemma YfAB g f args:YfA8(Seq(If g(Call(Some(None,None))f args)Skip)(panLang.Return(Const(n2w 1)))).
Proof.
intros s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If g _ _,s))as[[o|]u]eqn:H.
- injection E as<- <-;destruct o;try contradiction;rewrite evaluate_eqn in H;cbn[evaluate_body]in H.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[exfalso;eapply YfAA;exact H|].
rewrite evaluate_eqn in H;discriminate.
- rewrite evaluate_eqn in E;injection E as<- <-;discriminate Z.
Qed.
Theorem YfAC:YfA8 Yly.
Proof.
apply zero_dec;apply zero_seq;[apply zero_if;[apply zero_bind;[reflexivity|apply zero_if;[apply YfAB|apply YfA9;reflexivity]]|apply YfA9;reflexivity]|apply YfA9;reflexivity].
Qed.
End Continuation.
End QbB5.
Module QbB6.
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
Import QAw.
Open Scope N_scope.
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import Qdx.
Definition transfer_writer f:=bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
End QbB6.
Module QbB7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QbX QiB.
Local Opaque evaluate Yi guestAst.
Import QZ Qag Qeh Qq3 QdI.
Definition YfAD:=let fs:=call_closure 5000[] [strlit "run_precompile";strlit "precompile_index"]in fun f=>memb f fs.
Example dispatch_journal_check:List.forallb(entry_ok(strlit "journal_n")YfAD)(functions guestAst)=true/\ keeps_key(strlit "journal_n")YfAD Yly=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfAE {F}(s t:state 64 F)ev msg r:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 112=panSem.Word msg ->Yl s msg 136=panSem.Word(n2w 0) ->evaluate(prologue,s)=(r,t) ->r<>Some Error ->FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run Good.
destruct(YazM s t ev msg r Ev Ptr Run Good)as(Dp&Dm).
destruct(YazK s t ev msg r Ev Dp Ptr Dm NoTransfer Run)as(u&Tail&End).
rewrite(f_equal snd End:globals t=globals u).
exact(Yao _ _(proj1 dispatch_journal_check)(Yly,YFh s msg)C(proj2 dispatch_journal_check)r u Tail).
Qed.
End QbB7.
Module QbB8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QbX QiB.
Local Opaque evaluate Yi guestAst.
Import QZ Qag Qeh Qq3 QdI QbB4 QbB7 QA9 QC2 Qab.
Definition YfAF:=let fs:=call_closure 5000[] [strlit "frame_exception"]in fun f=>memb f fs.
Example catch_journal_checked:List.forallb(entry_ok(strlit "journal_n")YfAF)(functions guestAst)=true/\ keeps_key(strlit "journal_n")YfAF Y4w=true/\ keeps_key(strlit "journal_n")YfAF Y8V=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfAG {F}(s t:state 64 F)ev msg ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 112=panSem.Word msg ->Yl s msg 136=panSem.Word(n2w 0) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run.
destruct(YW9 _ _ _ C Run)as(en&z&before&last&Entry&Code&Inside&Path&Tail&End).
set(J:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "journal_n")).
assert(Same:forall u v,Yj u=Yj v ->J u=J v)by(intros u v E;exact(f_equal J E)).
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->r<>Some Error ->J z=J s).
{ intros r B Good;rewrite<-(Same _ _ Entry);apply(YfAE en z ev msg r Code);try assumption.
- rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- unfold Yl;rewrite(f_equal memory Entry:memory en=memory s);exact Ptr.
- unfold Yl;rewrite(f_equal memory Entry:memory en=memory s);exact NoTransfer. }
assert(Cb:code before=Yi).
{ rewrite<-(evaluate_code_invariant _ _ _ _ Tail),<-(f_equal code End:code t=code last),(evaluate_code_invariant _ _ _ _ Run);exact C. }
change(J t=J s);rewrite(Same _ _ End).
unfold J at 1;rewrite(Yao _ _(proj1 catch_journal_checked)(Y8V,before)Cb(proj2(proj2 catch_journal_checked))_ _ Tail).
change(J before=J s).
destruct Path as[(v&B&_&S)|(err&handler&B&_&S&Ch&H)].
- rewrite(Same _ _ S);apply(Body _ B);discriminate.
- unfold J at 1;rewrite(Yao _ _(proj1 catch_journal_checked)(Y4w,handler)Ch(proj1(proj2 catch_journal_checked))_ _ H).
change(J handler=J s);rewrite(Same _ _ S);apply(Body _ B);discriminate.
Qed.
End QbB8.
Module QbB9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QcT Qck QaH QG Qak Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qib Qam QbX Qaf QU QiB QaO QaK QcO QeM.
Local Opaque evaluate Yi guestAst.
Theorem YfAH {F}(start x:state 64 F):code start=Yi ->reached QG.entry_call start Ycj x ->exists w,eval x(Ybc(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals x)(strlit "journal_n")=Some(ValWord w).
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Ygm _ _ _ D P QG.entry_call start x Ycj Code eq_refl eq_refl X eq_refl)as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
apply YbNb in Mark;subst p;unfold YbNS in Edge;inversion Edge;subst.
destruct(Ygm _ _ _ D1 P1 QG.entry_call start z YbNS Code eq_refl eq_refl At eq_refl)as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
apply YbNc in Mark;subst p.
assert(Mem:exists w,Ya z(strlit "snapshot")w/\FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord w)).
{ unfold YbNT in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
match goal with H:shape_of ?a=One|- _=>destruct(YfI a H)as[w ->];exists w end.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
lazymatch goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>pose proof(Yvs _ _ _ _ B)as Val;pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YN _ _ Code _ _ R)B)as Data;change(FLOOKUP(globals last)(strlit "journal_n")=Some(ValWord w));rewrite(f_equal snd Data:globals last=globals st);exact Val end. }
destruct Mem as(w&Val&Journal);exists w.
assert(Store:evaluate(Yrm,z)=(None,x))by assumption.
assert(G:=proj2(Ybr _ _ _ _ Store)).
split;[|rewrite G;exact Journal].
assert(Rec:exists rec,FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Store as E;rewrite evaluate_eqn in E;cbn[Yrm evaluate_body YfP eval extra.OPT_MMAP]in E;destruct(FLOOKUP(globals z)(strlit "cur_cont"))as[[[rec]| |]|]eqn:H;try discriminate E;eexists;reflexivity. }
destruct Rec as(rec&Cur).
destruct(YbT z x(YfP(strlit "cur_cont")24)(Var Local(strlit "snapshot"))_ w(YdQ z _ rec 24 Cur)Val Store)as(Domain&W&_).
apply(YOd x _(rec+n2w 24)%w _);[apply YdQ;now rewrite G|rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact Domain|exact W].
Qed.
End QbB9.
