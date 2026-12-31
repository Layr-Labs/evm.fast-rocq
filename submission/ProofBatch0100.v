From Candidate Require Import ProofBatch0096 ProofBatch0097 ProofBatch0099 ProofBatch0080 ProofBatch0000 ProofBatch0089 ProofBatch0054 ProofBatch0055 ProofBatch0024 ProofBatch0007 ProofBatch0040 ProofBatch0062 ProofBatch0047 ProofBatch0077 ProofBatch0046 ProofBatch0021 ProofBatch0056 ProofBatch0057 ProofBatch0002 ProofBatch0092 ProofBatch0013 ProofBatch0058 ProofBatch0085 ProofBatch0023 ProofBatch0045 ProofBatch0012 ProofBatch0049 ProofBatch0065 ProofBatch0073 ProofBatch0034 ProofBatch0001 ProofBatch0039 ProofBatch0087 ProofBatch0090 ProofBatch0088 ProofBatch0098 ProofBatch0069 ProofBatch0006 ProofBatch0035 ProofBatch0053 ProofBatch0025 ProofBatch0044 ProofBatch0036 ProofBatch0064 ProofBatch0066 ProofBatch0022 ProofBatch0067 ProofBatch0082 ProofBatch0081 ProofBatch0003 ProofBatch0010 ProofBatch0028 ProofBatch0043 ProofBatch0063 ProofBatch0014 ProofBatch0011 ProofBatch0086 ProofBatch0095 ProofBatch0004 ProofBatch0093 ProofBatch0084 ProofBatch0078 ProofBatch0075 ProofBatch0083 ProofBatch0070 ProofBatch0032 ProofBatch0091 ProofBatch0018 ProofBatch0072 ProofBatch0059 ProofBatch0060 ProofBatch0026 ProofBatch0037 ProofBatch0076 ProofBatch0051 ProofBatch0079 ProofBatch0019 ProofBatch0009 ProofBatch0052 ProofBatch0071 ProofBatch0074 ProofBatch0068 ProofBatch0005 ProofBatch0061 ProofBatch0094.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
Module Qbfh.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbZM QgL QbfG QbZA Qb3 QT QEd QU QaE QQ Qa9 Qac QJ Qat Qdf Qay Qby QE7 QbMW.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Import Parameters.
Theorem YghC {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Yos tx sender \/Ycj z bs tx msg fence first sender) -> (Yos tx recipient \/Ycj z bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\ Ycb z t bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory z a) /\ forall a,YC msg 176 a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(YnC en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\ (Yos tx key \/Ycj z bs tx msg fence first key)).
{ destruct(YLr en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgSW z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgSt z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
split;[intros owns Rt;exact(proj1(proj2 Step owns Rt))|exact(conj High Message)].
- destruct(YggP z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(New&NewIndexes&NewFloor&NewLinks&Keep&High&Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep(conj High Message))).
Qed.
End Qbfh.
Module Qbfi.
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
Import QeF QaD QT QU QQ Qn9 QQf Qac QJ QgT Qab Qbk QnN QY QaK QN QrE QaT Qaiu QajT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Definition optional_tail_h:=YnI(Yh guestFn_get_account_optional).
Theorem YghD {F} root(start en result:state 64 F)target rv addr bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached root start(Yh guestFn_get_account_optional)en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yfr en tx 8 20 target ->Ya en(strlit "addr")target ->scratchStart<=w2n addr ->YUJ root start addr ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->memory result addr=memory en addr.
Proof.
intros Ms Visit R Phase Key Floor Witness Run.
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yec 8 "addr")optional_tail_h en result rv eq_refl Run)as(after&Mark&Tail).
destruct(Yg7c en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M R Phase Key Mark)as(Ra&Next).
pose proof(Yda9 en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(Ydbx en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")YxW)by(unfold YxW;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi en after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yh guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(Yzc _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yg7c m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M2 Rm(YoN after m tx 8 20 target Fm Next)K2 Write)as(Rz&_).
pose proof(Yda9 m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(Ydbx m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Yf3d root start z last target v addr bs pl rows n bo arr tx log builder msg fence first Ms(QY.reached_trans _ _ _ _ _ _ Visit Where)Rz K3 Floor Witness Read)as Hb.
rewrite<-H1;change(memory(Yj result)addr=memory(Yj after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qbfi.
Module Qbfj.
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
Import QjI Qbw QgL Qbfi QT QU QbMf Qm2 QQ QbM Qn9 Qdc Qaf QRr QJ QhJ QnN QN Qdf QtL QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YghE input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->forall key,YcG bs key \/Ycj s bs tx msg fence first key ->Ya s(strlit "addr")key ->scratchStart<=w2n addr ->YUJ(Yh guestFn_get_account)s addr ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros D start Root M Tbl key Range Ka Floor Witness Run.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Root)as Cs.
destruct(Yd7y input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YwS in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"] (Seq(If Yro YgN panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YwS;exact(reached_root _ _)).
destruct(YLE _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yeb _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
pose proof(Yef s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tbl)as Ren.
rewrite(HighK addr Floor).
destruct Range as[Sep|Own].
- exact(Yf3e _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first M Visit(proj1 Ren) (Yftr en _ _ _ _ _ _ _ _ _ _ _ _ key Ren Sep)Key Floor Witness Get).
- destruct(YlY s bs tx msg fence first key Own(proj1(proj2 Tbl)))as(Tx&_).
exact(YghD _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first M Visit(proj1 Ren) (YoN s en tx 8 20 key eq_refl Tx)Key Floor Witness Get).
Qed.
End Qbfj.
Module Qbfk.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QgL QSS Qbfg Qbfh QFl Qb3 QT QEd QU QcF Qv8 Qan Qah Quh Qm2 QaE QQ QbM Qa9 QfO QbMg Qac Qai QdK Qaf QJ QY QN Qat Qdf QG Qay Qby Qbs Qak Q2Q Qbfj Qn9.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeY get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Theorem YghF input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcG bs sender \/Ycj en bs tx msg fence first sender) -> (YcG bs recipient \/Ycj en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->R fin/\Ycb en fin bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->YUJ move en a ->memory fin a=memory en a) /\ forall a,YC msg 176 a ->memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\Ycb en x bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->YUJ move en a ->memory x a=memory en a) /\ forall a,YC msg 176 a ->memory x a=memory en a).
assert(Range:forall addr,YcG bs addr ->Yos tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(Yftt en fin P value M(conj Live(conj(fun _ V=>V)(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Own&Hi&Word);split.
+exact(Yef x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+split;[intros X V;exact(proj1(YgPj x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
split;[intros a H W;rewrite(f_equal fst Same:memory y=memory x);exact(Hi a H W)|].
intros a Cell;rewrite(f_equal fst Same:memory y=memory x);exact(Word a Cell).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Own&Hi&Word)Frame Upper _ _;split.
+exact(Ysm x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+split;[intros X V;exact(proj1(Yxh x y bs tx msg fence first hp top Frame X(Own X V)))|].
split;[intros a H W;rewrite(Upper a H);exact(Hi a H W)|].
intros a Cell;destruct Tables as(h&_&_&_&Ptr&_&_&_&_&_&End&Limit&_).
pose proof(Ydf x hp h(table_heap_before _ _ _ _ Frame)Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame a);[exact(Word a Cell)|unfold YC in Cell;lia].
- intros site args Here x body ls rt r y At(Tables&Own&Hi&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yef x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcG bs key \/Ycj z bs tx msg fence first key)).
{ destruct(YO5 en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yci en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yci en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycb z y bs tx msg fence first/\ forall a,YC msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(YWd input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(Y1f input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New&Keep&Words).
split;[exact New|split;[exact(Yfc en z y _ _ _ _ _ Oz Keep)|]].
split.
{ intros a H W.
assert(Wz:YUJ account z a).
{ intros w u val Path Read;exact(W w u val(reached_trans _ _ _ _ _ _ Seen Path)Read). }
refine(eq_trans _(Hi a H W)).
change(memory y a=memory z a).
pose proof(YghE input ctxt initial k z y v a bs pl rows n bo arr tx log builder msg fence first D Visit(path_mapped _ _ _ _ M Seen)Tz)as Watched.
exact(Watched key Safe Addr H Wz Run). }
intros a Cell;exact(eq_trans(Words a Cell)(Word a Cell)).
- intros u last rv Seen(Ready&Own&Hi&Word)Run.
assert(Lift:forall key,YcG bs key \/Ycj en bs tx msg fence first key ->Yos tx key \/Ycj u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yci en u _ _ _ _ _ _ Own K)]. }
destruct(YghC en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Keep&Upper&Words).
split;[exact New|split;[exact(Yfc en u last _ _ _ _ _ Own Keep)|]].
split;[intros a H W;exact(eq_trans(Upper a H)(Hi a H W))|].
intros a Cell;exact(eq_trans(Words a Cell)(Word a Cell)).
Qed.
End Qbfk.
Module QH1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBJ Qdw QCT QgL Qbfk QHM Qb3 QEj Qf7 Qez QZ QT Qag Qaw QcF Qaa Qao Qbj QaW QaG Qah Qa7 Qm2 QaE QwL Qcg Qbg QaU QQ QbM Qa9 Qac Qai Qbm Qdh QdK QdC Qyt Qaf Qaq QsE QJ QY QN Qat Qdf QG Qay Qby Qa0 Qn9.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem YghG input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log builder anchor fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (YcG bs sender \/Ycj en bs tx anchor fence first sender) -> (YcG bs recipient \/Ycj en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Ybu t bs pl rows n bo arr tx log builder anchor fence first/\ Yn9 en t bs tx anchor fence first/\ (forall a,scratchStart<=w2n a ->YUJ move(set_locals ls(dec_clock s))a ->memory t a=memory s a).
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Qdw.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YA3 input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YFv input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yzz start st M(Yac _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlH;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yai _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite(proj2(Yai _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QHM.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y2l en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycn en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcN s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yef en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YtW en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycb en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcG block key \/Ycj en block tx anchor fence first key ->YcG block key \/Ycj m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yci en m _ _ _ _ _ _ Preserve K)]. }
destruct(YghF input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient D At Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(Tables&Keep&High&Words).
split;[exact Tables|split;[|exact High]].
split;[exact(Yfc en m t _ _ _ _ _ Preserve Keep)|].
split.
- intros i I.
assert(Cell:YC anchor 176(anchor+n2w i)%w).
{ unfold YC;rewrite Yo by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia. }
unfold Yl;rewrite<-(f_equal fst Same:memory m=memory en).
exact(Words _ Cell).
- destruct Tables as(_&_&_&Fields).
split;apply Fields;cbn[Qa0.tx_rows List.In];tauto.
Qed.
End QH1.
Module Qbfl.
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
Import QCT QgL QH1 Qbex QEk Qbeu Qbet Qb3 Qas QZ QT QcQ Qcf QcF QiS Qaa Qao QaG Qah Qm2 QbJ QQ QbM Qac Qai Qzv Qaf QJ Qab QY QN Qdf QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyr pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YghH input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->Yeq(w2n cr)(globals entry) ->Yhw entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->YcG bs sender ->Ycj entry bs tx msg fence first recipient ->Ready final.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YgfY pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YQT pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yj p)child);now rewrite E).
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yci entry p _ _ _ _ _ _(Ya4 entry p _ _ _ _ _ E)C)as Key.
pose proof(YghG input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (or_introl A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
refine(Ygfb pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _ Seed Body Flow Cut _(Ygfe pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(Yhw(Yj p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbD _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(Yftw input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qbfl.
Module Qbfm.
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
Import QgL QH1 Qbem Qb3 QZ QT Qag QcQ Qcf Qd5 QcF Qub Qhw QiS Qaa Qao QaG Qah QbBq Qm2 QbJ QaU QQ QbM Ql2 Qac Qai QfZ QbBj QdC Qzv Qaf QJ Qab Qaj QY QN Qdf QG QbFq QjX Qk2 Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YghI input ctxt s0 k lower(s t:S)child cr msg out bs pl rows n bo arr tx log builder anchor fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl s child 112=panSem.Word msg ->Yeq(w2n cr)(globals s) ->Yhw s child(cr+n2w 103)%w ->Ybu s bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yl s msg 16=panSem.Word sender ->Yl s msg 32=panSem.Word recipient ->YcG bs sender ->Ycj s bs tx anchor fence first recipient ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ (forall a,YOH child cr a ->memory t a=memory s a) /\ (forall i,i=72 \/i=80 ->Yl t cr i=Yl s cr i) /\ Yl t child 112=Yl s child 112.
Proof.
intros D U P Time R Ev Cur Fr Lo Gap Ptr Order Fresh Tables Journal From To Sep Key Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(YeV input ctxt s0 k _ _ s(strlit "evm_empty")D R(or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Protect:forall a,w2n cr<=w2n a ->(w2n a<=w2n cr+103 \/w2n child<=w2n a) ->YfGA child a ->forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->memory z a=memory en a).
{ intros a Low Band Obs en z r Rp Frame Body Flow.
pose proof(Ya8 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=reached_trans _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yi)by exact(YJ _ _(proj1 M)_ _ Rp).
assert(Even:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yo by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z r child(cr+n2w 103)%w a lower D Site Even Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)Body Flow ltac:(lia)_ _).
- change(Yhw(Yj en)child(cr+n2w 103)%w);rewrite Frame;exact Fresh.
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
assert(G:globals en=globals s)by exact(f_equal globals Frame).
assert(W:forall b i,Yl en b i=Yl s b i)by(intros;unfold Yl;now rewrite(f_equal memory Frame:memory en=memory s)).
pose proof(Yef s en _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Frame)(f_equal memaddrs Frame)(f_equal be Frame)Tables)as Te.
pose proof(Yci s en _ _ _ _ _ _(Ya4 s en _ _ _ _ _ Frame)Key)as Ke.
destruct(YghG input ctxt s0 k lower en r z child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient D U P Site Body ltac:(lia)Even Fr(eq_trans(W _ _)Ptr)Te ltac:(rewrite G;exact Journal) (eq_trans(W _ _)From) (eq_trans(W _ _)To) (or_introl Sep) (or_intror Ke)site x args b ls rt At Call Entry o y Eval Good)as(_&_&Keep).
assert(Hi:w2n cr<=w2n w)by(destruct Later as[->|H];lia).
refine(Keep w ltac:(lia)_).
intros u v rv Seen Exit.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Call Entry)as Path.
pose proof(YJ _ _ Ce _ _ At)as Cx.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body x _ _ _ _ _ Cx Entry);reflexivity).
rewrite B in Path.
pose proof(reached_trans _ _ _ _ _ _ Path Seen)as Read.
refine(Yftw input ctxt s0 k en u v rv w lower D U P(N.le_trans _ _ _ ltac:(exact(N.le_trans _ _ _ Time T)) (Ya8 _ _ _ _ _ _ _ _ Read Body Exit))Site Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YJ _ _ Ce _ _ AtY).
assert(Target:b=YhR)by(rewrite(Qcf.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YfGQ input ctxt s0 k site y args ls rt child a o v D(QY.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y33 a Above)Eval Good). }
assert(Watch:forall a,YOH child cr a ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
assert(B:w2n cr<=w2n a/\ (w2n a<=w2n cr+103 \/w2n child<=w2n a)).
{ destruct(proj1 A)as[(i&I& ->)|Hi];[rewrite Yo by lia|];lia. }
refine(Y2R s t child cr a out M Em Ev Cur Fr Gap _(Protect a(proj1 B)(proj2 B)(or_introl(or_introl(Ydz6 child cr a Gap(proj1 A)))))Run).
split;[|exact(proj2 A)];intros i I.
apply YUR;[exact(Ydz6 child cr a Gap(proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(Yfa0 s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(Y2R s t child cr(cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply(f_equal(@w2n 64))in Eq;cbn in I;rewrite !Yo in Eq by lia;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by lia;lia.
+apply Protect;[rewrite Yo by lia;lia|rewrite Yo by lia;lia|].
left;left;left;rewrite Yo by lia;lia.
- refine(proj2(Y2R s t child cr(child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by lia;lia.
+apply Protect;[rewrite Yo by lia;lia|rewrite Yo by lia;lia|].
right;exists 112;auto. }
refine(proj1(Watch(cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by lia;lia.
Qed.
End Qbfm.
Module Qbfn.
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
Import Qbdl Q19 QbdT QZ Qhw Qc5 Qaa Qao QbN QaG QaP Qbz Qbu QN Qa3 QJ3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YghJ(s entry t:S)ev rec tail root stack child cr m sp:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YH ev ->w2n rec+104<=w2n ev ->YpB s ev rec ->w2n sp<=w2n rec ->w2n cr+104<=w2n child -> (forall a,w2n sp<=w2n a ->memory t a=memory s a) ->YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->Yjk entry cr ev rec(n2w 2)m ->Yl entry cr 48=panSem.Word sp ->Yl entry cr 80=panSem.Word(n2w 0) -> (forall a,YOH child cr a ->memory t a=memory entry a) -> (forall i,i=72 \/i=80 ->Yl t cr i=Yl entry cr i) ->YBT s t ev rec/\YaH t child cr((ev,rec)::tail) /\ Yjk t cr ev rec(n2w 2)m/\ (Yl s ev 216=panSem.Word(n2w 0) ->holds(suspended_output ev cr)(memory t)).
Proof.
intros Chain Nest Fr Gap Log Cap Fit High Ev Cur(Parent&Prev&Tag&Msg)Mark Zero Seen Extra.
assert(Up:YBT s t ev rec).
{ apply(Ygbu s t ev rec sp Fr Gap Cap Log);intros;apply High;assumption. }
assert(Watch:forall i,i<64 ->i<>32 ->Yl t cr i=Yl entry cr i).
{ intros i Small Diff;apply Seen.
split;[left;exists i;auto|].
intro E;apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(pose proof(w2n_lt child);lia);lia. }
assert(Link:Yjk t cr ev rec(n2w 2)m).
{ pose proof(Watch 0 ltac:(lia)ltac:(lia))as Base;unfold Yl in Base;rewrite !(proj1 WORD_ADD_0)in Base.
unfold Yjk;rewrite Base,!Watch by lia;auto. }
split;[exact Up|split].
- refine(conj Ev(conj Cur _)).
refine(spill_child _ _ _ ev rec(n2w 2)m _ _ _(Y9k s t ev rec tail root stack Chain Nest Up)).
+discriminate.
+exact Link.
- split;[exact Link|].
intro Cleared.
split.
+rewrite High;[exact Cleared|].
destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+split.
*rewrite<-(Watch 48 ltac:(lia)ltac:(lia))in Mark.
unfold Y8;unfold Yl in Mark;rewrite Mark;change(w2n sp<=w2n ev);lia.
*left;rewrite<-(Extra 80(or_intror eq_refl))in Zero.
unfold Y8;unfold Yl in Zero;rewrite Zero;reflexivity.
Qed.
End Qbfn.
Module Qbfo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCT Qb3 QZ Qaa Qbj QJ Qnl QN Qat Qdf Qba.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YghK(a en z t:S)root site bs pl rows n bo arr tx log builder msg fence first m(fp sp:word 64):reached root a site en ->Ybu a bs pl rows n bo arr tx log builder msg fence first ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp -> (forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory en q=memory a q) ->Ycb en z bs tx msg fence first -> (forall q,YC msg 176 q ->memory z q=memory en q) ->Yn9 z t bs tx msg fence first ->Yn9 a t bs tx msg fence first.
Proof.
intros Path((hp&o&f&w&_&_&Cap&_&_&_&MF&FH&_) &_)Gl Low Outside Keep Words(Pres&Msg&Links).
change(w2n hp<=scratchStart)in Cap.
split.
- intros owns R;apply Pres,Keep.
refine(Yje a en bs tx msg fence first owns R(YbJ _ _ _ _ Path) (reached_byte_order _ _ _ _ Path)_ _).
+intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+intros q Small;apply Outside;left;lia.
- split;[|exact Links].
intros i I;rewrite Msg by exact I;unfold Yl.
assert(Small:i<=160)by(cbn in I;lia).
assert(B:w2n(msg+n2w i)%w=w2n msg+i)by(apply Yo;pose proof(w2n_lt hp);lia).
rewrite Words by(unfold YC;lia);apply Outside;left;lia.
Qed.
End Qbfo.
Module Qbfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QJn QZ Qvi QbW Qaa QbK Qao QaG Qbu QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YghL(s en t:S)ev rec m fp:YH ev ->w2n rec+104<=w2n ev ->globals en=globals s|+ (strlit "scratch_ptr",ValWord m) ->Y1g en t ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n m ->w2n m<=w2n rec -> (forall q,w2n rec<=w2n q ->memory t q=memory s q) ->YaB s ev rec ->YaB t ev rec.
Proof.
intros(_&Roof&_)Gap Gl Keys Mem Low Hi Keep((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros i Small;apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gev:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev"))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gcur:FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont"))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gemp:FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty"))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gsp:FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gfp:FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Mem|cbn;tauto]).
split;[|split].
- split;[unfold YF;now rewrite Gev|split;[now rewrite Gcur|split;[unfold empty_word in*;now rewrite Gemp|]]].
destruct Stack as(base&h&cap&old&top&A&H&P&R&D&L&Fit&_&F&Bot&_).
rewrite Mem in F;injection F as<-.
exists base,h,cap,fp,m;rewrite !Upper by lia.
repeat first[assumption|split|lia].
- destruct Bank as(base&cap&top&A&H&_&_&Fit).
exists base,cap,m;rewrite !Upper by lia;exact(conj A(conj H(conj Gsp(conj Hi Fit)))).
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YF in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YF;rewrite Gev,Gcur;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yl t rec off=Yl s rec off).
{ intros off Small;apply Keep;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Y8 in*.
change(Y0C(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !K by lia.
Qed.
End Qbfp.
Module Qbfq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfA QXM QgL QJn Qbfa QbfC QbfX QbfB Qb3 QDp Qas QZ Qhh QU Qan QaF Qaa QEJ QaE QQ Qa9 Qac Qai QJ Qab QY QN Qat Qdf QG Qbfb Qbfe QT Qah Qc5 Qm4 QbW Qaj QHh Qbff QHj QCT Qao Qar QbK Qae Qba Qbj Qbfl QwQ QEk Qez QaV QiS QcQ Qbfm Qhw QaG Qbfn Q19 QbdT Qkl Qbz QbN QaP QJ3 Qy3 Qbeu QbfN Qbbq Qbfo Qbfp Qa0 Qbbi.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Theorem YghM input ctxt s0 k d kb h t second r lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ygg6 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca z last o m,Ygh4 bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\ Y9N en z/\Y1g en z/\Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ Ya z(strlit "contract_address")ca/\YiW z(strlit "csnap"::YfT) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ scratchStart<=w2n m/\w2n m+176<=dimword 64/\ (forall a,w2n m<=w2n a ->memory z a=memory en a) /\Yl z m 32=panSem.Word ca/\ reached Yz d YVg z/\ Tables z/\Key z ca/\Ycb en z bs tx msg fence first/\ (forall a,YC msg 176 a ->memory z a=memory en a) /\ Yj t=Yj last/\ ((exists x,r=Some(Exception(strlit "EvmErr")x) /\Yj t=Yj z/\YDu bs tx msg fence first t) \/ (exists v depth w ev rec sp,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\ Yl z m 128=panSem.Word depth/\w2n depth<=1024/\ FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ Ya z(strlit "child_mark")sp/\ exists open_en opened child cr entry final out, (Yyr z bs pl rows n bo arr tx log builder msg fence first final/\ Key final ca/\Yyr z bs pl rows n bo arr tx log builder msg fence first t/\Key t ca/\ (exists a,reached(creation_body second)h(nonce_tail false)a/\ YaB a ev rec/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ (forall q,w2n sp<=w2n q ->memory t q=memory a q) /\ YDu bs tx msg fence first a/\Yn9 a t bs tx msg fence first/\ (exists tail root stack,YaH a ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ YBT a t ev rec/\YaH t child cr((ev,rec)::tail) /\ Yjk t cr ev rec(n2w 2)m/\holds(suspended_output ev cr)(memory t) /\ YpW bs tx msg fence first t)) /\ YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ Yl t child 112=panSem.Word m/\Yl t m 32=panSem.Word ca/\ (forall a,YOH child cr a ->memory t a=memory entry a) /\ (forall i,i=72 \/i=80 ->Yl t cr i=Yl entry cr i) /\ (forall a,w2n m<=w2n a ->memory t a=memory z a) /\ Yeq(w2n cr)(globals entry) /\Yhw entry child(cr+n2w 103)%w) /\ (YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\ Yl entry child 112=panSem.Word m/\Yl entry m 32=panSem.Word ca/\ (forall a,w2n m<=w2n a ->memory entry a=memory z a) /\ (forall a,w2n a<scratchStart ->memory entry a=memory z a) /\ (forall hp,Yn z hp ->Yn entry hp) /\ Yn9 z entry bs tx msg fence first/\Tables entry/\Key entry ca/\ FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals z)(strlit "journal")) /\ reached Yz d(Yh guestFn_frame_open)open_en/\Yj open_en=Yj z/\ Ya open_en(strlit "msg")m/\Ya open_en(strlit "kind")(n2w 2) /\ evaluate(Yh guestFn_frame_open,open_en)=(Some(panSem.Return(ValWord child)),opened) /\ reached Yz d(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals opened/\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ w2n cr+104<=w2n child/\Yjk entry cr ev rec(n2w 2)m/\ Yl entry cr 48=panSem.Word sp/\Yl entry cr 72=panSem.Word(n2w 0) /\ Yl entry cr 80=panSem.Word(n2w 0) /\Yl entry cr 88=panSem.Word ca/\ (forall a,~YKi cr a ->memory entry a=memory opened a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final)).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(Ygh8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower D Site Route U P Time Floor Eq Layout SK Before After M Loss)as(en&ca&z&last&o&m&Init&Loc&Keys&Cm&Kind&Ca&Sc&Ptr&Low&Bound&High&Target&Guard&Tbl&K&Keep&Words&Back&Cases).
exists en,ca,z,last,o,m.
refine(conj Init(conj Loc(conj Keys(conj Cm(conj Kind(conj Ca(conj Sc _))))))).
refine(conj Ptr(conj Low(conj Bound(conj High(conj Target(conj Guard _)))))).
refine(conj Tbl(conj K(conj Keep(conj Words(conj Back _))))).
destruct Cases as[(x&R&Err&Same)|(v&depth&w&R&Ret&Cell&Depth&Reach&Eval)].
- left;exists x;refine(conj(eq_trans R Err)(conj(eq_trans Back Same)_)).
refine(YgXA bs tx msg fence first z t(eq_trans Back Same)_).
destruct Init as(a&ev&rec&sender&sp&fp&m0&fin&_&_&_&Earlier&ToEn&_&_&Msg0&_&_&_&_&_&_&_&FpLow&Ord&Room&Parent&Gl&_&_&_&_&Outside&Fr&Sep&Stack&Ta&_&_&_&OldSp&FpAt&Resume&_).
assert(Ptr0:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m0))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
rewrite Keys in Ptr by(cbn[frame_keys List.map List.In];auto 8).
rewrite Ptr in Ptr0;injection Ptr0 as<-.
destruct(Yfq a ev rec Stack)as(top&TopPtr&_&Cap).
rewrite OldSp in TopPtr;injection TopPtr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite High by lia;apply Outside;right;lia. }
refine(Resume z(YghL a en z ev rec m fp Fr Sep Gl Keys FpAt Ord ltac:(lia)Hi Stack)Hi _).
refine(YghK a en z z _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp ToEn Ta Gl FpLow Outside Keep Words _).
split;[intros owns T;exact T|split;[intros;reflexivity|]].
destruct Tbl as(_&_&_&Fields);split;apply Fields;cbn[Qa0.tx_rows List.In];tauto.
- right.
pose proof Init as(a&ev&rec&sender&sp&fp&m0&fin&_&_&_&Earlier&ToEn&_&_&_&_&_&Mark&_&Off&Size&_&FpLow&_&Room&Parent&Gl&From&_&_&_&Outside&Fr&Sep&Stack&Ta&Sender&_&_&OldSp&FpAt&Family).
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
destruct(Yfq a ev rec Stack)as(top&TopPtr&_&Cap).
rewrite OldSp in TopPtr;injection TopPtr as<-.
assert(Ez:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev. }
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur. }
assert(Args:forall key val,List.In key YfT ->Ya en key val ->Ya z key val).
{ intros key val I H;unfold Ya;rewrite(proj2 Loc)by auto;exact H. }
pose proof(Args(strlit "child_mark")_ ltac:(left;reflexivity)Mark)as Sp.
exists v,depth,w,ev,rec,sp.
refine(conj R(conj Ret(conj Cell(conj Depth(conj Ez(conj Cz(conj Sp _))))))).
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Top Site)Reach)as Mz.
rewrite Ret in Eval.
destruct(YghB Yz d z last m ca ev rec sp v Mz Cm Kind Sc Sp(Args(strlit "out_start")_ ltac:(cbn[YfT List.map List.In];auto 8)Off) (Args(strlit "out_size")_ ltac:(cbn[YfT List.map List.In];auto 8)Size)Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Facts).
exists op,opened,child,cr,entry,final,out.
rewrite<-and_assoc;split.
2:rewrite(f_equal(@Yx _)Back:Yx t=Yx last);exact Facts.
destruct Facts as(Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZz input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Empty:empty_word z).
{ exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em. }
assert(Ident:m=m0).
{ rewrite Keys in Ptr by(cbn[frame_keys List.map List.In];auto 8).
rewrite Gl,FLOOKUP_UPDATE in Ptr;cbn in Ptr;injection Ptr as ->;reflexivity. }
subst m0.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(Ygh3 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Yn9 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
split.
2:{ refine(conj Fc(conj Bottom(conj Gap(conj Cut(conj Link(conj To(conj Upper(conj Lower(conj Hp _))))))))).
exact(conj Sw(conj Te(conj Ke J))). }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Guard(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper,High by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
pose proof(YghH z bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr m sender ca out D U P(reached_trans _ _ _ _ _ _ Site At)Call TimeE(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To Sender Ke)as Post.
destruct(YghI input ctxt s0 k lower entry final child cr m out bs pl rows n bo arr tx log builder msg fence first sender ca D U P TimeE(reached_trans _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Order Fresh Te Journal Sent To Sender Ke Call)as(Active&Continuation&Watch&Extra&ChildMsg).
pose proof(eq_trans(f_equal(@Yx _)Back:Yx t=Yx last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(Above:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yo in I by lia;lia. }
split;[exact Post|split;[exact(Yci z final _ _ _ _ _ _(proj1(proj2 Post))K)|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
assert(Dt:memaddrs t=memaddrs final).
{ rewrite(f_equal memaddrs Back:memaddrs t=memaddrs last),Dl,Df, (YbJ _ _ _ _ At),(YbJ _ _ _ _ Reach);reflexivity. }
assert(Bt:be t=be final).
{ rewrite(f_equal be Back:be t=be last),Bl,Bf, (reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Reach);reflexivity. }
pose proof(Ygfa z bs pl rows n bo arr tx log builder msg fence first final t Exit Dt Bt Post)as Pt.
split;[exact Pt|split;[exact(Yci z t _ _ _ _ _ _(proj1(proj2 Pt))K)|]].
split.
{ assert(H:forall q,w2n sp<=w2n q ->memory t q=memory a q).
{ intros q I;rewrite Above,High by lia;apply Outside;right;exact I. }
exists a;refine(conj Earlier(conj Stack(conj Room(conj Cap(conj H _))))).
destruct Family as(_&Launch&Log&Zero&tail&root&stack&Chain&Nest&Save).
split;[exact Launch|].
pose proof(YghK a en z t _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp ToEn Ta Gl FpLow Outside Keep Words(proj2 Pt))as GuardHeap.
split;[exact GuardHeap|].
exists tail,root,stack;split;[exact Chain|split;[exact Nest|]].
enough(Done:YBT a t ev rec/\YaH t child cr((ev,rec)::tail) /\ Yjk t cr ev rec(n2w 2)m/\ (Yl a ev 216=panSem.Word(n2w 0) ->holds(suspended_output ev cr)(memory t))).
{ destruct Done as(Up&Ch&Lk&Out);destruct GuardHeap as(Reserv&MsgKeep&_).
exact(conj Up(conj Ch(conj Lk(conj(Out Zero)(Save t child cr Ch Up Reserv MsgKeep(Out Zero)))))). }
refine(YghJ a entry t ev rec tail root stack child cr m sp Chain Nest Fr Sep Log Cap Gap H _ _ Record SavedMark Output _ _).
- unfold YF;rewrite(f_equal snd Exit:globals t=globals final);exact Active.
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- now rewrite Memory.
- unfold Yl;rewrite Memory;exact Extra. }
unfold YF;rewrite(f_equal snd Exit:globals t=globals final).
split;[exact Active|split;[exact Continuation|]].
split;[unfold Yl;rewrite Memory;exact(eq_trans ChildMsg Link)|].
split;[unfold Yl;rewrite Above;[exact Target|rewrite Yo by lia;lia]|].
split;[now rewrite Memory|split;[unfold Yl;rewrite Memory;exact Extra|]].
exact(conj Above(conj Order Fresh)).
Qed.
End Entry.
End Qbfq.
Module Qbfr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCT QbfA QXM QgL Qbfq Qbc0 Qbbq Qy3 QDp QbdT Qas QZ QT Qan Qc5 QaF Qaa FrameIterationWork QbN Qah QaP Qm2 QaE QQ Qa9 Qbz Qac Qai QJ QaV Qab QY QN Qdf QG QJ3.
Import Qbbi.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
  Definition YghN(h t:S)second(r:option(result 64)):Prop:=exists v a ev rec tail root stack child cr m ca,r=Some(panSem.Return v) /\ reached(creation_body second)h(nonce_tail false)a/\ YDu bs tx msg fence first a/\ YaH a ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ YBT a t ev rec/\Yn9 a t bs tx msg fence first/\ YaH t child cr((ev,rec)::tail) /\ Yjk t cr ev rec(n2w 2)m/\holds(suspended_output ev cr)(memory t) /\ Yl t child 112=panSem.Word m/\Yl t m 32=panSem.Word ca/\ w2n child+280<=w2n(m+n2w 32)%w/\ Tables t/\Key t ca/\~YcG bs ca/\YpW bs tx msg fence first t.
Theorem YghO input ctxt s0 k d kb h t second r lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ~YDu bs tx msg fence first t ->mapped h ->Ygg6 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->YghN h t second r.
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After Lost M Loss.
destruct(YghM s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower D Site Route U P Time Floor Eq Layout SK Before After M Loss)as(en&ca&z&last&o&m&_&_&_&_&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_& [(ex&_&_&L)| (v&depth&w&ev&rec&sp&R&_&_&_&_&_&_&open_en&opened&child&cr&entry&final&out& (_&_& (Tb&_) &K& (a&Earlier&_&_&_&_&Launch&Heap&tail&root&stack&Chain&Nest&Up&Ch&Link&Output&Saved) &_&_&Child&Target&_) & (_&_&_&Room&_) &_)]).
- contradiction.
- exists w,a,ev,rec,tail,root,stack,child,cr,m,ca.
refine(conj R(conj Earlier(conj Launch(conj Chain(conj Nest(conj Up(conj Heap(conj Ch _)))))))).
refine(conj Link(conj Output(conj Child(conj Target(conj _(conj Tb(conj K _))))))).
+rewrite Yo by lia;lia.
+exact(conj(YgU8 t bs tx msg fence first ca K)Saved).
Qed.
Definition YghP op(h t:S)r:Prop:=Ygg7 s bs pl rows n bo arr tx log buf address msg fence first lo op h t r/\ ((op=240/\YghN h t false r) \/ (op=245/\YghN h t true r)).
Theorem YghQ input ctxt s0 k sys lower kb y:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yy8 s y(Ygg7 s bs pl rows n bo arr tx log buf address msg fence first lo) ->Yy8 s y YghP.
Proof.
intros D start main Sys Iter U P Time Floor Layout SK Before After(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run&Case&End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Case _)End))))))))).
destruct Case as(_&Lost&Cases).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(YaP _ _ _ _ Hit)as Clock.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)as Mh.
destruct Cases as[(Op&Loss)|(Op&Loss)];rewrite Op in Path.
- left;exact(conj Op(YghO input ctxt s0 k _ kb h t false r lower D At Path U P ltac:(lia)Floor eq_refl Layout SK Before After Lost Mh Loss)).
- right;exact(conj Op(YghO input ctxt s0 k _ kb h t true r lower D At Path U P ltac:(lia)Floor eq_refl Layout SK Before After Lost Mh Loss)).
Qed.
End Entry.
End Qbfr.
Module QdA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qlz QgL QbWk Qb3 QZ Qm2 Qbd Qeh Qab QnN QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
  Section Target.
Context(bs tx msg fence first:word 64).
Definition Yct(s:S)addr:Prop:=YcG bs addr \/Ycj s bs tx msg fence first addr.
Definition YcC(s:S)ev:Prop:=exists pm addr,Yl s ev 112=panSem.Word pm/\Yl s pm 32=panSem.Word addr/\ Yct s addr/\ (pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
Lemma YghR s ev:Yzm s ev msg bs ->YcC s ev.
Proof.
intros(pm&addr&P&A&K&L);exists pm,addr;exact(conj P(conj A(conj(or_introl K)L))).
Qed.
Lemma Ymo s t addr:Yfm s t bs tx msg fence first ->Yct s addr ->Yct t addr.
Proof.
intros Pass[K|K];[now left|right;exact(YTX s t bs tx msg fence first addr Pass K)].
Qed.
Lemma Yxg s addr:Yct s addr ->Yb2 s bs tx ->YcG bs addr \/ (Yfr s tx 8 20 addr/\Yfr s bs 72 20 addr).
Proof.
intros[K|K]Ix;[now left|right;exact(YlY s bs tx msg fence first addr K Ix)].
Qed.
Lemma YfA s t ev:Yj t=Yj s ->YcC s ev ->YcC t ev.
Proof.
intros Eq(pm&addr&P&A&K&L);exists pm,addr.
unfold Yl;rewrite(f_equal memory Eq:memory t=memory s).
refine(conj P(conj A(conj _ L))).
destruct K as[K|K];[now left|right].
exact(Yci s t bs tx msg fence first addr(Ya4 s t _ _ _ _ _ Eq)K).
Qed.
Lemma YghS s t ev:Yfm s t bs tx msg fence first ->Ymq s t ev msg ->Yl t ev 112=Yl s ev 112 ->YcC s ev ->YcC t ev.
Proof.
intros Pass(Low&High)Slot(pm&addr&P&A&K&L);exists pm,addr.
refine(conj(eq_trans Slot P)(conj _(conj(Ymo s t addr Pass K)L))).
destruct L as[->|Above];[exact(eq_trans Low A)|exact(eq_trans(High _ Above)A)].
Qed.
End Target.
End QdA.
Module Qbfs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgL Qbbp Qbbo Qbfr Qbc0 QbXB QbWk QdA Qro Qas QZ QaF QaG Qab Qaj QN Qdf Qbbi Qbbj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma YghT bs tx msg fence first pl rows n bo arr log buf h t second r:YghN bs pl rows n bo arr tx log buf msg fence first h t second r ->forall ev,YF t ev ->YcC bs tx msg fence first t ev.
Proof.
intros(v&a&p&rec&tail&root&stack&child&cr&m&ca&_&_&_&_&_&_&_& (Act&_) &_&_&P&A&Top&_&K&_)ev E.
unfold YF in E;rewrite Act in E;injection E as<-.
exists m,ca;exact(conj P(conj A(conj(or_intror K)(or_intror Top)))).
Qed.
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Definition YghU(x:S):Prop:= (forall ev,YF x ev ->YcC bs tx msg fence first x ev) /\ Ygm x tx/\YpW bs tx msg fence first x/\Yyk x.
Lemma YghV h t second r y:YghN bs pl rows n bo arr tx log buf msg fence first h t second r -> ((exists v,r=Some(panSem.Return v) /\Yj y=Yj t) \/ (exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yj z=Yj t/\ FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(YwR,z)=(None,u) /\Yj y=Yj u)) ->YghU y/\~(forall ev,YF y ev ->Yzm y ev msg bs).
Proof.
intros Switch End.
pose proof(YghT bs tx msg fence first pl rows n bo arr log buf h t second r Switch)as Target.
destruct Switch as(v&a&p&rec&tail&root&stack&child&cr&m&ca&R&_& (_&_&_&Links) &C&Nest& (High&Keep&_&Slots) & (_&_&Marks) &Ct& (_&_&_&Link) &_&Child&Addr&_&_&_&Bad&Saved).
destruct End as[(_&_&Same)|(ex&z&u&E&_)];[|congruence].
assert(G:globals y=globals t)by exact(f_equal globals Same).
split.
- split.
+intros ev Active;apply(YfA bs tx msg fence first t y ev Same).
apply Target;unfold YF in*;now rewrite<-G.
+split.
*exact(Y8h t y tx(f_equal(@Yx _)Same)(f_equal memaddrs Same)(f_equal be Same)Marks).
*split;[exact(YKm bs tx msg fence first t y Same Saved)|].
apply(creation_frame t y Same).
refine(YgX6 a t p rec tail root stack child cr C Nest Ct _(Slots 112 ltac:(cbn;tauto))_ Links).
-- intros q([(i&Small& ->)|Above] &_);[apply Keep;lia|exact(High q Above)].
-- intros _;now rewrite Child,Link.
- intros Old.
destruct(Old child ltac:(unfold YF;rewrite G;exact(proj1 Ct)))as(pm&key&P&A&Sep&_).
unfold Yl in P,A,Child,Addr;rewrite(f_equal memory Same:memory y=memory t)in P,A.
rewrite Child in P;injection P as<-;rewrite Addr in A;injection A as<-;contradiction.
Qed.
Lemma YghW y:Yy8 s y(YghP s bs pl rows n bo arr tx log buf address msg fence first lo) ->YghU y/\~(forall ev,YF y ev ->Yzm y ev msg bs).
Proof.
intros(pc&b&h&t&r&_&_&_&_&_&_&_&_& (_& [(_&A)|(_&A)]) &End).
- exact(YghV h t false r y A End).
- exact(YghV h t true r y A End).
Qed.
End Entry.
End Qbfs.
Module Qbft.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QnC QgL Qqq QdA Qb3 Qbbi Qbbj QXd QbdT Qb0 QZ Qaa QfB QbN QaP Qbz QhM Qab Qbu Qa3 QAc Qsf.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Saved.
Context(bs tx msg fence first:word 64).
Definition YV1(s:S):Prop:=forall rec p,Yyt s rec p ->YgWJ s bs tx msg fence first p rec/\YcC bs tx msg fence first s p.
Lemma YghX s:YpW bs tx msg fence first s ->YV1 s.
Proof.
intros Old rec p E;destruct(Old rec p E)as(R&T);exact(conj R(YghR bs tx msg fence first s p T)).
Qed.
Lemma YghY s t:Yj t=Yj s ->YV1 s ->YV1 t.
Proof.
intros Frame Keep rec p(ev&top&tail& (A&B&Ch) &Edge).
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as M.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
assert(C:YaH s ev top tail)by exact(conj A(conj B(YhF t s _ _ _(eq_sym M)Ch))).
destruct(Keep rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj C Edge)))))as((L&Out&Res) &Target).
split.
- split;[exact(Yox s t p msg M L)|split;[now rewrite M|exact(Ys3 s t _ _ _ _ _ _ Frame Res)]].
- exact(YfA bs tx msg fence first s t p Frame Target).
Qed.
  Lemma YghZ(s t:S)ev top tail root stack:YaH s ev top tail ->nested_frames root stack((ev,top)::tail) ->YyU s tail ->YpH s t ev ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) -> (forall p,List.In(top,p)(saved_pairs top tail) ->holds(suspended_output p top)(memory s) ->holds(suspended_output p top)(memory t)) ->YV1 s ->forall rec p,List.In(rec,p)(saved_pairs top tail) ->YgWJ t bs tx msg fence first p rec/\YcC bs tx msg fence first t p.
Proof.
intros Cs N Full Hi Pres Msg Output Old rec p Edge.
destruct(Old rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj Cs Edge)))))as((Links&Out&R) &pm&addr&Slot&Field&Key&Place).
destruct(YgWk root stack ev top tail rec p N Edge)as(prev&I&Fit&Bound&Pos).
destruct(Ymd _ _ _ _ _ N p prev I)as(Gap&Fr).
pose proof Fr as(_&Roof&_);change(w2n p+280<=2965299200)in Roof.
assert(P:forall i,i<=216 ->Yl t p i=Yl s p i).
{ intros i Small;unfold Yl;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+unfold Ybh,Y8 in Links|- *;unfold Yl in P,Msg.
rewrite !P by lia;rewrite !Msg by(cbn;tauto);exact Links.
+split;[|exact(YgWl s t ev p prev bs tx msg fence first Hi Fr Gap(Full p prev I)Pres R)].
destruct Pos as[->|Up];[exact(Output p Edge Out)|].
refine(holds_local _ _ _ _ Out).
intros a[(i&Off& ->)|(i&Off& ->)];apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|split;[|exact Place]]].
+destruct Place as[->|High];[now rewrite Msg by now left|].
unfold Yl;rewrite Hi by lia;exact Field.
+destruct Key as[K|K];[now left|right;exact(Yci s t bs tx msg fence first addr Pres K)].
Qed.
Theorem Ygha(s t:S)ev top tail root stack:YaH s ev top tail ->YaH t ev top tail ->nested_frames root stack((ev,top)::tail) ->YyU s tail ->YpH s t ev ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) -> (forall p,List.In(top,p)(saved_pairs top tail) ->holds(suspended_output p top)(memory s) ->holds(suspended_output p top)(memory t)) ->YV1 s ->YV1 t.
Proof.
intros Cs(At&Bt&Ct)N Full Hi Pres Msg Output Old rec p(e&r&fs& (A&B&Ch) &Edge).
rewrite At in A;injection A as<-;rewrite Bt in B;injection B as<-.
pose proof(Ymx t ev top _ Ct _ Ch)as Eq;injection Eq as<-.
exact(YghZ s t ev top tail root stack Cs N Full Hi Pres Msg Output Old rec p Edge).
Qed.
Lemma Yghb(s t:S)ev top tail root stack child next:YaH s ev top tail ->YaH t child next((ev,top)::tail) ->nested_frames root stack((ev,top)::tail) ->YyU s tail ->YBT s t ev top ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) ->YgWJ t bs tx msg fence first ev next ->YcC bs tx msg fence first t ev ->YV1 s ->YV1 t.
Proof.
intros Cs(At&Bt&Ct)N Full(Hi&Keep&_&Slots)Pres Msg Ready Loc Old rec p(e&r&fs& (A&B&Ch) &Edge).
rewrite At in A;injection A as<-;rewrite Bt in B;injection B as<-.
pose proof(Ymx t child next _ Ct _ Ch)as Eq;injection Eq as<-.
destruct Edge as[New|Edge];[injection New as<- <-;exact(conj Ready Loc)|].
refine(YghZ s t ev top tail root stack Cs N Full Hi Pres Msg _ Old rec p Edge).
intros parent I Out.
destruct(YgWk root stack ev top tail top parent N I)as(prev&InP&Fit&_).
destruct(Ymd _ _ _ _ _ N parent prev InP)as(Gap&_&Roof&_).
change scratchEnd with 2965299200 in Roof.
refine(holds_local _ _ _ _ Out).
intros a[(i&Off& ->)|(i&Off& ->)].
- apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- apply Keep;cbn in Off;lia.
Qed.
End Saved.
End Qbft.
Module Qbfu.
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
Import QnC QLN QgL Qbbp Qbbo Qbbq Qbfs Qbft QdA Qb3 QJD Qbbj QbdT Qro Qb0 QZ Qgz Qhw Qaa QfB QbN QaG QaP Qbz Qcn Qab Qbu QN Qio QAc Qsf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ye2 bs tx msg fence first(s:S):Prop:= (forall ev,YF s ev ->YcC bs tx msg fence first s ev) /\Ygm s tx/\ YV1 bs tx msg fence first s/\Yyk s.
Lemma Yog bs tx msg fence first(s t:S):Yj t=Yj s ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros Frame(Loc&Marks&Saved&Links).
refine(conj _(conj(proj2(YgV s t tx msg Frame)Marks) (conj(YghY bs tx msg fence first s t Frame Saved)(creation_frame s t Frame Links)))).
intros ev Act;unfold YF in Act;rewrite(f_equal globals Frame:globals t=globals s)in Act.
exact(YfA bs tx msg fence first s t ev Frame(Loc ev Act)).
Qed.
Lemma Yghc bs tx msg fence first s:YghU bs tx msg fence first s ->Ye2 bs tx msg fence first s.
Proof.
intros(T&L&P&C);exact(conj T(conj L(conj(YghX bs tx msg fence first s P)C))).
Qed.
Lemma Yghd bs tx msg fence first s:YDu bs tx msg fence first s ->Ye2 bs tx msg fence first s.
Proof.
intros(T&L&P&C);apply Yghc.
exact(conj(fun ev A=>YghR bs tx msg fence first s ev(T ev A))(conj L(conj P C))).
Qed.
Lemma Yghe(s t:S)ev rec tail root stack bs tx msg fence first:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyU s tail ->Ya7 t ev rec ->Yei s t ev rec ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) -> (forall i,i=72 \/i=80 ->Yl t rec i=Yl s rec i) ->YV1 bs tx msg fence first s ->YV1 bs tx msg fence first t.
Proof.
intros C N Full(Et&Ct&_)Obs Pres Msg Words Saved.
destruct(YaL _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqs s t ev rec _ _(proj2(proj2 C)) (proj1(YqG _ _ _ _ _ N))Obs)as Sp.
assert(High:YpH s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Ygha bs tx msg fence first s t ev rec tail root stack C(conj Et(conj Ct Sp))N Full High Pres Msg _ Saved).
intros p Edge Out.
destruct(YgWk root stack ev rec tail rec p N Edge)as(prev&I&Fit&_).
destruct(Ymd _ _ _ _ _ N p prev I)as(Above&_&Top&_).
change scratchEnd with 2965299200 in Top.
refine(holds_local _ _ _ _ Out).
intros a[(i&Off& ->)|(i&Off& ->)].
- apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- destruct Off as[<-|Off].
+apply Obs;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Words;cbn in Off;lia.
Qed.
Lemma Yghf(s t:S)ev rec tail root stack bs tx msg fence first:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyU s tail ->Ya7 t ev rec ->Yei s t ev rec ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) -> (forall i,i=72 \/i=80 ->Yl t rec i=Yl s rec i) ->Yl t ev 112=Yl s ev 112 ->(Ygm s tx ->Ygm t tx) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros C N Full St Obs Pres Msg Extra Slot Mark(Loc&Marks&Saved&Links).
pose proof St as(A&B&_).
refine(conj _(conj(Mark Marks)(conj(Yghe s t ev rec tail root stack bs tx msg fence first C N Full St Obs Pres Msg Extra Saved) (YgX5 s t ev rec tail root stack(proj2(proj2 C))N A B Obs Slot(Links ev rec tail C))))).
intros e E;unfold YF in E,A;rewrite A in E;injection E as<-.
destruct(Loc ev(proj1 C))as(pm&addr&Ptr&Field&K&Place).
exists pm,addr;refine(conj(eq_trans Slot Ptr)(conj _(conj _ Place))).
2:{ destruct K as[K|K];[now left|right;exact(Yci s t bs tx msg fence first addr Pres K)]. }
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
refine(eq_trans(Obs _ _)Field);split;[right;exact High|].
destruct(YaL _ _ _ N)as((_&Gap&_) &_).
intro Eq;rewrite Eq,Yo in High by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem Yghg(s t:S)ev top tail root stack child next bs tx msg fence first:YaH s ev top tail ->YaH t child next((ev,top)::tail) ->nested_frames root stack((ev,top)::tail) ->YyU s tail ->Ybh s ev msg ->YcF s ev top ->Yko s bs tx msg fence first ev ->YBT s t ev top ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) -> (Ygm s tx ->Ygm t tx) ->holds(suspended_output ev next)(memory t) ->YcC bs tx msg fence first t child -> (Yl t next 16=panSem.Word(n2w 2) ->Yl t child 112=Yl t next 40) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros C Ct N Full Links Packet Log Up Pres Msg Mark Out Target Tag(Loc&Marks&Saved&Creation).
pose proof Up as(Hi&Keep&_&Slots).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Obs:Yei s t ev top).
{ intros a([(i&Small& ->)|High] &_);[apply Keep;lia|exact(Hi a High)]. }
refine(conj _(conj(Mark Marks)(conj(Yghb bs tx msg fence first s t ev top tail root stack child next C Ct N Full Up Pres Msg _ _ Saved) (YgX6 s t ev top tail root stack child next C N Ct Obs(Slots 112 ltac:(cbn;tauto))Tag Creation)))).
- intros p E;pose proof(proj1 Ct)as A;unfold YF in E,A;rewrite A in E;injection E as<-;exact Target.
- refine(conj _(conj Out(Ygbr s t ev top bs tx msg fence first Up Fr Packet Pres Log))).
unfold Ybh,Y8 in Links|- *;unfold Yl in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm&addr&Ptr&Field&Key&Place).
exists pm,addr;refine(conj(eq_trans(Slots 112 ltac:(cbn;tauto))Ptr)(conj _(conj _ Place))).
2:{ destruct Key as[K|K];[now left|right;exact(Yci s t bs tx msg fence first addr Pres K)]. }
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold Yl;rewrite Hi by lia;exact Field.
Qed.
End Qbfu.
Module Qbfv.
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
Import Qbbu Qbc0 Qbbq Qbbt QmI Qbfu QbbM QZ Qgz Qhw QaF Qaa QfB QbN QaG QQ Qbz Qab Qpz Qnl QN Qio.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma Yghh(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo:Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo t ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yei s t ev rec ->Yl t ev 112=Yl s ev 112 -> (forall i,i=72 \/i=80 ->Yl t rec i=Yl s rec i) ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yzf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros(((B&Xs) &_) & (owns&Rt&_) &_)A C Et Ct Obs Ptr Extra Dom Be Glob Low Old.
destruct B as(e&r&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
unfold YF in Ev,Et;rewrite Et in Ev;injection Ev as<-.
rewrite Ct in Cur;injection Cur as<-.
destruct(Xs ev rec tail(conj Et(conj Ct Spill)))as((l&X) &_).
pose proof(proj1(proj2(proj1(proj2 X))))as Full.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct Rt as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi.
assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by(apply Glob;now left).
assert(Chain:YaH s ev rec tail).
{ exact(conj A(conj C(Yqs t s ev rec _ _ Spill(proj1(YqG _ _ _ _ _ N))(fun a H=>eq_sym(Obs a H))))). }
assert(Prev:YyU s tail).
{ refine(Yf8X t s root stack ev rec tail hp N Full Hp(eq_sym Dom)_ _ _).
- intros low(h&PH&Bound);exists h;rewrite<-Key;auto.
- intros a Above;symmetry;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in Above by(pose proof(w2n_lt ev);lia);lia.
- intros p r a _ _ Bound;symmetry;apply Low;lia. }
refine(Yghf s t ev rec tail root stack bs tx msg fence first Chain N Prev(proj1 Live)Obs _ _ Extra Ptr(YgXB s t tx hp Hp ltac:(lia)Hi Key Dom Be Low)Old).
- intros region R;exact(Yje s t _ _ _ _ _ region R Dom Be Glob Low).
- intros i I;unfold Yl;apply Low;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.
Lemma Yghi(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo:Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo t ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YwW ev rec s t ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros Post A C((((Et&Ct&_) &_) &Obs) &Ptr&Extra&Dom&Be&Glob&Low).
exact(Yghh start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C Et Ct Obs Ptr Extra Dom Be Glob Low).
Qed.
Lemma Yghj(start s t z u:S)exn bs pl rows n bo arr tx log buf address msg fence first lo:mapped s ->Yj z=Yj s ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwR,z)=(None,u) ->Yj t=Yj u ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo t ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros M Z Err Call T Post.
destruct(YgXO start s t z u exn bs pl rows n bo arr tx log buf address msg fence first lo M Z Err Call T Post)as(ev&rec&A&C&W).
exact(Yghi start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C W).
Qed.
Lemma Yghk(start x y:S)bs pl rows n bo arr tx log buf address msg fence first lo:mapped x ->YV2 x y ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y ->let P:=Ye2 bs tx msg fence first in P x ->~P y ->Yy8 x y(fun _ h t _=>P h/\~P t).
Proof.
intros M Launch Post P Good Bad.
destruct(YgXh x y M Launch)as(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&En&Hr&_&Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj _ Suffix))))))))).
split;[exact(Yog bs tx msg fence first x h En Good)|].
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite En;exact M).
assert(Lost:~P t).
{ intro Ok;apply Bad.
destruct Suffix as[(v&_&Fin)|(exn&z&u&_&Z&Err&Catch&Fin)].
- exact(Yog bs tx msg fence first t y Fin Ok).
- exact(Yghj start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo(YI _ _ _ _ Hr Mh)Z Err Catch Fin Post Ok). }
exact Lost.
Qed.
End Qbfv.
Module Qbfw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QnC Qlz QbOO QbWi QbON QbWk QPb QdA QyV QZ QT QU Qaa Qao QaG QaM QQ Qbd Qab QN Qdf.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition Yghl(h pre:S)ev bs tx msg fence first:Prop:=exists pm addr,Yl h ev 112=panSem.Word pm/\ YfyU ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\Yl pre pm 32=panSem.Word addr/\ Yct bs tx msg fence first pre addr.
Lemma Y1V(s h pre:S)ev bs pl rows n bo arr tx log buf msg fence first:YH ev ->Yj h=Yj s ->YkN bs pl rows n bo arr tx log buf msg fence first s ->YcC bs tx msg fence first s ev ->Ymq s pre ev msg ->Yfm s pre bs tx msg fence first ->Yghl h pre ev bs tx msg fence first.
Proof.
intros(Lo&Hi&_)E Tables(pm&addr&Ptr&Field&Key&Loc)(Low&High)Pass.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:Yl pre pm 32=Yl s pm 32).
{ destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold Yl in*;rewrite(f_equal memory E:memory h=memory s),Cell.
refine(conj Ptr(conj _(conj Field(conj Field(Ymo bs tx msg fence first s pre addr Pass Key))))).
destruct Loc as[->|Top].
- pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&_&_&Hp&_&_&_&Msg&Fit&_).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply Yo;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Slot,Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply YdDm;lia|right;lia].
Qed.
Definition Yghm(pre u:S):Prop:=exists bs pl rows n bo arr tx log builder anchor fence first,Ybu pre bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ (forall to,Ya u(strlit "to")to ->Yct bs tx anchor fence first pre to) /\ (exists pm,Ya u(strlit "msg")pm/\ forall sender,Yl pre pm 32=panSem.Word sender ->Yct bs tx anchor fence first pre sender).
Theorem Y0k(h pre u:S)ev f tgt bs pl rows n bo arr tx log builder anchor fence first: (f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->YH ev ->YF h ev ->caller_path Yb5 tgt u(Yh f)h ->Ybu pre bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->Yghl h pre ev bs tx anchor fence first ->Yghm pre u.
Proof.
intros Kind M Fr Ev Path Tables J(pm&addr&Ptr&Safe&Old&New&Key).
assert(A:Yfye h u ev).
{ destruct Kind as[->| ->].
- exact(Yfyf h u ev 241 tgt(or_introl eq_refl)M Fr Ev Path).
- exact(Yfyf h u ev 242 tgt(or_intror eq_refl)M Fr Ev Path). }
destruct A as(p&to&P&Msg&To&Cases).
rewrite Ptr in P;injection P as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first.
refine(conj Tables(conj J(conj _(ex_intro _ pm(conj Msg _))))).
- intros w W;unfold Ya in W,To;rewrite To in W;injection W as<-.
destruct Cases as[->|Field];[left;exact(YgM1 ev bs Fr)|].
specialize(Field Safe);rewrite Old in Field;now injection Field as<-.
- intros w W;rewrite New in W;now injection W as<-.
Qed.
End Qbfw.
Module Qbfx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdE QCi QbdK QbdJ Qbdo QbdC QB3 Qbc4 QbeM QbdD Qbcw Q3q QFG Q7H QbcB QPb Qbcq Qbfw QdA QFa QbcX Qbc3 QbYd QSu QDp Q4l Qas QZ Q6Y QT Qag QU QkX Qaw QdZ QbW Qan QaF Qaa Qao Qam QaG QbE Qah QaE Qgo Qfs QbEx Qcr Q49 Qbn Qml QQ Qa9 QfO QYK Qac Qai Qaq QJ Qab QY QlY QN QG QiF Qak Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yghn(h x:S)ev bs tx msg fence first site args p ls rt:mapped h ->YF x ev ->reached(creation_prefix false)h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yghl h x ev bs tx msg fence first ->Yl x ev 112=Yl h ev 112 ->exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Yct bs tx msg fence first x addr.
Proof.
intros M Ev At Here(vs&Av&Look&_) (pm&addr&Ptr&Safe&Old&Now&Key)Cell.
destruct YgXz as(Sp&Prev&Mark&Args).
assert(Site:account_mark site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(binding_spine_path account_mark YgXy YPi _ Sp h x site(proj1 M)At Site)as Path.
destruct(Ygcp _ _ _ _ Path _ Prev)as(y&To).
destruct(YWJ _ _ _ _ _ _ _ _ To eq_refl)as(v&Read&Rest).
assert(X:x=set_var(strlit "msg")v y)by(inversion Rest;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate).
assert(Msg:Ya x(strlit "msg")pm).
{ rewrite X in Ev,Cell|-*.
change(YF y ev)in Ev;change(Yl y ev 112=Yl h ev 112)in Cell.
unfold YgZ,Ybb in Read;cbn[eval]in Read;rewrite(YdJ y _ _ _ Ev)in Read.
cbn[ValWord mem_load mem_load_f]in Read.
destruct(classical_dec _)in Read;destruct(is_wf_shape _ _)in Read;try discriminate Read.
rewrite Ptr in Cell;unfold Yl in Cell;rewrite Cell in Read;injection Read as<-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite(YgXv _ _ _ _ _ Path)in Args.
assert(A:args=[YVv]).
{ destruct site;try discriminate Site;cbn[binding_args]in Args;rewrite Site in Args;try discriminate Args.
destruct Here as(_& <-);now injection Args. }
subst args.
assert(Actual:vs=[ValWord addr]).
{ cbn[extra.OPT_MMAP]in Av;unfold YVv in Av;cbn[eval]in Av;rewrite(Ybg _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold Yl in Now;rewrite Now in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygho input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yj h=Yj s ->YkN bs pl rows n bo arr tx log buf msg fence first s ->YcC bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yl x ev 112=Yl s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec a z/\record_words x z rec/\Yl z ev 32=Yl x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Yct bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(Yghn h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yl;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(Y1V s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX YjF _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al&_&owns&R&Own)].
2:{ destruct(YgZM input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al(ex_intro _ owns(conj(YhO x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_&New&High).
split;[exact New|].
destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:Yem en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgRx input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(YgaL input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
Theorem Yghp input ctxt s0 k sys lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yj h=Yj s ->evaluate(Qbcq.creation_cut early second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YeR ev rec watch ->Ye9 ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->Ygax s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch ->Live ev rec watch pre/\record_words s pre rec.
Proof.
intros D start main Sys Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target Fresh.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
refine(Ygaz s bs pl rows n bo arr tx log buf address msg fence first lo start h pre early second r ev rec watch(proj1 M0)Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Fresh _).
intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct Name as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeY(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(YgeC s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(Ygho input ctxt s0 k sys h ev rec lower kb watch D Sys Handler U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
exact(conj Lz W).
Qed.
Theorem Yghq input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yj h=Yj s ->evaluate(Qbcq.creation_cut early second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YeR ev rec watch ->Ye9 ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->Live ev rec watch pre/\record_words s pre rec.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
refine(Yghp input ctxt s0 k sys lower h pre early second r ev rec kb watch D Sys(reached_trans _ _ _ _ _ _ Dispatch Handler)U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target _).
refine(Ygb2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout h early second Mh _).
refine(Ygb5 s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor YgbU YgbW).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yai _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yai _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb6;rewrite A,B;exact Scratch.
Qed.
End Loss.
End Qbfx.
Module Qbfy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qlz Qbdm Qbdl QbeY Qqq Qpo Qbd8 Q19 Qbec Qbdj QmI Q7H QPb QbYu QbdA QbdY QbdZ Qbfu QdA QVX QbYl Qb3 QJD Q8s QSu QDp QbWT QbdT Qbdi Qro QcI Qas Qb0 QZ QT Qhw QbW Qan QaF FrameIterationWork Qao QfB QbN QaG Qfo QbE Qah QaP Qzy QaE Qos Qbn Qml QQ Qbz Qac Qai Qcn QJ Qab Qly QY QN QG Qa3 Qay Qio Qk4 QAc Qae QdJ Qar.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yghr(pre t:S)bs tx msg fence first:Prop:=exists ev rec tail child next,YaH pre ev rec tail/\YaH t child next((ev,rec)::tail) /\ YBT pre t ev rec/\Ycb pre t bs tx msg fence first/\ (forall i,List.In i[32;152;160] ->Yl t msg i=Yl pre msg i) /\ Ygm t tx/\holds(suspended_output ev next)(memory t) /\ YcC bs tx msg fence first t child/\ (Yl t next 16=panSem.Word(n2w 2) ->Yl t child 112=Yl t next 40).
Lemma Yghs(s pre t:S)ev rec tail root stack bs tx msg fence first:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyU s tail ->Ybh s ev msg ->YcF s ev rec ->Yko s bs tx msg fence first ev ->Ya7 pre ev rec ->YBT s pre ev rec ->Yfm s pre bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl pre msg i=Yl s msg i) ->Ye2 bs tx msg fence first s ->Yghr pre t bs tx msg fence first ->Ye2 bs tx msg fence first t.
Proof.
intros C N Full Links Packet Log(A&B&_)Up Pres Msg Old(p&r&fs&child&next& (A' &B' &Ch) &Ct&Up' &Pres' &Msg' &Marks&Out&Target&Tag).
unfold YF in A;rewrite A in A';injection A' as<-;rewrite B in B';injection B' as<-.
assert(Sp:spill_chain pre ev rec((ev,rec)::tail)).
{ refine(Yqs s pre ev rec _ _(proj2(proj2 C)) (proj1(YqG _ _ _ _ _ N))_).
intros a([(i&Small& ->)|Hi] &_).
- apply(proj1(proj2 Up));lia.
- exact(proj1 Up a Hi). }
pose proof(Ymx _ ev rec _ Sp _ Ch)as Eq;injection Eq as<-.
exact(Yghg s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Links Packet Log(YgcU s pre t ev rec Up Up') (Yfc s pre t _ _ _ _ _(Y4z _ _ _ _ _ _ _ Pres)Pres') (fun i I=>eq_trans(Msg' i I)(Msg i I)) (fun _=>Marks)Out Target Tag Old).
Qed.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
  Definition Yght(s:S):Prop:=forall d op h pre r,reached YR s Yz d ->Yj d=Yj s -> (op=244 \/op=250) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Ydw(Yh(Yax op)),h)=(r,pre) ->YaZ r ->exists ev rec,YH ev/\w2n rec+104<=w2n ev/\ YaB s ev rec/\YaB pre ev rec/\ Yl pre ev 112=Yl s ev 112/\Yfm s pre bs tx msg fence first/\ YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\ Ye2 bs tx msg fence first pre/\ YpB pre ev rec/\ (exists tail root stack,YaH pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ (exists hp,Yn pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\YkN bs pl rows n bo arr tx log buf msg fence first pre) /\ (forall en t,reached(Yh(Yax op))h Ybl en ->YpB en ev rec ->Ygch en t ev rec tail root stack ->Ygck en t ev rec tail) /\ (forall en t rv,Yer h ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->reached(Yh(Yax op))h Ybl en ->YgcX en ev)) /\ (forall t,Yghr pre t bs tx msg fence first ->Ye2 bs tx msg fence first t).
Lemma Yghu input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->Ye2 bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first ->Yght(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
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
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Ok:YEa(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygat input ctxt s0 k sys(dec_clock x)d op lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(Ygaq(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgRo(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgRY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(Yax op)pre r _ eq_refl(reached_trans _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPQ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qml.YkA(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Ygc5(dec_clock x)bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h(Yax op)ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr(proj1 Xs)Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>YgYS input ctxt s0 k sys lower h(Yax op)site args st p ls rt v z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(Ygc7(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre(Yax op)r ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Flow Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing Lookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))as((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(YgcT(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXu(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(Yghf(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4z _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split;[exact(YUl _ _ _ _ Up(YQG _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
- exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y9k(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|split].
+destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia.
+split.
*intros en t R Log Entry.
exact(Ygcl input ctxt s0 k en t ev rec tail root stack D(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))Fr Gap Log Entry).
*intros en t rv Range Body R.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
assert(Ah:YF h ev)by(change(YF(Yj h)ev);now rewrite H).
assert(Bh:Yae h ev)by(change(Yae(Yj h)ev);now rewrite H).
assert(Gh:YZ h)by(change(YZ(Yj h));now rewrite H).
refine(Ygf3 op h t en ev rv Op(path_mapped _ _ _ _ M Origin)Fr Ah Bh Gh Range Body R _).
intros z Cut.
pose proof(fun site args st p ls rt v z0=>length_lookup input ctxt s0 k sys lower h(Yax op)site args st p ls rt v z0 ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Sys Hit U P Time Sponge Order Fr Gap)as LenLookup.
destruct(Ygek(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h z(Yax op)None ev rec kb Kind Origin H Cut Logic.I Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing LenLookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))as(LiveZ&LenZ).
split;[exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveZ))))))|].
unfold Yl;rewrite(f_equal memory H:memory h=memory(dec_clock x));exact LenZ. }
intro t.
exact(Yghs(dec_clock x)pre t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked)) (proj1(proj1(proj2 Xs))) (Ys3 x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev)) (proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbfy.
Module Qbfz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlz QCT Qbdl QCi QB3 QgL Qqq Qpo Qbbr Q19 QmI Q7H QPb Qbcq Qbfx Qbfw Qbfu Qbft Qbfy QFa QbYl Qb3 QJD Q8s QDp QbWT QbdT Qbdi Qro QcI Qas Qb0 QZ QT QdZ QbW Qan QaF Qaa FrameIterationWork Qao QfB QbN QaG Qah QaP Qzy QaE Qos Qfs Qbn Qml QQ Qbz Qac Qai QJ Qab Qbu QY QN Qdf QG Qay QAc Qae QdJ Qar Qa6.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Push.
Context(bs tx msg fence first ev rec:word 64)(tail:list(word 64*word 64)).
Definition Yghv(x:S):Prop:=forall t child next,YaH t child next((ev,rec)::tail) ->YBT x t ev rec ->Ycb x t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl x msg i) ->holds(suspended_output ev next)(memory t) ->YV1 bs tx msg fence first t.
Lemma Yghw(s x:S):Yghv s ->YBT s x ev rec ->Ycb s x bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl x msg i=Yl s msg i) ->Yghv x.
Proof.
intros Save Up Pres Msg t child next Ct Up' Pres' Msg' Out.
exact(Save t child next Ct(YgcU s x t ev rec Up Up') (Yfc s x t _ _ _ _ _ Pres Pres') (fun i I=>eq_trans(Msg' i I)(Msg i I))Out).
Qed.
Lemma Yghx s root stack:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyU s tail ->Ybh s ev msg ->YcF s ev rec ->Yko s bs tx msg fence first ev ->Ye2 bs tx msg fence first s ->Yghv s.
Proof.
intros C N Full Links Packet Log(Loc&_&Saved&_)t child next Ct Up Pres Msg Out.
pose proof Up as(Hi&Keep&_&Slots).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
refine(Yghb bs tx msg fence first s t ev rec tail root stack child next C Ct N Full Up Pres Msg _ _ Saved).
- refine(conj _(conj Out(Ygbr s t ev rec bs tx msg fence first Up Fr Packet Pres Log))).
unfold Ybh,Y8 in Links|- *;unfold Yl in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm&addr&Ptr&Field&Key&Place).
exists pm,addr;refine(conj(eq_trans(Slots 112 ltac:(cbn;tauto))Ptr)(conj _(conj _ Place))).
2:{ destruct Key as[K|K];[now left|right;exact(Yci s t bs tx msg fence first addr Pres K)]. }
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold Yl;rewrite Hi by lia;exact Field.
Qed.
End Push.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Definition Yghy(s h pre:S)second:Prop:=exists ev rec,YH ev/\w2n rec+104<=w2n ev/\ YaB s ev rec/\YaB pre ev rec/\ Yl pre ev 112=Yl s ev 112/\Yfm s pre bs tx msg fence first/\ YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\ Ye2 bs tx msg fence first pre/\ (Yghl h pre ev bs tx msg fence first/\Ybu pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\YpB pre ev rec/\ (exists tail root stack,YaH pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ (exists hp,Yn pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\YkN bs pl rows n bo arr tx log buf msg fence first pre/\ YBT s pre ev rec/\ (forall i,List.In i[32;152;160] ->Yl pre msg i=Yl s msg i) /\ Yghv bs tx msg fence first ev rec tail s)) /\ Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre/\ (forall prior,evaluate(Qbcq.creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) /\ (forall post,Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->record_words pre post rec -> (forall i,i=168 \/i=176 ->Yl post ev i=Yl pre ev i) ->Ye2 bs tx msg fence first post) /\ (forall post z,Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->record_words pre post rec -> (forall i,i=168 \/i=176 ->Yl post ev i=Yl pre ev i) ->YaB z ev rec -> (forall q,w2n rec<=w2n q ->memory z q=memory post q) ->Yn9 post z bs tx msg fence first ->Ye2 bs tx msg fence first z) /\ (forall t,Yghr pre t bs tx msg fence first ->Ye2 bs tx msg fence first t).
Definition Yghz(s:S):Prop:=forall d second h pre r,reached YR s Yz d ->Yj d=Yj s ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->Yj h=Yj s ->evaluate(creation_prefix second,h)=(r,pre) ->YaZ r ->Yghy s h pre second.
Lemma Ygi0 input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->Ye2 bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first ->Yghz(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs d second h pre r LocalSite Frame LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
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
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qml.YkA(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):YkN bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->YeR ev rec' watch ->Ye9 ev rec' watch ->cellP(dec_clock x)ev rec' watch(memory(dec_clock x)watch) ->Yfy(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre/\ QFa.record_words(dec_clock x)pre rec').
{ intros rec' watch Gap' Cls Hand Cell.
exact(Yghq(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(YkL(dec_clock x)ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre&Keep).
pose proof LivePre as(((Pres&Stack&_&Slot) & (Data&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_).
assert(Ok:YEa(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(YgcT(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXu(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(Yghf(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4z _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws&item&L&_&_&_&_&_&_&Rows).
destruct(Y6C pre bs pl rows n bo arr tx log buf address msg fence first lo L(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exact(Y1V(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres). }
split;[exact(YUl _ _ _ _ Up(YQG _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
- exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y9k(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1.
refine(conj Hp1(conj _(conj _(conj Hi1(conj(conj IxPre(conj OrderPre Marks)) (conj Up(conj Handles _)))))));[lia|lia|].
exact(Yghx bs tx msg fence first ev rec tail(dec_clock x)root stack(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked)) (proj1(proj1(proj2 Xs))) (Ys3 x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))Old). }
split;[exact LivePre|].
split.
{ intros prior Run.
exact(proj1(Yghq(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d lower h prior true second None ev rec kb(ev+n2w 112)%w D Sys Dispatch LocalHit U P Time Sponge Order H Run I Before After Buf Arena Fr Gap(proj1 Xs)Cls Hand Cell LayoutTick Init Seed Target)). }
split.
{ intros post(((Reg&St&_&Field) & (_&ap&bp&Link) & (_&_&PostMarks) &MsgPost&HighPost) &_)RecPost Fields.
refine(Yghf(dec_clock x)post ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 St)_(Y4z _ _ _ _ _ _ _ Reg)_ _ Field(fun _=>PostMarks)Old).
- intros q([(i&Small& ->)|Above] &Ne);[|exact(HighPost q Above)].
exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))).
- intros i J;destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YXu pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))). }
split.
{ intros post z(((Reg&St&_&Field) & (_&ap&bp&Link) & (_&_&PostMarks) &MsgPost&HighPost) &_)RecPost Fields Sz HiZ(KeepZ&MsgZ&MarksZ).
refine(Yghf(dec_clock x)z ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Sz)_(Yfc _ _ _ _ _ _ _ _(Y4z _ _ _ _ _ _ _ Reg)KeepZ)_ _ _(fun _=>MarksZ)Old).
- intros q([(i&Small& ->)|Above] &Ne).
+refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
+exact(eq_trans(HiZ q ltac:(lia))(HighPost q Above)).
- intros i J;refine(eq_trans(MsgZ i J)_);destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YXu pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
- refine(eq_trans(HiZ _ _)Field).
rewrite Yo by(pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
intro t.
exact(Yghs(dec_clock x)pre t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked)) (proj1(proj1(proj2 Xs))) (Ys3 x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev)) (proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbfz.
Module Qbg0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeU Qbc Qjc QAV QbYO QbYR QN4 Qb3 QfX QT QU QCF QDD Qaa QaG QcV QgY QrD QQ Qbz Qff QjF Qkm QeL Qaq QJ Qaj Qbk QjN Qnl QN SiteTracker.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import ListNotations.
Lemma Ygi1 {F}(m d:state 64 F)ev args:mapped m ->YF m ev ->evaluate(Call(Some(None,None))(strlit "charge_gas")args,m)=(None,d) ->globals d=globals m/\forall x,x<>(ev+n2w 64)%w ->x<>(ev+n2w 184)%w ->memory d x=memory m x.
Proof.
intros M A Pay.
destruct(Ydi m d None _ _ Pay)as(p&ls&rt&v&z&En&Run&Eq&_).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QDD.charge_lookup)as ->.
split;[exact(eq_trans(f_equal(@globals 64 _)Eq)(proj1(YI6(set_locals ls(dec_clock m))z ev v A Run)))|].
intros x H1 H2;rewrite(f_equal(@memory 64 _)Eq:memory d=memory z).
exact(proj2(YI6(set_locals ls(dec_clock m))z ev v A Run)x H1 H2).
Qed.
Lemma Ygi2 {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:mapped h ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site f args ->List.In f YOm ->exists d,mapped d/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b d/\ Ya d(strlit "beneficiary")(ev+n2w 240)%w/\ Ycb h d bs tx msg fence first/\ (forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc) /\reached opcode h YgQO d/\lreach YgQO d site x.
Proof.
intros M B At Here Kind.
apply YeE in At;destruct At as[[->_]|[No|(s&Stat&Pop)]];[contradiction| |].
{ exfalso;refine(YkU _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Stat with evaluate(?q,_)=_=>assert(Ck:Yeh(effect_function YcP 2)q=true)by(vm_compute;reflexivity);destruct(YgQH h s o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck M B Stat)as(Ms&Bs);clear Ck end.
apply Ygc in Pop;destruct Pop as[[->_]|(p&ls&rt&v&z&En&Call&Sh&Rt&Mask)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
pose proof(YgQF s z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(strlit "bv")p ls rt v Ms Bs En Call)as B1.
set(u:=set_var(strlit "bv")v(set_locals(locals s)z))in*.
assert(M1:mapped u)by exact(YI _ _ _ _ Call Ms).
apply Ygc in Mask;destruct Mask as[[->_]|(p1&ls1&rt1&v1&z1&En1&Call1&Sh1&Rt1&Read)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(YgQG u z1 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(strlit "beneficiary")_ p1 ls1 rt1 v1 M1 B1 En1 Call1)as(B2& ->).
set(w:=set_var(strlit "beneficiary")(ValWord(ev+n2w 240)%w)(set_locals(locals u)z1))in*.
assert(M2:mapped w)by exact(YI _ _ _ _ Call1 M1).
apply Ygc in Read;destruct Read as[[->_]|(p2&ls2&rt2&v2&z2&En2&Call2&Sh2&Rt2&Gas)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(YAm w z2(strlit "is_warm_address")_ _ _ _ _ ltac:(vm_compute;reflexivity) (proj1 M2)En2 Call2)as(Mem&Gl).
destruct(evaluate_invariants _ _ _ _ Call2)as(D&_&Byte&_).
apply QrD.lreach_dec in Gas;destruct Gas as[[->_]|(cost&Cost&Ax)];[contradiction|].
set(y:=set_var(strlit "gas_cost")cost(set_var(strlit "warm")v2(set_locals(locals w)z2)))in*.
assert(My:mapped y)by exact(YI _ _ _ _ Call2 M2).
assert(Eq:Yx y=Yx w)by(change((memory z2,globals z2)=(memory w,globals w));now rewrite Mem,Gl).
pose proof(Y7g o w y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq D Byte B2)as By.
assert(Ay:Ya y(strlit "beneficiary")(ev+n2w 240)%w).
{ unfold Ya,y,w;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;repeat destruct(decide _);try reflexivity;congruence. }
apply YeE in Ax;destruct Ax as[[->_]|[No|(m&Adj&Debit)]];[contradiction| |].
{ exfalso;refine(YkU _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Adj with evaluate(?q,_)=_=>assert(Ck:Yeh(effect_function YcP 2)q=true)by(vm_compute;reflexivity);destruct(YgQH y m o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck My By Adj)as(Mm&Bm);clear Ck end.
assert(Am:Ya m(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Adj with evaluate(?q,_)=_=>unfold Ya;rewrite(YeN(strlit "beneficiary")(q,y)ltac:(vm_compute;reflexivity)None m Adj(or_introl eq_refl));exact Ay end. }
apply YeE in Debit;destruct Debit as[[->_]|[No|(d&Pay&Next)]];[contradiction| |].
{ exfalso;refine(YkU _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Pay with evaluate(?q,_)=_=>assert(Ck:Yeh(effect_function YcP 2)q=true)by(vm_compute;reflexivity);destruct(YgQH m d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck Mm Bm Pay)as(Md&Bd);clear Ck end.
assert(Ad:Ya d(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Pay with evaluate(?q,_)=_=>unfold Ya;rewrite(YeN(strlit "beneficiary")(q,m)ltac:(vm_compute;reflexivity)None d Pay(or_introl eq_refl));exact Am end. }
assert(Path:reached opcode h YgQO d).
{ assert(Shape:One=shape_of cost)by(cbn[eval]in Cost;injection Cost as<-;reflexivity).
lazymatch type of Stat with evaluate(?q,_)=_=>lazymatch type of Pay with evaluate(?p,_)=_=>lazymatch type of Adj with evaluate(?adj,_)=_=>set(t3:=Seq p YgQO);set(t2:=Seq adj t3);set(t1:=Dec(strlit "gas_cost")One(panLang.Const(n2w 5000))t2);set(t0:=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "beneficiary")]t1);set(tm:=DecCall(strlit "beneficiary")One(strlit "to_address_masked")[Var Local(strlit "bv")]t0);set(tp:=DecCall(strlit "bv")(Comb[One;One;One;One])(strlit "stack_pop")[]tm);pose proof(lrs _ _ _ _ _ _(lr0 _ _)(l_seqr q tp h s Stat))as P0;pose proof(lrs _ _ _ _ _ _ P0(l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Rt))as P1;pose proof(lrs _ _ _ _ _ _ P1(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Call1 Sh1 Rt1))as P2;pose proof(lrs _ _ _ _ _ _ P2(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Call2 Sh2 Rt2))as P3;pose proof(lrs _ _ _ _ _ _ P3(l_dec _ _ _ _ _ _ Cost Shape))as P4;pose proof(lrs _ _ _ _ _ _ P4(l_seqr adj t3 y m Adj))as P5;exact(Yaa _ _ _ _(lrs _ _ _ _ _ _ P5(l_seqr p YgQO m d Pay)))end end end. }
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Es:YF s ev)by exact(proj1(proj1(proj1(proj2(proj2 Bs))))).
assert(Eu:YF u ev)by exact(proj1(proj1(proj1(proj2(proj2 B1))))).
assert(Em:YF m ev)by exact(proj1(proj1(proj1(proj2(proj2 Bm))))).
destruct(Y36 s ev(strlit "stack_pop") []1 _ _ _ _ _ eq_refl Ms Fr Es En Call Logic.I)as(PopG&PopW).
destruct(Y36 u ev(strlit "to_address_masked")_ 0 _ _ _ _ _ eq_refl M1 Fr Eu En1 Call1 Logic.I)as(MaskG&MaskW).
assert(Hs:Yx s=Yx h).
{ lazymatch type of Stat with evaluate(?q,_)=_=>exact(YdD _(Yb3 8)q ltac:(vm_compute;reflexivity)h s _(proj1 M)Stat)end. }
assert(Hm:Yx m=Yx y).
{ lazymatch type of Adj with evaluate(?q,_)=_=>exact(YdD _(Yb3 8)q ltac:(vm_compute;reflexivity)y m _(proj1 My)Adj)end. }
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygi1 m d ev _ Mm Em Pay)as(PayG&PayW).
assert(Gd:globals d=globals h).
{ rewrite PayG,(f_equal snd Hm:globals m=globals y),(f_equal snd Eq:globals y=globals w).
exact(eq_trans MaskG(eq_trans PopG(f_equal snd Hs))). }
pose proof(f_equal fst Hm:memory m=memory y)as MemM.
pose proof(f_equal fst Hs:memory s=memory h)as MemS.
assert(Keep:forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc).
{ intros loc KindLoc.
assert(Away:forall i,i=16 \/i=64 \/i=184 ->loc<>(ev+n2w i)%w).
{ intros i I ->;destruct KindLoc as[Low|E];[rewrite Off in Low by lia;lia|apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]. }
assert(Unt:YNO ev loc).
{ split;[apply Away;tauto|destruct KindLoc as[Low| ->];[lia|rewrite Off by lia;lia]]. }
rewrite(PayW loc(Away 64 ltac:(tauto))(Away 184 ltac:(tauto))),MemM.
change(memory z2 loc=memory h loc);rewrite Mem.
change(memory z1 loc=memory h loc);rewrite(MaskW loc Unt).
change(memory z loc=memory h loc);rewrite(PopW loc Unt),MemS;reflexivity. }
exists d;refine(conj Md(conj Bd(conj Ad(conj _(conj Keep(conj Path Next)))))).
intros owns Rtable;apply(Yje h d bs tx msg fence first owns Rtable).
- exact(eq_trans(proj2 Md)(eq_sym(proj2 M))).
- destruct(evaluate_invariants _ _ _ _ Stat)as(_&_&S0&_).
destruct(evaluate_invariants _ _ _ _ Call)as(_&_&S1&_).
destruct(evaluate_invariants _ _ _ _ Call1)as(_&_&S2&_).
destruct(evaluate_invariants _ _ _ _ Adj)as(_&_&S3&_).
destruct(evaluate_invariants _ _ _ _ Pay)as(_&_&S4&_).
exact(eq_trans S4(eq_trans S3(eq_trans Byte(eq_trans S2(eq_trans S1 S0))))).
- intros;now rewrite Gd.
- intros;apply Keep;now left.
Qed.
End Qbg0.
Module QzY.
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
Import QjI Qjc QgL QbYN QAV QbYx QbYS Qbg0 QbYR QdA QbZZ QbZa Qb3 Qh1 Qey QZ QT Qag QU Qck QCF Qb1J Qan Qaa QaG Qgo Qb9H QrD QQ Qa9 Qbz Qac Qai Qbm Qkm Qaq QJ Qab Qaj Qbk QjN QY QN SiteTracker QG Qc2 QiF Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma YgL(s t:S)bs tx msg fence first addr:Ycb s t bs tx msg fence first ->Yct bs tx msg fence first s addr ->Yct bs tx msg fence first t addr.
Proof.
intros Pass[K|K];[now left|right;exact(Yci s t bs tx msg fence first addr Pass K)].
Qed.
Lemma Ygi3(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:mapped h ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->lreach opcode h site x ->YN site f args ->List.In f(List.tl YOm) ->exists y key,mapped y/\Yd7 y bs pl rows n bo arr tx log builder msg fence first/\ Ya y(strlit "beneficiary")(ev+n2w 240)%w/\Ya y(strlit "originator")key/\ Yct bs tx msg fence first y key/\reached opcode h destruct_alive y/\lreach destruct_alive y site x.
Proof.
intros M Eq B(pm&key&Ptr&Cell&Key&Loc)Floor At Here In.
destruct(Ygi2 h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f M B At Here(or_intror In))as(d&Md&Bd&Ad&Paid&Keep&Path&Next).
unfold YgQO in Next.
apply YeE in Next;destruct Next as[[->_]|[No|(u&Warm&Later)]];[contradiction| |].
{ exfalso;refine(YkU _ _ _ _ _ _ _ No Here);destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
pose proof(YI _ _ _ _ Warm Md)as Mu.
pose proof Bd as(N& (_&_&Obs) & ((Act&_) &R&_) &LH).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Eu:YF u ev).
{ unfold YF in*.
lazymatch type of Warm with evaluate(?q,_)=_=>rewrite(Yap _ _(proj1 active_writer_table)(q,d)(proj1 Md)eq_refl None u Warm);exact Act end. }
assert(Post:Ycb d u bs tx msg fence first/\Yd7 u bs pl rows n bo arr tx log builder msg fence first/\ Ya u(strlit "beneficiary")(ev+n2w 240)%w/\Yl u msg 32=Yl d msg 32/\ (forall p,w2n Yy<=w2n p ->memory u p=memory d p)).
{ destruct(YdO2 _ _ _ _ Warm)as(flag&_& [(_&Call)|(_& ->)]).
- destruct(Ydi d u None _ _ Call)as(p&ls&rt&v&z&En&Run&End&Locals).
destruct(YgQR d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z Md Bd Floor Ad En Run)as(_&W&J&High).
split.
{ apply(Yfc d z u bs tx msg fence first);[|exact(Ya4 z u bs tx msg fence first End)].
pose proof Md as Mx;pose proof Bd as Bx;pose proof Ad as Addr;rename x into laterx;rename Call into WarmCall;rename d into x,Run into Call.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
intros owns Rx;exact(proj1(YgTC y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call owns(Ya4 x y bs tx msg fence first eq_refl owns Rx))). }
split;[apply(Yi1 z);[exact J|exact(f_equal(@Yx _)End)|exact(f_equal(@memaddrs 64 _)End)|exact(f_equal(@be 64 _)End)]|].
split;[unfold Ya;rewrite Locals;exact Ad|].
unfold Yl;rewrite(f_equal(@memory 64 _)End:memory u=memory z);exact(conj(proj1 W)High).
- split;[intros own Ia;exact Ia|]. exact(conj(proj1 LH)(conj Ad(conj eq_refl(fun _ _=>eq_refl)))). }
destruct Post as(Pass&J&Au&Msg&High).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Pu:Yl u ev 112=panSem.Word pm).
{ unfold Yl;rewrite High,Keep,(f_equal(@memory 64 _)Eq:memory h=memory o);[exact Ptr|now right|].
change(w2n Yy)with scratchStart;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cu:Yl u pm 32=panSem.Word key).
{ destruct Loc as[->|Top].
- rewrite Msg;unfold Yl;rewrite Keep,(f_equal(@memory 64 _)Eq:memory h=memory o);[exact Cell|left].
destruct R as(hp&_&_&_&_&_&Lim&_&_&_&Fit&Cap&_).
change(w2n hp<=scratchStart)in Lim;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yl;rewrite High;[rewrite Obs;[exact Cell|]|change(w2n Yy)with scratchStart;lia].
split;[now right|intro Bad;rewrite Bad,Yo in Top by(pose proof(w2n_lt ev);lia);lia]. }
apply QrD.lreach_dec in Later;destruct Later as[[->_]|(orig&LoadOrig&Alive)];[contradiction|].
assert(Arg:orig=ValWord key).
{ refine(loaded_word u _(pm+n2w 32)%w key orig _ Cu LoadOrig).
pose proof(Ye4 u ev 112 pm Eu(Ycn u ev 112 Mu Fr ltac:(lia)eq_refl)Pu)as Get.
change(eval u(Op asm.Add[YgZ 112;panLang.Const(n2w 32)])=Some(ValWord(pm+n2w 32)%w)).
cbn[eval extra.OPT_MMAP];rewrite Get;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
subst orig.
exists(set_var(strlit "originator")(ValWord key)u),key.
split;[exact Mu|split;[apply(Yi1 u);[exact J|reflexivity|reflexivity|reflexivity]|]].
pose proof(YgL o u bs tx msg fence first key(Yfc o h u bs tx msg fence first(Ya4 o h bs tx msg fence first Eq) (Yfc h d u bs tx msg fence first Paid Pass))Key)as Ku.
refine(conj _(conj _(conj(YgL u(set_var(strlit "originator")(ValWord key)u)bs tx msg fence first key(Ya4 u(set_var(strlit "originator")(ValWord key)u)bs tx msg fence first eq_refl)Ku) (conj _ Alive)))).
3:{ unfold YgQO in Path.
lazymatch type of Path with reached _ _(Seq ?q(Dec ?name ?sh ?e ?tl))_=>pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Warm))as Next;exact(reached_child _ _ _ _ _ _ Next(dec_run name sh e tl u _ LoadOrig eq_refl))end. }
- exact(YfeH u u(strlit "originator") (strlit "beneficiary") (ValWord key)_ ltac:(discriminate)Au).
- exact(YfeG u u _ _).
Qed.
Theorem Ygi4 input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped h ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lreach opcode h site x ->YN site f args ->List.In f(List.tl(List.tl YOm)) ->lower<=clock x ->exists z key,mapped z/\Yd7 z bs pl rows n bo arr tx log builder msg fence first/\ Ya z(strlit "beneficiary")(ev+n2w 240)%w/\Ya z(strlit "originator")key/\ Yct bs tx msg fence first z key/\reached opcode h Y5z z/\lreach Y5z z site x.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here In Time.
destruct(Ygi3 h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f M Eq B Loc Floor At Here(or_intror In))as(y&key&My&I&Addr&Orig&Key&Path&Next).
unfold destruct_alive in Next,Path.
apply Ygc in Next;destruct Next as[[->_]|(p&ls&rt&v&u&En&Call&Sh&Shape&Later)].
{ destruct Here as[Bad _];destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate Bad. }
set(z:=set_var(strlit "alive")v(set_locals(locals y)u))in*.
assert(PathZ:reached opcode h Y5z z).
{ exact(reached_child _ _ _ _ _ _ Path(Ytz _ _ _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Shape))). }
assert(Bound:lower<=clock u)by(exact(N.le_trans _ _ _ Time(Y6r _ _ _ _(Yaa _ _ _ _ Later)))).
pose proof(YeX _ _ _ _(strlit "is_account_alive")_ _ _ _ Path(conj eq_refl eq_refl)En)as Into.
pose proof En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 My),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
destruct(YaL _ _ _(proj1 B))as(((Pf&Rf&_) &_) &_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(YgQE input ctxt initial k c u v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Order Hi Fit eq_refl(Yi1 y c _ _ _ _ _ _ _ _ _ _ _ _ I eq_refl eq_refl eq_refl))as Iu.
pose proof(Yi1 y c bs pl rows n bo arr tx log builder msg fence first I eq_refl eq_refl eq_refl)as Ic.
assert(Mode:Yem c bs tx(ev+n2w 240)%w)by(left;exact(conj Hi Fit)).
destruct(Ygr c bs tx _(proj2(proj2 Ic))Mode)as(Tk&Bl).
assert(Pass:Ycb y z bs tx msg fence first).
{ apply(Yfc y u z bs tx msg fence first);[|exact(Ya4 u z bs tx msg fence first eq_refl)]. intros owns Ry.
exact(proj1(YgTB input ctxt initial k c u v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tk Bl eq_refl(proj1 Ic)owns(Ya4 y c bs tx msg fence first eq_refl owns Ry))). }
pose proof(YgL y z bs tx msg fence first key Pass Key)as Kz.
exists z,key;split;[exact(path_mapped _ _ _ _ M PathZ)|].
refine(conj(Yi1 u z _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) (conj _(conj _(conj Kz(conj PathZ Later))))).
- exact(YfeH y u(strlit "alive") (strlit "beneficiary")v _ ltac:(discriminate)Addr).
- exact(YfeH y u(strlit "alive") (strlit "originator")v _ ltac:(discriminate)Orig).
Qed.
End QzY.
Module Qbg1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDG Qbbo Qbbu Qbbt Qbby QbXB QmI Qbbv Qbbx Qbfv Qbfu QdA QbYb Qb0 QZ QT QbW QaF Qao Qbj QaG Qfo QFI QbDw QaM QQ Qjy Qbd Qac QhM Qqp QJ Qab Qaj Qly QN Qk4 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygi5 bs tx msg fence first(s:S):Prop:=Ye2 bs tx msg fence first s/\ exists ev rec,YH ev/\w2n rec+104<=w2n ev/\YaB s ev rec.
Lemma Ygi6 bs tx msg fence first(s t:S):Yx s=Yx t ->memaddrs t=memaddrs s ->be t=be s ->Ygi5 bs tx msg fence first s ->Ygi5 bs tx msg fence first t.
Proof.
intros Eq D B(Old&e&r&Fr&Gap&Stack).
split.
- pose proof(f_equal fst(eq_sym Eq):memory t=memory s)as Mem.
pose proof(f_equal snd(eq_sym Eq):globals t=globals s)as Gl.
assert(Keep:forall p,YcC bs tx msg fence first s p ->YcC bs tx msg fence first t p).
{ intros p(pm&addr&H&A&Key&L).
exists pm,addr;unfold Yl;rewrite Mem;refine(conj H(conj A(conj _ L))).
refine(Ymo bs tx msg fence first s t addr _ Key).
intros owns O;exists owns;split;[exact(YTa s t _ _ _ _ _ _ O(eq_sym Eq)D B)|auto]. }
destruct Old as(Loc&Marks&Saved&Links).
refine(conj _(conj(Y8h s t tx(eq_sym Eq)D B Marks)(conj _ _))).
+intros ev A;unfold YF in A;rewrite Gl in A.
exact(Keep ev(Loc ev A)).
+intros rec p(ev&top&tail& (A&C&Ch) &Edge).
rewrite Gl in A,C.
pose proof(YhF t s _ _ _(eq_sym Mem)Ch)as Sp.
destruct(Saved rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj(conj A(conj C Sp))Edge)))))as((L&Out&Res) &Target).
split;[|exact(Keep p Target)].
split;[exact(Yox s t p msg Mem L)|split;[now rewrite Mem|]].
intros l data cap;unfold Yl;rewrite Mem;intros Slot Ptr Size Fit Low.
destruct(Res l data cap Slot Ptr Size Fit Low)as(Above&owns&Rt&O).
exact(conj Above(ex_intro _ owns(conj(YTa s t _ _ _ _ _ _ Rt(eq_sym Eq)D B)O))).
+intros ev top tail(A&C&Ch);rewrite Gl in A,C.
unfold creation_pairs,Yl;rewrite Mem.
exact(Links ev top tail(conj A(conj C(YhF t s _ _ _(eq_sym Mem)Ch)))).
- exists e,r;exact(conj Fr(conj Gap(YeA s t e r(eq_sym Eq)Stack))).
Qed.
  Definition Ygi7 bs tx msg fence first(h y:S)op:Prop:=let body:=Yh(Yax op)in exists pre en mid flag,evaluate(Ydw body,h)=(None,pre) /\ Yx pre=Yx en/\reached body h Ybl en/\ evaluate(Ybl,en)=(Some(panSem.Return flag),mid) /\ (forall ev,YH ev ->YF h ev ->exists pm,Yl h ev 112=panSem.Word pm/\YgXR en ev pm) /\ Ymv en/\ (~Ygi5 bs tx msg fence first pre \/ (flag=ValWord(n2w 1) /\Yj y=Yj mid/\Ygi5 bs tx msg fence first en/\ ~Ye2 bs tx msg fence first mid)).
Lemma Ygi8(start h t y:S)op value bs pl rows n bo arr tx log buf address msg fence first lo:mapped h ->(op=244 \/op=250) ->evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) ->Yj y=Yj t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y -> ~Ye2 bs tx msg fence first y ->Ygi7 bs tx msg fence first h y op.
Proof.
intros M Op Run Exit Post Bad.
set(body:=Yh(Yax op))in*.
assert(Args:fst(Ylp body)=fst(Ylp(Ypt op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgC[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp body))QFI.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YgXY op body h t value eq_refl Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&R&Call&Recipient&Qg&One&Fp&Mp&Tail&End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Recipient(conj Qg _)))))).
destruct(classic(Ygi5 bs tx msg fence first pre))as[Ready|Missing];[right|now left].
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(Ygi6 bs tx msg fence first pre en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(Qbj.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].
- pose proof(eq_trans Exit(One H))as F.
exact(conj H(conj F(conj New(fun Ok=>Bad(Yog bs tx msg fence first mid y F Ok))))).
- exfalso;apply Bad.
destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C& (empty&Empty) &_).
pose proof(YgQs en mid ev empty flag(proj1 Me)A Empty Call Reject)as Depth.
destruct(YgXM ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail(eq_trans Exit End))as((((Et&Ct&_) &_) &Obs) &Ptr&Extra&Dom&Be&Glob&Low).
exact(Yghh start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C Et Ct Obs Ptr Extra Dom Be Glob Low Old).
Qed.
Definition Ygi9 bs tx msg fence first(h t:S)op exn:Prop:=let body:=Yh(Yax op)in let err:=Some(Exception(strlit "EvmErr")exn)in(evaluate(Ydw body,h)=(err,t) /\~Ygi5 bs tx msg fence first t) \/exists pre en mid,evaluate(Ydw body,h)=(None,pre) /\ Yx pre=Yx en/\reached body h Ybl en/\ Ymv en/\evaluate(Ybl,en)=(err,mid) /\ Yj t=Yj mid/\~Ygi5 bs tx msg fence first pre.
Lemma YgiA(start h t y z u:S)op exn bs pl rows n bo arr tx log buf address msg fence first lo:mapped h ->(op=244 \/op=250) ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) -> (forall en,reached(Yh(Yax op))h Ybl en ->YZ en) ->Yj z=Yj t ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwR,z)=(None,u) ->Yj y=Yj u ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y -> ~Ye2 bs tx msg fence first y ->Ygi9 bs tx msg fence first h t op exn.
Proof.
intros M Op Run Arena Z Err Catch Fin Post Bad.
pose proof(YI _ _ _ _ Run M)as Mt.
set(body:=Yh(Yax op))in*.
assert(Args:fst(Ylp body)=fst(Ylp(Ypt op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgC[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp body))QFI.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YfR2 op body h t exn Op Args Cut M Run)as[Early|(pre&en&mid&Pre&Data&R&Qg&Call&End)].
- left;split;[exact Early|].
intros(Old&_);apply Bad.
exact(Yghj start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post Old).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
intro Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(Ygi6 bs tx msg fence first pre en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(Qbj.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C&_).
pose proof(YgXa ev rec Fr Gap en mid exn Me(Arena en R)Live Call)as W.
pose proof(YLd ev rec mid t End(proj1(proj1 W)))as Wt.
destruct(YgXO start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post)as(e&r&Et&Ct&Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev&Cur&_).
unfold YF in Et,Ev;rewrite Ev in Et;injection Et as<-;rewrite Cur in Ct;injection Ct as<-.
apply Bad;exact(Yghi start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C(YxD ev rec _ _ _ W(YxD ev rec _ _ _ Wt Wy))Old).
Qed.
End Qbg1.
Module Qbg2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QnC Qbdm QCT Qbdl QbdX QzY Qbc0 Q19 Qep Qbdj QmI Qbbv Qbfu Qbg1 Qbfy QdA QFa Qbeg Qbeh QbdT Qas QZ QT QbW Qaa FrameIterationWork Qao Qbj QbN QaG Qfo QSx Qbn QQ Qbd QeY Qac QhM QJ Qab Qaj Qly QY QN QG Qk4 Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgiB(pre en t:S)ev rec tail pm bs tx msg fence first:Yx pre=Yx en ->YaH pre ev rec tail ->YH ev ->w2n rec+104<=w2n ev ->YcC bs tx msg fence first pre ev ->Yl en ev 112=panSem.Word pm ->YgXR en ev pm ->Ygck en t ev rec tail ->YgcX en ev ->Yn9 pre t bs tx msg fence first ->Yghr pre t bs tx msg fence first.
Proof.
intros Data Chain Fr Gap(p&addr&Ptr&Field&Key&_)Pm Quiet(child&cr&cm&Now&Tag&Up&Slot&Args&Low&High&Out)Fits(Pres&Msg&Marks).
unfold Yl in Ptr,Field;rewrite(f_equal fst Data:memory pre=memory en)in Ptr,Field.
unfold Yl in Pm;rewrite Pm in Ptr;injection Ptr as<-.
destruct Quiet as(sender&to&From&To&Where).
pose proof(proj2(Args sender to From To))as Dest.
assert(Safe:Yct bs tx msg fence first t to).
{ destruct Where as[->|Same].
- left;right;destruct Fr as(Floor&Roof&_).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with 2952790016;change scratchStart with 2952790016 in Floor.
change(dimword 64)with 18446744073709551616;lia.
- unfold Yl in Same;rewrite Field in Same;injection Same as<-.
exact(YgL pre t bs tx msg fence first addr Pres Key). }
assert(Place:w2n child+280<=w2n(cm+n2w 32)%w).
{ destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj(Out Fits)(conj _ _)))))))).
- unfold YBT,YpH,record_words,Yl.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,to;exact(conj Slot(conj Dest(conj Safe(or_intror Place)))).
- rewrite Tag;discriminate.
Qed.
Lemma YgiC input ctxt s0 k(start origin s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YR s ->mapped s ->Yln origin ->Yj s=Yj origin ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y ->YeZ y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall en,reached YR s Ybl en ->YZ en) ->Yght bs pl rows n bo arr tx log buf address msg fence first lo s ->let Live:=Ye2 bs tx msg fence first in ~Live y ->Yy8 s y(fun _ h t _=>Live h/\~Live t) ->Yy8 s y(fun op h t _=>(op=240 \/op=245 \/op=241 \/op=242) /\Live h/\~Live t).
Proof.
intros Decl Iter M Meter Tick SepHead Post Arenas Setup Live Damage(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Old&Bad) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj _(conj Old Bad)).
enough(NotQuiet:~(w2n b=244 \/w2n b=250))by(clear - Kind NotQuiet;lia).
intro Op.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite E;exact M).
assert(Ready:forall pre result,evaluate(Ydw(Yh(Yax(w2n b))),h)=(result,pre) ->YaZ result ->Ygi5 bs tx msg fence first pre).
{ intros pre result Body Flow.
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Body Flow)as(ev&rec&Fr&Sep&_&Stack&_&_&_&New&_).
exact(conj New(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Sep Stack))))). }
destruct End as[(v&Ret&Fin)|(exn&z&u&Ret&Z&Err&Catch&Fin)].
2:{ destruct(YgiA start h t y z u(w2n b)exn bs pl rows n bo arr tx log buf address msg fence first lo Mh Op(eq_trans Run(f_equal(fun a=>(a,t))Ret)) (fun en R=>Arenas en(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R)))Z Err Catch Fin SepHead Damage)as[(Early&Fail)|(pre&en&mid&Pre&_&_&_&_&_&Fail)].
- exact(Fail(Ready _ _ Early eq_refl)).
- exact(Fail(Ready _ _ Pre Logic.I)). }
destruct(Ygi8 start h t y(w2n b)v bs pl rows n bo arr tx log buf address msg fence first lo Mh Op(eq_trans Run(f_equal(fun a=>(a,t))Ret))Fin SepHead Damage)as(pre&en&mid&flag&Pre&Data&R&Call&Recipient&Args&Loss).
destruct Loss as[Fail|(-> &Eq&Good&Lost)];[exact(False_rect _(Fail(Ready _ _ Pre Logic.I)))|].
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Pre Logic.I)as(ev&rec&Fr&Sep&Stack0&Stack&Slot&_&_&Prior&Log& (tail&root&stack&Chain&Nest& (hp&Hp&Tx&Msg&Hi&IxPre&OrderPre&Marks) &Start&Room) &Recover).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R))as Here.
pose proof(YeA pre en ev rec(eq_sym Data)Stack)as St.
assert(L:YpB en ev rec).
{ unfold YpB,Yl;rewrite<-(f_equal fst Data:memory pre=memory en);exact Log. }
pose proof(Ygc3 en mid ev rec(proj1(path_mapped _ _ _ _ M Here)) (Arenas en Here)Fr Sep St L Args Call)as Push.
assert(C:YaH en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhF pre en ev rec _(eq_sym(f_equal fst Data)) (proj2(proj2 Chain))))). }
pose proof(Ygci en mid ev rec tail root stack C Nest(path_mapped _ _ _ _ M Here) (Arenas en Here)Fr Sep St L Push)as Entry.
assert(Ev:YF h ev).
{ change(YF(Yj h)ev);rewrite E;exact(proj1(proj1 Stack0)). }
destruct(Recipient ev Fr Ev)as(pm&Ptr&To).
assert(Pm:Yl en ev 112=panSem.Word pm).
{ unfold Yl in Slot,Ptr|- *;rewrite<-(f_equal fst Data:memory pre=memory en),Slot.
rewrite(f_equal memory E:memory h=memory s)in Ptr;exact Ptr. }
pose proof(Start en mid R L Entry)as Active.
pose proof(Room en t v(proj1(YrF origin h Meter(eq_trans E Tick))) (eq_trans Run(f_equal(fun a=>(a,t))Ret))R)as Fits.
assert(BadHeap:~Yn9 pre mid bs tx msg fence first).
{ intro Heap;apply Lost;apply Recover.
exact(YgiB pre en mid ev rec tail pm bs tx msg fence first Data Chain Fr Sep(proj1 Prior ev(proj1(proj1 Stack)))Pm To Active Fits Heap). }
destruct(evaluate_invariants _ _ _ _ Pre)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Call)as(D1&_&B1&_).
assert(D:memaddrs mid=memaddrs pre).
{ rewrite D1,D0,(proj2(path_mapped _ _ _ _ M Here));symmetry;exact(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))). }
assert(B:be mid=be pre).
{ rewrite B1,B0;exact(Qbj.reached_byte_order _ _ _ _ R). }
refine(YgfB input ctxt s0 k(w2n b)h en mid bs Decl(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Site Path))Op R _).
exact(YgfA pre en mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec tail root stack(path_mapped _ _ _ _ M Here)Data D B IxPre OrderPre Marks(YMF y mid _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Post)Entry BadHeap).
Qed.
End Qbg2.
Module Qbg3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qbc0 QPc Qpo QeQ QmI Qbfv Qbfu Qbg2 Qbfy QbbM QDp QcI Qas QT Qan FrameIterationWork Qa4 Qah QSx Qcm QaE Qos Qbq QaR QQ QaH Qb6 Qbd Qac Qai Qgv QJ QY QN QG Qay QdJ Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgiD(bs tx msg fence first:word 64)op(h t:S) (_:option(result 64)):Prop:= (op=240 \/op=245 \/op=241 \/op=242) /\ Ye2 bs tx msg fence first h/\~Ye2 bs tx msg fence first t.
Theorem YgiE input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb(x y:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log -> (forall en,reached QG.entry_call start Yb8 en ->cut<=clock en ->YZ en) ->Yrc head cut -> (forall z,Qbq.driver_prefix head z ->cut<clock z ->Yb7 z tx/\ log_ready z bs tx msg fence first/\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb) ->let H:=fun z=>Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo z/\ YbZ start z/\Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)in Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->cut<=clock y ->clock y<clock x ->H x ->H y ->Ye2 bs tx msg fence first(dec_clock x) ->~Ye2 bs tx msg fence first y ->YV2(dec_clock x)y ->Yy8(dec_clock x)y(YgiD bs tx msg fence first).
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Earlier H Path On Run Low Less(Sep&Bank&J)Post Old Bad Launch.
destruct(Earlier x Path ltac:(lia))as(Fields&Logs&Layout).
pose proof(reached_trans _ _ _ _ _ _ Route(Ycl head x Path))as Loop.
destruct(Yfe x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(reached_trans _ _ _ _ _ _ Sys Iter)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mx.
pose proof(Yghu bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower x kb D U P Sys Iter Time Floor Key Before After(Arena x(reached_trans _ _ _ _ _ _ Sys Loop)ltac:(lia))Layout Sep Bank J Fields Old Logs)as Setup.
refine(YgiC input ctxt s0 k start x(dec_clock x)y bs pl rows n bo arr tx log buf address msg fence first lo D Root Mx(Credit x Path On ltac:(lia))eq_refl(proj1 Post) (YMF(dec_clock y)y _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1(proj2(proj2 Post))))_ Setup Bad(Yghk start(dec_clock x)y bs pl rows n bo arr tx log buf address msg fence first lo Mx Launch(proj1 Post)Old Bad)).
intros en R.
pose proof(reached_trans _ _ _ _ _ _ Iter R)as At.
refine(Ywc input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys At)_).
exact(N.le_trans _ _ _ Time(Yxf _ _ _ _ At)).
Qed.
End Qbg3.
Module Qbg4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgL Q3q Qbfw QdA Quz QZ QU Qbd QJ Qaj Qnl QN Qdf Qk4 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YBk(s:S):Prop:=exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,Ybu s bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ Ya s(strlit "caller")sender/\Ya s(strlit "to")recipient/\ Yct bs tx anchor fence first s sender/\Yct bs tx anchor fence first s recipient.
Lemma Y5E body target(h pre u en:S):evaluate(body,h)=(None,pre) ->reached target h Ybl en ->Yx pre=Yx u ->Yx en=Yx pre ->YFC u en ->Yghm pre u ->YBk en.
Proof.
intros Prefix Reach Data Same(sender&recipient&From&To&LocalTo&Case) (bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&Tables&Log&ToOk&pm&Pm&FromOk).
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D&_&B&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
assert(Pass:forall addr,Yct bs tx anchor fence first pre addr ->Yct bs tx anchor fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yci pre en bs tx anchor fence first addr _ K).
intros owns R.
refine(Yje pre en bs tx anchor fence first owns R _ _ _ _).
- rewrite D;exact(YbJ _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
split.
- refine(Yef pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+rewrite D;exact(YbJ _ _ _ _ Reach).
+rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
refine(conj Log(conj From(conj To(conj _(Pass recipient(ToOk recipient LocalTo)))))).
apply Pass;destruct Case as[->|Field];[exact(ToOk recipient LocalTo)|apply FromOk].
unfold Yl;rewrite(f_equal fst Data:memory pre=memory u);exact(Field pm Pm).
Qed.
End Qbg4.
Module Qbg5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbeS Qbbu Qbc0 Qbbt QmI QbeX Qbg3 Qbfv Qbfu Qbg1 QyV QT QbW QaF FrameIterationWork Qbj Qbo QaG Qfo QFE QDc QRN QaM QQ Qbd Qac QJ Qab Qaj QY QN Qk4 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidExit.
Context(start y:S) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Post:Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y.
Local Abbreviation L:=(Ye2 bs tx msg fence first).
Lemma YgiF(u last z v:S)ev rec ex:mapped last ->YaB u ev rec ->YwW ev rec u last ->Yj z=Yj last ->FLOOKUP(locals z)(strlit "err")=Some ex ->evaluate(YwR,z)=(None,v) ->Yj y=Yj v ->L u ->L y.
Proof.
intros M Live A Z Err Catch End.
destruct(YgXO start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo M Z Err Catch End Post)as(e&r&E&R&B).
pose proof(proj1(proj1(proj1 A)))as(Ev&Cur&_).
unfold YF in E;rewrite Ev in E;injection E as<-.
rewrite Cur in R;injection R as<-.
exact(Yghi start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post(proj1(proj1 Live)) (proj1(proj2(proj1 Live))) (YxD ev rec u last y A B)).
Qed.
End PaidExit.
Import ListNotations.
Section Gap.
Context(bs tx msg fence first:word 64).
Local Abbreviation L:=(Ye2 bs tx msg fence first).
Local Abbreviation Ready:=(Ygi5 bs tx msg fence first).
Definition YgiG(f:decl 64) (h t:S) (r:option(result 64)):Prop:=let body:=Yh f in let prefix:=before_mark Yb5 body in(exists ex,evaluate(prefix,h)=(Some(Exception(strlit "EvmErr")ex),t) /\~L t) \/ (exists pre,evaluate(prefix,h)=(None,pre) /\ (~Ready pre \/exists u target ev,caller_path Yb5 target u body h/\ Yx pre=Yx u/\Ready u/\Ygeg f h u t ev r)).
Lemma YgiH(start h t y:S)f r pl rows n bo arr log buf address lo: (f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->evaluate(Yh f,h)=(r,t) -> ((exists val,r=Some(panSem.Return val) /\Yj y=Yj t) \/ (exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\Yj z=Yj t/\ FLOOKUP(locals z)(strlit "err")=Some ex/\evaluate(YwR,z)=(None,v) /\Yj y=Yj v)) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached(Yh f)h Ybl en ->YZ en) -> ~L t ->~L y ->YgiG f h t r.
Proof.
intros Kind M Run End Post Arena Lost Bad.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
destruct(YgeM h t f r bs(fun _=>True)Kind Flow Run(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Exec&Data&Path&At&Bind&Exit&_)].
{ left;exists ex;auto. }
right;exists pre;split;[exact Exec|].
destruct(classic(Ready pre))as[Ok|No];[right|now left].
pose proof(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Ygi6 bs tx msg fence first pre u Data(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B))Ok)as New.
destruct New as(Old&ev&rec&Fr&Gap&Stack).
exists u,target,ev;refine(conj Path(conj Data(conj(conj Old(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap Stack)))))_))).
assert(No:~YwW ev rec u last).
{ intro W;apply Bad.
destruct End as[(v&_&Eq)|(ex&z&v&_&Z&Err&Catch&Fin)].
- exact(Yghi start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post(proj1(proj1 Stack))(proj1(proj2(proj1 Stack))) (YxD ev rec u last y W(YLd ev rec last y(eq_trans Eq Exit)(proj1(proj1 W))))Old).
- exact(YgiF start y bs pl rows n bo arr tx log buf address msg fence first lo Post u last z v ev rec ex(YI _ _ _ _ Bind Mu)Stack W(eq_trans Z Exit)Err Catch Fin Old). }
enough(Ygeg f h u last ev r)as(en&mid&val&Eq&Reach&A&G&Gen&E&Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj(eq_trans Exit E)Addr)))))). }
destruct Kind as[->| ->].
- destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Bind.
exact(Ygej _ h u last ev rec M Fr Gap Stack No YCR YvO r(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(Ygej _ h u last ev rec M Fr Gap Stack No YAc cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.
End Gap.
Definition YgiI bs tx msg fence first op h t r:=YgiD bs tx msg fence first op h t r/\ ((op=241 \/op=242) ->YgiG bs tx msg fence first(Yax op)h t r).
Lemma YgiJ(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached YR s Ybl en ->YZ en) -> ~Ye2 bs tx msg fence first y ->Yy8 s y(YgiD bs tx msg fence first) ->Yy8 s y(YgiI bs tx msg fence first).
Proof.
intros M Post Arena Bad(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run&Gap&End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Gap _)End))))))))).
intro Op.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as At.
refine(YgiH bs tx msg fence first start h t y(Yax(w2n b))r pl rows n bo arr log buf address lo _(path_mapped _ _ _ _ M At)Run End Post(fun en R=>Arena en(reached_trans _ _ _ _ _ _ At R)) (proj2(proj2 Gap))Bad).
destruct Op as[->| ->];[now left|now right].
Qed.
End Qbg5.
Module Qbg6.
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
Import Qbdl QbdX QgL QJL Q19 QJm Qbdj Qbg4 QdA QFl Qbdk QbdT Qbdi QZ QT QcQ Qa2 QbW QiS Qcl Qc5 Qaa QbK Qao Qje Qbj QbN QaG QaP Quh Quc QQ Qbz Qjv QgM Qxz Qp2 Qac QhM QJ Qab Qaj Qpz Qju Qk6 QN Qdf Qa3 QwY Qk4 QJ3 Qae Qbs Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgiK(en:S)msg:=exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,Ybu en bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ Yl en msg 16=panSem.Word sender/\Yl en msg 32=panSem.Word recipient/\ Yct bs tx anchor fence first en sender/\Yct bs tx anchor fence first en recipient.
Lemma YgiL(s en site:S)msg hp:table_heap_frame s en hp hp ->FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") -> (forall off,off<=168 ->Yl en msg off=Yl site msg off) ->transfer_arguments s site msg -> ~YgiK en msg ->~YBk s.
Proof.
intros Frame J Cells Args Miss(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient& (R&Ix&Fld&Links) &Log&From&To&A&B).
apply Miss;exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact(Ysm s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|].
destruct(Args sender recipient From To)as(Send&Recv).
assert(Lift:forall key,Yct bs tx anchor fence first s key ->Yct bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yci s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxh s en bs tx anchor fence first hp hp Frame X Y)). }
rewrite J,Cells,Cells by lia;exact(conj Log(conj Send(conj Recv(conj(Lift sender A) (Lift recipient B))))).
Qed.
Definition YzG(entry:S) (child cr msg:word 64):Prop:=YgiK entry msg/\Yeq(w2n cr)(globals entry) /\ Yhw entry child(cr+n2w 103)%w.
Definition YgiM(s t:S)ev rec tail root stack:Prop:=exists entry final child cr msg out,reached Ybl s(Yh guestFn_frame_start)entry/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final/\ YF entry child/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ w2n child+280<=w2n msg/\w2n msg+176<=w2n rec/\ Yl entry child 112=panSem.Word msg/\YzG entry child cr msg/\ transfer_arguments s entry msg/\ Yl entry msg 152=Yl s ev 168/\Yl entry msg 160=Yl s ev 176/\ memory entry cr=panSem.Word ev/\Yl entry cr 8=panSem.Word rec/\ Yl entry cr 16=panSem.Word(n2w 1) /\ YaH entry child cr((ev,rec)::tail) /\ nested_frames root(cr::stack)((child,cr)::(ev,rec)::tail) /\ YBT s entry ev rec/\ (YgcX s ev ->holds(suspended_output ev cr)(memory entry)) /\ (forall key,List.In key Yzf ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\ (forall a,w2n a<scratchStart ->memory entry a=memory s a).
Theorem YgiN(s t:S)ev rec tail root stack:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YpB s ev rec ->Ygc1 false s t ev rec ->YBk s ->YgiM s t ev rec tail root stack.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(Ygcb Ybl s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaI en hp fp msg)by(unfold YaI;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJ6;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHC en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq6 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7T en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YH2 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVO en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygcc Ybl s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5A en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVs en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom(Ybt en msg 40)(Ybt en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXc en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i&I& ->);rewrite Yo in H by lia;lia. }
pose proof(Ygcd en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:YzG entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(YgiL s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yn;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbN _ _(YbK _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfRZ en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Yuy opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yo in Later by lia;lia. }
destruct(YbVY en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
assert(Offs:forall j,j=0 \/j=8 \/j=16 ->Yl entry cr j=Yl opened cr j).
{ intros j J;rewrite(Marks j J);unfold Yl;now rewrite(f_equal memory AF:memory ready=memory opened). }
assert(Par:memory entry cr=panSem.Word ev).
{ pose proof(Offs 0(or_introl eq_refl))as Z;unfold Yl in Z;rewrite !(proj1 WORD_ADD_0)in Z;exact(eq_trans Z Parent). }
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Cut _))))))))).
split;[lia|];split;[exact Ptr|];split;[exact Q|];split.
- intros a b A B;rewrite !Fields by lia;exact(Args a b A B).
- rewrite(Fields 152 ltac:(lia)),(Fields 160 ltac:(lia)),(Offs 8 ltac:(auto)),(Offs 16 ltac:(auto)).
assert(Guard:YBT s entry ev rec).
{ refine(YgcU s site entry ev rec Up _).
apply(Ygbu site entry ev rec rec Fr0 Gap0(N.le_refl _) (YUl _ _ _ _ Up Between)).
intros a H _;apply HighCell;lia. }
refine(conj Addr(conj Stor(conj Par(conj OldRec(conj Tag _))))).
split.
+refine(conj Ev'(conj Cur' _)).
refine(spill_child _ _ _ ev rec(n2w 1)_ _ _ _(Y9k s entry ev rec tail root stack Chain Nest Guard)).
*discriminate.
*refine(conj Par(conj _(conj _(Ybt entry cr 40)))).
-- rewrite Offs by auto;exact OldRec.
-- rewrite Offs by auto;exact Tag.
+split;[apply allocated_child;assumption||lia|].
split;[exact Guard|].
split.
*refine(YgcY s site ready entry ev cr sp Fr0 ltac:(lia)Zero Mark Keys Len Slots Saved OffArg Sz _).
intros a H;apply HighCell;lia.
*exact(conj Registered OlderEntry).
Qed.
Lemma YgiO(pre en mid:S)ev rec tail root stack:mapped en ->YZ en ->Yx en=Yx pre ->YH ev ->w2n rec+104<=w2n ev ->YaB pre ev rec ->YaH pre ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YpB pre ev rec ->YBk en ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->YgiM en mid ev rec tail root stack.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(YeA pre en ev rec Data Stack)as St.
assert(L:YpB en ev rec).
{ unfold YpB,Yl;rewrite(f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:YaH en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhF pre en ev rec _(f_equal fst Data) (proj2(proj2 Chain))))). }
exact(YgiN en mid ev rec tail root stack C Nest M Arena Fr Sep St L(Ygc2 false en mid ev rec(proj1 M)Arena Fr Sep St L Logic.I Gen)Rows).
Qed.
End Qbg6.
Module Qbg7.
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
Import Qbdm QH1 QzY Q19 Qbem Qbg6 QdA Qbdi QZ QT Qag QcQ Qcf Qd5 QcF Qub Qhw QiS Qaa Qao QaG Qah QaP QbBq QbJ QaU QQ QbM Ql2 QYK Qac Qai QfZ QbBj Qjz QdC Qzv Qaf QJ QaV Qab Qaj QY QN Qdf QG QbFq QjX Qk2 Qio Qk4 Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Y2n input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->lower<=clock(snd(evaluate(Yh guestFn_frame_start,entry))) ->YF entry child ->YH child ->Yl entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->YzG entry child cr msg ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->forall a,w2n cr<=w2n a ->YxF en a.
Proof.
intros D start U P At Time Ev Fr Ptr Lo(Rows&Order&_)R F a High.
destruct(evaluate(prologue,en))as[r last]eqn:Body.
pose proof(YaP _ _ _ _ R)as End;rewrite Body in End;cbn[snd]in End.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(Cut:lower<=clock last)by lia.
assert(Ev1:YF en child)by(change(YF(Yj en)child);now rewrite F).
assert(Ptr1:Yl en child 112=Word msg)by(change(Yl(Yj en)child 112=panSem.Word msg);now rewrite F).
assert(Ord:Yeq(w2n a)(globals en)).
{ rewrite(f_equal globals F:globals en=globals entry).
destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct Rows as(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&Tables&Journal&From&To&A&B).
pose proof(Yef entry en _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)F) (f_equal memaddrs F)(f_equal be F)Tables)as Live.
assert(Lift:forall key,Yct bs tx anchor fence first entry key ->Yct bs tx anchor fence first en key).
{ intro key;apply YgL;intros X;apply YhO;exact F. }
rewrite<-(f_equal globals F:globals en=globals entry)in Journal.
unfold Yl in From,To;rewrite<-(f_equal memory F:memory en=memory entry)in From,To.
assert(Above:scratchStart<=w2n a)by lia.
intros p caller args body ls rt Seen Call Enter outcome t Eval Flow.
destruct(YghG input ctxt s0 k lower en r last child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient D U P Pro Body Cut Ev1 Fr Ptr1 Live Journal From To(Lift sender A) (Lift recipient B)p caller args body ls rt Seen Call Enter outcome t Eval Flow)as(_&_&Keep).
refine(Keep a Above _).
intros w y rv Hit Exit.
pose proof(YbD _ _ _ _ _ _ _ _ _ Seen Call Enter)as Move.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _(YJ _ _ C0 _ _ Pro)_ _ Seen)as Cx.
assert(E:body=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body caller _ _ _ _ _ Cx Enter);reflexivity).
rewrite E in Move.
pose proof(reached_trans _ _ _ _ _ _ Move Hit)as Read.
exact(Yftw input ctxt s0 k en w y rv a lower D U P(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Read Body Exit))Pro Read Above Ord Exit).
Qed.
Lemma YgiP input ctxt s0 k lower(s t:S)child cr msg out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl s child 112=panSem.Word msg ->YzG s child cr msg ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ (forall a,YOH child cr a ->memory t a=memory s a) /\ (forall i,i=72 \/i=80 ->Yl t cr i=Yl s cr i) /\ Yl t child 112=Yl s child 112.
Proof.
intros D U P Time R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(YeV input ctxt s0 k _ _ s(strlit "evm_empty")D R(or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Protect:forall a,w2n cr<=w2n a ->(w2n a<=w2n cr+103 \/w2n child<=w2n a) ->YfGA child a ->forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->memory z a=memory en a).
{ intros a Low Band Obs en z r Rp Frame Body Flow.
pose proof(Ya8 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=reached_trans _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yi)by exact(YJ _ _(proj1 M)_ _ Rp).
assert(Even:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yo by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z r child(cr+n2w 103)%w a lower D Site Even Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)Body Flow ltac:(lia)_ _).
- change(Yhw(Yj en)child(cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(Y2n input ctxt s0 k lower s en cr child msg D U P R ltac:(rewrite Run;exact Time)Ev Fr Ptr Lo Q Rp Frame w ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YJ _ _ Ce _ _ AtY).
assert(Target:b=YhR)by(rewrite(Qcf.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YfGQ input ctxt s0 k site y args ls rt child a o v D(QY.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y33 a Above)Eval Good). }
assert(Watch:forall a,YOH child cr a ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
assert(B:w2n cr<=w2n a/\ (w2n a<=w2n cr+103 \/w2n child<=w2n a)).
{ destruct(proj1 A)as[(i&I& ->)|Hi];[rewrite Yo by lia|];lia. }
refine(Y2R s t child cr a out M Em Ev Cur Fr Gap _(Protect a(proj1 B)(proj2 B)(or_introl(or_introl(Ydz6 child cr a Gap(proj1 A)))))Run).
split;[|exact(proj2 A)];intros i I.
apply YUR;[exact(Ydz6 child cr a Gap(proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(Yfa0 s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(Y2R s t child cr(cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply(f_equal(@w2n 64))in Eq;cbn in I;rewrite !Yo in Eq by lia;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by lia;lia.
+apply Protect;[rewrite Yo by lia;lia|rewrite Yo by lia;lia|].
left;left;left;rewrite Yo by lia;lia.
- refine(proj2(Y2R s t child cr(child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by lia;lia.
+apply Protect;[rewrite Yo by lia;lia|rewrite Yo by lia;lia|].
right;exists 112;auto. }
refine(proj1(Watch(cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by lia;lia.
Qed.
Theorem YgiQ input ctxt s0 k lower(s t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->reached QG.entry_call(set_clock k s0)Ybl s ->YH ev ->w2n rec+104<=w2n ev ->YpB s ev rec ->YgiM s t ev rec tail root stack ->Ygck s t ev rec tail.
Proof.
intros D U P Time Gen R Fr0 Sep Log(entry&final&child&cr&msg&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&Above&Size&Ptr&Q&Args&_&_&_&_&Tag&Chain&Nest&Up&Output&_).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Gen Run)as Tf.
destruct(YgiP input ctxt s0 k lower entry final child cr msg out D U P ltac:(lia) (reached_trans _ _ _ _ _ _ R At)Ev Cur Fr Lo Gap Ptr Q Run)as(E&C&Keep&Extra&Msg).
pose proof(f_equal fst End:memory t=memory final)as Mem.
pose proof(f_equal snd End:globals t=globals final)as G.
assert(Same:forall a,YOH child cr a ->memory t a=memory entry a)by(intros a A;rewrite Mem;exact(Keep a A)).
assert(High:forall a,w2n child+280<=w2n a ->memory t a=memory entry a).
{ intros a H;apply Same;split;[now right|].
intro Eq;subst a;rewrite Yo in H by(pose proof(w2n_lt child);lia);lia. }
exists child,cr,msg.
split.
- split;[now rewrite G|split;[now rewrite G|]].
exact(Yqs entry t child cr _ _(proj2(proj2 Chain)) (proj1(YqG _ _ _ _ _ Nest))Same).
- split.
+refine(eq_trans(Same(cr+n2w 16)%w _)Tag).
split;[left;exists 16;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt child);lia);lia.
+split.
*refine(YgcU s entry t ev rec Up _).
apply(Ygbu entry t ev rec rec Fr0 Sep(N.le_refl _) (YUl _ _ _ _ Up Log)).
intros a H _;apply High;lia.
*split;[unfold Yl;rewrite Mem;exact(eq_trans Msg Ptr)|].
split.
2:{ refine(conj Above(conj Size _));intro Fits.
refine(holds_local _ _ _ _(Output Fits)).
intros a[(i&I& ->)|(i&I& ->)].
- apply High;pose proof(w2n_lt ev);destruct Fr0 as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- destruct I as[<-|I].
+apply Same;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt child);lia);lia.
+rewrite Mem;apply Extra;cbn in I;lia. }
intros a b A B;unfold Yl;rewrite !High by(rewrite Yo by(pose proof(w2n_lt rec);lia);lia).
exact(Args a b A B).
Qed.
End Qbg7.
Module Qbg8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVy QuQ Q3q Qbdt Q7H QbcB Qbdu QPb Qbfw QdA QbcX Qbc2 Qbc3 QKN QSu QDp Q4l Qas QyV QZ QT QU QkX Qan Qao QaG Qfo Qah QaE Qml QQ Qa9 QYK Qac Qai Qaq QJ Qab QY QN QG Qak Qar.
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
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgiR op(h x:S)ev site args p ls rt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeI op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yghl h x ev bs tx msg fence first ->exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Yct bs tx msg fence first x addr.
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_) (pm&addr&Ptr&Safe&Old&Now&Key).
pose proof(binding_spine_path sender_site YgRq sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YgXp h x ev op site Op M Fr Ev Path)as(pm' &to&Ptr' &Msg&To&Mode).
rewrite Ptr in Ptr';injection Ptr' as<-.
assert(Args:binding_args sender_site(YeI op)=Some args).
{ rewrite(YgXv _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_& <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YVv]=Some args)in Args;injection Args as<-.
cbn[extra.OPT_MMAP]in Av;unfold YVv in Av;cbn[eval]in Av;rewrite(Ybg _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold Yl in Now;rewrite Now in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
Theorem YgiS input ctxt s0 k sys lower kb(h:S)op ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh(Yax op))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> (op=241 \/op=242) ->mapped h ->YF h ev ->Yj h=Yj s ->YZ s ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->YkN bs pl rows n bo arr tx log buf msg fence first s ->YcC bs tx msg fence first s ev ->Ygcy s bs pl rows n bo arr tx log buf address msg fence first lo h(Yax op)ev ->Ygd0 s bs pl rows n bo arr tx log buf address msg fence first lo h(Yax op)ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc(rec&a&site&f&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Bad&Site&Lost).
destruct Names as[->| ->].
- exfalso.
destruct(YgiR op h x ev site args p ls rt Op Mh Fr Ev At(Site eq_refl)Here Enter(Y1V s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr& [K|(Al&_&owns&R&Own)]).
{ exact(Bad eq_refl(ex_intro _ target(conj Addr K))). }
apply Lost.
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
exact(proj1(proj2(YgZM input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al(ex_intro _ owns(conj(YhO x en bs tx msg fence first owns eq_refl R)Own))Le Run))).
- exists rec,a,site,args,x,p,ls,rt,val,z;repeat first[assumption|split].
exact(YYl op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter).
Qed.
End Loss.
End Qbg8.
Module Qbg9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVy QCi Qbcw Qbd1 QFG Q7H QbcB QPb Qbfw Qbg8 QdA QFa QbcX QKN QSu QDp Qas QyV QZ QT QU QkX Qan Qaa Qao Qbo QaG Qfo Qah QaE Qgo Qfs Qml QQ Qa9 QYK Qac Qai Qaq QJ Qab QY QN QG Qak Qar Qad.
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
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YgiT input ctxt s0 k sys h op ev rec a lower kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> (op=241 \/op=242) ->mapped h ->YF h ev ->Yj h=Yj s ->YZ s ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->YkN bs pl rows n bo arr tx log buf msg fence first s ->YcC bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb5(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) -> (f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z/\record_words x z rec/\Yl z ev 32=Yl x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- destruct(YgiR bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(Y1V s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al&_&owns&R&Own)].
2:{ destruct(YgZM input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al(ex_intro _ owns(conj(YhO x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_&New&High).
split;[exact New|].
destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:Yem en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgRx input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(YgaL input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YYl op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
split.
+exact(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(YgaN input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qbg9.
Module QbgA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QuQ Qbbr Qbe6 QbeD QbWk QbeC Q7H QbcB QS9 QbdB QPb QYM Qbd3 QXm Qbg9 QdA QFa QVX QI2 QbeB QKN QbYd QbYe QSu QN5 QDp Qcx Qas QyV Qkp QZ QT QkX Q0w QDd QbW Qan Qaa Qao Qb9 Qbj Qbo QaG Qfo QbE Qah QaE QaU Qbn Qqh QdH Qml QQ Qjy Qa9 QfO Qac Qbe5 Qai Qaq QJ QbD Qab Qaj QY QN QG QCI Qak QbS4 Qar Qa6.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkN bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgiU input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(before_mark Yb5(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->YgRu s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcC bs tx msg fence first s ev ->(Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec) /\Ygdk op h ev/\ (forall z,evaluate(before_mark Yr2(Yh f0),h)=(None,z) ->YF z ev/\Yl z ev 32=Yl h ev 32).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Run Flow Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(Ygav s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>Ygaw input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Fr Gap)as Lookup.
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(YgiT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypj x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSg x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yys _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzU x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(High32:scratchStart<=w2n(ev+n2w 32)%w).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo.
pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Step:forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->sender_site site=true) ->forall x p ls rt v z,reached(before_mark Yb5(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yah v ->Live ev rec a z/\record_words x z rec/\(f<>strlit "extend_memory" ->Yl z ev 32=Yl x ev 32)).
{ intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ split;[|tauto];exact(Y6t start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YY2 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6f _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGN start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
enough(Live ev rec a z/\record_words x z rec/\Yl z ev 32=Yl x ev 32)as(J0&J1&J2)by exact(conj J0(conj J1(fun _=>J2))).
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ym0 in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeY f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb5(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\Yl z' ev 32=Yl y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YGb bs tx(set_locals ls'(dec_clock y)))as Key.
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
+assert(Key:YGt(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgRg op h x site args Op Mh Visit Here _).
destruct(wmark(Yhu op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y80 x ev ls Fr(proj2(proj2 I0))).
exact(YgRf op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6K s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgRc x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|exact(conj(YTl x z ev rec(proj1(proj2 Wa))Gap High)(High _ High32))].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yq4 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb5(Yh f0))h Yjt en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y4m en z val(fun y=>Live ev rec a y/\record_words x y rec/\Yl y ev 32=Yl x ev 32)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Len);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split;[intros i I|];unfold Yl;rewrite(f_equal fst E:memory y=memory u);[exact(Ru i I)|exact Len].
*intros u y Fresh(Lu&Ru&Len);split.
-- exact(YgYP s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
split;[|exact(eq_trans(Hi _ High32)Len)];exact(Yrd x u y rec Ru(YTl u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjt en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly Kp).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz Kp). }
assert(Writers:forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->sender_site site=true) ->YcR(before_mark Yb5(Yh f0))h Inv site f args).
{ intros site f args Name Here Sender x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(Step site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good)as(Lz&W&_).
exact(conj Lz(Yrd s x z rec Rx W)). }
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yys _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC6 s h H));split;auto|].
exact(YPZ s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split.
- exact(YgXt s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h pre f0 r Kind Mh Writers InitH Run Flow).
- split.
2:{ intros z Exec.
assert(Cut:before_mark Yr2(before_mark Yb5(Yh f0))=before_mark Yr2(Yh f0))by(apply Ygdm;destruct Kind as[->| ->];vm_compute;reflexivity).
rewrite<-Cut in Exec.
assert(Init32:Yl h ev 32=Yl s ev 32)by(unfold Yl;now rewrite(f_equal memory H:memory h=memory s)).
rewrite Init32.
unshelve epose proof(Ygdn s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h z f0 None Kind Mh _(conj(proj1 InitH)Init32)Exec Logic.I)as(Iz&Len).
- intros site f args Name Here x p ls rt v y At(I0&Lx)Enter Body Good.
assert(N:f<>strlit "extend_memory" /\f<>strlit "get_account" /\ (YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")).
{ destruct Name as[Name| ->];[apply Ym0 in Name;cbn in Name;destruct Name as[<-|[<-|[<-|[]]]]|]; (split;[discriminate|split;[discriminate|first[left;reflexivity|right;right;reflexivity]]]). }
destruct N as(Ne&Ng&F).
destruct(Step site f args F Here ltac:(tauto)x p ls rt v y At I0 Enter Body Good)as(Ly&_&L).
exact(conj Ly(eq_trans(L Ne)Lx)).
- exact(conj(proj1(proj1(proj1(proj2(proj1(proj1 Iz))))))Len). }
intros site x args p ls rt val z Path Mark Here Enter Body.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YfM _ _ _ _ _ Path)as(y&Exec&Eq).
destruct(YgdM s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h y f0 None sender_site Kind Mh(or_introl eq_refl)Writers InitH Exec Logic.I)as(Iy&_).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x Fr Gap Cls Before After(eq_sym Eq) (eq_trans(proj2 Mx)(eq_sym(proj2(YI _ _ _ _ Exec Mh)))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Iy)as Ix.
exact(proj2(proj2(Accounts Cls Cell site _ args x p ls rt val z(or_introl eq_refl)Here At Ix Enter Body(fun _=>Mark)))).
Qed.
End Loss.
End QbgA.
Module QbgB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qlz Qbdl QbeL Qqq Qpo Q19 Qbdv QmI Qbdt QbeF Q7H QbcB QPb Qbds Qbfw Qbfu QbgA Qbg8 Qbfy QbYl Q8s QbeB QDp QbWT Qbdi Qro QcI Qas QyV QZ QT QbW Qan QaF FrameIterationWork Qao QbN Qbo QaG Qfo QbE Qah Qzy QaE Qos Qbn Qml QaM QQ Qbz Qac Qai QJ Qab QY QN Qdf QG Qay Qae QdJ Qar.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgiV(s:S):Prop:=forall d op h pre r,reached YR s Yz d ->Yj d=Yj s -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj s ->evaluate(before_mark Yb5(Yh(Yax op)),h)=(r,pre) ->YaZ r ->exists ev rec,YH ev/\w2n rec+104<=w2n ev/\ YaB s ev rec/\YaB pre ev rec/\ Yl pre ev 112=Yl s ev 112/\Yfm s pre bs tx msg fence first/\ YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\ Ye2 bs tx msg fence first pre/\ (Yghl h pre ev bs tx msg fence first/\Ybu pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\YpB pre ev rec/\ (exists tail root stack,YaH pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ (exists hp,Yn pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\YkN bs pl rows n bo arr tx log buf msg fence first pre)) /\ (forall target u t rv,caller_path Yb5 target u(Yh(Yax op))h ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->Ygds u ev) /\ (forall t,Yghr pre t bs tx msg fence first ->Ye2 bs tx msg fence first t).
Lemma YgiW input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->Ye2 bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first -> (forall h,Yj h=Yj x ->Yer h) ->YgiV(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs Range d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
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
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPQ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qml.YkA(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):YkN bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YEa(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygd2(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgiS(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(Ygcz(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygcx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgYR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRw(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct(YgiU(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as(((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep) &Sender&Watch).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(YgcT(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXu(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(Yghf(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4z _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws&item&L&_&_&_&_&_&_&Rows).
destruct(Y6C pre bs pl rows n bo arr tx log buf address msg fence first lo L(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exact(Y1V(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres). }
split;[exact(YUl _ _ _ _ Up(YQG _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
- exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y9k(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia. }
split.
{ intros target u t rv Path Run.
refine(Yge9 op h t u ev rv target Op Mh Fr Eh _ _(Range h H)Run Watch Path _).
- change(Yae(Yj h)ev);rewrite H;exact Buf.
- change(YZ(Yj h));rewrite H;exact Arena.
- intros next;exact(Ygdl op h next u ev rec target Op(proj1 Mh)Fr Gap Sender). }
intro t.
exact(Yghs(dec_clock x)pre t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked)) (proj1(proj1(proj2 Xs))) (Ys3 x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev)) (proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End QbgB.
Module QbgC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbdm Qbc0 Q19 Qbdj Q3q QbeF Qbg3 Qbfw Qbg4 Qbfu Qbg5 Qbg7 Qbg6 QbgB Qbg1 Qbfy Qas QyV QZ QT FrameIterationWork QbN Qbo QaG Qfo QaM QQ Qbd Qac Qai QJ QaV Qab Qaj QY QN QG Qk4 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YgiX bs tx msg fence first y op(h t:S)r:Prop:=let body:=Yh(Yax op)in YgiD bs tx msg fence first op h t r/\ ((op=241 \/op=242) ->exists pre u target ev en mid value,evaluate(before_mark Yb5 body,h)=(None,pre) /\ caller_path Yb5 target u body h/\Yx pre=Yx u/\ Ygi5 bs tx msg fence first u/\r=Some(panSem.Return value) /\ reached body h Ybl en/\YF en ev/\Yx en=Yx u/\ evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yj t=Yj mid/\Yj y=Yj mid/\ YFC u en/\(Ygds u ev ->YgcX en ev) /\YBk en/\ (exists rec tail root stack,YaH pre ev rec tail/\ YgiM en mid ev rec tail root stack/\Ygck en mid ev rec tail) /\ ~Yghr pre mid bs tx msg fence first).
Lemma YgiY input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YR s ->lower<=clock(snd(evaluate(YR,s))) -> (forall en,reached YR s Ybl en ->YZ en) ->mapped s ->YgiV bs pl rows n bo arr tx log buf address msg fence first lo s ->Yy8 s y(YgiI bs tx msg fence first) ->Yy8 s y(YgiX bs tx msg fence first y).
Proof.
intros D start U P Iter Time Arenas M Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Rest&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Rest _)End))))))))).
intro Op.
destruct(Gap Op)as[(ex&Early&Bad)|(pre&Exec&Cases)].
{ destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Early eq_refl)as(ev&rec&_&_&_&_&_&_&_&Now&_);exact(False_rect _(Bad Now)). }
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)as(ev&rec&Fr&Sep&Old&Stack&_&_&_&Now& (Input&T&J&_) &Log& (tail&root&stack&Chain&Nest&_) &_&Recover).
destruct Cases as[NotReady|(u&target&e&Origin&Data&Ready&en&mid&value&Ret&Reach&Act&Eq&Gen&Out&Addresses&Output)].
{ exfalso;apply NotReady;split;[exact Now|exists ev,rec;auto]. }
assert(Y:Yj y=Yj mid).
{ destruct End as[(v&_&F)|(ex&z&v&Err&_)];[exact(eq_trans F Out)|congruence]. }
exists pre,u,target,e,en,mid,value.
refine(conj Exec(conj Origin(conj Data(conj Ready(conj Ret(conj Reach(conj Act(conj Eq(conj Gen(conj Out(conj Y(conj Addresses(conj Output _))))))))))))).
assert(Rows:YBk en).
{ refine(Y5E _ _ _ _ _ _ Exec Reach Data(eq_trans Eq(eq_sym Data))Addresses _).
refine(Y0k h pre u ev(Yax(w2n b))target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))Fr _ Origin T J Input).
+destruct Op as[->| ->];[now left|now right].
+change(YF(Yj h)ev);rewrite E;exact(proj1(proj1 Old)). }
split;[exact Rows|split].
- assert(Same:Yx en=Yx pre)by exact(eq_trans Eq(eq_sym Data)).
assert(A:YF en ev).
{ unfold YF;rewrite(f_equal snd Same:globals en=globals pre);exact(proj1(proj1 Stack)). }
unfold YF in Act,A;rewrite A in Act;injection Act as<-.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Reach))as R.
pose proof(YgiO pre en mid ev rec tail root stack(path_mapped _ _ _ _ M R) (Arenas en R)Same Fr Sep Stack Chain Nest Log Rows Gen)as Opened.
exists rec,tail,root,stack;refine(conj Chain(conj Opened _)).
pose proof(YaP _ _ _ _ R)as Bound;rewrite Gen in Bound;cbn[snd]in Bound.
refine(YgiQ input ctxt s0 k lower en mid ev rec tail root stack D U P ltac:(lia)Gen(reached_trans _ _ _ _ _ _ Iter R)Fr Sep _ Opened).
unfold YpB,Yl;rewrite(f_equal fst Same:memory en=memory pre);exact Log.
- intro Sw;apply(proj2(proj2 Rest)).
exact(Yog bs tx msg fence first mid t Out(Recover mid Sw)).
Qed.
End QbgC.
Module QED.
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
Import QnC Qbdm QCT QzY QbOO QbWi QJL Qbdj Q3q QPb Qbfw Qbfy QdA QFa Qb3 QbdT Qez QyV QZ QT Qag QU Qaa Qao QbN QaG Quh Qa7 QaM QQ QJ Qaj Qpz Qnl QN Qdf Qk4 Qae Qbs Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y0l(pre en:S)bs tx msg fence first:Prop:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\ Yct bs tx msg fence first pre sender/\Yct bs tx msg fence first pre recipient.
Lemma YUu(h pre u en:S)ev f tgt bs tx anchor fence first: (f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->YH ev ->YF h ev ->caller_path Yb5 tgt u(Yh f)h ->Yx pre=Yx u ->YFC u en ->Yghl h pre ev bs tx anchor fence first ->Y0l pre en bs tx anchor fence first.
Proof.
intros Kind M Fr Ev Path Data(sender&recipient&From&Dest&LocalTo&Case) (pm&addr&Ptr&Safe&Old&New&Key).
assert(A:Yfye h u ev).
{ destruct Kind as[->| ->].
- exact(Yfyf h u ev 241 tgt(or_introl eq_refl)M Fr Ev Path).
- exact(Yfyf h u ev 242 tgt(or_intror eq_refl)M Fr Ev Path). }
destruct A as(p&to&P&Msg&To&Cases).
rewrite Ptr in P;injection P as<-.
assert(R:Yct bs tx anchor fence first pre recipient).
{ unfold Ya in LocalTo,To;rewrite To in LocalTo;injection LocalTo as<-.
destruct Cases as[->|Field];[left;exact(YgM1 ev bs Fr)|].
specialize(Field Safe);rewrite Old in Field;now injection Field as<-. }
exists sender,recipient;refine(conj From(conj Dest(conj _ R))).
destruct Case as[->|Field];[exact R|].
specialize(Field pm Msg);unfold Yl in New,Field;rewrite(f_equal fst Data:memory pre=memory u),Field in New.
now injection New as<-.
Qed.
Lemma YgiZ(pre en entry:S)cm bs pl rows n bo arr tx log builder msg fence first:mapped en ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybl en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yzf ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->Y0l pre en bs tx msg fence first ->Ybu pre bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->Yn9 pre entry bs tx msg fence first/\ Ybu entry bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\ exists sender recipient,Yl entry cm 16=panSem.Word sender/\Yl entry cm 32=panSem.Word recipient/\ Yct bs tx msg fence first entry sender/\Yct bs tx msg fence first entry recipient.
Proof.
intros M E D B Reach Keys Low Args(sender&recipient&From&To&A&C) (R&Ix&Fld&Links)J.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_&_&_&Size&High&_).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yzf ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I;rewrite(Keys _ I);now rewrite(f_equal snd E:globals en=globals pre). }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a).
{ intros a H;rewrite(Low a ltac:(lia));now rewrite(f_equal fst E:memory en=memory pre). }
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold Yn;rewrite(K _(or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(Ysm pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(Yje pre entry _ _ _ _ _ _ Rt D B K L)|split].
+intros i I;apply L;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Tables as(_&_&_&Post);split;apply Post;cbn[Qa0.tx_rows List.In];tauto.
- split;[exact Tables|split].
+assert(Q:keeps_key(strlit "journal")Ydx Ybl=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 M)Q Reach)), (f_equal snd E:globals en=globals pre);exact J.
+destruct(Args sender recipient From To)as(Snd&Rec).
exists sender,recipient;refine(conj Snd(conj Rec _)).
assert(P:Ycb pre entry bs tx msg fence first).
{ intros owns Rt;exact(Yje pre entry _ _ _ _ _ _ Rt D B K L). }
exact(conj(YgL pre entry _ _ _ _ _ sender P A)(YgL pre entry _ _ _ _ _ recipient P C)).
Qed.
Lemma Ygia(pre en t:S)ev rec tail bs pl rows n bo arr tx log buf msg fence first:Yx pre=Yx en ->YaH pre ev rec tail ->YkN bs pl rows n bo arr tx log buf msg fence first pre ->Y0l pre en bs tx msg fence first ->Ygck en t ev rec tail ->YgcX en ev ->Yn9 pre t bs tx msg fence first ->Yghr pre t bs tx msg fence first.
Proof.
intros Data Chain Tables(sender&recipient&From&To&_&Key) (child&cr&cm&Now&Tag&Up&Slot&Args&Low&High&Out)Fits(Pres&Msg&Marks).
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj(Out Fits)(conj _ _)))))))).
- unfold YBT,YpH,record_words,Yl.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,recipient;refine(conj Slot(conj(proj2(Args sender recipient From To))(conj(YgL pre t bs tx msg fence first recipient Pres Key)(or_intror _)))).
rewrite Yo by(pose proof(w2n_lt rec);lia);lia.
- rewrite Tag;discriminate.
Qed.
End QED.
Module QbgD.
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
Import QCT QH1 QzY QJL Qbex QEk Qbeu Qbet QED Qbg7 Qbg6 Qb3 Qas QZ QT QiS Qaa Qao Qbj QaG Qah QbJ QaU QQ Qac Qai QdC Qaq QJ QaV Qab Qaj Qpz QY QN Qdf QG Qk4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyr pre bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygib input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl en ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybl en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yzf ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->Y0l pre en bs tx msg fence first ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YF entry child ->YH child ->Yl entry child 112=panSem.Word cm ->reached(Yh guestFn_frame_start)entry prologue p ->Yj p=Yj entry ->lower<=clock(snd(evaluate(prologue,p))) ->Ready p/\ forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Ready t.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YgiZ pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YQT pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
split;[exact Seed|].
destruct Seed as(Tp&R&K&Links).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
destruct(YghG input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgL entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (YgL entry p _ _ _ _ _ recipient(Ya4 entry p _ _ _ _ _ E)C)site s args body ls rt Reach Here Enter outcome t Run Good)as(Tt& (Rt&Kt&Lt) &_).
split;[exact Tt|split;[intros owns Init;exact(Rt owns(R owns Init))|]].
split;[intros i I;exact(eq_trans(Kt i I)(K i I))|exact Lt].
Qed.
Lemma Ygic input ctxt s0 k lower(en t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl en ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybl,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->Y0l pre en bs tx msg fence first ->YgiM en t ev rec tail root stack ->memaddrs t=memaddrs en ->be t=be en ->Ready t.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&_&_&_&_&_&_&_&_&_&Keys&Older)Dt Bt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
apply(Ygfa pre bs pl rows n bo arr tx log builder msg fence first final t End(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(YgfY pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygib input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yj p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(Ygfb pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move(Ygfe pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(Yhw(Yj p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y2n input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End Prologue.
End QbgD.
Module QbgE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qbc0 QPc Qpo QeQ Qep QmI Qbg3 Qbfu QbgC Qbg5 QbgD QED QbgB QbbM QDp QcI Qas QT Qan FrameIterationWork Qa4 Qbj QaG Qfo Qah Qcm QaE Qos Qbq QaR QQ QaH Qb6 Qbd Qac Qai Qgv QJ QaV Qab QY QN QG Qay Qk4 QdJ Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygid bs tx msg fence first op(h t:S) (_:option(result 64)):Prop:= (op=240 \/op=245) /\Ye2 bs tx msg fence first h/\~Ye2 bs tx msg fence first t.
Lemma Ygie input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YR s ->lower<=clock(snd(evaluate(YR,s))) ->YgiV bs pl rows n bo arr tx log buf address msg fence first lo s ->Yy8 s y(YgiX bs tx msg fence first y) ->Yy8 s y(Ygid bs tx msg fence first).
Proof.
intros D start U P Iter Time Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Rest&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj _(proj2 Rest))End))))))))).
destruct(proj1 Rest)as[Create|[Create|Op]];[now left|now right|exfalso].
destruct(Gap Op)as(pre&u&target&ev&en&mid&value&Exec&Origin&Data&Ready&Ret&Reach&Act&Eq&Gen&Out&Y&Addresses&Output&Rows&Switch&Bad).
destruct Switch as(rec&tail&root&stack&Chain&Entry&Active).
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)as(e&c&Fr&_&Old&Stack&_&_&_&_& (Input&Indexed&Journal&Low) &_& (l&a&j&_&_&hp&_&_&_&_&Tables) &Bound&_).
assert(Same:e=ev).
{ assert(A:YF pre e)by exact(proj1(proj1 Stack)).
unfold YF in A;rewrite(proj1 Chain)in A;now injection A. }
subst e;rewrite Ret in Run.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Reach))as R.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre).
{ rewrite Dp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Site Path)))as Mh.
now rewrite(proj2(path_mapped _ _ _ _ Mh Reach)),(proj2 Mh). }
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
assert(Keys:Y0l pre en bs tx msg fence first).
{ refine(YUu h pre u en ev(Yax(w2n b))target _ _ _ _ _ _(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Site Path)))Fr _ Origin Data Addresses Input).
- destruct Op as[->| ->];[now left|now right].
- change(YF(Yj h)ev);rewrite E;exact(proj1(proj1 Old)). }
pose proof(proj2(Ygic pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first input ctxt s0 k lower en mid ev rec tail root stack D U P(reached_trans _ _ _ _ _ _ Iter R) (eq_trans Eq(eq_sym Data))De Be(N.le_trans _ _ _ Time(YaP _ _ _ _ R))Low Indexed Journal Keys Entry Dt Bt))as Heap.
apply Bad.
exact(Ygia pre en mid ev rec tail bs pl rows n bo arr tx log buf msg fence first(eq_trans Data(eq_sym Eq))Chain Tables Keys Active(Output(Bound target u t value Origin Run))Heap).
Qed.
Theorem Ygif input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb(x y:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log -> (forall en,reached QG.entry_call start Yb8 en ->cut<=clock en ->YZ en) ->Yrc head cut -> (forall z,Qbq.driver_prefix head z ->cut<clock z ->Yb7 z tx/\ log_ready z bs tx msg fence first/\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb) ->let H:=fun z=>Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo z/\ YbZ start z/\Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)in Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->cut<=clock y ->clock y<clock x ->H x ->H y ->Ye2 bs tx msg fence first(dec_clock x) ->~Ye2 bs tx msg fence first y ->YV2(dec_clock x)y ->Yy8(dec_clock x)y(Ygid bs tx msg fence first).
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Earlier H Path On Run Low Less(Sep&Bank&J)Post Old Bad Launch.
destruct(Earlier x Path ltac:(lia))as(Fields&Logs&Layout).
pose proof(reached_trans _ _ _ _ _ _ Route(Ycl head x Path))as Loop.
destruct(Yfe x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(reached_trans _ _ _ _ _ _ Sys Iter)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mx.
pose proof(YgiW bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower x kb D U P Sys Iter Time Floor Key Before After(Arena x(reached_trans _ _ _ _ _ _ Sys Loop)ltac:(lia))Layout Sep Bank J Fields Old Logs(fun h Eq=>proj1(YrF x h(Credit x Path On ltac:(lia))Eq)))as Setup.
assert(Bound:lower<=clock(snd(evaluate(YR,dec_clock x))))by exact(N.le_trans _ _ _ Time(YaP _ _ _ _ Iter)).
assert(Arenas:forall en,reached YR(dec_clock x)Ybl en ->YZ en).
{ intros en R.
pose proof(reached_trans _ _ _ _ _ _ Iter R)as At.
refine(Ywc input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys At)_).
exact(N.le_trans _ _ _ Time(Yxf _ _ _ _ At)). }
refine(Ygie input ctxt s0 k lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D U P Root Bound Setup _).
refine(YgiY input ctxt s0 k lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D U P Root Bound Arenas Mx Setup _).
refine(YgiJ start _ _ bs pl rows n bo arr tx log buf address msg fence first lo Mx(proj1 Post)Arenas Bad _).
exact(YgiE input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb x y D Sys Route U P Time Floor Before After Key Arena Credit Earlier Path On Run Low Less(conj Sep(conj Bank J))Post Old Bad Launch).
Qed.
End QbgE.
Module QbgF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QW6 Qbc5 QB3 QXM Qbc8 Qbc4 Qbc7 Qbc0 Qbfz Qbfu QbgE QdA QRA QZ Q6Y QT QU Qky QVm Qb3b QaF Qaa FrameIterationWork QbK Qao QbT Qam QaG Qb9H Q49 QaM QQ QfO Qbd Qac QJ Qab Qaj QN QaeT Qak Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Definition Ygig bs tx msg fence first op(h t:S)r:Prop:=Ye2 bs tx msg fence first h/\~Ye2 bs tx msg fence first t/\ ((op=240/\creation_trace h t false r) \/ (op=245/\creation_trace h t true r)).
Lemma Ygih(s y:S)bs tx msg fence first:mapped s ->Yy8 s y(Ygid bs tx msg fence first) ->Yy8 s y(Ygig bs tx msg fence first).
Proof.
intros M(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Op&Good&Bad) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
refine(conj Good(conj Bad _)).
destruct Op as[Op|Op];rewrite Op in Run.
- left;exact(conj Op(YRt h t false r Mh Flow Run)).
- right;exact(conj Op(YRt h t true r Mh Flow Run)).
Qed.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Definition Ygii(s h t:S)second r:Prop:=exists pre u ls rt mid,evaluate(creation_prefix second,h)=(None,pre) /\Yx pre=Yx u/\ caller_path YjF(YDm second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt/\ reached(creation_body second)h YbU(set_locals ls(dec_clock u)) /\ Y3m u(set_locals ls(dec_clock u))mid t r/\ Yghy bs pl rows n bo arr tx log buf address msg fence first lo s h pre second.
Definition Ygij(s:S)op(h t:S)r:Prop:=Ye2 bs tx msg fence first h/\~Ye2 bs tx msg fence first t/\ ((op=240/\Ygii s h t false r) \/ (op=245/\Ygii s h t true r)).
Lemma Ygik(s y:S):Yghz bs pl rows n bo arr tx log buf address msg fence first lo s ->Yy8 s y(Ygig bs tx msg fence first) ->Yy8 s y(Ygij s).
Proof.
intros Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
assert(Step:forall second,reached Yz(Ybj(YaX s)pc)(creation_body second)h ->creation_trace h t second r ->Ygii s h t second r).
{ intros second Hit[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Origin&Enter&Root&Outcome)].
- destruct(Setup _ second _ _ _ Site eq_refl Hit E Early eq_refl)as(ev&rec&_&_&_&_&_&_&_&Ok&_).
contradiction.
- exists pre,u,ls,rt,mid.
exact(conj Exec(conj Data(conj Origin(conj Enter(conj Root(conj Outcome(Setup _ second _ _ _ Site eq_refl Hit E Exec Logic.I))))))). }
destruct Cases as[(Op&Trace)|(Op&Trace)];rewrite Op in Path.
- left;exact(conj Op(Step false Path Trace)).
- right;exact(conj Op(Step true Path Trace)).
Qed.
End Loss.
Lemma Ygil(en x:S)ev bs tx msg fence first:code en=Yi ->YH ev ->YF en ev ->empty_word en ->YcC bs tx msg fence first en ev ->w2n msg+176<=scratchStart ->caller_path account_mark sender_site x YbU en ->YJP en x ev/\exists addr,Ya x(strlit "sender_address")addr/\(Yct bs tx msg fence first en addr/\exists pm,Yl en ev 112=panSem.Word pm/\Yl en pm 32=panSem.Word addr).
Proof.
intros C Fr Ev(w&Empty) (pm&addr&Ptr&Field&Key&Loc)Bound Path.
rewrite YgY9 in Path.
destruct(Qb3b.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
pose proof(YdI7 _ _ _ _ _ Guard)as ->.
destruct(YWJ _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&_&P1).
destruct(YWJ _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&Emp&P2).
destruct(Qb3b.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
unfold sender_read in P3.
destruct(YWJ _ _ _ _ _ _ _ _ P3 eq_refl)as(m&Read&P4).
destruct(YWJ _ _ _ _ _ _ _ _ P4 eq_refl)as(v&ReadAddr&Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
subst x.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_).
destruct(YgY7(set_var(strlit "empty")empty(set_var(strlit "call_data")cd en))y ev w C Ev Empty Clear)as(G&W).
change(globals y=globals en)in G.
change(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory y a=memory en a)in W.
split;[exact(conj G(conj D(conj B W)))|].
assert(Ey:YF y ev)by(unfold YF;rewrite G;exact Ev).
assert(P:Yl y ev 112=panSem.Word pm).
{ unfold Yl;rewrite W;[exact Ptr|].
intros i I Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia. }
assert(A:Yl y pm 32=panSem.Word addr).
{ unfold Yl;rewrite W;[exact Field|].
intros i I Eq;apply(f_equal(@w2n 64))in Eq.
destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;cbn in I.
rewrite(Yo ev i)in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Loc as[->|Top];[rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;change(scratchStart)with 2952790016 in Bound;lia)|];lia. }
pose proof(Qb9H.loaded_word y _ _ pm m(YdJ y _ _ 112 Ey)P Read)as ->.
set(z:=set_var(strlit "msg")(ValWord pm)y)in*.
assert(M:Ya z(strlit "msg")pm)by(unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Qb9H.loaded_word z _ _ addr v(Ybg z _ _(n2w 32)M)A ReadAddr)as ->.
exists addr;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Key(ex_intro _ pm(conj Ptr Field)))].
Qed.
Definition Ygim(en mid:S)ev bs tx msg fence first r:Prop:=exists x ls rt z val last addr,caller_path account_mark sender_site x YbU en/\reached YbU en sender_site x/\YJP en x ev/\ QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt/\ reached YbU en(Yh guestFn_get_account)(set_locals ls(dec_clock x)) /\ Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\(Yct bs tx msg fence first en addr/\exists pm,Yl en ev 112=panSem.Word pm/\Yl en pm 32=panSem.Word addr) /\ evaluate(Yh guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ reached YbU en after_sender(set_var(strlit "sender")val(set_locals(locals x)z)) /\ evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\ Yj mid=Yj last.
Lemma Ygin(en mid:S)ev msg bs tx fence first r:mapped en ->YH ev ->YF en ev ->empty_word en ->YcC bs tx msg fence first en ev ->w2n msg+176<=scratchStart -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YgY4 en mid r ->Ygim en mid ev bs tx msg fence first r.
Proof.
intros M Fr Ev Emp Target Bound Flow(x&y&Path&Site&Bind&Exit).
destruct(Ygil en x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target Bound Path)as(Clear&addr&A&Key).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
rewrite sender_binding in Bind.
enough(exists b ls rt z val last,QJ.entry_call x(strlit "get_account")sender_args b ls rt/\ evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ shape_of val=One/\shape_of val=rt/\ evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\ Yj y=Yj last)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
{ pose proof Entry as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exists x,ls,rt,z,val,last,addr.
refine(conj Path(conj Site(conj Clear(conj Entry(conj _(conj _(conj Key(conj Run(conj _(conj Tail(eq_trans Exit End))))))))))).
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ x _ _ _ Entry)).
- cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-;reflexivity|discriminate Look].
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Run Shape Ty)). }
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(QVm.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QVm.YfYA _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;assert(Free:YeY(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yj1(b,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ sender_args b ls rt(proj1 Mx)Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Ready:=(Yghy bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Ye2 bs tx msg fence first).
Definition Ygio(s h t:S)second r:Prop:=exists pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in evaluate(creation_prefix second,h)=(None,pre) /\Yj pre=Yj en/\ caller_path YjF(YDm second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt/\ reached(creation_body second)h YbU en/\Y3m u en mid t r/\ Ready s h pre second/\evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ev,YF pre ev ->Ygim en mid ev bs tx msg fence first o).
Lemma Ygip(s h t:S)second r:mapped h ->~Launch t ->Ygii bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->Ygio s h t second r.
Proof.
intros M Bad(pre&u&ls&rt&mid&Exec&_&Path&Entry&Site&Out&Setup).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAD _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yj pre=Yj en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_& (tail&root&stack&_&_&hp&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yog bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgY5 en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- exfalso;apply Bad;exact(Yog _ _ _ _ _ en t(eq_trans(Throw ex Fail)Back)Le).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(Ygin en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
Definition Ygiq(s:S)op(h t:S)r:Prop:=Launch h/\~Launch t/\ ((op=240/\Ygio s h t false r) \/ (op=245/\Ygio s h t true r)).
Lemma Ygir(s y:S):mapped s ->Yy8 s y(Ygij bs pl rows n bo arr tx log buf address msg fence first lo s) ->Yy8 s y(Ygiq s).
Proof.
intros M(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
destruct Cases as[(Op&Trace)|(Op&Trace)].
- left;exact(conj Op(Ygip s h t false r Mh Bad Trace)).
- right;exact(conj Op(Ygip s h t true r Mh Bad Trace)).
Qed.
End Loss.
End QbgF.
Module QbgG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeF Qjm Qb0 QT QU QxH Qan Qao Qah QQ QQf Qac Qai QJ QgT Qab QAs Qbk QnN Qajc QaK QN QbFS Qau QrE QG QaT QajT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Opaque guestAst Yi evaluate.
Theorem Ygis {scope:prog 64} input ctxt s0 k sys en mark after result target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en(YnI(Yh guestFn_get_account_optional))after ->Yam mark bs pl rows n bo arr tx log builder msg fence first ->Yfr mark tx 8 20 target ->mapped mark ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YH child ->Ybh mark child msg ->Yfs mark floor child a b ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YnI(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->exists next,Yfs result next child a b.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Fr Links Rows LA LB Floor U P Time Tail.
pose proof(Yg7c mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" 20 target(or_introl eq_refl)ltac:(vm_compute;discriminate)M R Phase Key Mark)as(Ra&Next).
destruct(YFH mark bs pl rows n bo arr tx log builder msg fence first child floor a b R Rows(proj1 Links)(proj2 Links))as(h&H&Al&Lim&Rm0).
set(row:=Build_record_table 8 20 24 32).
pose proof(YdBW mark after bs pl rows n bo arr tx log builder msg fence first h child a b row target "addr" M R H Fr Rm0(proj1 Links)(proj2 Links)(or_introl eq_refl)Key Mark)as RowA.
pose proof(YdcO mark after bs pl rows n bo arr tx log builder msg fence first row "addr" target child R(or_introl eq_refl)M Key Mark Fr Links)as LinkA.
pose proof(Ydbx mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")YxW)by(unfold YxW;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Sys)Active)After)as Ma.
destruct(Yzc _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- exists h;exact(Yi2 after result _ _ _ _ Hit RowA).
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yg7c m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" 20 target(or_introl eq_refl)ltac:(vm_compute;discriminate)M2 Rm(YoN after m tx 8 20 target Fm Next)K2 Write)as(Rz&_).
pose proof(Yox after m _ _(f_equal(@memory _ _)Fm)LinkA)as Lm.
destruct(YFH m bs pl rows n bo arr tx log builder msg fence first child h a b Rm(Yi2 after m _ _ _ _ Fm RowA) (proj1 Lm)(proj2 Lm))as(hm&Hm&Am&Fitm&Rm').
pose proof(YdBW m z bs pl rows n bo arr tx log builder msg fence first hm child a b row target "addr" M2 Rm Hm Fr Rm' (proj1 Lm)(proj2 Lm)(or_introl eq_refl)K2 Write)as RowZ.
pose proof(YdcO m z bs pl rows n bo arr tx log builder msg fence first row "addr" target child Rm(or_introl eq_refl)M2 K2 Write Fr Lm)as Lz.
pose proof(Ydbx m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yj m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
destruct(YfZ8 input ctxt s0 k sys en z last target v child hm a b sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Fr RowZ Lz LA LB Floor U P Time Read)as(next&RowsT).
exists next;exact(Yi2 last result _ _ _ _ Final RowsT).
Qed.
End QbgG.
Module QbgH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeF QaC Qbw QaD QbgG QbcI QbcK Q0n Qb0 QZ QT QU Qb2N Qaw Qan Qaa Qao Qah Qaje Qo5 QdH Qlb Qyl QQ Qa9 QeY Qdc Qac Qai QbB QRr QJ QaV Qab Qaj Qbu Qfn QhJ QnN QY QN Qat QtL QG Qbs.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Opaque guestAst Yi evaluate.
Theorem Ygit input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let opt:=Yh guestFn_get_account_optional in reached QG.entry_call start main sys ->reached main sys opt en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YeZ en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yfr en tx 8 20 target ->Yfr en bs 72 20 target ->YH child ->Ydh en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->YeZ t bs pl rows n bo arr tx log builder msg fence first/\ Ydh t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order(Ix&Handles)Key Tk Bk Fr(_& (floor&Rows) &Links)Sp Cap Run.
pose proof(proj1 Ix)as R.
pose proof(YgYm input ctxt s0 k sys en t rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor ltac:(pose proof(proj1 Order);lia)Ix Tk Bk Key Run)as It.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
pose proof(YaP _ _ _ _ Site)as End;rewrite Run in End;cbn[snd]in End.
assert(Low:lower<=clock t)by lia.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Low Floor target Tk Bk Key R O R BsR TxR MsgR P88)as(_&_&Keep).
pose proof R as(hp&_&_&_&Hp&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
assert(W:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory en)msg off).
{ intros off Fit;unfold Y8;apply f_equal;apply Keep;split.
- rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- exists fence,(w2n first-w2n fence);split;[exact MsgR|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[split;[exact It|unfold Qaje.ordered_message_handles;rewrite !W by lia;exact Handles]|].
pose proof Fr as(F&B&Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Exec.
unfold opt in Exec;rewrite(proj1 installed_account_marks)in Exec.
destruct(YaE(Yec 8 "addr")_ _ _ _ eq_refl Exec)as(after&Mark&Tail).
assert(A:reached opt en(YnI opt)after).
{ unfold opt at 1;rewrite(proj1 installed_account_marks);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Mark)]. }
split;[exact(proj1 It)|split].
- unfold Qaje.ordered_message_handles in Handles.
apply(Ygis input ctxt s0 k sys en en after t target rv child floor rowA rowB sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Tk Me Key Mark Sp Cap Fr Links Rows);try assumption.
+rewrite(proj1 Rows),(proj1 Links);exact(proj1 Handles).
+rewrite(proj1(proj2 Rows)),(proj2 Links);exact(proj2 Handles).
- assert(High:forall off,off<=176 ->Y8(memory t)child off=Y8(memory en)child off).
{ intros off Bound;unfold Y8;apply f_equal.
apply(YgYk input ctxt s0 k en t target rv(child+n2w off)%w sp lower bs pl rows n bo arr tx log builder msg fence first D At R Tk Key Sp);try assumption;rewrite Yo by lia;lia. }
unfold Ybh;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yro YgN panLang.Skip).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ygiu input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let opt:=Yh guestFn_get_account in reached QG.entry_call start main sys ->reached main sys opt en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YeZ en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yfr en tx 8 20 target ->Yfr en bs 72 20 target ->YH child ->Ydh en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->YeZ t bs pl rows n bo arr tx log builder msg fence first/\ Ydh t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order Ix Key Tk Bk Fr Links Sp Cap Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yd7y input ctxt s0 k en t rv D Root Run)as(args&ls0&result&z&A0&L0&Get0&HighK).
unfold opt in Site,Run;rewrite YwS in Site,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yeb _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qdc.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
destruct(Ygit input ctxt s0 k sys e z target result child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB D Sys Read U P Time Floor Order(lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)K(YoN en e tx 8 20 target eq_refl Tk) (YoN en e bs 72 20 target eq_refl Bk)Fr(YnM en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Links)Sp Cap Get0)as(Iz&G& (floor&Rows) &L).
pose proof G as(hp&_&_&_&Ptr&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
set(b:=set_var(strlit "a")result(set_locals(locals en)z))in*.
destruct(YaE empty_test final_account b last rv eq_refl Tail)as(u&Test&End).
assert(Eq:Yj t=Yj u)by exact(eq_trans Frame(Ykd _ _ _ _ End)).
assert(Heap:exists top,table_heap_frame z u hp top).
{ destruct(Yq9 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->].
2:{ exists hp;constructor;try assumption;try reflexivity;try(split;[lia|exact Lim]);intros;reflexivity. }
assert(At:reached main sys YgN b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yro YgN panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(returning_empty_account_heap_frame start b u hp Map(Qaw.Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Sys At)Ptr Al Lim ltac:(lia)Empty)as(next&H&_).
exists next;destruct H;constructor;assumption. }
destruct Heap as(top&Hframe);destruct Hframe as[H Ht Align Span BG TG Dom Byte Older].
pose proof(YfZA z u bs pl rows n bo arr tx log builder msg fence first hp top Iz Ptr Ht Align Span BG TG Dom Byte(fun a _=>Older a))as Iu.
pose proof(lookup_handles_data u t _ _ _ _ _ _ _ _ _ _ _ _ Iu(f_equal(@Yx HostMemory)Eq) (f_equal(@memaddrs 64 HostMemory)Eq)(f_equal(@be 64 HostMemory)Eq))as It.
split;[exact It|split;[exact(proj1(proj1 It))|]].
assert(Slots:forall off,off=168 \/off=176 ->Yl t child off=Yl z child off).
{ intros off Dis;unfold Yl;apply HighK;destruct Fr as(F&B&_);change scratchEnd with 2965299200 in B;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YfZB z t bs pl rows n bo arr tx log builder msg fence first child floor rowA rowB hp G Ptr Rows L(eq_trans(f_equal(@memaddrs 64 HostMemory)Eq)Dom)(eq_trans(f_equal(@be 64 HostMemory)Eq)Byte) (fun a _ Bound=>eq_trans(f_equal(fun x=>memory x a)Eq)(Older a Bound))Slots)as(Rt&Lt).
split;[exists hp;exact Rt|exact Lt].
Qed.
End QbgH.
Module QbgI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QjI Qui QT QU QQM QQ Qn9 Qai QJ QaS QaK QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Ygiv {F}(x y:state 64 F):Prop:=forall sp,FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) -> (forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory y a=memory x a) /\ (forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\memaddrs y=memaddrs x/\ (forall low,YaK low(globals x) ->YaK low(globals y)).
Lemma YM8 {F}(s t:state 64 F):YkQ s t ->Ygiv s t.
Proof. intros(H&Rest)sp _;split;[intros a A _;exact(H a A)|exact Rest]. Qed.
Lemma Ygiw {F}(s t u:state 64 F):Ygiv s t ->Ygiv t u ->Ygiv s u.
Proof.
intros P Q sp S;destruct(P sp S)as(H&K&D&L).
destruct(Q sp ltac:(rewrite K by(cbn;tauto);exact S))as(H' &K' &D' &L').
split;[intros a A B;rewrite(H' a A B);exact(H a A B)|].
split;[intros k I;rewrite(K' k I);exact(K k I)|].
split;[exact(eq_trans D' D)|intros low E;exact(L' low(L low E))].
Qed.
Theorem Ygix input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true s tx key ->Ya s(strlit "addr")key ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ygiv s t.
Proof.
intros D start Site M R Phase Addr U P Run Time sp Sp.
split;[intros a A B;exact(Y5B input ctxt initial k s t ret a sp lower bs pl rows n bo arr tx log builder msg fence first D Site R key Phase Addr Sp B A U P Run Time)|].
split.
- intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
+rewrite Sp;exact(YMB s t sp ret M Sp Run).
+apply(Yt1 s t _(proj1 M)Run);cbn in I;intuition congruence.
- split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low A;exact(YfYN s t low ret(proj1 M)A Run).
Qed.
End QbgI.
Module QbgJ.
Import Base.
Import words.
Import panSem.
Import Qb3 QaQ Qat Qae Qv8.
Open Scope N_scope.
  Definition YFN {F}(x y:state 64 F)bs tx msg fence first:Prop:=forall owns,Y7 x bs tx msg fence first owns ->forall b len,owns b len ->w2n msg+176<=w2n b ->forall a,YC b len a ->memory y a=memory x a.
Lemma Ygiy {F}(x y z:state 64 F)bs tx msg fence first:Ycb x y bs tx msg fence first ->YFN x y bs tx msg fence first ->YFN y z bs tx msg fence first ->YFN x z bs tx msg fence first.
Proof.
intros P A B owns R b len O L a W.
exact(eq_trans(B owns(P owns R)b len O L a W)(A owns R b len O L a W)).
Qed.
Lemma Ygiz {F}(x y:state 64 F)bs tx msg fence first hp:Yn x hp -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->YFN x y bs tx msg fence first.
Proof.
intros H K owns(h&os&fs&ws&P&_&_&B&T&Fm&_&_&_&_&_&_&_&_&_&Bounds)b len O L a W.
destruct(Bounds b len O)as(_&_&Top).
rewrite(Ydf x hp h H P)in Top.
unfold YC in W;apply K;lia.
Qed.
End QbgJ.
Module QbgK.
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
Import QaC Qbw QaD QLN Qb3 QbcI QbcJ QbcL Q0n QbgI QbgJ QZ QT QU Qb2N Qaw Qan Qaa Qao QQM Qah Qo5 QdH Qlb Qyl QQ Qa9 QeY Qdc QxJ Qac Qai QbB QRr QJ QaV Qab Qaj Qfn QhJ QnN QY QaQ QN Qat QtL QG Qbs QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yro YgN panLang.Skip).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ygj0 input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let opt:=Yh guestFn_get_account in reached QG.entry_call start main sys ->reached main sys opt en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YeZ en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yfr en tx 8 20 target ->Yfr en bs 72 20 target ->Yb7 en tx ->YH child ->Ydh en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->YeZ t bs pl rows n bo arr tx log builder msg fence first/\ (exists a b,Ydh t bs pl rows n bo arr tx log builder msg fence first child a b) /\ (forall i,i=152 \/i=160 ->Yl t msg i=Yl en msg i) /\ Ygiv en t/\Ycb en t bs tx msg fence first/\ YfW en t tx msg/\YFN en t bs tx msg fence first.
Proof.
intros D start main opt Sys Site U P Time Floor Order Ix Key TK BK Fields Fr Links Sp Cap Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yd7y input ctxt s0 k en t rv D Root Run)as(args&ls0&result&z&A0&L0&Get0&HighK).
pose proof Run as Whole.
unfold opt in Site,Run;rewrite YwS in Site,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yeb _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qdc.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(YoN en e tx 8 20 target eq_refl TK)as Tk.
pose proof(YoN en e bs 72 20 target eq_refl BK)as Bk.
pose proof(reached_trans _ _ _ _ _ _ Sys Read)as AtOpt.
pose proof(YaP _ _ _ _ Read)as Bound;change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
assert(Low:lower<=clock z)by lia.
pose proof(lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ie.
pose proof(proj1(proj1 Ie))as Re.
destruct(YgYo input ctxt s0 k sys e z target result child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB D Sys Read U P Time Floor Order(lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)K Tk Bk Fr(YnM en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Links)Sp Cap Get0)as(Iz&ra&rb&G& (floor&Rows) &L).
pose proof G as(hp&_&_&_&Ptr&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
set(b:=set_var(strlit "a")result(set_locals(locals en)z))in*.
destruct(YaE empty_test final_account b last rv eq_refl Tail)as(u&Test&End).
assert(Eq:Yj t=Yj u)by exact(eq_trans Frame(Ykd _ _ _ _ End)).
assert(Heap:exists top,table_heap_frame z u hp top).
{ destruct(Yq9 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->].
2:{ exists hp;constructor;try assumption;try reflexivity;try(split;[lia|exact Lim]);intros;reflexivity. }
assert(At:reached main sys YgN b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yro YgN panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(returning_empty_account_heap_frame start b u hp Map(Qaw.Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Sys At)Ptr Al Lim ltac:(lia)Empty)as(next&H&_).
exists next;destruct H;constructor;assumption. }
destruct Heap as(top&Hframe);pose proof Hframe as[H Ht Align Span BG TG Dom Byte Older].
pose proof(YfZA z u bs pl rows n bo arr tx log builder msg fence first hp top Iz Ptr Ht Align Span BG TG Dom Byte(fun a _=>Older a))as Iu.
pose proof(lookup_handles_data u t _ _ _ _ _ _ _ _ _ _ _ _ Iu(f_equal(@Yx HostMemory)Eq) (f_equal(@memaddrs 64 HostMemory)Eq)(f_equal(@be 64 HostMemory)Eq))as It.
split;[exact It|].
split.
{ exists ra,rb;split;[exact(proj1(proj1 It))|].
assert(Slots:forall off,off=168 \/off=176 ->Yl t child off=Yl z child off).
{ intros off Dis;unfold Yl;apply HighK;destruct Fr as(F&B&_);change scratchEnd with 2965299200 in B;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YfZB z t bs pl rows n bo arr tx log builder msg fence first child floor ra rb hp G Ptr Rows L(eq_trans(f_equal(@memaddrs 64 HostMemory)Eq)Dom)(eq_trans(f_equal(@be 64 HostMemory)Eq)Byte) (fun a _ Bound=>eq_trans(f_equal(fun x=>memory x a)Eq)(Older a Bound))Slots)as(Rt&Lt).
split;[exists hp;exact Rt|exact Lt].
}
assert(Seen:forall own,Y7 e bs tx msg fence first own ->forall b len,own b len ->forall a,YC b len a ->w2n bs<=w2n a ->memory z a=memory e a).
{ intros own R b0 len Hold a C Fit.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr size=>base ptr size \/own ptr size).
pose proof(YiT e bs tx msg fence first base own Re R)as Tables.
destruct(resident_layout input ctxt s0 k e z result lower bs pl rows n bo arr tx log builder msg fence first D AtOpt U P Get0 Low Floor target Tk Bk K Re O Tables ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity)ltac:(left;left;left;right;right;right;right;right;split;reflexivity))as(_&_&Frozen).
exact(Frozen a(conj Fit(ex_intro _ b0(ex_intro _ len(conj(or_intror Hold)C))))). }
assert(Msg:forall i,i+8<=176 ->Yl z msg i=Yl e msg i).
{ intros i Fit;unfold Yl;refine(Seen _ Re fence(w2n first-w2n fence) (or_intror(conj eq_refl eq_refl))_ _ _);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Last:forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
{ intros a A;exact(eq_trans(f_equal(fun x=>memory x a)Eq)(Older a A)). }
split.
{ intros i I;rewrite<-(Msg i ltac:(lia):Yl z msg i=Yl en msg i);unfold Yl;apply Last.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
{ intros p P0;split.
- intros a A B;rewrite HighK by exact A.
exact(YgYk input ctxt s0 k e z target result a p lower bs pl rows n bo arr tx log builder msg fence first D AtOpt Re Tk K P0 B A U P Get0 Low).
- split.
+intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
*rewrite P0;exact(YMB en t p rv Me P0 Whole).
*apply(Yt1 en t _(proj1 Me)Whole);cbn in I;intuition congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Whole))|].
intros low A;exact(YfYN en t low rv(proj1 Me)A Whole). }
assert(Pass:Ycb en z bs tx msg fence first).
{ exact(Yfc en e z bs tx msg fence first(Ya4 en e _ _ _ _ _ eq_refl) (YgYn input ctxt s0 k e z result lower bs pl rows n bo arr tx log builder msg fence first D AtOpt U P Get0 Low Floor target Tk Bk K Re)). }
split.
{ intros own R;exact(Ya4 u t _ _ _ _ _ Eq own(Yt7 z u bs tx msg fence first own hp top(Pass own R)Hframe)). }
split.
- refine(Yho en z t tx msg _(YgMt z t bs pl rows n bo arr tx log builder msg fence first hp G(proj1(proj1 It))Ptr(eq_trans(f_equal(@memaddrs 64 HostMemory)Eq)Dom) (eq_trans(f_equal(@be 64 HostMemory)Eq)Byte)(fun a _=>Last a))).
split;[exact(Msg 32 ltac:(lia))|].
intros Links0;exact(proj2(proj2(proj2(YgYl input ctxt s0 k e z result lower bs pl rows n bo arr tx log builder msg fence first D AtOpt U P Get0 Low Floor target Tk Bk K Re)Fields(proj2(YgV en e tx msg eq_refl)Links0)))).
- refine(Ygiy en z t bs tx msg fence first Pass _(Ygiz z t _ _ _ _ _ hp Ptr(fun a _=>Last a))).
intros own R b0 len Own Fit a C.
refine(Seen own(Ya4 en e _ _ _ _ _ eq_refl own R)b0 len Own a C _).
unfold YC in C;lia.
Qed.
End QbgK.
Module QbgL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz QCi Qbdp Qbdr Qbc8 Qbdq QgL Qbbr Q7H QbcB QdA QbgH QbcX QbgK QDp Qas QZ QT QU Qky QbW Qan Qaa Qao QQM Qah QaE QQ Qa9 Qjh QYK Qac Qai QJ Qab Qbu Qadw QY Qnl QN Qkl QG Qae Qa6.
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
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygj1 input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys YbU en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yj pre=Yj en ->Live ev rec a pre ->YJP en x ev ->reached YbU en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Yct bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in Live ev rec a post/\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\ (forall i,(i=168 \/i=176) \/i=88 ->Yl post ev i=Yl pre ev i) /\ Yl post ev 216=Yl x ev 216/\ Yfm pre post bs tx msg fence first/\ (forall key,Yx5 pre(Y8(memory pre)ev 168)key ->Yx5 post(Y8(memory post)ev 168)key).
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YJP pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YJP;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(Ygcr s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct Mode as[Mode|Mode].
{ exact(Ygcv s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls z val target D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run). }
assert(Key:Ycj g bs tx msg fence first target).
{ refine(Yci en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yje en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia]. }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
destruct(YgZM input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Run)as(_&Lz&High).
split.
- exact(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z post Fr Gap Clear Before After eq_refl eq_refl eq_refl Lz).
- destruct Le as(((Reg&St&_) &_& (Ix&Fields&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(YlY g bs tx msg fence first target Key Read)as(Tk&Bk).
destruct L as((_& (_&aa&ak&Linked) &_) &_).
pose proof(Ygcu pre g bs pl rows n bo arr tx log builder msg fence first ev aa ak Fr Frame Linked)as AtG.
destruct(Yfq g ev rec St)as(sp&Sp&Low&Cap).
destruct(Ygj0 input ctxt s0 k sys g z target val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr AtG Sp ltac:(lia)Run)as(_&_&_&_&Preserve&_).
split.
+intros q I;transitivity(memory x q).
*change(memory z q=memory g q);apply High;lia.
*apply(proj2(proj2(proj2 Frame)));intros i J Eq.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
subst q;cbn in J;rewrite Yo in I by(change(dimword 64)with 18446744073709551616;lia);lia.
+split.
2:{ split.
{ change(memory z(ev+n2w 216)%w=memory g(ev+n2w 216)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- intros owns R.
assert(Rg:=Yje pre g bs tx msg fence first owns R(proj1(proj2 Frame)) (proj1(proj2(proj2 Frame)))ltac:(intros key _;rewrite<-(proj1 Frame);reflexivity)ltac:(intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia])).
exists owns;exact(conj(YhO z post bs tx msg fence first owns eq_refl(Preserve owns Rg))(fun _ _ H=>H)).
- intros key Safe.
destruct(Ygiu input ctxt s0 k sys g z target val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Path U P Time Floor Order Ix Addr Tk Bk Fr AtG Sp ltac:(lia)Run)as(_&AtZ).
pose proof(proj1 Linked)as(hp&_&_&_&H&_&Hi&_).
assert(Hg:Yn g hp)by(change(Yn x hp);unfold Yn;rewrite(proj1 Frame);exact H).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Path))as Mg.
destruct(YfYN g z(w2n hp)val(proj1 Mg) (ex_intro _ hp(conj Hg(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Grow&_).
exact(Ygct pre z _ _ _ _ _ _ _ _ _ _ _ _ ev aa ak hp stop key Linked AtZ H Ptr Grow Safe). }
intros i J;unfold Yl;transitivity(memory x(ev+n2w i)%w).
*change(memory z(ev+n2w i)%w=memory g(ev+n2w i)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*apply(proj2(proj2(proj2 Frame)));intros j Small Eq.
apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in Small;lia.
Qed.
End Loss.
End QbgL.
Module QbgM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qlz QCT QCi QgL QbfG QzY QTy QbcW Qbbr Qbf5 Qbf6 QFG Q7H QbcB QdA Qb3 QbcX QbgK QDp Qro Qas QT Qa2 QU QbW Qan QaF Qaa Qao QEJ Qzm QaE Qgo QQ Qa9 QYK Qai QJ QaV Qab Qaj QY QaQ QN Qat Qkl Qdf QG Qa0 Qa6.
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
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygj2 input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in reached QG.entry_call start main sys ->reached main sys nonce x ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Yct bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->exists u last v,reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\ Yct bs tx msg fence first u addr/\Live ev rec a u/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\ (forall q,w2n rec<=w2n q ->memory u q=memory x q) /\ evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L(owns&R&Own)Run.
destruct(YkL s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->Yj g=Yj x ->Ya g(strlit "addr")addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\Yfm g z bs tx msg fence first/\ forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(YlF s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yci x g bs tx msg fence first addr(Ya4 x g _ _ _ _ _ E)Mode)as Key.
destruct(YgZM input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg&St&_) & (_&aa&ak&Linked) & (Ix&Fields&_) &_) &_).
destruct(YlY g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk&Bk).
destruct(Yfq g ev rec St)as(sp&Sp&Low&Cap).
destruct(Ygj0 input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_&_&_&_&Preserve&_).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:Yem g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpS g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgRx input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaP _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Ygr g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(Y9r input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Ygg1 x t rv addr M Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(YgZL s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(YhO x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Yct bs tx msg fence first u addr).
{ apply(YgL z u _ _ _ _ _ addr Keep).
apply(Ymo bs tx msg fence first g z addr Preserve).
exact(YgL x g _ _ _ _ _ addr(Ya4 x g _ _ _ _ _ E)Mode). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))).
destruct(Yfq s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
Local Example commit_keys:forallb(fun key=>call_global_check key(preserves_key key 14) (Yh guestFn_modify_state_commit))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygj3 input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Yct bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ YaB t ev rec/\ Yn9 u t bs tx msg fence first/\ (forall q,scratchStart<=w2n q ->memory t q=memory u q).
Proof.
intros D start Site Path Order Before After Layout Fr Gap M Arg[Sep|Key]LiveU Run.
{ exact(nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D Site Path Order Before After Layout Fr Gap M Arg Sep LiveU Run). }
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct LiveU as(((_&Stack&_) & ((Rows&_) &_) & ((Ix&_) &Fields&Links) &_) &_).
pose proof(Rows L Seed)as At.
destruct(Y6C u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
destruct At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Yk1 input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
destruct(YggP u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Key Run)as(New&NewIndexes&NewFloor&NewLinks&Pass&High&Message).
refine(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) (conj _(conj _ High))).
{ refine(YKQ u t ev rec Fr Gap _ _ Stack).
- intros key I;pose proof commit_keys as Check;rewrite forallb_forall in Check.
exact(YbN key _(YbK key 14)_(Check key I)u t _(proj1 M)Run).
- destruct(Yfq u ev rec Stack)as(sp&_&Low&Cap').
intros q BoundQ;apply High;lia. }
split.
- exact Pass.
- split.
+intros i I;apply Message;unfold YC;rewrite Yo by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia.
+split;apply NewLinks;cbn[Qa0.tx_rows List.In];tauto.
Qed.
End Loss.
End QbgM.
Module QbgN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLN QCT Qbf8 Qbf3 Qbco QbcS QFV QW6 QzY Qbbt Qy3 Q7H Qbfu QbgM QdA QFa Qb3 QDp Qas QZ QT QU QbW Qan QaF Qaa Qao QaE QQ Qa9 Qac Qai QJ Qab Qaj QY QaQ QN Qkl Qdf QG.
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
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygj4(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Yct bs tx msg fence first en addr/\ Live ev rec(ev+n2w 112)%w en/\ (forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl en ev i=Yl post ev i) /\ (exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yj after=Yj fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem Ygj5(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Yct bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgZy s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->Ygj4 post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(Ygfu x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(Ygfx u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G) (conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D) (conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgYy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YSK p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymo bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
Definition Ygj6(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl u ev i=Yl post ev i) /\ (exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YaB after ev rec/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ Yn9 u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Yct bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem Ygj7 input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Ygj4 post last ev rec ca o ->exists hit,Ygj6 post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(Ygj2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)as(u&t&v&At&A&KeyU&Lu& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(Ygj3 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfc u t after bs tx msg fence first Keep(Ya4 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yef t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(YeA t after ev rec Data St)|].
split.
*destruct(Yfq s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgV t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yl st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgL u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
Lemma Ygj8(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (forall u z,Live ev rec(ev+n2w 112)%w u ->record_words post u rec -> (forall i,i=168 \/i=176 ->Yl u ev i=Yl post ev i) ->YaB z ev rec -> (forall q,w2n rec<=w2n q ->memory z q=memory u q) ->Yn9 u z bs tx msg fence first ->Ye2 bs tx msg fence first z) -> (forall z,YaB z ev rec ->Ye2 bs tx msg fence first z ->YwW ev rec z last ->False) -> (exists hit,Ygj6 post last ev rec ca o hit) ->Ygj6 post last ev rec ca o false.
Proof.
intros M Fr Gap Flow Resume Bad([] &Case);[|exact Case].
destruct Case as(u&after&stop&addr&Lu&Rec&Handles&_&_&St&Hi&Heap&_&_&_&Next&Run&End).
exfalso;apply(Bad after St(Resume u after Lu ltac:(intros i I;apply Rec;rewrite Yo by(pose proof(w2n_lt ev);lia);lia) (fun i I=>Handles i(or_introl I))St Hi Heap)).
pose proof(Ygg3 after stop ev rec o(path_mapped _ _ _ _ M Next)Fr Gap St Flow Run)as R.
exact(YxD ev rec after stop last R(YLd ev rec stop last End(proj1(proj1 R)))).
Qed.
End Loss.
End QbgN.
Module QbgO.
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
Import QbcR Qbca Qbco Qbc9 QbcS QW6 Qbc5 Qbcs QB3 Qbct QbdO QXM Qbc8 Qbc4 QbdQ QUx QbdS Qbc0 Qbbt QmI Q7H Qbcq Qbfv QbgF QbgL Qbfz Qbfu QbgN Qbg5 QdA QDp Qas QZ QT QU Qky Qaw QbW Qv8 Qan QaF Qaa FrameIterationWork QbK Qao QbT QaG Qah QaE QbEx Qcr Q49 Qbn QaM QQ Qa9 Qac Qai QJ Qab Qbu Qadw QY QN QG Qae Qad.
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
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(Yghy bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Ye2 bs tx msg fence first).
Definition Ygj9(h t:S)second r:Prop:=exists pre u ls rt mid o ev rec x ls' z val last,let en:=set_locals ls(dec_clock u)in let post:=set_var(strlit "sender")val(set_locals(locals x)z)in evaluate(creation_prefix second,h)=(None,pre) /\Yj pre=Yj en/\ caller_path YjF(YDm second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt/\ reached(creation_body second)h YbU en/\Y3m u en mid t r/\ Ready s h pre second/\evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ YF pre ev/\YH ev/\w2n rec+104<=w2n ev/\YaB pre ev rec/\ caller_path account_mark Qbc5.sender_site x YbU en/\ reached YbU en(Yh guestFn_get_account)(set_locals ls'(dec_clock x)) /\ evaluate(Yh guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\ reached YbU en after_sender post/\evaluate(after_sender,post)=(o,last) /\Yj mid=Yj last/\ (Live ev rec(ev+n2w 112)%w post/\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post/\YgYI post last o/\ (forall i,(i=168 \/i=176) \/i=88 ->Yl post ev i=Yl pre ev i) /\Yl post ev 216=panSem.Word(n2w 0)) /\ (exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\ Live ev rec(ev+n2w 112)%w prior/\Yn prior ca/\aligned 3 ca/\ w2n ca+24<=w2n(Yab ca(n2w 24)) /\w2n(Yab ca(n2w 24))<=w2n Yy/\ Ya post(strlit "contract_address")ca/\YJP en x ev/\ Yn pre(Yab ca(n2w 24)) /\Yx5 post(Y8(memory post)ev 168)ca/\ Ygj6 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o false).
Definition YgjA op(h t:S)r:Prop:=Launch h/\~Launch t/\ ((op=240/\Ygj9 h t false r) \/ (op=245/\Ygj9 h t true r)).
Definition YgjB:Prop:=forall y base,Yf0 base bs pl rows n bo arr tx log buf address msg fence first lo y ->~Launch y ->Yy8 s y(Ygiq bs pl rows n bo arr tx log buf address msg fence first lo s) ->Yy8 s y YgjA.
Theorem YgjC input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgjB.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout y base Head Lost(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Iter Site)Path)as Hit.
assert(Step:forall second,reached Yz(Ybj(YaX s)pc)(creation_body second)h ->reached main sys(creation_body second)h ->Ygio bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->Ygj9 h t second r).
{ intros second Via Handler(pre&u&ls&rt&mid&o&Exec&Eq&Origin&Entry&At&Out&Setup&Body&Flow&Get).
pose proof Setup as(ev&rec&Fr&Gap&Stack&PreStack&Slot&_&_&_& (Current&_) &_&_&LivePre&Early&Resume&Commit&_).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A& (Key&pm&Ptr&MsgAt) &Read&Post&Tail&Exit).
assert(OriginKey:Yct bs tx msg fence first s addr).
{ pose proof(Yog bs tx msg fence first h s(eq_sym E)Good)as Initial.
destruct(proj1 Initial ev(proj1(proj1 Stack)))as(pm0&addr0&P0&A0&K0&_).
destruct Current as(pm1&addr1&P1&_&A1&B1&_).
unfold Yl in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite<-(f_equal memory Eq:memory pre=memory(set_locals ls(dec_clock u)))in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
rewrite P0 in P1;injection P1 as<-.
rewrite A0 in A1;injection A1 as<-.
rewrite B1 in MsgAt;now injection MsgAt as<-. }
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
destruct(Ygj1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L&Record&Fields&Zero&Preserve&Transfer).
assert(Rpre:forall i,i<=96 ->Yl(set_var(strlit "sender")val(set_locals(locals x)z))rec i=Yl pre rec i).
{ intros i I;apply Record;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre(fun i I=>Fields i(or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(NoRefund:forall a,YaB a ev rec ->Launch a ->YwW ev rec a last ->False).
{ intros a StA GoA Reject.
exfalso;apply Lost.
assert(Fl:YaZ r)by(destruct End as[(v& -> &_)|(ex&w&q& -> &_)];[exact I|reflexivity]).
pose proof(YgaD _ _ _ _ _ _ ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
destruct End as[(v&_&Fin)|(ex&w&q&_&Frame&Err&Catch&Fin)].
- exact(Yghi base _ y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Head(proj1(proj1 StA)) (proj1(proj2(proj1 StA))) (YxD ev rec _ t y Back(YLd ev rec t y Fin(proj1(proj1 Back))))GoA).
- exact(YgiF base y bs pl rows n bo arr tx log buf address msg fence first lo Head _ t w q ev rec ex(YI _ _ _ _ Run Mh)StA Back Frame Err Catch Fin GoA). }
destruct(YgaC _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ St Go Reject). }
assert(Cap:Yl x ev 216=panSem.Word(n2w 0)).
{ refine(Ygbq _ _ _(proj1 Me)_ _ Caller).
- unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact Act.
- unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj(conj L(conj Record(conj Go(conj Warm(conj Fields(eq_trans Zero Cap))))))_).
destruct(YgaB h u x z second ls rt val Mh Origin Entry Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydf prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj(Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start _ Yz M0 Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb6 h Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals E:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(Ygbk h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(Ygbo h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
refine(conj Allocated(conj(Transfer ca Safe)_)).
pose proof(YgYw s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow(YgYX s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack Before After LocalKey(Transfer ca Safe)L Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Warm))as Alive.
destruct(YgZC s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Before After Flow Alive)as[(v&Lv&Rec&Handles&Reject)|Done].
2:{ refine(Ygj8 s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Flow _ NoRefund _).
{ intros a endstate La Ra Ha;refine(Commit a endstate La _ _).
- intros i I;exact(eq_trans(Ra i I)(Rpre i I)).
- intros i I;exact(eq_trans(Ha i I)(Fields i(or_introl I))). }
refine(Ygj7 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o D Sys(reached_trans _ _ _ _ _ _ Iter Site) (reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(Ygj5 s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Gap Before After Flow _).
refine(YgZz s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Before After Layout Mp Fr Gap Stack Align _).
exact(YgZR s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v(proj1(proj2(proj1(proj1 Lv)))) (Resume v Lv _ _)Reject).
- intros i I;refine(eq_trans _(Rpre i I));apply Rec;rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
- intros i I;exact(eq_trans(Handles i(or_introl I))(Fields i(or_introl I))). }
destruct Cases as[(Op&Trace)|(Op&Trace)];rewrite Op in Hit,Path.
- left;exact(conj Op(Step false Path Hit Trace)).
- right;exact(conj Op(Step true Path Hit Trace)).
Qed.
End Loss.
End QbgO.
Module QbgP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCT QXM QgL QwQ QbfL QJn QbfC QbfP Qyp QKp QbfB QHA QbfW Q19 Qy3 Q7H QbgO Qbfz Qbfu QdA Qb3 Q8s QDp QbdT QEj Qas QZ Qhh QT QU Qhw QbW QaF Qaa Qao Qbj QbN QaG Qm2 QaE QQ Qa9 Qbz Qac QJ Qab Qaj QnN QY Qnl QN Qat Qdf QG Qio Qba.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgjD(s pre u a:S)ev rec tail:YH ev ->w2n rec+104<=w2n ev ->YpB pre ev rec ->YBT s pre ev rec -> (forall i,List.In i[32;152;160] ->Yl pre msg i=Yl s msg i) ->Yghv bs tx msg fence first ev rec tail s ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w u -> (forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory pre q) -> (forall i,i=168 \/i=176 \/i=88 ->Yl u ev i=Yl pre ev i) -> (forall q,w2n rec<=w2n q ->memory a q=memory u q) ->Yn9 u a bs tx msg fence first ->Yghv bs tx msg fence first ev rec tail a.
Proof.
intros Fr Gap Between Up Handles Save((_& (_&ap&bp&Lp) &_&_&_) &_) (((Reg&_&_&Field) & (_&au&bu&Lu) &_&Msg&High) &_)Band Slots After(Keep&Words&_).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Ev:forall i,i<=176 ->Yl a ev i=Yl u ev i).
{ intros i I;apply After;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yghw bs tx msg fence first ev rec tail s a Save _(Yfc _ _ _ _ _ _ _ _(Y4z _ _ _ _ _ _ _ Reg)Keep)_).
- destruct Up as(_&Records&Logs&Old).
split;[intros q B;exact(eq_trans(After q ltac:(lia))(High q B))|].
assert(Inside:forall q,w2n rec<=w2n q<w2n ev ->memory a q=memory pre q).
{ intros q I;exact(eq_trans(After q(proj1 I))(Band q I)). }
split.
+intros i I;refine(eq_trans _(Records i I));apply Inside.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
+split.
*intros l L i I;refine(eq_trans _(Logs l L i I)).
destruct(Between l(eq_trans(Old 88(or_introl eq_refl))L))as(B&T).
apply Inside;rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
*intros i I;rewrite Ev by(cbn in I;lia).
destruct I as[<-|[<-|I]].
-- rewrite Slots by lia;apply Old;now left.
-- exact Field.
-- rewrite Slots by(cbn in I;lia);apply Old;right;right;exact I.
- intros i I;refine(eq_trans(Words i I)_).
destruct I as[<-|I];[exact Msg|].
refine(eq_trans(YXu pre u ev msg(proj2(proj2 Lp)) (proj2(proj2 Lu)) (fun j J=>Slots j ltac:(lia))i ltac:(cbn in I;lia)) (Handles i(or_intror I))).
Qed.
End Setup.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgjE(a:S)ev rec:Prop:= (forall y,YaB y ev rec -> (forall q,w2n rec<=w2n q ->memory y q=memory a q) ->Yn9 a y bs tx msg fence first ->Ye2 bs tx msg fence first y) /\ Ye2 bs tx msg fence first a/\YpB a ev rec/\ Yl a ev 216=panSem.Word(n2w 0) /\ exists tail root stack,YaH a ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ Yghv bs tx msg fence first ev rec tail a.
  Theorem YgjF h t second r:Ygj9 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after stop o ev rec ca sender,YggX t r stop o/\ reached(creation_body second)h(nonce_tail false)after/\ evaluate(nonce_tail false,after)=(o,stop) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ YH ev/\w2n rec+104<=w2n ev/\YaB after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Ya after(strlit "sender_address")sender/\Yct bs tx msg fence first after sender/\ Ya after(strlit "contract_address")ca/\Ycj after bs tx msg fence first ca/\ ~YcG bs ca/\ (Yfr after tx 8 20 ca/\Yfr after bs 72 20 ca) /\ YgjE after ev rec.
Proof.
intros(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&_&_&_&_&At&Out&Setup&Generic&Flow&_&Fr&Gap&Pre&_&_&_&Post&_&Back& (LivePost&Rec&_&_&Log&Zero) &prior&ca&_&LiveP&Hp&Al&_&_&_&_&_&_&entry&after&stop&sender&LiveU&Record&Fields&R&Tables&Stack&High&Heap&CA&Sender&Key&Next&Run&Final).
pose proof LiveP as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgU7 prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(YggZ _ _ _ _ _ _ _ Out Generic(eq_trans Back Final))|].
split;[exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
split;[exact(YgU8 after bs tx msg fence first ca Owner)|].
split;[exact(YlY after bs tx msg fence first ca Owner(proj1(proj2 Tables)))|].
destruct Setup as(p&c&_&_&_&Old&_&_&_&_&_&Between& (tail&root&stack& (_&_&Chain) &Nest&hp&_&_&_&_&_&Up&Handles&Save) &LivePre&_&_&Commit&_).
pose proof(proj1 Pre)as(E&C&_);pose proof(proj1 Old)as(E' &C' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite C in C';injection C' as<-.
assert(Band:forall q,w2n rec<=w2n q<w2n ev ->memory entry q=memory pre q).
{ intros i I;exact(eq_trans(Record i I)(Rec i I)). }
assert(Keep:forall i,i<=96 ->Yl entry rec i=Yl pre rec i).
{ intros i I;apply Band;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
assert(Resume:=Commit entry).
assert(Fixed:forall i,i=168 \/i=176 ->Yl entry ev i=Yl pre ev i).
{ intros i I;exact(eq_trans(Fields i(or_introl I))(Log i(or_introl I))). }
split.
{ intros y Sy Hy(Ky&My&Links).
destruct Heap as(Ka&Ma&_).
refine(Resume y LiveU Keep Fixed Sy(fun q B=>eq_trans(Hy q B)(High q B))_).
exact(conj(Yfc _ _ _ _ _ _ _ _ Ka Ky) (conj(fun i I=>eq_trans(My i I)(Ma i I))Links)). }
split.
- exact(Resume after LiveU Keep Fixed Stack High Heap).
- assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+intros l L;rewrite Hi,Fields,(Log 88(or_intror eq_refl))in L by lia;exact(Between l L).
+split;[rewrite Hi,Fields by lia;exact Zero|].
exists tail,root,stack;split.
2:{ split;[exact Nest|].
refine(YgjD bs pl rows n bo arr tx log buf address msg fence first lo s pre entry after ev rec tail Fr Gap Between Up Handles Save LivePre LiveU Band _ High Heap).
intros i I;exact(eq_trans(Fields i ltac:(lia))(Log i ltac:(lia))). }
pose proof(proj1 Stack)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(Yqs pre after ev rec _ _ Chain(proj1(YqG _ _ _ _ _ Nest))_).
intros q([(i&Small& ->)|Above] &_).
*rewrite High;[apply Keep;lia|rewrite Yo by(pose proof(w2n_lt ev);lia);lia].
*rewrite High by lia.
destruct LivePre as((_&_&_&_&Hpre) &_).
destruct LiveU as((_&_&_&_&Hu) &_).
exact(eq_trans(Hu q Above)(eq_sym(Hpre q Above))).
Qed.
End Loss.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YgjG h t second r:mapped h ->Ygj9 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m site last o,YggX t r last o/\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after YWV site/\ Yq7 o/\evaluate(YWV,site)=(o,last) /\ Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\ Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals site=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 16=panSem.Word sender/\Yl site m 32=panSem.Word ca/\ Yl site m 152=Yl after ev 168/\Yl site m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaB after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Yct bs tx msg fence first after sender/\Ycj site bs tx msg fence first ca/\ ~YcG bs ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ YgjE bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(YgjF s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Loss)as(a&stop&o&ev&rec&ca&sender&Return&Path&Run&Flow&Fr&Gap&Stack&Tables&Sender&Key&Ca&New&NotLow&_&Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(YggE a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygge x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj NotLow(conj Sp(conj Fp Family)))))))))).
refine(Yci a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yje a site bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Loss.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YgjH h t second r:mapped h ->Ygj9 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m en fin o,Yj t=Yj fin/\ ((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after(Yh guestFn_start_child)en/\ Yq7 o/\evaluate(Yh guestFn_start_child,en)=(o,fin) /\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\ Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\ Ya en(strlit "out_size")(n2w 0) /\YiW en YfT/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl en m 16=panSem.Word sender/\Yl en m 32=panSem.Word ca/\ Yl en m 152=Yl after ev 168/\Yl en m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaB after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Yct bs tx msg fence first after sender/\Ycj en bs tx msg fence first ca/\ ~YcG bs ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ YgjE bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(YgjG s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)as(a&ev&rec&ca&sender&sp&fp&m&site&last&v&Return&Path&Next&Flow&Tail&Cm&Ca&Ms&Fs&Low&Bound&Room&Parent&G&From&To&A&B&Outside&Fr&Gap&Stack&Tables&Key&New&Bad&Ptr).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Msite.
destruct(Yggg site last m sp fp ca v(proj1 Msite)Cm Ms Fs Ca Flow Tail)as(en&fin&o&At&Eq&Msg&Kind&Mark&Mem&Start&Size&Contract&Scalar&Run&End&Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back&Exit).
split;[exact Back|split;[exact Exit|]].
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_&V)|(ex& -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal(@memory 64 _)Eq:memory en=memory site)as W.
unfold Yl;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj Bad Ptr))))))).
exact(Yci site en bs tx msg fence first ca(Ya4 site en _ _ _ _ _ Eq)New).
Qed.
End Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Lemma YNT(x y:S)ca:Yj y=Yj x ->Tables x ->Key x ca ->Tables y/\Key y ca.
Proof.
intros Eq Tbl K;split.
- exact(Yef x y bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(Yci x y bs tx msg fence first ca(Ya4 x y _ _ _ _ _ Eq)K).
Qed.
Definition YgjI(h:S)second(en:S)ca o(last t:S) (r:option(result 64)):Prop:=exists after ev rec sender sp fp m fin,Yj fin=Yj last/\ Yj t=Yj fin/\ ((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after(Yh guestFn_start_child)en/\ Yq7 o/\evaluate(Yh guestFn_start_child,en)=(o,fin) /\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\ Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\ Ya en(strlit "out_size")(n2w 0) /\YiW en YfT/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl en m 16=panSem.Word sender/\Yl en m 32=panSem.Word ca/\ Yl en m 152=Yl after ev 168/\Yl en m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaB after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Yct bs tx msg fence first after sender/\Ycj en bs tx msg fence first ca/\ ~YcG bs ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ YgjE bs tx msg fence first after ev rec.
Theorem YgjJ input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ygj9 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca c endmark e f z last o,YgjI h second en ca o last t r/\Y9N en z/\Y1g en c/\reached(creation_body second)h(Yh guestFn_start_child)en/\ reached Yz d(Yh guestFn_mark_account_created)c/\ mapped c/\Tables c/\Key c ca/\YNd en c bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory c a=memory en a) /\ (forall a,YC msg 176 a ->memory c a=memory en a) /\ Ygh1 en ca(Yh guestFn_mark_account_created)c endmark/\ Yj e=Yj endmark/\Ygh1 en ca(Yh guestFn_increment_nonce)e f/\ Yj z=Yj f/\reached(Yh guestFn_start_child)en YVg z/\ Yq7 o/\evaluate(YVg,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(YgjH s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)as(x&ev&rec&ca&sender&sp&fp&m&en&fin&o&Facts).
pose proof Facts as(_&_&At&Next&Flow&Run&Cm&Kind&_&_&_&_&_&_&Low&_&_&_&Gl&_&Cell&_&_&Outside&_&_&_&T&_&K&_).
pose proof(Yggi x en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as Dispatch.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(Ygh2 en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)as(z&last&Loc& (a&b&c&v&e&f&A& (Del&_&ret&Done) &B&Mark&E&Inc&F) &Guard&Rest&Exit).
destruct(YNT en a ca A Te K)as(Ta&Ka).
destruct(YggW input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret D Site(reached_trans _ _ _ _ _ _ Dispatch Del)Eq Layout(path_mapped _ _ _ _ Me Del)Ta Ka SK Before After Done)as(Tb&Kb&Step&High&Msg).
destruct(YNT b c ca B Tb Kb)as(Tc&Kc).
exists en,ca,c,v,e,f,z,last,o.
split;[exists x,ev,rec,sender,sp,fp,m,fin;exact(conj Exit Facts)|].
split;[exact Loc|].
split.
{ intros k0 Mem;rewrite(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals en).
exact(YggK a b guestFn_destroy_storage ret(proj1(path_mapped _ _ _ _ Me Del)) (or_introl eq_refl)Done k0 Mem). }
refine(conj Reach(conj(reached_trans _ _ _ _ _ _ Dispatch(proj1 Mark))(conj(path_mapped _ _ _ _ Me(proj1 Mark)) (conj Tc(conj Kc(conj _(conj _(conj _(conj Mark(conj E(conj Inc(conj F(conj Guard(conj Flow Rest)))))))))))))).
- refine(YEM en a c _ _ _ _ _ _(YEM a b c _ _ _ _ _ Step _)).
+exact(YtW en a _ _ _ _ _(f_equal Yx A)(f_equal memaddrs A)(f_equal be A)).
+exact(YtW b c _ _ _ _ _(f_equal Yx B)(f_equal memaddrs B)(f_equal be B)).
- intros q H;rewrite(f_equal memory B:memory c=memory b),High by exact H;now rewrite(f_equal memory A:memory a=memory en).
- intros q H;rewrite(f_equal memory B:memory c=memory b),Msg by exact H;now rewrite(f_equal memory A:memory a=memory en).
Qed.
End Entry.
End QbgP.
Module QbgQ.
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
Import alignment.
Import SourceSemantics Parameters.
Import QbWa Qbg7 Qbg6 QbWe QbWb QZ QT Qag QU Qck Qaa QbK Qao QbE6 QfB QaG Qah Q29 QbJ QQ QbE4 QwD Qac Qai Qjz QdC QbBu QJ Qab QaS Qm4 Qk6 QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YgjK input ctxt s0 k lower(op opened entry final:S)child cr msg out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_open)op ->YZ op ->Ya op(strlit "msg")msg ->Ya op(strlit "kind")(n2w 2) ->evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->globals entry=globals opened ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) -> (forall a,~YKi cr a ->memory entry a=memory opened a) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word msg ->YzG entry child cr msg ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->~YIG final.
Proof.
intros D start U P Reach Arena M K Open Re Gentry Ev' Cur' Keep Fr Bottom Gap Ptr Mode Body Time.
assert(Mtop:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Mtop Reach)as Me.
pose proof(path_mapped _ _ _ _ Mtop Re)as Men.
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YH2 op opened _ Me Arena Open Logic.I)as Post.
assert(Emp:empty_word entry)by exact(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D Re(or_introl eq_refl)).
assert(EmO:empty_word opened)by(unfold empty_word;rewrite<-Gentry;exact Emp).
assert(Cur:FLOOKUP(globals opened)(strlit "cur_cont")=Some(ValWord cr))by(now rewrite<-Gentry).
destruct(Yf8W input ctxt s0 k op opened(n2w 2)msg(ValWord child)D Reach K M Open Post EmO)as(c1&r1&R1&Cur1&_&Full1).
injection R1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(Full1 ltac:(destruct Fr as(_&Rf&_);lia))as Po.
destruct(YfRN input ctxt s0 k op opened(n2w 2)msg(ValWord child)D Reach K M Open Post EmO)as(c2&r2&R2&Cur2&Wo).
injection R2 as<-;rewrite Cur in Cur2;injection Cur2 as<-.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Room:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(Ko:forall a,Yev opened child a ->memory entry a=memory opened a).
{ intros a A;apply Above;destruct(Wo a A)as[->|[->|(Lo&_)]];try rewrite Yo by lia;lia. }
assert(Pkc:YcF entry child cr).
{ apply(Yop opened entry child cr Po(YBf opened entry Mo Men));[intros low Lw;unfold YaK in*;rewrite Gentry;exact Lw|exact Ko].
}
assert(Wc:forall a,Yev entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n cr+104<=w2n a/\w2n a<w2n child)).
{ intros a A;exact(Wo a(Y8z opened entry child cr a Po Ko A)).
}
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply Yo;lia).
assert(ScrE:forall a,Yev entry child a ->scratchStart<=w2n a)by(intros a A;destruct(Wc a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,Yev entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)by(intros a A;destruct(Wc a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
assert(MoveC:forall en,reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->forall a,Yev entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxF en a).
{ intros en R Eq a Own.
apply(Y2n input ctxt s0 k lower entry en cr child msg D U P Re ltac:(rewrite Body;exact Time)Ev' Fr Ptr Bottom Mode R Eq).
destruct Own as[A|[->| ->]];[destruct(Wc a A)as[->|[->|H]]| |];try rewrite Off by lia;lia. }
pose proof(proj2(proj2 Mode))as Frc.
assert(Starter:YgLb final child).
{ refine(YgLi input ctxt s0 k entry final child cr out(cr+n2w 103)%w D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE MoveC Body Frc _).
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YfRa input ctxt s0 k entry final child cr out D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE MoveC Body)as(_&Ocf&_).
assert(ActF:YF final child).
{ unfold YF;rewrite<-Ev';exact(Yap _ _(proj1 active_writer_table)(Yh guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body). }
exact(YgLc final child ActF Starter(fun a A=>ScrE a(Ocf a A))).
Qed.
End QbgQ.
Module QbgR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCT QXM QgL Qbfn QbfG QbfK QbfD QwQ QHh QJn Qbfo QbfC Qbfp Qyp QH1 Qbff QHj QbfB Qbfe QzY Qy3 Qbex QEk Qbeu Qbet QbgO QbgP Qbfu Qbg7 Qbg6 Qbft QdA Qb3 QbfY QDp QbdT Qez Qas QZ Qhh QT QcQ QU Qcf QcF Qhw QbW QiS Qan Qc5 QaF Qaa QbK Qao Qbj QbN QEJ QaG Qah QaP Qzm QaE QbJ QQ QbM Qa9 Qbz Qac Qai Qzv Qaf QzQ QJ QaV Qab Qaj Qm4 QY QN Qat Qkl Qdf QG QJ3 Qae Qba Qa0 Qar QbgQ QbWa QbWf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Theorem YgjL input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ygj9 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca e f z last o,YgjI bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\Y9N en z/\Y1g en e/\ reached(creation_body second)h(Yh guestFn_start_child)en/\ reached Yz d(Yh guestFn_increment_nonce)e/\ mapped e/\Tables e/\Key e ca/\Ycb en e bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory e a=memory en a) /\ (forall a,YC msg 176 a ->memory e a=memory en a) /\ Ya e(strlit "addr")ca/\(exists ret,evaluate(Yh guestFn_increment_nonce,e)=(Some(panSem.Return ret),f)) /\ Yj z=Yj f/\reached(Yh guestFn_start_child)en YVg z/\ Yq7 o/\evaluate(YVg,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(YgjJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Path Eq Layout SK Before After M Loss)as(en&ca&c&v&e&f&z&last&o&Init&Loc&Keys&Reach&_&Mc&Tc&Kc&Step&High&Msg& (_&Addr&ret&Mark) &E& (Visit&Arg&Run) &F&Guard&Flow&Tail).
destruct(YUF c v bs pl rows n bo arr tx log builder msg fence first ca ret Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&Words).
pose proof(Yci c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YNT bs pl rows n bo arr tx log buf msg fence first v e ca E Tv Kv)as(Te&Ke).
pose proof(reached_trans _ _ _ _ _ _ Reach Visit)as ToNonce.
exists en,ca,e,f,z,last,o.
split;[exact Init|split;[exact Loc|]].
split.
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals v),<-(Keys k0 Mem).
exact(YggK c v guestFn_mark_account_created ret(proj1 Mc) (or_intror(or_introl eq_refl))Mark k0 Mem). }
refine(conj Reach(conj(reached_trans _ _ _ _ _ _ Path ToNonce)(conj(path_mapped _ _ _ _ M ToNonce) (conj Te(conj Ke(conj _(conj _(conj _(conj Arg(conj Run(conj F(conj Guard(conj Flow Tail))))))))))))).
- intros X R;exact(Ya4 v e _ _ _ _ _ E X(Keep X(proj1(proj2 Step X R)))).
- intros q H;rewrite(f_equal memory E:memory e=memory v),Hi,High;[reflexivity|exact H|exact H].
- intros q H;rewrite(f_equal memory E:memory e=memory v),Words,Msg;assumption||reflexivity.
Qed.
End Entry.
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Theorem YgjM input ctxt s0 k d kb h t second r lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ygj9 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca z last o,YgjI bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\Y9N en z/\Y1g en z/\ (forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory en a) /\ reached(creation_body second)h(Yh guestFn_start_child)en/\ Tables z/\Key z ca/\Ycb en z bs tx msg fence first/\ (forall a,YC msg 176 a ->memory z a=memory en a) /\ reached(Yh guestFn_start_child)en YVg z/\ Yq7 o/\evaluate(YVg,z)=(o,last).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(YgjL s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Route Eq Layout SK Before After M Loss)as(entry&ca&e&f&z&last&o&Init&Loc&Keys&Reach&At&Me&Te&Ke&Pass&High&Msg&Arg& (ret&Run) &F&Guard&Flow&Tail).
pose proof(YaP _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(YggV input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret D(reached_trans _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))as(en&fin&v&Visit&Addr& (R&Ix&Order&Links) &Kc&Own&Message&Scratch&Body&End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(heap&old&fresh&warm&_&_&_&_&_&_&_&_&B&_).
destruct(Yk1 input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
destruct(YggP en fin bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)as(New&Idx&Fields&All&Keep&Hi&Words).
pose proof(eq_trans F End)as Final.
destruct(YNT bs pl rows n bo arr tx log buf msg fence first fin z ca Final(conj New(conj Idx(conj Fields All))) (Yci en fin _ _ _ _ _ _ Keep Kc))as(Tz&Kz).
exists entry,ca,z,last,o.
split;[exact Init|split;[exact Loc|]].
assert(Sp:forall sp,FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp)).
{ intros sp H;rewrite Keys;[exact H|cbn[frame_keys List.map List.In];auto 8]. }
split.
{ destruct Init as(x&ev&rec&sender&sp&fp&m&fin0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Gl&_).
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(apply Sp;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(YggK en fin guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ Me Visit)) (or_intror(or_intror eq_refl))Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros sp H q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch sp(Sp sp H))q Low Above);exact(High q Low). }
refine(conj Reach(conj Tz(conj Kz(conj _(conj _(conj Guard(conj Flow Tail))))))).
- intros X H;exact(Ya4 fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros a In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption||reflexivity.
Qed.
End Entry.
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Theorem YgjN input ctxt s0 k d kb h t second r lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ygj9 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca z last o m,YgjI bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\ Y9N en z/\Y1g en z/\Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ Ya z(strlit "contract_address")ca/\YiW z(strlit "csnap"::YfT) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ scratchStart<=w2n m/\w2n m+176<=dimword 64/\ (forall a,w2n m<=w2n a ->memory z a=memory en a) /\Yl z m 32=panSem.Word ca/\ reached Yz d YVg z/\ Tables z/\Key z ca/\Ycb en z bs tx msg fence first/\ (forall a,YC msg 176 a ->memory z a=memory en a) /\ Yj t=Yj last/\ ((exists x,r=o/\o=Some(Exception(strlit "EvmErr")x) /\Yj last=Yj z) \/ (exists v depth w,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\Yl z m 128=panSem.Word depth/\w2n depth<=1024/\ reached Yz d Yfi z/\evaluate(Yfi,z)=(o,last))).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(YgjM s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower D Site Route U P Time Floor Eq Layout SK Before After M Loss)as(en&ca&z&last&o&Init&Loc&Keys&Hi&At&T&K&Keep&Words&Guard&Flow&Run).
pose proof Init as(x&ev&rec&sender&sp&fp&m&fin&Back&Out&Result&_&_&_&_&Cm&Kind&Ca&_&_&_&_&Scalars&Low&Start&Room&_&Gl&_&Target&_).
assert(Ptr:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(High:forall a,w2n m<=w2n a ->memory z a=memory en a)by(intros;apply(Hi m Ptr);lia).
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Route At)Guard)as G.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Guard)as Mz.
pose proof Loc as(Snap&Names).
exists en,ca,z,last,o,m.
split;[exact Init|split;[exact Loc|split;[exact Keys|]]].
split;[unfold Ya;rewrite Names by auto;exact Cm|].
split;[unfold Ya;rewrite Names by auto;exact Kind|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfT List.map List.In];auto 8);exact Ca|].
split.
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w&H);exists w;unfold Ya;rewrite Names by auto;exact H. }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
pose proof(w2n_lt sp)as Bound.
split;[lia|split;[lia|split;[exact High|]]].
split.
{ unfold Yl;rewrite High;[exact Target|rewrite Yo by lia;lia]. }
refine(conj G(conj T(conj K(conj Keep(conj Words _))))).
split;[exact(eq_trans Out Back)|].
destruct(YggJ en z last m o(proj1 Mz)Loc Cm Flow Run)as[Bad|(v&dep&Ret&Cell&Depth&Next&Tail)].
- destruct Bad as(x0&Err&Same).
destruct Result as[(v&w&V&_)|(ex&_&R)];[rewrite Err in V;discriminate|].
left;exists x0;auto.
- destruct Result as[(rv&w&_&R)|(ex&X&_)];[|rewrite Ret in X;discriminate].
right;exists v,dep,w;split;[exact R|];exact(conj Ret(conj Cell(conj Depth(conj(reached_trans _ _ _ _ _ _ G Next)Tail)))).
Qed.
End Entry.
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyr pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YgjO input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->Yeq(w2n cr)(globals entry) ->Yhw entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Yct bs tx msg fence first entry sender ->Ycj entry bs tx msg fence first recipient ->Ready final.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YgfY pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YQT pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yj p)child);now rewrite E).
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yci entry p _ _ _ _ _ _(Ya4 entry p _ _ _ _ _ E)C)as Key.
pose proof(YghG input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgL entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
refine(Ygfb pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _ Seed Body Flow Cut _(Ygfe pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(Yhw(Yj p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbD _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(Yftw input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Theorem YgjP input ctxt s0 k d kb h t second r lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ygj9 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca z last o m,YgjI bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\ Y9N en z/\Y1g en z/\Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ Ya z(strlit "contract_address")ca/\YiW z(strlit "csnap"::YfT) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ scratchStart<=w2n m/\w2n m+176<=dimword 64/\ (forall a,w2n m<=w2n a ->memory z a=memory en a) /\Yl z m 32=panSem.Word ca/\ reached Yz d YVg z/\ Tables z/\Key z ca/\Ycb en z bs tx msg fence first/\ (forall a,YC msg 176 a ->memory z a=memory en a) /\ Yj t=Yj last/\ ((exists x,r=Some(Exception(strlit "EvmErr")x) /\Yj t=Yj z/\Ye2 bs tx msg fence first t) \/ (exists v depth w ev rec sp,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\ Yl z m 128=panSem.Word depth/\w2n depth<=1024/\ FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ Ya z(strlit "child_mark")sp/\ exists open_en opened child cr entry final out, (Yyr z bs pl rows n bo arr tx log builder msg fence first final/\ Key final ca/\Yyr z bs pl rows n bo arr tx log builder msg fence first t/\Key t ca/\ (exists a,reached(creation_body second)h(nonce_tail false)a/\ YaB a ev rec/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ (forall q,w2n sp<=w2n q ->memory t q=memory a q) /\ Ye2 bs tx msg fence first a/\Yn9 a t bs tx msg fence first/\ (exists tail root stack,YaH a ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ YBT a t ev rec/\YaH t child cr((ev,rec)::tail) /\ Yjk t cr ev rec(n2w 2)m/\holds(suspended_output ev cr)(memory t) /\ YV1 bs tx msg fence first t)) /\ YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ Yl t child 112=panSem.Word m/\Yl t m 32=panSem.Word ca/\ (forall a,YOH child cr a ->memory t a=memory entry a) /\ (forall i,i=72 \/i=80 ->Yl t cr i=Yl entry cr i) /\ (forall a,w2n m<=w2n a ->memory t a=memory z a) /\ Yeq(w2n cr)(globals entry) /\Yhw entry child(cr+n2w 103)%w/\ ~YIG t) /\ (YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\ Yl entry child 112=panSem.Word m/\Yl entry m 32=panSem.Word ca/\ (forall a,w2n m<=w2n a ->memory entry a=memory z a) /\ (forall a,w2n a<scratchStart ->memory entry a=memory z a) /\ (forall hp,Yn z hp ->Yn entry hp) /\ Yn9 z entry bs tx msg fence first/\Tables entry/\Key entry ca/\ FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals z)(strlit "journal")) /\ reached Yz d(Yh guestFn_frame_open)open_en/\Yj open_en=Yj z/\ Ya open_en(strlit "msg")m/\Ya open_en(strlit "kind")(n2w 2) /\ evaluate(Yh guestFn_frame_open,open_en)=(Some(panSem.Return(ValWord child)),opened) /\ reached Yz d(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals opened/\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ w2n cr+104<=w2n child/\Yjk entry cr ev rec(n2w 2)m/\ Yl entry cr 48=panSem.Word sp/\Yl entry cr 72=panSem.Word(n2w 0) /\ Yl entry cr 80=panSem.Word(n2w 0) /\Yl entry cr 88=panSem.Word ca/\ (forall a,~YKi cr a ->memory entry a=memory opened a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final)).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(YgjN s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower D Site Route U P Time Floor Eq Layout SK Before After M Loss)as(en&ca&z&last&o&m&Init&Loc&Keys&Cm&Kind&Ca&Sc&Ptr&Low&Bound&High&Target&Guard&Tbl&K&Keep&Words&Back&Cases).
exists en,ca,z,last,o,m.
refine(conj Init(conj Loc(conj Keys(conj Cm(conj Kind(conj Ca(conj Sc _))))))).
refine(conj Ptr(conj Low(conj Bound(conj High(conj Target(conj Guard _)))))).
refine(conj Tbl(conj K(conj Keep(conj Words(conj Back _))))).
destruct Cases as[(x&R&Err&Same)|(v&depth&w&R&Ret&Cell&Depth&Reach&Eval)].
- left;exists x;refine(conj(eq_trans R Err)(conj(eq_trans Back Same)_)).
refine(Yog bs tx msg fence first z t(eq_trans Back Same)_).
destruct Init as(a&ev&rec&sender&sp&fp&m0&fin&_&_&_&Earlier&ToEn&_&_&Msg0&_&_&_&_&_&_&_&FpLow&Ord&Room&Parent&Gl&_&_&_&_&Outside&Fr&Sep&Stack&Ta&_&_&_&OldSp&FpAt&Resume&_).
assert(Ptr0:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m0))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
rewrite Keys in Ptr by(cbn[frame_keys List.map List.In];auto 8).
rewrite Ptr in Ptr0;injection Ptr0 as<-.
destruct(Yfq a ev rec Stack)as(top&TopPtr&_&Cap).
rewrite OldSp in TopPtr;injection TopPtr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite High by lia;apply Outside;right;lia. }
refine(Resume z(YghL a en z ev rec m fp Fr Sep Gl Keys FpAt Ord ltac:(lia)Hi Stack)Hi _).
refine(YghK a en z z _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp ToEn Ta Gl FpLow Outside Keep Words _).
split;[intros owns T;exact T|split;[intros;reflexivity|]].
destruct Tbl as(_&_&_&Fields);split;apply Fields;cbn[Qa0.tx_rows List.In];tauto.
- right.
pose proof Init as(a&ev&rec&sender&sp&fp&m0&fin&_&_&_&Earlier&ToEn&_&_&_&_&_&Mark&_&Off&Size&_&FpLow&_&Room&Parent&Gl&From&_&_&_&Outside&Fr&Sep&Stack&Ta&Sender&_&_&OldSp&FpAt&Family).
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
destruct(Yfq a ev rec Stack)as(top&TopPtr&_&Cap).
rewrite OldSp in TopPtr;injection TopPtr as<-.
assert(Ez:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev. }
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur. }
assert(Args:forall key val,List.In key YfT ->Ya en key val ->Ya z key val).
{ intros key val I H;unfold Ya;rewrite(proj2 Loc)by auto;exact H. }
pose proof(Args(strlit "child_mark")_ ltac:(left;reflexivity)Mark)as Sp.
exists v,depth,w,ev,rec,sp.
refine(conj R(conj Ret(conj Cell(conj Depth(conj Ez(conj Cz(conj Sp _))))))).
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Top Site)Reach)as Mz.
rewrite Ret in Eval.
destruct(YghB Yz d z last m ca ev rec sp v Mz Cm Kind Sc Sp(Args(strlit "out_start")_ ltac:(cbn[YfT List.map List.In];auto 8)Off) (Args(strlit "out_size")_ ltac:(cbn[YfT List.map List.In];auto 8)Size)Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Facts).
exists op,opened,child,cr,entry,final,out.
rewrite<-and_assoc;split.
2:rewrite(f_equal(@Yx _)Back:Yx t=Yx last);exact Facts.
destruct Facts as(Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZz input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Empty:empty_word z).
{ exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em. }
assert(Ident:m=m0).
{ rewrite Keys in Ptr by(cbn[frame_keys List.map List.In];auto 8).
rewrite Gl,FLOOKUP_UPDATE in Ptr;cbn in Ptr;injection Ptr as ->;reflexivity. }
subst m0.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNT bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Yn9 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
split.
2:{ refine(conj Fc(conj Bottom(conj Gap(conj Cut(conj Link(conj To(conj Upper(conj Lower(conj Hp _))))))))).
exact(conj Sw(conj Te(conj Ke J))). }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Guard(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper,High by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ refine(YgL a entry bs tx msg fence first sender _ Sender).
exact(proj1(YghK a en z entry _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp ToEn Ta Gl FpLow Outside Keep Words Sw)). }
pose proof(YgjO z bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr m sender ca out D U P(reached_trans _ _ _ _ _ _ Site At)Call TimeE(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as Post.
assert(Start:YzG entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(YgiP input ctxt s0 k lower entry final child cr m out D U P TimeE(reached_trans _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Start Call)as(Active&Continuation&Watch&Extra&ChildMsg).
pose proof(eq_trans(f_equal(@Yx _)Back:Yx t=Yx last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(Above:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yo in I by lia;lia. }
split;[exact Post|split;[exact(Yci z final _ _ _ _ _ _(proj1(proj2 Post))K)|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
assert(Dt:memaddrs t=memaddrs final).
{ rewrite(f_equal memaddrs Back:memaddrs t=memaddrs last),Dl,Df, (YbJ _ _ _ _ At),(YbJ _ _ _ _ Reach);reflexivity. }
assert(Bt:be t=be final).
{ rewrite(f_equal be Back:be t=be last),Bl,Bf, (reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Reach);reflexivity. }
pose proof(Ygfa z bs pl rows n bo arr tx log builder msg fence first final t Exit Dt Bt Post)as Pt.
split;[exact Pt|split;[exact(Yci z t _ _ _ _ _ _(proj1(proj2 Pt))K)|]].
split.
{ assert(H:forall q,w2n sp<=w2n q ->memory t q=memory a q).
{ intros q I;rewrite Above,High by lia;apply Outside;right;exact I. }
exists a;refine(conj Earlier(conj Stack(conj Room(conj Cap(conj H _))))).
destruct Family as(_&Launch&Log&Zero&tail&root&stack&Chain&Nest&Save).
split;[exact Launch|].
pose proof(YghK a en z t _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp ToEn Ta Gl FpLow Outside Keep Words(proj2 Pt))as GuardHeap.
split;[exact GuardHeap|].
exists tail,root,stack;split;[exact Chain|split;[exact Nest|]].
enough(Done:YBT a t ev rec/\YaH t child cr((ev,rec)::tail) /\ Yjk t cr ev rec(n2w 2)m/\ (Yl a ev 216=panSem.Word(n2w 0) ->holds(suspended_output ev cr)(memory t))).
{ destruct Done as(Up&Ch&Lk&Out);destruct GuardHeap as(Reserv&MsgKeep&_).
exact(conj Up(conj Ch(conj Lk(conj(Out Zero)(Save t child cr Ch Up Reserv MsgKeep(Out Zero)))))). }
refine(YghJ a entry t ev rec tail root stack child cr m sp Chain Nest Fr Sep Log Cap Gap H _ _ Record SavedMark Output _ _).
- unfold YF;rewrite(f_equal snd Exit:globals t=globals final);exact Active.
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- now rewrite Memory.
- unfold Yl;rewrite Memory;exact Extra. }
unfold YF;rewrite(f_equal snd Exit:globals t=globals final).
split;[exact Active|split;[exact Continuation|]].
split;[unfold Yl;rewrite Memory;exact(eq_trans ChildMsg Link)|].
split;[unfold Yl;rewrite Above;[exact Target|rewrite Yo by lia;lia]|].
split;[now rewrite Memory|split;[unfold Yl;rewrite Memory;exact Extra|]].
refine(conj Above(conj Order(conj Fresh _))).
intro Bad.
exact(YgjK input ctxt s0 k lower op opened entry final child cr m out D U P(reached_trans _ _ _ _ _ _ Site Path)ltac:(change(YZ(Yj op));now rewrite E)Msg Tag Open(reached_trans _ _ _ _ _ _ Site At)G Act C Other Fc Bottom Gap Link Start Call TimeE(YgLp t final Exit Bad)).
Qed.
End Entry.
End QbgR.
Module QbgS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QXM QgL Qbbo Qbc0 QbgO QbgR Qbfu QDp Qas QT Qan QaF Qaa FrameIterationWork QaG Qah QaE QQ Qa9 Qac Qai QJ QaV Qab QY QN Qdf QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Theorem YgjQ input ctxt s0 k d kb h t second r lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ~Ye2 bs tx msg fence first t ->mapped h ->Ygj9 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->False.
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After Lost M Loss.
destruct(YgjP s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower D Site Route U P Time Floor Eq Layout SK Before After M Loss)as(en&ca&z&last&o&m&_&_&_&_&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_& [(ex&_&_&L)| (v&depth&w&ev&rec&sp&R&_&_&_&_&_&_&open_en&opened&child&cr&entry&final&out& (_&_& (Tb&_) &K& (a&Earlier&_&_&_&_&Launch&Heap&tail&root&stack&Chain&Nest&Up&Ch&Link&Output&Saved) &_&_&Child&Target&_) & (_&_&_&Room&_) &_)]).
- contradiction.
- apply Lost.
destruct Launch as(_&_&_&Links).
destruct Heap as(_&_&Marks).
destruct Link as(_&_&_&Frame).
destruct Up as(High&Keep&_&Slots).
refine(conj _(conj Marks(conj Saved _))).
+intros q Act;pose proof(proj1 Ch)as E;unfold YF in Act,E;rewrite E in Act;injection Act as<-.
exists m,ca;refine(conj Child(conj Target(conj(or_intror K)(or_intror _)))).
rewrite Yo by lia;lia.
+refine(YgX6 a t ev rec tail root stack child cr Chain Nest Ch _(Slots 112 ltac:(cbn;tauto))_ Links).
*intros q([(i&Small& ->)|Above] &_);[apply Keep;lia|exact(High q Above)].
*intros _;now rewrite Child,Frame.
Qed.
Theorem YgjR input ctxt s0 k sys lower kb y:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yy8 s y(YgjA s bs pl rows n bo arr tx log buf address msg fence first lo) ->False.
Proof.
intros D start main Sys Iter U P Time Floor Layout SK Before After(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run&Case&End).
destruct Case as(_&Lost&Cases).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(YaP _ _ _ _ Hit)as Clock.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)as Mh.
destruct Cases as[(Op&Loss)|(Op&Loss)];rewrite Op in Path.
- exact(YgjQ input ctxt s0 k _ kb h t false r lower D At Path U P ltac:(lia)Floor eq_refl Layout SK Before After Lost Mh Loss).
- exact(YgjQ input ctxt s0 k _ kb h t true r lower D At Path U P ltac:(lia)Floor eq_refl Layout SK Before After Lost Mh Loss).
Qed.
End Entry.
End QbgS.
Module QbgT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qbc0 Qpo QeQ QmI QbgO QbgF QbgS Qbfz Qbfu QbgE QDp QbWT QcI Qas QT Qan FrameIterationWork Qa4 Qah Qcm QaE Qos Qbq QaR QQ QaH Qa9 Qb6 Qac Qai QJ QY QN QG Qay QdJ Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgjS input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb(x y:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log -> (forall en,reached QG.entry_call start Yb8 en ->cut<=clock en ->YZ en) ->Yrc head cut -> (forall z,Qbq.driver_prefix head z ->cut<clock z ->Yb7 z tx/\ log_ready z bs tx msg fence first/\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb) ->let H:=fun z=>Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo z/\ YbZ start z/\Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)in Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->cut<=clock y ->clock y<clock x ->H x ->H y ->Ye2 bs tx msg fence first(dec_clock x) ->~Ye2 bs tx msg fence first y ->Yal bs tx ->Yy8(dec_clock x)y(Ygid bs tx msg fence first) ->False.
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Earlier H Path On Run Low Less(Sep&Bank&J)Post Old Bad Order Launch.
destruct(Earlier x Path ltac:(lia))as(Fields&Logs&Layout).
pose proof(reached_trans _ _ _ _ _ _ Route(Ycl head x Path))as Loop.
destruct(Yfe x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(reached_trans _ _ _ _ _ _ Sys Iter)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mx.
pose proof(Ygi0 bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower x kb D U P Sys Iter Time Floor Key Before After(Arena x(reached_trans _ _ _ _ _ _ Sys Loop)ltac:(lia))Layout Sep Bank J Fields Old Logs)as Setup.
assert(Tick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout).
refine(YgjR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb y D Sys Iter U P Time Floor Tick Order Before After _).
refine(YgjC(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb D Sys Iter U P Time Floor Order Before After Tick y start(proj1 Post)Bad _).
refine(Ygir bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)y Mx _).
refine(Ygik bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)y Setup _).
exact(Ygih(dec_clock x)y bs tx msg fence first Mx Launch).
Qed.
End QbgT.
Module QbgU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeU BBCopy Qjc Qlz QbYo Q71 QbI3 QXU QbaZ QbI9 QbSz QbaY QbT4 QbT5 QCi Q8L QbWQ QbI2 QbYn Qbaa QN4 Qbdg QbHy QbWj Qq0 QbDP Qsa Qas QfX QZ QT Ql8 QU Qky Qod Qaw Qf6 QdZ QiH QbIA Qan QaF Qaa Qao QaG QcV QbE Qah QqO Qzn QaE QaU Qfs Qbn QsY QdH QdD QjZ QQ QbM Qa9 Qbz Qbd Qff QeY QhK QxJ Qac Qai Qaz Qcn Qaq QJ QaV QbD Qab Qaj QsB QgH Qbk QY QN QbH2 Qkl QKi Qds QG Qap QdS Qay QfN Qae Qak Qar Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import Parameters.
Import SourceSemantics.
Import extra.
Definition YUM(ev rec addr:word 64):=saved_slot ev rec addr/\YNO ev addr/\w2n rec<=w2n addr/\ addr<>(ev+n2w 32)%w/\addr<>(ev+n2w 40)%w.
Lemma YgjT {F} stmt(h s t:state 64 F)ev rec fuel r bs tx msg fence first addr:Yeh(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YUM ev rec addr ->evaluate(stmt,s)=(r,t) ->YaZ r ->Ylr h s bs tx msg fence first ev rec addr ->Ylr h t bs tx msg fence first ev rec addr.
Proof.
intros Static M Fr Gap(Cls&_)Run Flow(R&Cell).
exact(conj(YgM6 stmt h s t ev rec fuel r _ _ _ _ _ Static M Fr(proj1(proj1 Cell))Run Flow R) (YgcK stmt s t ev rec fuel r addr _ Static M Fr Gap Cls Cell Run Flow)).
Qed.
Lemma YgjU {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydc ls rt ->evaluate(Ydc,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->YUM ev rec addr ->Ylr o x bs tx msg fence first ev rec addr ->Ylr o t bs tx msg fence first ev rec addr.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqo u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros(_&_&Rx&N32&N40) (R&_&Bank&Cell).
split.
- refine(Yqz o x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(Yt7 x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yn;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|exact(eq_trans(Hz addr Rx N32 N40)Cell)]].
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 ->Yl t ev i=Yl x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
intros p c P C;rewrite B in P,C by auto;exact(Bank p c P C).
Qed.
Theorem YgjV input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yae h ev ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YUM ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ylr h t bs tx msg fence first ev rec addr \/YA4(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yae u ev/\YZ u/\ Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ylr h u bs tx msg fence first ev rec addr/\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P Clear Lo Cell Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Zero:Yfm h h bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof Clear as(Cls&Unt&Rx&_).
destruct(YgUZ h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|split].
- exact(YXk h h t _ _ _ _ _ H Zero).
- exact(YgRP h t ev rec addr _ Fr Unt Cell(proj1(proj1(proj1(proj2 Done))))K). }
assert(W3:Ylr h u3 bs tx msg fence first ev rec addr).
{ split;[exact(YXk h h u3 _ _ _ _ _ H3 Zero)|].
exact(YgRP h u3 ev rec addr _ Fr Unt Cell(proj1(proj1(proj1(proj2 B3))))K3). }
assert(Ch:Yeh(effect_function YcP 2)Yfb=true/\ keeps_local(strlit "addr")Yfb=true/\keeps_local(strlit "acc")Yfb=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlG _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(watch_frame h l3 t _ _ _ _ _ _ _ _ F3(YgjT Yfb h u3 l3 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Lf W3)). }
apply(Ygq h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YPm h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfb 2 _ Cc M3 B3 E Lf). }
pose proof(YgjT Yfb h u3 u4 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Logic.I W3)as W4.
pose proof(Yue u3 u4 h root stack ev rec tail l bs tx msg fence first Yfb 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrM Yfb u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytl Yfb u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(Yfb,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeN _(Yfb,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlG _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YffL u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGC u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YJF start u4 lower(strlit "acc")M0(Yac _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Reg5.
pose proof(YgUa u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as High.
destruct(YMo u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ys7 Yfb u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydi u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGC,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
split;[exact(Yqz h u4 u5 _ _ _ _ _(proj1 W4)Reg5)|].
apply(YPK u4 u5 ev rec addr _ Fr Gap Rx(proj2 W4)(proj1(proj1 I5))).
intros x A;apply High;change(w2n Yy)with scratchStart;lia.
Qed.
Theorem YgjW input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Yae h ev ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YUM ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ylr h t bs tx msg fence first ev rec addr \/YA4 fb h ev(strlit "warm_after_charge") /\YA4 fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAe u/\mapped u/\Yae u ev/\YZ u/\ Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ylr h u bs tx msg fence first ev rec addr/\ evaluate(YAe,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Clear Lo Cell Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgjV input ctxt s0 k Ytw h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ left;exact Done. }
unfold Ytw in S,Rx.
destruct(YlG _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDR x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YyE x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydi x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgjU start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
destruct(Y3j start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygq h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaI in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yee y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yiz _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypy(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygq h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaP _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgUc input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After(proj1(proj1(proj1(proj2 Ben))))RM CodeCache Idx Order Kaddr Hi Fit Body)as RegZ.
pose proof(YgRO input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D(reached_trans _ _ _ _ _ _ Sys CodeSite)U P(N.le_trans _ _ _ Time Ct)Sponge N(proj1(proj2 Ben))RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
destruct(Yfeu input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(Yfd2 input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
assert(WatchZ:Ylr h z bs tx msg fence first ev rec addr).
{ split;[exact(Yqz h en z _ _ _ _ _(proj1 WatchEn)RegZ)|].
exact(YPK en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 WatchEn) (proj1(proj1(proj1(proj2 Bz))))HighZ). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygq h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|]]].
exact(conj(watch_frame h z u _ _ _ _ _ _ _ _ eq_refl WatchZ)(conj Tail(eq_trans F Ft))).
Qed.
Lemma YgjX {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r addr:YUM ev rec addr ->Ylr h x bs tx msg fence first ev rec addr ->panSem.code x=Yi ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yae x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yae z ev/\Ylr h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk6 _(YkE 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNf x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfNy x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yfq x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
split;[exact(YXk h x z _ _ _ _ _(conj G(conj D(conj B Low))) (proj1 Watch))|].
exact(YPK x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 Watch) (proj1(proj1(YffO x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)))High). }
split;[exact N|split;[exact(YffO x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YUn x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Lemma YgjY {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r addr:YUM ev rec addr ->Ylr h x bs tx msg fence first ev rec addr ->mapped x ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yae x ev -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yae u ev ->copy_span u ev args) ->evaluate(YAe,x)=(r,z) ->Yah r ->Ya7 z ev rec/\Ylr h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch M B Buf Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yae u ev/\Ylr h u bs tx msg fence first ev rec addr).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);split;[exact(Y7g h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)|].
split;[exact(Yee s t ev E Fp)|split].
- exact(YXk h s t _ _ _ _ _(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) (proj1 G)).
- exact(cellP_data s t ev rec addr _ E(proj2 G)). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeh Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgjX u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o addr Clear K(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(Yvj copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlG _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Watch))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Watch))E Logic.I)as(I&_&K).
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yeh(effect_function YcP 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YPm h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(YgjT copy_pc h y z ev rec 3 r _ _ _ _ _ addr CheckPC My Fr Gap Clear R Lf K).
Qed.
Theorem YgjZ input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yer h ->Yae h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YUM ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ylr h y bs tx msg fence first ev rec addr.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Clear Lo Cell Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgjW input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Sys Site Time Order Bh Live Floor U V Before KeyGap After Clear Lo Cell Run Good Ty)as[(Done&Saved)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&Tail&Frame)].
- exact Saved.
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yae v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9G h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgDx h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgjY u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r addr Clear Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(watch_frame h last y _ _ _ _ _ _ _ _ Frame Cl).
Qed.
Theorem Ygja input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yer s ->Yae s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeZ s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YUM ev rec addr ->Ye9 ev rec addr ->cellP s ev rec addr(memory s addr) ->Yfm s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=60).
assert(Byte:List.In op YCf)by(unfold op;cbn;auto 8).
set(en:=YaY s(n2w op)).
pose proof(YiG _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuQ op))h ->Yj h=Yj s ->evaluate(Yh(YuQ op),h)=(r,y) ->Yah r ->Ylr s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(YkH s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yhl s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yee s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:Yer h).
{ intros child A;change(Yzr(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
assert(E:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite E;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YgjZ input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After Clear Lo Ch Run Good)as(Reg&Cy).
split;[|now rewrite E in Cy].
refine(Yqz s h y _ _ _ _ _(Yvp s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Ylr s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main sys en z op _ _ ret(YG6 op Byte)(YG5 op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main sys en z op _ _ exn(YG6 op Byte)(YG5 op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaC YE Yz s)as(kk&W).
destruct(Yg2 s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(Reg&_&_&Keep).
split;[exact(Yvp s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg&Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(Yvp s u t _ _ _ _ _ End _).
refine(Yqz s z u _ _ _ _ _ Reg _).
destruct(Yux entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(Yt7 z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End QbgU.
Module QbgV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbb6 Qbdb Qlz Q3x Qbad Qbaq Qbdd Qbbr QmI Qbfu Qbap Q8s Qbdh QbgU Qbdg Qbbn QDp Qas QZ QT Qan QaF Qaa QaG Qzy QaE Qos QsY Qbd Qai QJ QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem Ygjb input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf) (ws&item&items&_&_&_&_&_&_&Rows)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(Ygc9 input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt&_&Obs) &_) &_&et&rt&atab&ktab&_&_&_&Stt&_&_&Links).
pose proof(proj1(proj1 Xt))as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
pose proof(YgV0 input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as Records.
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1(proj1 Xt))Obs _ _ _ _ _ Saved).
- apply Y4z.
exact(YgcC input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
- intros i I;destruct I as[<-|I].
+exact(proj1(proj2 Records)).
+refine(YXu s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j Choice;destruct(YgcR s ev rec j Fr Gap Live Choice)as(Cls&Hand&Unt&Rx&Cell).
exact(YgVS input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _ D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call).
- intros i Choice;destruct(YBl ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
exact(YgcQ input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak a D Kind Root Site U P Time Floor Order N Lo J Ix L Slot Hand Unt ltac:(lia) (YLh s ev rec a _ Slot(conj Live eq_refl))Fetch Call).
- destruct(YkL s ev rec 112 Fr Gap Live eq_refl)as(Cls&Hand&Unt&Rx&Cell).
exact(YgVS input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _ D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call).
- exact(proj2(proj2 Records)).
Qed.
Theorem Ygjc input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yer s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YgE1 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt&_&Obs) &_) &_&et&rt&atab&ktab&_&_&_&Stt&_&_&Links).
pose proof(proj1(proj1 Xt))as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;apply Yo;pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
change(dimword 64)with 18446744073709551616;lia. }
assert(Watch:forall j,j=168 \/j=176 ->Yfm s t bs tx msg fence first/\Yl t ev j=Yl s ev j).
{ intros j Choice;destruct(YgcR s ev rec j Fr Gap Live Choice)as(Cls&Hand&Unt&Rx&Cell).
refine(YgUh input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _ D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After(conj Cls(conj Unt(conj Rx _)))Hand Cell).
split;intro Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia. }
pose proof(YgV2 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as Records.
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1(proj1 Xt))Obs _ _ _ _ _ Saved).
- apply Y4z;exact(proj1(Watch 168(or_introl eq_refl))).
- intros i I;destruct I as[<-|I].
+exact(proj1(proj2 Records)).
+exact(YXu s t ev msg(proj2(proj2 L))Links(fun j H=>proj2(Watch j H))i ltac:(cbn in I;lia)).
- intros i Choice;destruct(YBl ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YUM ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
split;intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia. }
exact(proj2(Ygja input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak a D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand(YLh s ev rec a _ Slot(conj Live eq_refl)))).
- destruct(YkL s ev rec 112 Fr Gap Live eq_refl)as(Cls&Hand&Unt&Rx&Cell).
refine(proj2(YgUh input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _ D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After(conj Cls(conj Unt(conj Rx _)))Hand Cell)).
split;intro Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
- exact(proj2(proj2 Records)).
Qed.
End QbgV.
Module QbgW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import Qbw QeU QbOZ QbOa QbSo QLz Qbdg Qbbs Qq0 QZ QT QU Qf6 QdZ Qe0 QbW QiH QdU Qem QaF Qaa Qao Qb9 QfB QaG QbE Qzn QaU QCS Qbn QbDh QAe QbDk QbDX QQ Qbz Qax Qbd QhK QB6 Qac Qaz QeL QbSk Qaq QJ QbD Qab Qaj QaS QgH QY QN QbAV QG Qap QdS Qkj QfN Qak Qar Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Definition Ygjd(ev rec a:word 64):= (exists off,off<104/\a=(rec+n2w off)%w) \/w2n ev<=w2n a.
Lemma Ygje {F}(s:state 64 F)ev rec:YH ev ->scratchStart<=w2n rec ->YcF s ev rec ->Yjl s ev(Ygjd ev rec).
Proof.
intros Fe Rlo(tab&keys&nodes&ord&cap&size&stride&P136&Rd&Order&Own&Rb&Lh&Cl).
pose proof Order as(O1&O2&O3&O4&O5).
destruct Own as(l&data&count&c&L88&Words&Sl&Lp&Pos&Fit&Span&Disj).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Lh l L88)as Lt.
pose proof(w2n_lt l)as Ll.
exists l,data,count,c;split;[exact L88|split;[exact Words|split;[exact Sl|split;[exact Lp|split;[exact Pos|split;[exact Fit|split;[exact Span|]]]]]]].
assert(Ro:forall off,off<104 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yo;change(dimword 64)with 18446744073709551616 in*;lia).
assert(Lo:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i)by(intros i I;apply Yo;cbn in I;change(dimword 64)with 18446744073709551616 in*;intuition lia).
assert(Small:c<dimword 64)by(change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Cl l data c L88(proj1 Words)(proj2(proj2 Words))Small)as(S1&S2).
intros a X W;destruct W as[(i&Ii& ->)|(Dlo&Dhi)];destruct X as[(off&Off&E)|Hi].
- apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
- rewrite Lo in Hi by assumption;cbn in Ii;intuition lia.
- subst a;rewrite Ro in*by assumption.
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Low|High].
+destruct(S2 Low(c-1)ltac:(lia))as((hp&_&End&Limit) &_).
change(w2n Yy)with scratchStart in Limit;lia.
+specialize(S1 High);lia.
- lia.
Qed.
Lemma Ygjf {F}(s t:state 64 F)ev rec l:Yjl s ev(Ygjd ev rec) ->Yl s ev 88=panSem.Word l ->Yl t ev 88=panSem.Word l -> (forall i,List.In i[0;8;16] ->Yl t l i=Yl s l i) ->Yjl t ev(Ygjd ev rec).
Proof.
intros(l0&data&count&cap&Old& (V0&V8&V16) &Rest)L T Keep.
rewrite L in Old;injection Old as<-.
exists l,data,count,cap;split;[exact T|split;[|exact Rest]].
split;[rewrite Keep by(cbn;auto);exact V0|split;rewrite Keep by(cbn;auto);assumption].
Qed.
Definition Ygjg {F}(en:state 64 F)ev rec l a(s:state 64 F):=Y5X en ev rec l s/\Yjl s ev(Ygjd ev rec) /\memory s a=memory en a.
Lemma Ygjh {F}(start en:state 64 F)ev rec l a:mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->forall site f args,YfPF f=true ->YN site f args ->YcR(Yh guestFn_op_log)en(Ygjg en ev rec l a)site f args.
Proof.
intros Ms Root M Fe Gap Slot site f args B Here x p ls rt r t At(Meter&Own&Old)Enter Body Fl.
pose proof(Yfza start en ev rec l Ms Root M Fe Gap site f args B Here x p ls rt r t At Meter Enter Body Fl)as Mt.
split;[exact Mt|].
destruct Meter as((Sx& (Low&_) &Pl&L) &Bf&Ba&_).
pose proof(proj2(proj2(proj2(proj1 Mt))))as Lt.
pose proof(proj1 Ms)as Cs.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Header:(forall i,List.In i[0;8;16] ->Yl t l i=Yl x l i) ->Yjl t ev(Ygjd ev rec))by exact(Ygjf x t ev rec l Own L Lt).
assert(Same:memory t=memory x ->Yjl t ev(Ygjd ev rec) /\memory t a=memory en a).
{ intro Mem;split;[apply Header;intros;unfold Yl;now rewrite Mem|now rewrite Mem]. }
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->Yjl t ev(Ygjd ev rec) /\memory t a=memory en a).
{ intros Name.
assert(Se:YcP f=true)by(destruct Name as[->|[->| ->]];reflexivity).
split.
2:{ exact(proj2(YgXF _ en ev rec a _ M Fe Gap(or_introl(proj2(proj2 Slot)))site f args Se Here x p ls rt r t At(conj Sx Old)Enter Body Fl)). }
apply Header.
destruct Own as(l0&d&n&c&P&_&_&Top&_);rewrite L in P;injection P as<-.
intros i I.
assert(A:w2n(l+n2w i)%w=w2n l+i)by(apply Yo;pose proof(w2n_lt ev);cbn in I;intuition lia).
assert(K:YmS ev rec(l+n2w i)%w).
{ split;[right;lia|intros j J E;apply(f_equal w2n)in E;rewrite A,Off in E by(cbn in J;intuition lia);cbn in I;intuition lia]. }
assert(Bank:YuS x ev(l+n2w i)%w).
{ intros base cap H T;destruct(Pl base cap H T);cbn in I;intuition lia. }
exact(proj2(proj2(YDC _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
}
apply Ym0 in B;cbn in B.
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- apply Stack;auto.
- exact(Same(proj1(YAm x t _ args p ls rt r YfOo(proj1 Mx)Enter Body))).
- apply Stack;auto.
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfOW _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Yez Look)as(bytes& -> &Arg& ->).
destruct(YdX(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1&_&_&_&_&Mem&G).
exact(Same Mem).
- set(u:=set_locals ls(dec_clock x))in*.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqo u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
destruct Slot as(Lo&Hi&_).
split.
+apply Header;intros i I;unfold Yl.
destruct Own as(l0&d&n&c&P&_&_&Top&_);rewrite L in P;injection P as<-.
assert(A:w2n(l+n2w i)%w=w2n l+i)by(apply Yo;pose proof(w2n_lt ev);cbn in I;intuition lia).
apply Hz;[lia|..];intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;cbn in I;intuition lia.
+rewrite<-Old;apply Hz;[exact Lo|..];intro Eq;subst a;rewrite Off in Hi by lia;lia.
- exact(Same(proj1(YAm x t _ args p ls rt r YfOp(proj1 Mx)Enter Body))).
- apply Stack;auto.
Qed.
Lemma Ygji {F}(en x t:state 64 F)ev rec l a:YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->globals t=globals x -> (forall b,scratchStart<=w2n b ->memory t b=memory x b) ->Ygjg en ev rec l a x ->Ygjg en ev rec l a t.
Proof.
intros Fe Gap(Lo&_)G K(Meter&Own&Old).
pose proof(YgCp en x t ev rec l Fe Gap G K Meter)as Mt.
pose proof(YcS x ev rec(proj1(proj1 Meter)))as Low.
destruct(proj2(proj1 Meter))as((H&_) &_&L).
split;[exact Mt|split;[|rewrite K by lia;exact Old]].
refine(Ygjf x t ev rec l Own L(proj2(proj2(proj2(proj1 Mt))))_).
destruct Own as(l0&d&n&c&P&_&_&Top&_);rewrite L in P;injection P as<-.
intros i I;apply K;rewrite Yo by(pose proof(w2n_lt ev);cbn in I;intuition lia);lia.
Qed.
Lemma Ygjj {F}(start en:state 64 F)ev rec l nt gas height a:mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->saved_slot ev rec a ->YF en ev ->YZ en ->Yl en ev 16=Word height ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->Yej(Yh guestFn_op_log)en(Ygjg en ev rec l a)(Yh guestFn_op_log).
Proof.
intros Ms Root M Fe Gap Nt Bound Slot Ev(hp&fp&sp& (H&_) & (_&Hi&_))Height G Gas.
assert(Al:YaK(w2n hp)(globals en))by(exists hp;split;[exact H|split;[lia|exact Hi]]).
apply(YfPt en nt(w2n hp)ev gas height _ M Nt Bound Al Fe Ev Height G Gas).
- intros x y Eq _ _;exact(Ygji en x y ev rec l a Fe Gap Slot(f_equal snd Eq) (fun a _=>f_equal(fun m=>fst m a)Eq)).
- intros x y Eq _ _ Keep;exact(Ygji en x y ev rec l a Fe Gap Slot Eq(fun a A=>Keep a(or_intror A))).
- exact(Ygjh start en ev rec l a Ms Root M Fe Gap Slot).
- intros x r y R Lx Run Flow.
destruct(YgCh en x y _ ev r M(proj1(proj1(proj1(proj1(proj1 Lx)))))R Run Flow)as(u&z&entry&rv&E&Lg&Mu&Pre&Exec&Post).
assert(Lu:Ygjg en ev rec l a u)by(change(Ygjg en ev rec l a(Yj u));rewrite Pre;exact Lx).
change(Ygjg en ev rec l a(Yj y));rewrite Post.
destruct Lu as(Meter&Own&Old).
split;[exact(YfzY en u z ev rec l entry rv Mu Fe Gap E Lg Meter Exec)|].
pose proof(YcS u ev rec(proj1(proj1 Meter)))as Rlo.
destruct(proj1(proj2(proj2 Meter)))as(cursor&fb&sb& (Hc&_) & (_&Lim&_)).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Band:forall b,Ygjd ev rec b ->w2n b+8<=w2n cursor \/scratchStart<=w2n b).
{ intros b[(i&I& ->)|Hi'];right;[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia)|];lia. }
destruct(Yf83 u z ev entry cursor rv(Ygjd ev rec)Mu Fe Hc Lim Band ltac:(right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia)Own E Lg Exec)as(T&Keep).
split;[exact T|rewrite<-Old;apply Keep;left;destruct Slot as(_&_&i&I& ->);exists i;split;[lia|reflexivity]].
Qed.
Local Opaque dispatcher.
Theorem Ygjk {F}(start a out:state 64 F)root stack ev rec tail l op gas height addr:mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yae a ev ->YZ a ->Yl a ev 16=Word height ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->YdK a ev ->saved_slot ev rec addr ->Ye9 ev rec addr ->evaluate(Yz,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intros Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Slot Hand Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
set(P:=fun z:state 64 F=>YaB z ev rec/\memory z addr=memory a addr).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y).
{ intros x y SF(B&G);split;[exact(YeA x y ev rec(f_equal(@Yx _)SF)B)|now rewrite(f_equal(@memory 64 F)SF:memory y=memory x)]. }
set(en_d:=YaY a(n2w op)).
pose proof(YiG _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfQ0 en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yj en=Yj a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(Ygk a en root stack ev rec tail l N MG Dom Lx)as Xen.
pose proof Xen as(Sen&Pen&_).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yae en ev)by exact(Yee a en ev MG Bf).
assert(Baen:YZ en)by(unfold YZ,YaI in*;rewrite G;exact Ba).
assert(H16e:Yl en ev 16=Word height)by(unfold Yl in*;rewrite Mem;exact H16).
assert(G64e:Yl en ev 64=Word gas)by(unfold Yl in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y5X en ev rec l en).
{ split;[exact(conj Sen(YfzX en ev rec tail l Fe Xen))|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(YnH a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))))|apply N.le_refl]. }
pose proof(Ygjj start en ev rec l _ gas height addr Ms Root Men Fe Gap Nt Nb Slot Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaZ o)by(destruct o;[exact Fl|contradiction Fl]).
pose proof(Ygje en ev rec Fe(YcS en ev rec Sen)(proj1 Pen))as Own.
destruct(PP en o zz(reached_root _ _)(conj L0(conj Own eq_refl))Body Lf)as(((Sz&_) &_) &_&Keep).
split;[exact Sz|now rewrite Keep,Mem]. }
destruct(YaC YE Yz a)as(kk&W).
destruct(Yg2 a out(n2w op)kk(proj1 M)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Transfer z _ Run Logic.I)).
- destruct(Transfer z _ Run eq_refl)as(((Ev&Cur&Empty&_) &_) &Keep).
pose proof(YI _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&K).
rewrite(f_equal(@memory 64 F)End:memory out=memory u),(K addr Hand);exact Keep.
Qed.
End QbgW.
Module QbgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbXF QbSo QbSr Qqq Qpo QmI Qbfu Qb3 Qbbd QbgW Qbdg Qbbn QcI Qem Qcl QaF Qaa QaG QbE QQ Qbz Qbd Qac QAt QJ Q3o QN Qat QG Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Ygjl(start en u:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):mapped start ->reached QG.entry_call start Yz en ->YZ en ->log_ready en bs tx msg fence first ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo en ->YbZ start en ->Yer en ->160<=w2n op<=164 ->eval en Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,en)=(None,u) ->Ye2 bs tx msg fence first en ->Ye2 bs tx msg fence first u.
Proof.
intros M R Arena Res Sep Bn Copy Hit Fetch Call Saved.
pose proof(path_mapped _ _ _ _ M R)as Men.
destruct Sep as(((B&Xs) &_) & (P&Rt&_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Buf:Yae en ev).
{ destruct Bn as(e&r&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
destruct(Yvw en ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybt en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdK en ev)as Al.
destruct(YgCr start en u root stack ev rec tail l(w2n op)_ _ M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St&Obs) &_).
assert(Pen:Yu1 en ev rec[])by(split;[exact(proj1(proj1(proj2 X)))|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]).
assert(Tail:YVH en ev[])by(intros l' d c _ _ _ _ _ p r b len[]).
pose proof(Res ev Ev)as ResE.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
assert(Pass:Ycb en u bs tx msg fence first).
{ intros owns O.
pose proof O as(hp&_&_&_&Ptr&_&Hi&_).
pose proof(YgD8 en ev rec[]l bs tx msg fence first hp owns Pen(proj2(proj2(proj2 X)))ResE Tail O Ptr Hi)as Storage.
destruct(Y8f start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_&Bs&Ts&Keep&_&stop&Top&Alg&Span).
apply(Yewi en u bs tx msg fence first hp stop owns O Ptr Top Alg Span Bs Ts Dom Be).
intros old fresh warm Bl Tr W G a A;apply Keep;left;exists old,fresh,warm;auto. }
pose proof Rt as(hp&old&fresh&warm&Layout).
pose proof Layout as(Ptr&_&Hi&_&_&_&Top&First&_&_&Bl&Tr&W&Gr&_).
pose proof(YgD8 en ev rec[]l bs tx msg fence first hp P Pen(proj2(proj2(proj2 X)))ResE Tail Rt Ptr Hi)as Storage.
destruct(Y8f start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_&_&_&Keep&Fields&stop&End&_&Span).
refine(Yghf en u ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1 St)Obs Pass _ _(Fields 112(or_introl eq_refl))_ Saved).
- intros i I;apply Keep;left;exists old,fresh,warm;refine(conj Bl(conj Tr(conj W(conj Gr _)))).
right;right;left;unfold YC;cbn in I;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros i Choice;refine(Ygjk start en u root stack ev rec tail l(w2n op)_ _ _ M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al _(proj2(YBl ev rec i Fe Gap Choice))Call).
unfold saved_slot;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]].
- refine(proj2(YgMx en u tx msg hp stop Ptr End(proj1 Span)Dom Be _)).
intros p Word;apply Keep;left;exists old,fresh,warm;refine(conj Bl(conj Tr(conj W(conj Gr _)))).
destruct(YgWW en bs tx msg fence first hp old fresh warm P Layout p Word)as[A|[A|[A|(r&b&len&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
Qed.
End QbgX.
Module QbgY.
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
Import Qbfs Qbfu FrameIterationWork Qa4 Qbq QaR Qb6 QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Inductive driver_slice(z:S):S->Prop:= |slice_end:driver_slice z z|slice_step x y:Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->driver_slice z y ->driver_slice z x.
Lemma Ygjm z x y:driver_slice x z ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->driver_slice y z.
Proof.
intros Path On Run;induction Path as[|a b A B _ IH].
- exact(slice_step y x y On Run(slice_end y)).
- exact(slice_step y a b A B IH).
Qed.
Lemma Ygjn z x:driver_slice z x ->clock z<=clock x.
Proof.
intros Path;induction Path as[|a b A B _ IH];[lia|].
pose proof(evaluate_clock _ _ _ _ B)as Le;change(clock b<=clock a-1)in Le;lia.
Qed.
Lemma Ygjo head a b:Qbq.driver_prefix head a ->Qbq.driver_prefix head b ->clock b<=clock a ->driver_slice b a.
Proof.
intros P Q;induction P as[|x y Trace IH On Run];intro Bound.
- clear Bound;induction Q as[|x y Trace IH On Run];[constructor|exact(Ygjm _ _ _ IH On Run)].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Yfe x On)as(w&_&_&Pos).
specialize(IH ltac:(lia));inversion IH as[|a' b' A B Rest];subst;[lia|].
rewrite Run in B;injection B as<-;exact Rest.
Qed.
Section Loss.
Context(bs tx msg fence first:word 64).
Local Abbreviation Live:=(Ye2 bs tx msg fence first).
Definition Ygjp head hi lo:Prop:=exists x y,Qbq.driver_prefix head x/\Yan Yar x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yar y=true/\ lo<=clock y/\clock y<clock x/\clock x<=hi/\Live(dec_clock x) /\~Live y.
Theorem Ygjq head a b:Qbq.driver_prefix head a ->Qbq.driver_prefix head b ->clock b<=clock a ->Yan Yar b=true ->YghU bs tx msg fence first a ->~Live(dec_clock b) ->Ygjp head(clock a) (clock b).
Proof.
intros P Q Bound End Seed Fail.
pose proof(Ygjo head a b P Q Bound)as Slice.
pose proof(Yghc bs tx msg fence first a Seed)as Ready.
clear Seed Bound;remember(clock a)as hi;assert(Upper:clock a<=hi)by lia;clear Heqhi.
induction Slice as[|x y On Run Tail IH].
- exact(False_rect _(Fail(Yog bs tx msg fence first b(dec_clock b)eq_refl Ready))).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Yfe x On)as(w&_&_&Pos).
destruct(classic(Live y))as[Good|Bad].
+exact(IH(Qbq.prefix_next head x y P On Run)Good ltac:(lia)).
+assert(Less:clock y<clock x)by lia.
exists x,y;refine(conj P(conj On(conj Run(conj _(conj(Ygjn b y Tail) (conj Less(conj Upper(conj(Yog bs tx msg fence first x(dec_clock x)eq_refl Ready)Bad)))))))).
inversion Tail;subst;assumption.
Qed.
End Loss.
End QbgY.
Module QbgZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import Qbbi Qbbn Qb3 QP8 QfB QbN Qa3 QhM Qpz Qnl Qvy Qcn Qgz Qbz QZ QaG.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma Ygjr(s:S)parent prev bs tx msg fence first:let u:=YfO s parent prev in Ycb s u bs tx msg fence first/\ Ycb u s bs tx msg fence first.
Proof.
intros u.
assert(Keys:forall k,List.In k Yzf ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold u,YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity. }
split;intros owns Rt.
- exact(Yje s u _ _ _ _ _ _ Rt eq_refl eq_refl Keys(fun _ _=>eq_refl)).
- exact(Yje u s _ _ _ _ _ _ Rt eq_refl eq_refl(fun k I=>eq_sym(Keys k I)) (fun _ _=>eq_refl)).
Qed.
Theorem Ygjs(s t:S)child top parent prev tail root stack bs tx msg fence first:YaH s child top((parent,prev)::tail) ->nested_frames root stack((parent,prev)::tail) ->YyU s tail ->Ya7 t parent prev ->Yei s t parent prev ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) -> (forall i,i=72 \/i=80 ->Yl t prev i=Yl s prev i) ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros Chain N Full St Obs Pres Msg Words Saved.
set(u:=YfO s parent prev).
assert(C:YaH u parent prev tail).
{ split;[unfold u,YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold u,YfO;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
apply(YhF s u _ _ _ eq_refl).
destruct Chain as(_&_&Sp);inversion Sp as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest&Eq);injection Eq as<- <- <-;exact Sub. }
destruct(Ygjr s parent prev bs tx msg fence first)as(Fwd&Back).
refine(YgWv u t parent prev tail root stack bs tx msg fence first C N _ St Obs(fun owns Rt=>Pres owns(Back owns Rt))Msg Words _).
- intros p r I;refine(Yop s u p r(Full p r I)eq_refl _(fun _ _=>eq_refl)).
intros low(h&H&B);exists h;split;[|exact B].
unfold u,YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H.
- intros rec p(e&r&fs& (A&B&Ch) &Edge).
destruct C as(E&R&Sp);rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(Ymx _ _ _ _ Sp _ Ch)as Eq;injection Eq as<-.
destruct(Saved rec p(ex_intro _ child(ex_intro _ top(ex_intro _((parent,prev)::tail) (conj Chain(or_intror Edge))))))as((Links&Out&Res) &Target).
refine(conj(conj Links(conj Out _))Target).
intros l data cap Slot Ptr Cap Small Low.
destruct(Res l data cap Slot Ptr Cap Small Low)as(Fit&owns&Rt&O).
exact(conj Fit(ex_intro _ owns(conj(Fwd owns Rt)O))).
Qed.
Import QC0.
Definition Ygjt(s t:S)parent prev bs tx msg fence first:Prop:=Ya7 t parent prev/\Yei s t parent prev/\ Ycb s t bs tx msg fence first/\ (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) /\ (forall i,i=72 \/i=80 ->Yl t prev i=Yl s prev i).
Lemma Ygju(start s t:S)child top parent prev tail bs tx msg fence first:Yvm start s ->YaH s child top((parent,prev)::tail) ->Ygjt s t parent prev bs tx msg fence first ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros((ev&r&fs&root&stack&Ex&N&Spill&_) &All)Chain(St&Obs&Pres&Msg&Words)Old.
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymx _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(All _ _ _ Chain)as((l&_& (_&Full&_) &_) &_).
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
exact(Ygjs s t child top parent prev tail root stack0 bs tx msg fence first Chain Sub(fun q v I=>Full q v(or_intror I))St Obs Pres Msg Words Old).
Qed.
End QbgZ.
Module Qbga.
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
Import Qvy QgL Qbbo Qbfu Qbft Qb3 QbgZ Qro QZ Qgz Qaa QfB QbN QaG QP8 Qbz QhM QC0 Qcn QN Qa3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ygjv(s t:S)child top parent prev tail root stack bs tx msg fence first:YaH s child top((parent,prev)::tail) ->nested_frames root stack((parent,prev)::tail) ->YyU s tail ->Ya7 t parent prev ->Yei s t parent prev ->Ycb s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i) -> (forall i,i=72 \/i=80 ->Yl t prev i=Yl s prev i) ->YV1 bs tx msg fence first s ->YV1 bs tx msg fence first t.
Proof.
intros Chain N Full St Obs Pres Msg Words Saved.
set(u:=YfO s parent prev).
assert(C:YaH u parent prev tail).
{ split;[unfold u,YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold u,YfO;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
apply(YhF s u _ _ _ eq_refl).
destruct Chain as(_&_&Sp);inversion Sp as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest&Eq);injection Eq as<- <- <-;exact Sub. }
destruct(Ygjr s parent prev bs tx msg fence first)as(Fwd&Back).
refine(Yghe u t parent prev tail root stack bs tx msg fence first C N _ St Obs(fun owns Rt=>Pres owns(Back owns Rt))Msg Words _).
- intros p r I;refine(Yop s u p r(Full p r I)eq_refl _(fun _ _=>eq_refl)).
intros low(h&H&B);exists h;split;[|exact B].
unfold u,YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H.
- intros rec p(e&r&fs& (A&B&Ch) &Edge).
destruct C as(E&R&Sp);rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(Ymx _ _ _ _ Sp _ Ch)as Eq;injection Eq as<-.
destruct(Saved rec p(ex_intro _ child(ex_intro _ top(ex_intro _((parent,prev)::tail) (conj Chain(or_intror Edge))))))as((Links&Out&Res) &Target).
split.
2:{ destruct Target as(pm&addr&Ptr&Field&K&Place).
exists pm,addr;refine(conj Ptr(conj Field(conj _ Place))).
destruct K as[K|K];[now left|right;exact(Yci s u bs tx msg fence first addr Fwd K)]. }
refine(conj Links(conj Out _)).
intros l data cap Slot Ptr Cap Small Low.
destruct(Res l data cap Slot Ptr Cap Small Low)as(Fit&owns&Rt&O).
exact(conj Fit(ex_intro _ owns(conj(Fwd owns Rt)O))).
Qed.
Theorem Ygjw(start s t:S)child top parent prev tail bs tx msg fence first:Yvm start s ->YaH s child top((parent,prev)::tail) ->Ygjt s t parent prev bs tx msg fence first ->Yl t parent 112=Yl s parent 112 ->(Ygm s tx ->Ygm t tx) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros((ev&r&fs&root&stack&Ex&N&Spill&_) &All)Chain(St&Obs&Pres&Msg&Words)Slot Mark(_&Marks&Saved&Creation).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymx _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(All _ _ _ Chain)as((l&_& (_&Full&_) &_) &_).
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
pose proof St as(Act&Cur&_).
refine(conj _(conj(Mark Marks)(conj(Ygjv s t child top parent prev tail root stack0 bs tx msg fence first Chain Sub(fun q v I=>Full q v(or_intror I))St Obs Pres Msg Words Saved) (creation_pop s t child top parent prev tail root stack0 Chain Sub Act Cur Obs Slot Creation)))).
intros e Active;unfold YF in Active,Act;rewrite Act in Active;injection Active as<-.
destruct(Saved top parent(ex_intro _ child(ex_intro _ top(ex_intro _((parent,prev)::tail) (conj Chain(or_introl eq_refl))))))as(_&pm&addr&Ptr&Field&K&Place).
exists pm,addr;refine(conj(eq_trans Slot Ptr)(conj _(conj _ Place))).
2:{ destruct K as[K|K];[now left|right;exact(Yci s t bs tx msg fence first addr Pres K)]. }
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
refine(eq_trans(Obs _ _)Field);split;[right;exact High|].
destruct(YaL _ _ _ Sub)as((_&Bound&_) &_).
intro Eq;rewrite Eq,Yo in High by(pose proof(w2n_lt parent);lia);lia.
Qed.
End Qbga.
Module Qbgb.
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
Import Qb3 QbgZ Qbbn Qb2 QZ Qgj Qag Qd5 Qf6 Qhy Qgz Qub Qaa QbK QaG QQ Qb5 Qcn Qab Qaj QsB Qnl QN QfN QaA Qao Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YJv(s z:S)p r bs tx msg fence first:Prop:=YF z p/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\ Yei s z p r/\Ycb s z bs tx msg fence first/\ (forall i,List.In i[32;152;160] ->Yl z msg i=Yl s msg i) /\ (forall i,i=72 \/i=80 ->Yl z r i=Yl s r i).
Lemma Ygjx(x s t:S)p r bs tx msg fence first:w2n msg+176<=scratchStart ->mapped s ->Ycr t ->evaluate(YxM,s)=(None,t) ->YJv x s p r bs tx msg fence first ->Ygjt x t p r bs tx msg fence first/\Yl t p 112=Yl s p 112.
Proof.
intros Low Ms Stack Run(P&R&Obs&Pres&Slots&Extra).
pose proof Stack as St.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yns,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct St as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yux en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
change(YF s ev)in A;unfold YF in A,P;rewrite P in A;injection A as<-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))in C;rewrite R in C;injection C as<-.
destruct Stack as(v&b0&_&_&_&Av&Cr&More).
unfold YF in Av;rewrite Ev in Av;injection Av as<-.
rewrite Cur in Cr;injection Cr as<-.
destruct(YoY en u p r err rv[]eq_refl Ms E P R Fr Gap eq_refl Body)as(_&High).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
split.
2: { unfold Yl;apply High;split.
- intros i I Eq;apply YdC in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in*;lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(conj(conj Ev(conj Cur More))(conj _(conj _(conj _ _)))).
- intros a H;refine(eq_trans(High a _) (Obs a H)).
destruct H as(Watch&Done);split;[|exact Done].
intros i I;apply YUR;[exact(Ydz6 p r a Gap Watch)| |].
+destruct Fr as(_&Hi&_);change(w2n p+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
+cbn[List.In]in I;intuition lia.
- intros owns Rt;exact(Yje s(set_locals(locals s)u)_ _ _ _ _ _(Pres owns Rt)D Byte Keys(fun a B=>Words a ltac:(lia))).
- intros i I;refine(eq_trans(Words(msg+n2w i)%w _) (Slots i I)).
change scratchStart with 2952790016 in Low|- *.
rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;lia);cbn in I;lia.
- intros i I;exact(eq_trans(High _(proj2(YBl p r i Fr Gap I))) (Extra i I)).
Qed.
Lemma Ygjy(s z t:S)p r bs tx msg fence first:Yj t=Yj z ->YJv s z p r bs tx msg fence first ->YJv s t p r bs tx msg fence first.
Proof.
intros Eq(A&C&Obs&Pres&Slots&Extra).
refine(conj _(conj _(conj _(conj(Yfc s z t _ _ _ _ _ Pres(Ya4 z t _ _ _ _ _ Eq))(conj _ _))))).
- unfold YF;now rewrite(f_equal globals Eq:globals t=globals z).
- now rewrite(f_equal globals Eq:globals t=globals z).
- unfold Yei;now rewrite(f_equal(@memory _ _)Eq:memory t=memory z).
- unfold Yl;now rewrite(f_equal(@memory _ _)Eq:memory t=memory z).
- unfold Yl;now rewrite(f_equal(@memory _ _)Eq:memory t=memory z).
Qed.
Lemma Ygjz(s z t:S)p r bs tx msg fence first:w2n msg+176<=scratchStart ->mapped z ->Ycr t -> (Yj t=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj t=Yj u) ->YJv s z p r bs tx msg fence first ->Ygjt s t p r bs tx msg fence first/\Yl t p 112=Yl z p 112.
Proof.
intros Low M St[Eq|(h&u&H&Catch&U)]Exit.
- split;[|exact(f_equal(fun st:S=>Yl st p 112)Eq)].
destruct(Ygjy s z t _ _ _ _ _ _ _ Eq Exit)as(P&R&More).
destruct St as(v&b&_&_&_&A&C&Rest).
unfold YF in A,P;rewrite P in A;injection A as<-;rewrite R in C;injection C as<-.
exact(conj(conj P(conj R Rest))More).
- assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(Su:Ycr u)by(change(Ycr(Yj u));now rewrite<-U).
destruct(Ygjx s h u p r bs tx msg fence first Low Mh Su Catch(Ygjy s z h _ _ _ _ _ _ _ H Exit))as(((A&B&Rest) &More) &Slot).
split;[|unfold Yl in Slot|- *;now rewrite(f_equal(@memory _ _)U:memory t=memory u),Slot,(f_equal(@memory _ _)H:memory h=memory z)].
destruct(Ygjy s u t p r bs tx msg fence first U(conj A(conj B More)))as(_&_&Done).
split;[|exact Done].
apply(YiI u t p r);[|exact(conj A(conj B Rest))].
change(Yx(Yj t)=Yx(Yj u));now rewrite U.
Qed.
End Qbgb.
Module Qbgc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Q1q Qb4k Qb97 QbRb QbQu Qb3 QJD Qui Q97 Qb8g QcI Qas Qb0 QZ QxK QfK Qc5 Qaa Qao QfB Qam QbN QaG QbE QaP Qos QLb QnO QX4 Qcn Qab Q4y QeC Qma QaK QN Qjp QAc Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section ParkedReturn.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let builder:=BuilderKeyBuffer buf.
Definition YDD(s:state 64 F):Prop:=Yfj bs pl rows n bo arr tx log builder msg fence first s/\ exists child rec parent previous kind message,Ya7 s child rec/\Yjk s rec parent previous kind message/\ w2n child+280<=w2n parent/\YWm s parent/\YH parent/\ scratchStart<=w2n previous/\w2n previous+104<=w2n parent/\ Ybh s parent msg/\Yae s parent/\holds(suspended_output parent rec)(memory s) /\ Ycx s bs tx msg fence first[(parent,previous)] /\YcF s parent previous/\ YJ8 s parent bs pl rows n bo arr tx log builder msg fence first/\Yvl s parent fence/\ Yko s bs tx msg fence first parent.
Definition Ygk0(x:state 64 F):=Yfj bs pl rows n bo arr tx log builder msg fence first x/\ forall child rec parent previous kind message rest,YaH x child rec((parent,previous)::rest) ->Yjk x rec parent previous kind message ->Ybh x parent msg/\holds(suspended_output parent rec)(memory x) /\ Yko x bs tx msg fence first parent/\ (forall b len,YeO x parent b len ->YGJ x tx log b len \/Yf0j x tx log b len).
Lemma Ygk1(start x ep s:state 64 F):YbZ start x ->Ywj start x bs tx msg fence first ->eval ep YlK=Some(ValWord(n2w 0)) ->Yj s=Yj ep ->YkQ x s ->Ycb x s bs tx msg fence first ->YrU x s bs tx msg ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YbG s msg ->Yf0k x s bs tx msg fence first log ->YJW x s log ->Yg8O bs tx log msg fence first x ->Ygk0 x ->YDD s.
Proof.
intros(child&rec&tail&root&stack&Ex&N&Ch&Launch&Pk&ActiveBuf&fp&Fm&Buf)Head Test Same Protection Pres Replay Tables Order Words Pass Seed(Jx&Fields).
pose proof Protection as(Hi&Keys&_).
pose proof Ex as((Act&Cur& (ew&Empty) &Pl) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&_)).
unfold YF in Act,Act1;rewrite Act in Act1;injection Act1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
assert(Keys4:forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals s)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Cs:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Ce:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(change(FLOOKUP(globals(Yj ep))(strlit "cur_cont")=Some(ValWord rec));rewrite<-Same;exact Cs).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_&End&_);lia).
assert(R:forall i,i<=104 ->Yl s rec i=Yl x rec i).
{ intros i L;unfold Yl;apply Hi;change(w2n Yy)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yo by lia;lia. }
assert(Nz:Yl x rec 16<>panSem.Word(n2w 0)).
{ unfold YlK in Test;cbn[eval]in Test.
destruct(eval ep(Ybb(strlit "cur_cont")16))as[[[tag]| | ]|]eqn:L;try discriminate Test.
pose proof(YmE _ _ _ _(YdJ ep _ rec 16 Ce)L)as E.
change(Yl(Yj ep)rec 16=panSem.Word tag)in E;rewrite<-Same in E.
change(Yl s rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as<-;discriminate Test. }
destruct(Yg7C x root stack child rec tail N Ch Pk Nz)as(parent&prev&kind&message&rest& -> &Link&Nk&Fc&Ord&Gap&Fp&Gp&Bank).
destruct(Fields child rec parent prev kind message rest(conj Act(conj Cur Ch))Link)as(ParentLinks&Out&Logx&Keep).
assert(Low:scratchStart<=w2n prev)by(destruct Fc as(L&_);lia).
destruct(Yg8S bs tx log msg fence first start x s child rec parent prev rest Head Words Pass Seed(conj Act(conj Cur Ch))Fp Low Keep)as(Cx&Fullx&LowKeep).
destruct(Yg8M x s bs tx msg fence first parent prev Protection Pres Cx Fullx Logx LowKeep)as(C&Full&Logs).
pose proof C as(owns& (hp&os&fs&ws&_&_&Limit&_&_&FM&MF&FH&_) &_).
assert(FS:w2n fence<=scratchStart)by(change(w2n hp<=scratchStart)in Limit;lia).
destruct(Yfz2 s bs pl rows n bo arr tx log builder msg fence first parent prev Fp Full FM FS Logs)as(Own&Floor).
pose proof(proj1(YfSJ x x child parent prev rest Pl ltac:(lia)Bank(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof(YfzE x fp child rec parent prev rest Fm Buf)as PB.
assert(St:Ya7 s child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact Act|split;[exact Cs|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Yg8H x s child rec Hi Keys4 Fc Rlo Top Pl). }
assert(Lk:Yjk s rec parent prev kind message).
{ unfold Yjk;rewrite !R by lia;rewrite Hi by exact Rlo;exact Link. }
destruct(Replay(YRL x bs pl rows n bo arr tx log builder msg fence first Jx))as(Reads&Cells).
pose proof(Yg8L x s parent msg Fp Protection Cells ParentLinks)as Links.
assert(Active:Ybh x child msg).
{ destruct Jx as(_& (ev0&r0&a&b&_&_&_& (Ev&_) &_&_&ChildLinks) &_).
unfold YF in Ev;rewrite Act in Ev;now injection Ev as<-. }
pose proof(Yg5q s child rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fc Rlo Ord St(Yg8I x s child rec Hi Keys4 Fc Rlo Top ActiveBuf) (Yg8L x s child msg Fc Protection Cells Active))as Joint.
split;[exact Joint|exists child,rec,parent,prev,kind,message].
assert(Above:w2n child+280<=w2n parent)by lia.
refine(conj St(conj Lk((conj Above(conj _(conj Fp(conj Low(conj Gp(conj Links(conj _(conj _(conj C(conj Full(conj Own(conj Floor Logs))))))))))))))).
- apply Ydeu;exact(Yg8H x s parent rec Hi Keys4 Fp Rlo Top PlP).
- exact(Yg8I x s parent rec Hi Keys4 Fp Rlo Top PB).
- exact(Yg8J x s parent rec Hi Fp Rlo Top Out).
Qed.
End ParkedReturn.
End Qbgc.
Module Qbgd.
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
Import asm.
Import panLang.
Import QZ QU QPW QjD Qcu QsL Qcl Qc5 Qsy QP8 QJ Qab Qbu QN.
Open Scope N_scope.
Local Opaque evaluate.
Import alignment.
Local Opaque Yi.
  Theorem creation_cut {F} (s t:state 64 F)child rec parent previous msg result:code s=Yi -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yjk s rec parent previous(n2w 2)msg ->evaluate(finish_body,s)=(Some result,t) ->exists en mid,reached finish_body s YcE en/\ Yj en=Yj s/\ Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\Ya en(strlit "msg")msg/\ evaluate(YcE,en)=(None,mid) /\ (Yl mid rec 8=panSem.Word previous ->exists u last,reached finish_body s Yeo u/\ FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")msg/\ Yj u=Yj(YfO mid parent previous) /\ evaluate(Yeo,u)=(Some result,last) /\ Yj last=Yj t/\ Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56)).
Proof.
intros Code Flow Rec Child(Parent&Prev&Kind&Msg)E.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
pose proof(reached_root finish_body s)as Path.
destruct(YbNz _ _ _ _ _ _ _ _ _ OK Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YbNz _ _ _ _ _ _ _ _ _ OK Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbNz _ _ _ _ _ _ _ _ _ ok site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFI st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct(YbNz _ _ _ _ _ _ _ _ _ OK Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YFI st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48(Ybt s rec 48)Path OK.
read_saved_binding rec Body' 56(Ybt s rec 56)Path OK.
read_saved_binding rec Body' 72(Ybt s rec 72)Path OK.
read_saved_binding rec Body' 80(Ybt s rec 80)Path OK.
do 1(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbNz _ _ _ _ _ _ _ _ _ OK Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind") (n2w 2) /\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
assert(Site:reached finish_body s YcE entry)by(exact(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_)=_=>change q with YcE in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(YcE,entry))as[[r|]mid]eqn:Pre.
{ injection Body' as Eq _;subst r;exfalso.
destruct Flow as[(v& ->)|(v& ->)].
- exact(YbMd _ creation_prefix_returns _ _ _ Pre).
- exact(Yf1c entry mid v Code Pre). }
exists entry,mid;refine(conj Site(conj eq_refl(conj K(conj Ch(conj M(conj Pre _)))))).
intro Mid.
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Pre))as Visit.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ymy(strlit "rec")YcE eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ymy(strlit "parent")YcE eq_refl _ _ _ Pre I);exact P).
rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbO0 _ _ _ rest mid _ _ OK After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbO0 _ _ _ rest ps _ _ OK Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(YFI _ rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:unfold Ya;cbn[set_kvar set_global set_globals locals];lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Ymy key YcE eq_refl _ _ _ Pre I)end;unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbgd.
Module Qbge.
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
Import QT QN QJ Q1t Qo3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ygk2 {F}(p:prog 64):=forall(s t:state 64 F),code s=Yi ->evaluate(p,s)<>(Some(Exception(strlit "EvmErr")(ValWord(n2w 0))),t).
Lemma nz_seq {F} p q:@Ygk2 F p ->@Ygk2 F q ->@Ygk2 F(Seq p q).
Proof.
intros P Q s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:B;[injection E as -> ->;exact(P _ _ C B)|exact(Q _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E)].
Qed.
Lemma nz_dec {F} k sh e p:@Ygk2 F p ->@Ygk2 F(Dec k sh e p).
Proof. intros P s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(bool_decide _)|];try discriminate E;destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(P(set_var k v s)_ C B). Qed.
Lemma Ygk3 {F} g p q:@Ygk2 F p ->@Ygk2 F q ->@Ygk2 F(If g p q).
Proof. intros P Q s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)in E;[exact(P _ _ C E)|exact(Q _ _ C E)]. Qed.
Definition Ygk4 {F}(name:mlstring):=forall(args:list(panSem.v 64))p ls rt,lookup_code Yi name args=Some(p,(ls,rt)) ->@Ygk2 F p.
Lemma Ygk5 {F} name k sh args tail:@Ygk4 F name ->@Ygk2 F tail -> @Ygk2 F(DecCall k sh name args tail).
Proof.
intros Fn P s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E].
destruct(evaluate(tail,_))as[o u]eqn:R in E;injection E as ->_.
exact(P(set_var k v(set_locals(locals s)z))_(eq_trans(evaluate_code_invariant _ _ _ _ B)C)R).
- injection E as -> ->_;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ C B).
Qed.
Lemma Ygk6 {F} name args dst:@Ygk4 F name ->@Ygk2 F(panLang.Call(Some(dst,None))name args).
Proof.
intros Fn s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];destruct dst as[[vk key]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
- injection E as -> ->_;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ C B).
Qed.
  Fixpoint nonzero_errors(allow:mlstring->bool)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>nonzero_errors allow a&&nonzero_errors allow b|Dec _ _ _ q=>nonzero_errors allow q|panLang.Call(Some(_,None))f _=>allow f|panLang.Call _ _ _=>false|DecCall _ _ f _ q=>allow f&&nonzero_errors allow q|Raise _ e=>match e with panLang.Const w=>negb(bool_decide(w=n2w 0))|_=>false end|_=>nonthrowing_loop_code p end.
Lemma Ygk7 {F} tag e: (match e with panLang.Const w=>negb(bool_decide(w=n2w 0))|_=>false end)=true -> @Ygk2 F(Raise tag e).
Proof.
destruct e;intro B;try discriminate B;intros s t C E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP _ _)in E;try discriminate E;destruct(_&&_)%bool in E;try discriminate E.
injection E as _ Eq _;subst;discriminate B.
Qed.
Lemma Ygk8 {F} allow: (forall f,allow f=true ->@Ygk4 F f) ->forall p,nonzero_errors allow p=true ->@Ygk2 F p.
Proof.
intros Env p;induction p;intro B;cbn[nonzero_errors]in B.
all:try solve[intros s t C;exact(YbO5(_,s)B _(ValWord(n2w 0))t)].
all:try solve[intros s t C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[apply nz_dec;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply nz_seq;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply Ygk3;auto].
all:try solve[apply Ygk7;exact B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply Ygk5;auto].
destruct o as[[dst[[tag[key h]]|]]|];[discriminate B|apply Ygk6;auto|discriminate B].
Qed.
Fixpoint nonzero_callee(fuel:nat)(name:mlstring):bool:=match fuel with O=>false|S k=>match FLOOKUP Yi name with|Some(_, (p,_))=>nonzero_errors(nonzero_callee k)p|None=>false end end.
Lemma Ygk9 {F} fuel name:nonzero_callee fuel name=true ->@Ygk4 F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn[nonzero_callee]in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP Yi name)as[[ps[b sh]]|]eqn:Fn;[|discriminate H];destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exact(Ygk8 _(fun f=>IH f)b H).
Qed.
Import Qb8x.
Theorem YgkA {F}(s t:state 64 F)err:code s=Yi ->evaluate(Yh guestFn_create_finish,s)=(Some(Exception(strlit "EvmErr")(ValWord err)),t) ->err<>n2w 0.
Proof.
intros C Run Eq;subst err.
enough(H:@Ygk2 F(Yh guestFn_create_finish))by exact(H s t C Run).
apply nz_dec,nz_dec,nz_seq;[apply(Ygk8 _(@Ygk9 F 4));vm_compute;reflexivity|].
apply nz_seq;[apply(Ygk8 _(@Ygk9 F 4));vm_compute;reflexivity|].
apply Ygk5;[apply(Ygk9 4);vm_compute;reflexivity|].
apply nz_seq;[apply(Ygk8 _(@Ygk9 F 4));vm_compute;reflexivity|].
apply nz_seq;[apply(Ygk8 _(@Ygk9 F 4));vm_compute;reflexivity|].
exact(fun x y=>Yf1Z x y(ValWord(n2w 0))).
Qed.
End Qbge.
Module Qxw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbc QbRC QT Qb8x QF5 Qv5 QbA QaG Qbn QQ QSR Qac QJ Qaj Qdu QN Qlp Qak.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@Yp2 f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qlp.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yp2 in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
  Definition YTT {F}(x y:state 64 F)child:Prop:=globals y=globals x/\memaddrs y=memaddrs x/\be y=be x/\ forall a,Yg6n child a ->memory y a=memory x a.
Section CaughtFee.
Context {F:Type}(start:state 64 F)(child:word 64).
Let P(x:state 64 F):=YTT start x child.
Let live(x:state 64 F):=P x/\YF x child.
Local Lemma Move x y:mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros M E D B(G&T&U&W).
refine(conj(eq_trans(f_equal snd E)G)(conj(eq_trans D T)(conj(eq_trans B U)_))).
intros a H;rewrite(f_equal fst E:memory y=memory x);exact(W a H).
Qed.
Local Lemma lift x y:mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->live x ->live y.
Proof. intros M H D B(Px&Ev);split;[exact(Move x y M H D B Px)|unfold YF;now rewrite(f_equal snd H:globals y=globals x)]. Qed.
Local Definition before_deposit p:=Ye8(arithmetic_read_only(arithmetic_reader 5))Yp2 p.
Local Lemma fee_fields p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaZ r ->live z.
Proof.
intros Check x r z M L E Fl.
refine(Y1X p x live _ _ p M lift _ _ Check x r z(reached_root _ _)L E Fl).
- intros q Test s res t At Ps Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(lift s t Ms(YdD _(Yb3 5)q Test s t res(proj1 Ms)Run)D B Ps).
- intros q f args Fee Here s b ls rt res t At((G&Dom&Byte&W) &Ev)Enter Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
set(en:=set_locals ls(dec_clock s))in*.
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Ms)in Look.
pose proof(fee_globals f Fee vs b ls rt Look en t res(proj1 Ms)Run)as Eq.
change(globals t=globals s)in Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[|unfold YF;now rewrite Eq].
refine(conj(eq_trans Eq G)(conj(eq_trans D Dom)(conj(eq_trans B Byte)_))).
intros a Away;refine(eq_trans _(W a Away)).
exact(YhE b en a(proj1 Ms) (YTt s _ _ _ _ _ child a(proj1 Ms)Ev Away Fee Enter) (_,_) (reached_root _ _)(QbA.checked_callee _ _ _ _ _ _(proj1 Ms)Enter)res t Run).
Qed.
Local Definition caught(p:prog 64):=forall(s t:state 64 F)err,mapped s ->live s ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->P t.
Local Lemma caught_decl k sh e q:caught q ->caught(Dec k sh e q).
Proof.
intros Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:S;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Run in E;injection E as -> <-.
eapply(Move u);[exact(YI _ _ _ _ Run M)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err M(lift s en M eq_refl eq_refl eq_refl L)Run).
Qed.
Local Lemma caught_seq p q:before_deposit p=true ->caught q ->caught(Seq p q).
Proof.
intros Check Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[res|]u]eqn:Run.
- injection E as -> <-;exact(proj1(fee_fields p Check s _ u M L Run eq_refl)).
- exact(Next u t err(YI _ _ _ _ Run M)(fee_fields p Check s None u M L Run I)E).
Qed.
Local Lemma caught_read k sh f args q:@Y4j F f ->caught q ->caught(DecCall k sh f args q).
Proof.
intros Read Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Cl;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:B.
rewrite(proj1 M)in Look;pose proof(Read _ _ _ _ Look(set_locals ls(dec_clock s))z o(proj1 M)B)as Same.
destruct(evaluate_invariants _ _ _ _ B)as(D&_&Bt&_).
assert(Keep:forall u:state 64 F,Yx u=Yx z ->memaddrs u=memaddrs z ->be u=be z ->live u).
{ intros u H U V;exact(lift s u M(eq_trans H Same)(eq_trans U D)(eq_trans V Bt)L). }
destruct o as[[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool eqn:C in E;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Q in E;injection E as -> <-.
assert(Me:mapped en)by exact(YI _ _ _ _ B M).
eapply(Move u);[exact(YI _ _ _ _ Q Me)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err Me(Keep en eq_refl eq_refl eq_refl)Q).
- injection E as -> -> <-;apply(proj1(Keep(empty_locals z)eq_refl eq_refl eq_refl)).
Qed.
Local Lemma YgkB:caught body.
Proof.
apply caught_decl,caught_decl,caught_seq;[reflexivity|].
apply caught_seq;[reflexivity|].
apply caught_read;[exact(Yb3 5(strlit "words_of")eq_refl)|].
apply caught_seq;[reflexivity|];apply caught_seq;[reflexivity|].
intros s t err M L E;exfalso;exact(Yf1Z s t err(proj1 M)E).
Qed.
Theorem YgkC t err:mapped start ->YF start child ->evaluate(body,start)=(Some(Exception(strlit "EvmErr")err),t) ->YTT start t child.
Proof.
intros M A R;refine(YgkB start t err M _ R);split;[repeat split;intros;reflexivity|exact A].
Qed.
End CaughtFee.
End Qxw.
Module Q7N.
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
Import asm.
Import QPa QPO Qoz Qtb QbL Qao QBF.
Import list.
Import Qcu QsL QU5 QE6 Qa4 Qab.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qao.
Import lemmas.
Import QE6.
Import ProtectedGlobal Qa3D.
Import QPW QDO Qpl QH5.
Import extra.
Import QaY Qa6.
Definition YgkD:=Seq(clear_cell 120(Var Global(strlit "evm_empty")))(clear_cell 128(panLang.Const(n2w 0))).
Definition YgkE:=discard "refill_frame_state_gas" [].
Definition YgkF:=Y6V(strlit "frame_halt")(Var Local(strlit "err")).
Example deposit_exception_shape:Yf1b=Seq Y1u(Seq YgkE(Seq YgkF YgkD)).
Proof. reflexivity. Qed.
End Q7N.
Module Q34.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QH5 QZ QT QU Q7N QdZ QW4 Qmk Qao QaN QaI Qam QaG Qsy QQ Qbm QN Qlp Qc2 QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst Yi evaluate.
Definition YgkG(child a:word 64):=forall i,List.In i[64;72;120;128;160;184;192] ->a<>(child+n2w i)%w.
Lemma YgkH {F} p(s t:state 64 F)r: (p=Yh guestFn_refill_frame_state_gas \/p=Yh guestFn_frame_halt) ->code s=Yi ->evaluate(p,s)=(r,t) ->globals t=globals s.
Proof.
intros P C Run;refine(globals_check_sound(arithmetic_reader 12)_ p _ s t r C Run).
- intros g H args q loc ret L u v o Code E;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code E)).
- destruct P as[->| ->];vm_compute;reflexivity.
Qed.
Theorem YgkI {F}(s t:state 64 F)child:mapped s ->YH child ->YF s child ->evaluate(YgkE,s)=(None,t) ->globals t=globals s/\forall a,YgkG child a ->memory t a=memory s a.
Proof.
intros M Fr Ev Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Yl en child 64)as[reg]eqn:R;destruct(Yl en child 192)as[spill]eqn:S.
pose proof(Ye4 en child 64 reg Ev(Ycn en child 64 M Fr ltac:(lia)eq_refl)R)as G.
pose proof(Ye4 en child 192 spill Ev(Ycn en child 192 M Fr ltac:(lia)eq_refl)S)as D.
split;[exact(YgkH _ en z _(or_introl eq_refl) (proj1 M)Body)|].
intros a Warm;apply(Yayd en z child reg spill rv Ev G D Body).
intros i[<-|[<-|[<-|[]]]];apply Warm;cbn;tauto.
Qed.
Theorem YgkJ {F}(s t:state 64 F)child err:mapped s ->YH child ->YF s child ->Ya s(strlit "err")err ->evaluate(YgkF,s)=(None,t) ->globals t=globals s/\Yl t child 160=panSem.Word err/\forall a,YgkG child a ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Run.
assert(Fn:FLOOKUP(code s)(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXH s t _ _(Var Local(strlit "err"))err _ Fn Err Run)as(rv&z&Body& ->).
set(en:=unary_entry s(strlit "err")err)in*.
destruct(Yl en child 64)as[reg]eqn:R;destruct(Yl en child 184)as[spent]eqn:S.
pose proof(Ye4 en child 64 reg Ev(Ycn en child 64 M Fr ltac:(lia)eq_refl)R)as G.
pose proof(Ye4 en child 184 spent Ev(Ycn en child 184 M Fr ltac:(lia)eq_refl)S)as D.
split;[exact(YgkH _ en z _(or_intror eq_refl) (proj1 M)Body)|].
split;[exact(proj2(proj2(YaL5 en z child spent reg err rv Ev eq_refl D G Body)))|].
intros a Warm;apply(Yaye en z child spent reg err rv Ev eq_refl D G Body).
intros i[<-|[<-|[<-|[]]]];apply Warm;cbn;tauto.
Qed.
Definition YgkK:=Seq YgkE(Seq YgkF YgkD).
Theorem YgkL {F}(s t:state 64 F)child err empty:mapped s ->YH child ->YF s child ->Ya s(strlit "err")err ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(YgkK,s)=(None,t) ->globals t=globals s/\Yl t child 160=panSem.Word err/\ forall a,YgkG child a ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Empty Run.
destruct(YM6 _ _ _ _ Run)as(v&Refill&End).
destruct(YM6 _ _ _ _ End)as(w&Halt&Clear).
destruct(YgkI s v child M Fr Ev Refill)as(Gv&Wv).
assert(Ev':YF v child)by(unfold YF;now rewrite Gv).
assert(Errv:Ya v(strlit "err")err).
{ unfold Ya;rewrite(Ymy _ YgkE eq_refl _ _ _ Refill Logic.I);exact Err. }
destruct(YgkJ v w child err(YI _ _ _ _ Refill M)Fr Ev' Errv Halt)as(Gw&Flag&Ww).
assert(Ew:YF w child)by(unfold YF;now rewrite Gw,Gv).
assert(EmptyW:FLOOKUP(globals w)(strlit "evm_empty")=Some(ValWord empty))by(now rewrite Gw,Gv).
destruct(YM6 _ _ _ _ Clear)as(z&A&B).
destruct(Ybm _ _ _ _ A)as(_&G).
destruct(Ybm _ _ _ _ B)as(_&J).
assert(Ez:YF z child)by(unfold YF;rewrite G;exact Ew).
destruct(YbQ _ _ _ _ _ _(YdJ _ _ _ 120 Ew) (EmptyW:eval w(Var Global(strlit "evm_empty"))=_)A)as(_&_&X).
destruct(YbQ _ _ _ _ _ _(YdJ _ _ _ 128 Ez) (eq_refl:eval z(panLang.Const(n2w 0))=_)B)as(_&_&Y).
split;[now rewrite J,G,Gw,Gv|split].
- unfold Yl;rewrite Y,X by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);exact Flag.
- intros a H;rewrite Y,X by(apply H;cbn;tauto);now rewrite Ww,Wv by exact H.
Qed.
End Q34.
Module Qbgf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QLN QbXH Qbge Qxw Q34 QnK QzT Qb3 Qui Qas QZ QT QU QPW Q7N QDO QW4 QU0 Qb4g Qaa Qao QaG Qsy QaE Qng QQ Qab QjN QN Qae Qak QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YOT {F}(x y:state 64 F)child:Prop:=globals y=globals x/\memaddrs y=memaddrs x/\be y=be x/\ forall a,YgkG child a ->memory y a=memory x a.
Lemma YgkM {F}(x y:state 64 F)child:YH child ->YOT x y child ->forall a,w2n a+8<=scratchStart ->memory y a=memory x a.
Proof.
intros(L&Roof&_)(_&_&_&K)a Low;apply K;intros i I Eq.
change(w2n child+280<=2965299200)in Roof;change(scratchStart<=w2n child)in L.
apply(f_equal w2n)in Eq;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
Qed.
Lemma YgkN {F}(s en z h:state 64 F)child err:mapped s ->YF s child ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->err<>n2w 0/\YOT s h child.
Proof.
intros M A Pre Run End.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Pre;exact M).
assert(Ae:YF en child)by(change(YF(Yj en)child);rewrite Pre;exact A).
split;[exact(YgkA en z err(proj1 Me)Run)|].
destruct(YgkC en child z(ValWord err)Me Ae Run)as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals _ _)End)(eq_trans G(f_equal(@globals _ _)Pre))) (conj(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D(f_equal(@memaddrs _ _)Pre))) (conj(eq_trans(f_equal(@be _ _)End)(eq_trans B(f_equal(@be _ _)Pre)))_))).
intros a H;rewrite(f_equal(@memory _ _)End:memory h=memory z),<-(f_equal(@memory _ _)Pre:memory en=memory s).
apply W;intros i I;apply H;cbn in I|-*;tauto.
Qed.
Lemma YgkO {F}(x u:state 64 F):mapped x ->evaluate(Y1u,x)=(None,u) ->exists e w,Yj e=Yj x/\witer journal_guard journal_body e w/\Yj u=Yj w.
Proof.
intros M Body.
destruct(YbM _ _ _ _ _ Body Logic.I)as(vs&b&ls&rt&rv&z&_&L&B&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(Y4D _ _ _ B)as(w&W&_& ->).
exists(set_locals ls(dec_clock x)),w;exact(conj eq_refl(conj W eq_refl)).
Qed.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Lemma YgkP(x y:state 64 F)child:mapped x ->YH child ->YOT x y child ->G x ->G y.
Proof.
intros M Fr R Gx;pose proof R as(G0&D&B&W).
eapply Yv2;[exact M|exact D|exact B|intros;now rewrite G0|now rewrite G0|exact(YgkM _ _ _ Fr R)|exact Gx].
Qed.
Lemma YgkQ(x y:state 64 F)child:YH child ->YOT x y child ->G x ->Live x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Live y.
Proof.
intros Fr R Gx Lx Before After;pose proof R as(G0&D&B&W).
destruct(proj1(proj1 Gx))as(hp&os&fs&ws&H&Al&Cap&_).
refine(YerS x y hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Lx _ ltac:(now rewrite G0)ltac:(now rewrite G0)ltac:(now rewrite G0)Before After).
constructor;[exact H|unfold Yn;now rewrite G0|exact Al|exact(conj(N.le_refl _)Cap)|now rewrite G0|now rewrite G0|exact D|exact B|].
intros a A;apply(YgkM _ _ _ Fr R);change(w2n hp<=scratchStart)in Cap;lia.
Qed.
Theorem YgkR(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf1b,h)=(None,last) ->Yj t=Yj last ->Yl t child 160<>panSem.Word(n2w 0) /\G t/\YOT s h child/\ exists u,mapped h/\mapped u/\G h/\G u/\YkQ h u/\Ycb h u bs tx msg fence first/\ YrU h u bs tx msg/\YfW h u tx msg/\YOT u t child.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End.
destruct(YgkN s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(YgkP s h child M Fr Fee Gs)as Gh.
pose proof(YgkQ s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YM6 _ _ _ _ Handler)as(u&Restore&Tail).
destruct(YgkO h u Mh Restore)as(e&w&E&W&T).
destruct(YgN1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymy _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YgkL u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOT u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
split.
- unfold Yl in Flag|-*;rewrite(f_equal(@memory _ _)End:memory t=memory last);rewrite Flag;congruence.
- refine(conj(YgkP u t child Mu Fr Change Gu)(conj Fee _)).
exists u;exact(conj Mh(conj Mu(conj Gh(conj Gu(conj High(conj Pres(conj Replay(conj Records Change)))))))).
Qed.
End Handler.
End Qbgf.
Module Q5m.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QLN Qbgf Q34 Qb8t Qb3 Qui Qbbc QZ Qaa Qao Qbi QaK Qnl QN Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YgkS {F}(x y:state 64 F)child:Prop:= (forall a,scratchStart<=w2n a ->YgkG child a ->memory y a=memory x a) /\ (forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
Lemma YgkT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:YH child ->YOT s t child ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ycb s t bs tx msg fence first/\YfW s t tx msg/\YrU s t bs tx msg.
Proof.
intros Fr Change Tables;pose proof Change as(G&D&B&_).
pose proof(YgkM _ _ _ Fr Change)as W.
split;[intros owns R;exact(Yje s t bs tx msg fence first owns R D B ltac:(intros;now rewrite G)W)|].
split;[exact(proj1(YgWS tx msg s t(YgWT bs pl rows n bo arr tx log builder msg fence first s Tables)D B ltac:(now rewrite G)W))|].
destruct Tables as(hp&old&fresh&warm&L).
pose proof L as(H&_&Max&O1&O2&O3&O4&O5&_&_&_&_&_&Group&_).
change(w2n hp<=scratchStart)in Max.
intros Reads;split.
- refine(Yf1P s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm L ltac:(unfold Yn;now rewrite G) (N.le_refl _)D B Reads _).
intros a A;apply W;destruct A as[C|[C|[C|(r&b&len&I&_&Seg&C)]]];unfold YC in C;try lia.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End);lia.
- intros i I;unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YgkU {F}(s h u t:state 64 F)child:YOT s h child ->YkQ h u ->YOT u t child ->YgkS s t child.
Proof.
intros(G&_&_&A)(H&K&_)(J&_&_&B);split.
- intros a High Out;rewrite(B a Out),(H a High);exact(A a Out).
- intros k I;rewrite J,(K k I),G;reflexivity.
Qed.
End Q5m.
Module Qbgg.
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
Import asm.
Import panLang.
Import QZ Qta QT QU QPW QXw QDO QjD QaB Qaf QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YgkV {F} root(start s t:state 64 F)child message:reached root start YcE s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->Ya s(strlit "msg")message ->Yl s child 160=panSem.Word(n2w 0) ->evaluate(YcE,s)=(None,t) ->exists(x u:state 64 F),reached root start YbOY x/\Yj x=Yj s/\Ya x(strlit "msg")message/\Ya x(strlit "child")child/\ evaluate(YbOY,x)=(None,u) /\Yj t=Yj u.
Proof.
intros Site Kind Kid Message Flag Run;destruct failed_prefix_shape as(Sel&Snap&Err).
rewrite Sel in Run,Site.
assert(G:eval s YVf=Some(ValWord(n2w 1)))by(unfold YVf;cbn[eval];rewrite Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ s _ G))as At.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;change(evaluate(YbOW,s)=(None,t))in Run.
rewrite Snap in Run,At;destruct(YdW _ _ _ _ _ _ Run)as(snap&u&Read&B& ->).
set(x:=set_var(strlit "csnap")snap s)in*.
assert(Sh:One=shape_of snap).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Read in Run;destruct(bool_decide _)eqn:SH;[exact(proj1(bool_decide_spec _)SH)|discriminate Run]. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s snap Read Sh))as Choice.
fold x in Choice;rewrite Err in B,Choice.
set(g:=Cmp Equal(YlC 160)(panLang.Const(n2w 0)):exp 64)in*.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
assert(R:exists err,eval x(YlC 160)=Some(ValWord err)).
{ unfold g in B;cbn[eval]in B;destruct(eval x(YlC 160))as[[[w]| | ]|];try discriminate B;eexists;reflexivity. }
destruct R as(err&R).
assert(Kx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid).
pose proof(YmE _ _ _ _(QU.Ybg x _ _(n2w 160)Kx)R)as V.
change(Yl s child 160=panSem.Word err)in V;rewrite Flag in V;injection V as<-.
assert(Test:eval x g=Some(ValWord(n2w 1)))by(unfold g;cbn[eval];rewrite R;reflexivity).
assert(Mx:Ya x(strlit "msg")message)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message).
rewrite Test in B;exists x,u;split;[exact(reached_child _ _ _ _ _ _ Choice(branch_run _ _ _ x _ Test))|repeat split;assumption||reflexivity].
Qed.
Theorem YgkW {F} root(start s t:state 64 F)child message:reached root start YcE s ->code start=Yi ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->Ya s(strlit "msg")message ->Yl s child 160=panSem.Word(n2w 0) ->evaluate(YcE,s)=(None,t) ->exists(en z:state 64 F),reached root start(Yh guestFn_create_finish)en/\Ya en(strlit "child")child/\ Ya en(strlit "msg")message/\Yj en=Yj s/\ ((exists ret,evaluate(Yh guestFn_create_finish,en)=(Some(panSem.Return ret),z) /\Yj t=Yj z) \/ (exists err(h last:state 64 F),evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) /\ reached root start Yf1b h/\Ya h(strlit "err")err/\Yj h=Yj z/\ evaluate(Yf1b,h)=(None,last) /\Yj t=Yj last)).
Proof.
intros At Code Kind Kid Message Flag Run;destruct(YgkV root start s t child message At Kind Kid Message Flag Run)as(x&u&Site&Frame&Mx&Kx&Body&End).
assert(Cx:code x=Yi)by exact(YJ _ _ Code _ _ Site).
rewrite create_handler_shape in Body,Site;destruct(YdW _ _ _ _ _ _ Body)as(zero&v&Z&Call& ->);injection Z as<-.
set(caller:=set_var(strlit "err")(ValWord(n2w 0))x)in*.
lazymatch type of Call with evaluate(?p,caller)=_=>assert(SiteCall:reached root start p caller)by(eapply reached_child;[exact Site|apply dec_run;reflexivity])end.
assert(Kc:Ya caller(strlit "child")child)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kx).
rewrite evaluate_eqn in Call;cbn[evaluate_body extra.OPT_MMAP eval]in Call.
unfold Ya in Kc;try rewrite Kc in Call.
assert(Msg:FLOOKUP(locals caller)(strlit "msg")=Some(ValWord message))by(unfold caller;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mx).
rewrite Msg in Call;cbn[option.OPTION_BIND Basics.compose]in Call;try rewrite Kc in Call;cbn[option.OPTION_BIND Basics.compose]in Call.
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
assert(Cc:code caller=Yi)by exact Cx;unfold lookup_code in Call;rewrite Cc,Fn in Call;destruct(_&&_)%bool eqn:Ok in Call;[|discriminate Call].
destruct(clock caller=?0)eqn:Tick in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(_,?st)]=>set(en:=st)in Call end.
assert(Entered:entry_call caller(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")](Yh guestFn_create_finish)(locals en)One).
{ exists[ValWord message;ValWord child];split;[cbn[extra.OPT_MMAP eval];rewrite Msg,Kc;reflexivity|split;[unfold lookup_code;rewrite Cc,Fn,Ok;reflexivity|apply N.eqb_neq;exact Tick]]. }
pose proof(reached_child _ _ _ _ _ _ SiteCall(called_run _ _ _ _ _ _ _ Entered))as Visit.
destruct(evaluate(Yh guestFn_create_finish,en))as[[r|]z]eqn:B in Call;[destruct r as[| | | |ret|tag exn|evt]|];try discriminate Call.
all:exists en,z;split;[exact Visit|split;[unfold en,Ya;cbn[set_locals locals];vm_compute;reflexivity|split;[unfold en,Ya;cbn[set_locals locals];vm_compute;reflexivity|split;[exact Frame|]]]].
- destruct(negb _)in Call;[discriminate Call|injection Call as<-];left;exists ret;split;[exact B|exact End].
- destruct(bool_decide(tag=strlit "EvmErr"))eqn:T in Call;[apply bool_decide_spec in T;subst tag|discriminate Call].
destruct(FLOOKUP _ _)as[sh|]eqn:Sh in Call;[|discriminate Call];destruct(_&&_)%bool eqn:Valid in Call;[|discriminate Call].
apply andb_true_iff in Valid as[S V];apply bool_decide_spec in S.
assert(W:exists err,exn=ValWord err).
{ unfold is_valid_value in V;change(lookup_kvar Local(strlit "err")caller)with(FLOOKUP(locals caller)(strlit "err"))in V.
assert(Zero:Ya caller(strlit "err")(n2w 0))by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Zero in V;apply bool_decide_spec in V;destruct exn as[[w]| | ];[exists w;reflexivity|discriminate V|discriminate V]. }
destruct W as[err ->];right;lazymatch type of Call with evaluate(_,?h)=_=>exists err,h,v end.
split;[exact B|split;[eapply reached_child;[exact SiteCall|eapply handler_run;[exact Entered|exact B|exact Sh|exact S|exact V]]|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[reflexivity|split;[exact Call|exact End]]].
Qed.
End Qbgg.
Module Qbgh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QLN Qbgf QbXI Qbgg QnK QzT Q5m Qb3 Qui Qas QZ QT QU QjD Qcu Qaa Qao QaG QaE QQ QJ Qab QaQ QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition returned_deposit {F}(s en mid:state 64 F)child message:Prop:=Yl en child 160=panSem.Word(n2w 0) /\ exists d done rv,reached finish_body s(Yh guestFn_create_finish)d/\ Ya d(strlit "child")child/\Ya d(strlit "msg")message/\Yj d=Yj en/\ evaluate(Yh guestFn_create_finish,d)=(Some(panSem.Return rv),done) /\Yj mid=Yj done.
Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Lemma YgkX(x y:state 64 F)child:YH child ->YOT x y child ->G x ->Ycb x y bs tx msg fence first/\YfW x y tx msg/\YrU x y bs tx msg.
Proof.
intros Fr C Gx;exact(YgkT x y bs pl rows n bo arr tx log builder msg fence first child Fr C(Yqf x bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gx)))).
Qed.
Theorem YgkY(s en mid:state 64 F)child message empty:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcE en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcE,en)=(None,mid) ->returned_deposit s en mid child message \/ (G mid/\YgkS en mid child/\YfW en mid tx msg/\Yl mid child 160<>panSem.Word(n2w 0) /\ Ycb en mid bs tx msg fence first/\YrU en mid bs tx msg).
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre.
destruct(classic(Yl en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgN4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)as((Gm&Pres) & (High&Keys&_) &Replay&Records&Pass).
refine(conj Gm(conj(conj(fun a H _=>High a H)Keys)(conj Records(conj _(conj Pres Replay))))).
unfold Yl;rewrite High;[exact Fail|].
change(w2n Yy)with scratchStart;destruct Fr as(L&Top&_).
rewrite Yo by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
destruct(YgkW _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;destruct(YgkR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End)as(NZ&Gm&Fee&u&_&_&Gh&Gu&High&Pres&Replay&Records&Tail).
destruct(YgkX en h child Fr Fee Ge)as(P1&C1&R1).
destruct(YgkX u mid child Fr Tail Gu)as(P2&C2&R2).
refine(conj Gm(conj(YgkU en h u mid child Fee High Tail)(conj _(conj NZ(conj _ _))))).
+exact(Yho en h mid tx msg C1(Yho h u mid tx msg Records C2)).
+exact(Yfc en h mid _ _ _ _ _ P1(Yfc h u mid _ _ _ _ _ Pres P2)).
+exact(YAX en h mid _ _ _ R1(YAX h u mid _ _ _ Replay R2)).
Qed.
End Prefix.
End Qbgh.
Module Q62.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Q34 Q5m Qb0 QZ Qaa Qao QbE Qej Qab Qbu QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YMY child a:YH child -> (w2n a<w2n child \/w2n child+280<=w2n a) ->YgkG child a.
Proof.
intros(_&End&_)L i I E;apply(f_equal w2n)in E.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo in E by(cbn in I;lia);cbn in I;lia.
Qed.
Lemma YgkZ {F}(s en mid:state 64 F)child:Yj en=Yj s ->YgkS en mid child ->YgkS s mid child.
Proof.
intros Frame(H&K);split.
- intros a A I;rewrite(H a A I);exact(f_equal(fun z:state 64 F=>memory z a)Frame).
- intros k I;rewrite(K k I);exact(f_equal(fun z:state 64 F=>FLOOKUP(globals z)k)Frame).
Qed.
Section Cells.
Context {F:Type}(s t:state 64 F)(child p:word 64).
Hypothesis Safe:YgkS s t child.
Hypothesis Fr:YH p.
Hypothesis Pos:p=child \/w2n child+280<=w2n p.
Lemma Ygka i:List.In i[8;16;24;32;40;168;176;232] ->memory t(p+n2w i)%w=memory s(p+n2w i)%w.
Proof.
intros I;destruct Fr as(L&H&_).
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(B:i<=232)by(cbn in I;lia).
apply(proj1 Safe);[rewrite Yo by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq.
assert(C:j<=192)by(cbn in J;lia).
destruct Pos as[->|P];rewrite !Yo in Eq by lia;[cbn in I,J;lia|lia].
Qed.
Lemma Ygkb:Yg8 s p ->Yg8 t p.
Proof.
intros(base&sp&cap&fp&top&R);exists base,sp,cap,fp,top;unfold Yl in*.
rewrite(Ygka 8),(Ygka 16),(Ygka 232)by(cbn;tauto).
rewrite(proj2 Safe(strlit "scratch_ptr"))by(cbn;tauto);rewrite(proj2 Safe(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma recovery_buffer:Yae s p ->Yae t p.
Proof.
unfold Yae,Y8;intros R.
rewrite(Ygka 24),(Ygka 32),(Ygka 40)by(cbn;tauto).
rewrite(proj2 Safe(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma Ygkc msg: (forall i,i=152 \/i=160 ->Yl t msg i=Yl s msg i) ->Ybh s p msg ->Ybh t p msg.
Proof.
intros Cells;unfold Ybh,Y8;unfold Yl in Cells.
rewrite(Ygka 168),(Ygka 176)by(cbn;tauto);rewrite !Cells by auto;exact(fun H=>H).
Qed.
End Cells.
End Q62.
Module Qbgi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QLN Qbgd QbXI QnK QzT Qbgc QbQu Qb3 Qui Qbgb QbgZ QXd QbbN Qas QZ QdE QU QjD Qcu QsL Qaa QaE QQ QP8 QJ Qab Qbu QN Q5m Qbgh Q62 QaG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Lemma Ygkd(x ep s:S):mapped x ->Live x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(epilogue_call,x)=(None,ep) ->Yj s=Yj ep ->Live s.
Proof.
intros M(prior&R&Bound)Before After Low Ord Run Frame.
refine(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)ep s Frame _).
exists prior;split;[|exact Bound].
refine(YgVw x ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior M ltac:(lia)Ord Low _ Before After Run R).
left;left;right;right;right;left;right;split;reflexivity.
Qed.
Definition YRT(s z:S)child rec parent prev message result:Prop:=exists en mid,reached finish_body s YcE en/\Yj en=Yj s/\ Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\Ya en(strlit "msg")message/\ evaluate(YcE,en)=(None,mid) /\Live en/\G en/\ returned_deposit s en mid child message/\ (Yl mid rec 8=panSem.Word prev ->exists u last,reached finish_body s Yeo u/\ FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord prev) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")message/\ Yj u=Yj(YfO mid parent prev) /\ evaluate(Yeo,u)=(Some result,last) /\ Yj last=Yj z/\ Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56)).
Definition Ygke(s z:S)child rec parent prev message result:Prop:=exists en mid,reached finish_body s YcE en/\Yj en=Yj s/\ Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\Ya en(strlit "msg")message/\ evaluate(YcE,en)=(None,mid) /\Live en/\G en/\ (~YRT s z child rec parent prev message result ->G mid/\YgkS en mid child/\YfW en mid tx msg/\Yl mid child 160<>panSem.Word(n2w 0) /\ Ycb en mid bs tx msg fence first/\YrU en mid bs tx msg/\ exists u last,reached finish_body s Yeo u/\ Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")message/\ Yj u=Yj(YfO mid parent prev) /\ evaluate(Yeo,u)=(Some result,last) /\ Yj last=Yj z/\ Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56) /\ YJv s u parent prev bs tx msg fence first).
Theorem Ygkf(before s z:S)child rec parent prev message result rest:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YDD bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->evaluate(finish_body,s)=(Some result,z) ->Ygke s z child rec parent prev message result.
Proof.
intros M Gs Ls Fit Before After Low Ord(J&ev&r&p&pr&k&m& (_&_& (empty&Empty) &_) &_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Flow Run.
destruct(creation_cut s z child rec parent prev message result(proj1 M)Flow Cur A Link Run)as(en&mid&Path&Frame&K&Ch&Ms&Pre&Next).
pose proof(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge _)))))))).
intro Fail.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
assert(Ae:YF en child)by(change(YF(Yj en)child);rewrite Frame;exact A).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal(@globals _ _)Frame:globals en=globals s);exact Empty).
destruct(YgkY head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en mid child message empty(proj1 M)Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre)as[Normal|(Gm&High&Records&Flag&Pres&Replay)].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
refine(conj Gm(conj High(conj Records(conj Flag(conj Pres(conj Replay _)))))).
assert(Hi:forall a,scratchStart<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite<-Mem;exact(proj1 High a H(YMY child a Fc L)). }
destruct Fp as(Lp&Roof&_).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:Yl mid rec 8=panSem.Word prev).
{ rewrite<-(proj1(proj2 Link));unfold Yl;apply Hi;rewrite Yo by lia;lia. }
destruct(Next R8)as(u&last&At&Ev&Rc&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer).
exists u,last;refine(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _))))))))).
assert(Mu0:memory u=memory mid)by exact(f_equal(@memory _ _)U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|HighA] &_);rewrite Mu0;apply Hi;try rewrite Yo by lia;lia.
- refine(Yfc s en u _ _ _ _ _(Ya4 _ _ _ _ _ _ _ Frame)_).
refine(Yfc en mid u _ _ _ _ _ Pres _).
exact(Yfc _ _ _ _ _ _ _ _(proj1(Ygjr mid parent prev bs tx msg fence first)) (Ya4 _ _ _ _ _ _ _ U)).
- intros i I;unfold Yl;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
pose proof(YRL s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
exact(proj2(Replay(proj1(Yz0 s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold Yl;rewrite Mu0;apply Hi;rewrite Yo by lia;lia.
Qed.
End Switch.
End Qbgi.
Module Qbgj.
Import asm.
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
Import Qbgb QZ QBm Qag Qa2 QU Qck QsL Qyh Qmo Qaa Qao Qb9 QbA QaG QK6 QQ QzF QuO QJ Qpz Qnl QN QBx QSd Qcs QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(base:S)(bs tx msg fence first parent prev:word 64).
Context(Low:scratchStart<=w2n prev)(Gap:w2n prev+104<=w2n parent)(Limit:w2n msg+176<=scratchStart).
Let Good:=fun s=>YJv base s parent prev bs tx msg fence first.
Let keys:=strlit "ev"::strlit "cur_cont"::Yzf.
Lemma Ygkg(s t:S):memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall p,w2n p+8<=scratchStart ->memory t p=memory s p) -> (forall p,w2n prev<=w2n p ->w2n p<>w2n parent ->memory t p=memory s p) ->Good s ->Good t.
Proof.
intros D B K W High(A&C&Obs&Pres&Slots&Prev).
refine(conj _(conj _(conj _(conj _(conj _ _))))).
- unfold YF;rewrite K by(now left);exact A.
- rewrite K by(right;now left);exact C.
- intros a H;refine(eq_trans(High a _ _) (Obs a H));destruct H as([(i&Small& ->)|Hi] &_);try rewrite Yo by(pose proof(w2n_lt parent);lia);lia.
- intros owns Rt;refine(Yje s t _ _ _ _ _ _(Pres owns Rt)D B _ W).
intros k I;apply K;right;right;exact I.
- intros i J;rewrite<-(Slots i J);unfold Yl;apply W.
pose proof(w2n_lt parent);rewrite Yo by(cbn in J;lia);cbn in J;lia.
- intros i J;rewrite<-(Prev i J);unfold Yl;apply High;rewrite Yo by(pose proof(w2n_lt parent);lia);lia.
Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yti)keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YjE)keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygkh(s t:S):YH parent ->mapped s ->(w2n parent)+32<dimword 64 ->YxU s scratchStart(w2n prev) ->evaluate(Yti,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Yde9 s t scratchStart(w2n prev)(proj1 M)ltac:(lia)Range Run)as K.
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
eapply Ygkg;[exact Dom|exact Be|exact Keys|intros;apply K;now left| |exact Gi].
intros p W _;apply K;now right.
Qed.
Local Example release_writes_checked:Yqn YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygki(s t:S)r:mapped s ->YH parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->evaluate(YjE,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxc as(Calls&Glob&Body).
apply(YCX _ _ _ _ _ _(proj1 M)Ev(Yz5 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
eapply Ygkg;[exact Dom|exact Be|exact Keys|intros;apply HK;lia| |exact Gi].
intros p _ H;apply HK;exact H.
Qed.
Lemma Ygkj root(start s t:S)kind r:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yeo s ->YH parent ->(w2n parent)+32<dimword 64 -> (forall p u o,(p=Yki \/p=YlU) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxU u scratchStart(w2n prev))) ->evaluate(YjG,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold YjG in Run;apply(YaxT _ _ _ _ _ _ G)in Run.
pose proof(YbO3 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\ (o=None ->YxU u scratchStart(w2n prev))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Yki u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YlU u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(Ygkh u t Fr(YI _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(Yno Yti ltac:(unfold Ynb;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem Ygkk root(start s t:S)kind r:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yeo s ->YH parent ->YF s parent ->(w2n parent)+32<dimword 64 -> (forall p u o,(p=Yki \/p=YlU) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxU u scratchStart(w2n prev))) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yeo,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>Ygkj root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq YjG YjE,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YjG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Ygki u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qbgj.
Module Qbgk.
Import asm.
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
Import Qbgb Qbgj QZ Qta Qag QU QXw Qck QsL Qyh Qao QaG QK6 QQ QuO Qab QN QcG QbY2 QLN Qbbc Qbbf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(base:S)(bs tx msg fence first parent prev:word 64).
Context(Low:scratchStart<=w2n prev)(Gap:w2n prev+104<=w2n parent)(Limit:w2n msg+176<=scratchStart).
Definition Ygkl(s:S):Prop:=YJv base s parent prev bs tx msg fence first/\ YfW base s tx msg/\ (forall p,Y7H parent p ->memory s p=memory base p).
Let Good:=fun s=>Ygkl s/\ record_room tx msg s.
Lemma Ygkm(s t:S):Yj t=Yj s ->Ygkl s ->Ygkl t.
Proof.
intros E(Saved&Rec&W).
refine(conj(Ygjy base s t _ _ _ _ _ _ _ E Saved) (conj(Yho base s t _ _ Rec(YgV s t _ _ E))_)).
intros a H;rewrite(f_equal(@memory _ _)E:memory t=memory s);exact(W a H).
Qed.
Lemma good_frame(s t:S):Yj t=Yj s ->Good s ->Good t.
Proof.
intros E(K&hp&H&R).
split;[exact(Ygkm s t E K)|exists hp;split;[|exact R]].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "heap_ptr"))E)H).
Qed.
Lemma failed_creation_choice(s t:S)child empty o:Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160<>panSem.Word(n2w 0) -> (forall x u,Yj x=Yj s ->Ya x(strlit "child")child ->evaluate(Yki,x)=(o,u) ->Good u) ->evaluate(YjG,s)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YVf=Some(ValWord(n2w 1)))by(unfold YVf;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[YjG Yeo]iota beta zeta in(match YjG with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YVf YbOI other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbOI,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbOJ,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YlC 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YlC 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YlC 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(YmE _ _ _ _(QU.Ybg x _ _(n2w 160)Cx)E)as Cell.
assert(NZ:err<>n2w 0)by(intro Z;subst err;exact(Flag Cell)).
assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn[eval];rewrite E;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite T in Choice.
eapply good_frame with(s:=v);[reflexivity|exact(Arm x v eq_refl Cx Choice)].
Qed.
Theorem Ygkn(s t:S)child empty r:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160<>panSem.Word(n2w 0) ->YH parent ->YF s parent -> (forall x u o,Yj x=Yj s ->Ya x(strlit "child")child ->evaluate(Yki,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yeo,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(YjG,s)=(o,u) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(failed_creation_choice s u child empty o K Ch Empty Flag(fun x z E C R=>Arms x z o E C R F)B F). }
change(evaluate(Seq YjG YjE,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YjG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
destruct(Keep u None Prefix(or_introl eq_refl))as((X&C&W) &Room).
destruct(YgWd base tx msg parent u t _ Mu Fr Ev Run(conj C(conj Room W)))as(Ct&Rt&Wt).
exact(conj(conj(Ygki base bs tx msg fence first parent prev Low Gap Limit u t _ Mu Fr Ev Run X) (conj Ct Wt))Rt).
Qed.
End Dispatch.
End Qbgk.
Module Q9e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QLN Qb4k Qb97 QnK QbRv QmI QzT QbRb QbQu QbbM Qb3 Qui Qbbi Qbgb QbgZ QXd Qro Qb8g QcI Qas QZ Qgj Qcu QlE Qaa FrameIterationWork QaJ QaE Qos QQ Qac Qb5 QJ Qab QaQ QN Qad.
Import Qa3 QkL Quv QCf Qbgc QbQy Qqq Qb0 Qbgi QY Qbbo Qbgk QbWk QbY3 QaG QbN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64).
Definition Yl3(en:S) (parent prev:word 64):Prop:=Yi5 en parent/\ forall base cap,Yl en parent 8=panSem.Word base ->Yl en parent 232=panSem.Word cap ->w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base.
  Definition Ygko(head:S)cell dir floor packet stop(s t:S):Prop:=exists x ep en z result child rec parent prev kind message rest,reached YR s Ybo x/\Yj x=Yj s/\ evaluate(epilogue_call,x)=(None,ep) /\Yj en=Yj ep/\ reached Ygg ep Qcu.finish_body en/\ evaluate(Qcu.finish_body,en)=(Some result,z) /\ ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) /\ YsA s en child rec parent prev kind message rest/\ Ygm en tx/\YfW z t tx msg/\ Yl3 en parent prev/\ mapped en/\w2n pl+64<=w2n fence/\w2n bo+72<=w2n fence/\ reached YR s Qcu.finish_body en/\ YkQ s en/\YfW s en tx msg/\ Ycb s en bs tx msg fence first/\ (Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en/\ (kind=n2w 2 ->Ygke head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en z child rec parent prev message result)) /\ YDD bs pl rows n bo arr tx log buf msg fence first en/\ ~Ygkl en bs tx msg fence first parent prev z.
Theorem Ygkp(start head pre t:S)cell dir floor packet stop:mapped(dec_clock pre) ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock pre) ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->YbZ start pre ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->Ygm(dec_clock pre)tx ->w2n msg+176<=scratchStart ->Ycr t -> (forall rec p,Yyt(dec_clock pre)rec p ->YgWJ(dec_clock pre)bs tx msg fence first p rec) -> (forall child rec p prev tail,YaH(dec_clock pre)child rec((p,prev)::tail) ->Ygjt(dec_clock pre)t p prev bs tx msg fence first ->Yl t p 112=Yl(dec_clock pre)p 112 ->Ygm t tx -> (Yzm(dec_clock pre)p msg bs ->Yww t msg bs) ->False) ->YgVt(dec_clock pre)t tx msg bs ->Ygko head cell dir floor packet stop(dec_clock pre)t.
Proof.
intros Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Links Limit Placed Old Lost(x&y&ep&en&z&Site&X&Done&Run&End&Time&Epi&Test&At&Arm&Same&Visit&Front&BackEnd&EndTarget&Exit).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock pre)x X Gp)as Gx.
pose proof(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre x X Lp)as Lx.
assert(Cut:clock x<=clock pre)by(pose proof(Yay _ _ _ _ Site)as P;change(clock x<=clock pre-1)in P;lia).
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi M)).
pose proof(Ypz x ep en High(Ynr ep en Same))as Hentry.
assert(Flow:exists result,((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) /\ evaluate(Qcu.finish_body,en)=(Some result,z)).
{ destruct Exit as[(v&R&_)|(e&R&_)];[exists(panSem.Return v)|exists(Exception(strlit "EvmErr")e)];split;try assumption;[left;now exists v|right;now exists e]. }
destruct Flow as(result&Ok&Eval).
pose proof(proj2 Front Links)as InLinks.
pose proof(Yt9 start pre x X Cut Buffer)as Bank.
destruct(Y0F start x ep en Bank Test Same Hentry)as(child0&rec0&p0&prev0&k0&msg0&tail&AtParent).
pose proof(YgWK(dec_clock pre)x en _ _ _ _ _ _ _ X AtParent)as HeadParent.
exists x,ep,en,z,result,child0,rec0,p0,prev0,k0,msg0,tail.
refine(conj Site(conj X(conj Epi(conj Same(conj Visit(conj Eval(conj Ok(conj HeadParent(conj InLinks(conj BackEnd _)))))))))).
pose proof HeadParent as(Chain&Link0&_&Fc&_&_&Above&Fp&Gap&Child&Cont&EnLink).
pose proof(proj1(proj2 Chain))as Cur0.
split.
{ pose proof(YfEA start(dec_clock pre)child0 rec0 p0 prev0 tail(proj1(proj1(proj1(YXv start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre Sep))))Chain)as Bk.
destruct(proj1(YcNo pre p0 prev0 tail)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))as((base&sp&cap&B&_&K&_&_&Side) &Room).
assert(Slot:forall i,i<=232 ->Yl en p0 i=Yl pre p0 i).
{ intros i Small;unfold Yl;rewrite(proj1 Hentry).
- now rewrite(f_equal(@memory _ _)X:memory x=memory pre).
- destruct Fp as(LowP&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- unfold Yi5,Ybn;rewrite !Slot by lia;exact Room.
- intros a c Ab Ac.
rewrite Slot,B in Ab by lia;injection Ab as<-.
rewrite Slot,K in Ac by lia;injection Ac as<-;exact Side. }
refine(conj Men(conj Pl(conj Bo _))).
split;[exact(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))|].
split;[exact(Ypz(dec_clock pre)x en(Ynr _ _ X)Hentry)|].
split;[exact Front|].
split.
{ exact(Yfc _ x _ _ _ _ _ _(Ya4 _ _ _ _ _ _ _ X) (Yfc x ep en _ _ _ _ _ Pres(Ya4 _ _ _ _ _ _ _ Same))). }
enough(Entry:YDD bs pl rows n bo arr tx log buf msg fence first en).
{ split.
- split;[exact Gen|].
intro Eq;subst k0.
refine(Ygkf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(dec_clock pre)en z child0 rec0 p0 prev0 msg0 result tail Men Gen _ Fit Before After Low Addr Entry HeadParent Ok Eval).
exact(Ygkd head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep en M Lx Before After Low Addr Epi Same).
- split;[exact Entry|]. {
intros((Active&Cur&Obs&Keep&Slots&Extra) &Records&Watch).
assert(Target:Yzm(dec_clock pre)p0 msg bs ->Yww z msg bs).
{ intros Loc ev Act;unfold YF in Act,Active;rewrite Active in Act;injection Act as<-.
destruct(YgWL(dec_clock pre)x en p0 tx msg bs X Fp Hentry Front Loc)as(pm&addr&Slot&Field&Key&Place).
exists pm,addr;split.
- unfold Yl;rewrite(Watch(p0+n2w 112)%w(or_introl eq_refl));exact Slot.
- split;[|exact(conj Key Place)].
destruct Place as[->|Top];[rewrite(proj1 Records);exact Field|].
unfold Yl;rewrite(Watch(pm+n2w 32)%w(or_intror Top));exact Field. }
enough(Post:Ygjt(dec_clock pre)t p0 prev0 bs tx msg fence first/\ Yl t p0 112=Yl z p0 112).
{ destruct Post as(Fields&Slot).
refine(Lost child0 rec0 p0 prev0 tail Chain Fields _(proj2 BackEnd(proj2 Records InLinks)) (fun L=>EndTarget(Target L))).
refine(eq_trans Slot(eq_trans(Watch _(or_introl eq_refl))_)).
unfold Yl;apply(proj1(Ypz(dec_clock pre)x en(Ynr _ _ X)Hentry)).
destruct Fc as(Lc&_);destruct Fp as(_&Roof&_).
change(w2n Yy)with scratchStart;change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Ygjz(dec_clock pre)z t p0 prev0 bs tx msg fence first Limit(YI _ _ _ _ Eval Men)Placed _ _).
- destruct Exit as[(rv&_&SameZ)|(ex&_&h&u&Eq&Catch&U)].
+left;exact(eq_trans End SameZ).
+right;exists h,u;exact(conj Eq(conj Catch(eq_trans End U))).
- pose proof(Ypz(dec_clock pre)x en(Ynr _ _ X)Hentry)as(HighAll&_).
pose proof(YRL x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint))as Rx.
pose proof(proj2(YAX x ep en bs tx msg Replay(Yz0 ep en bs tx msg Same)Rx))as Warm.
refine(conj Active(conj Cur(conj _(conj _(conj _ _))))).
+intros a H;rewrite(Obs a H);apply HighAll.
destruct Fc as(Lc&_);change(w2n Yy)with scratchStart.
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt p0);lia)|];lia.
+refine(Yfc _ en _ _ _ _ _ _ _ Keep).
exact(Yfc _ x _ _ _ _ _ _(Ya4 _ _ _ _ _ _ _ X) (Yfc x ep en _ _ _ _ _ Pres(Ya4 _ _ _ _ _ _ _ Same))).
+intros i I;rewrite Slots by exact I;destruct I as[<-|I];[exact(proj1 Front)|].
rewrite Warm by(cbn in I;lia);unfold Yl;now rewrite(f_equal(@memory _ _)X:memory x=memory(dec_clock pre)).
+intros i I;rewrite Extra by exact I;unfold Yl;apply HighAll.
destruct Fc as(Lc&_);change(w2n Yy)with scratchStart.
rewrite Yo by(pose proof(w2n_lt p0);lia);lia. } }
pose proof(Old rec0 p0(ex_intro _ child0(ex_intro _ rec0(ex_intro _((p0,prev0)::tail) (conj Chain(or_introl eq_refl))))))as Ready.
destruct(YA0 start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
assert(Saved:Ygk0 bs pl rows n bo arr tx log buf msg fence first x).
{ split;[exact(YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Current Link.
pose proof(proj1(proj2 Current))as Rc.
pose proof(f_equal(@memory _ _)X:memory x=memory(dec_clock pre))as Mem.
rewrite(f_equal(@globals _ _)X:globals x=globals(dec_clock pre)),Cur0 in Rc;injection Rc as<-.
pose proof(proj1 Link)as P;rewrite Mem,(proj1 Link0)in P;injection P as<-.
destruct Ready as(L&O&R).
split;[exact(Yox _ _ _ _ Mem L)|split;[now rewrite Mem|]].
split;[exact(Ys3 _ _ _ _ _ _ _ _ X R)|].
intros b len Seg;left;exact(packet_journal x p0 bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)b len(All child rec0 _ Current p0 prev(or_introl eq_refl))(or_introl Seg)). }
pose proof(YAX x ep en bs tx msg Replay(Yz0 ep en bs tx msg Same))as Ext.
pose proof(Yqf en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(Yfc x ep en bs tx msg fence first Pres(Ya4 ep en bs tx msg fence first Same))as Reservations.
pose proof(Yf0l x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg8O bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(Yf26 x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
exact(Ygk1 bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt(proj1(proj1(proj2 Gen)))ReservedWords(Yerh x ep en log Same Pass)Seed Saved).
Qed.
Theorem Ygkq(start head pre t:S)cell dir floor packet stop:mapped(dec_clock pre) ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock pre) ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->YbZ start pre ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->Ygm(dec_clock pre)tx ->w2n msg+176<=scratchStart ->Ycr t ->Yyk(dec_clock pre) ->YpW bs tx msg fence first(dec_clock pre) -> (YpW bs tx msg fence first(dec_clock t) ->Ygm t tx ->Yww t msg bs ->Yyk(dec_clock t) ->False) ->YgVt(dec_clock pre)t tx msg bs ->Ygko head cell dir floor packet stop(dec_clock pre)t.
Proof.
intros Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Links Limit Placed Matched Old Lost Pop.
refine(Ygkp start head pre t cell dir floor packet stop Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Links Limit Placed(fun rec p E=>proj1(Old rec p E))_ Pop).
intros child rec p prev tail Chain Fields Slot Marks Target.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre Sep)as Tick.
refine(Lost(YKm bs tx msg fence first t(dec_clock t)eq_refl(Ygju start(dec_clock pre)t child rec p prev tail bs tx msg fence first(proj1(proj1 Tick))Chain Fields Old))Marks(Target _)_).
- exact(proj2(Old rec p(ex_intro _ child(ex_intro _ rec(ex_intro _((p,prev)::tail) (conj Chain(or_introl eq_refl))))))).
- destruct Fields as((Act&Rc&_) &Observe&_).
exact(YgX7 start(dec_clock pre) (dec_clock t)child rec p prev tail(Yt9 start pre(dec_clock pre)eq_refl ltac:(change(clock pre-1<=clock pre);lia)Buffer)Chain Act Rc Observe Slot Matched).
Qed.
End Pop.
End Q9e.
Module Qbgl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbEB QLN Qbbo QmI Qbat Qbau Qbfu Qbft QdA Qb3 Qbbl Qbbj Qas QZ Qhw Ql9 Qe0 QaF Qaa QaG QQ Qbz Qb5 QCR QaK QN Qio Qae Qsf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygkr(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yq0(w2n op)=true ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros M(((B&X) &_) & (P&Rt&Prefix&_) &_)Tables Cb Fetch Call(Loc&Marks&Saved&Creation).
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
pose proof Rt as(h&_&_&_&H&A&Max&_&_&_&Msg&Bound&_).
destruct(Ye1v s t ev rec h(w2n op)Cb Fetch M Fr Low Gap H Max Live Call)as(Next&Keep).
pose proof(proj1 Next)as(Et&Ct&_).
pose proof(proj2(xinv_extended_bank_byteLog s s t root stack ev rec tail l h(w2n op)Cb Fetch M Nest H Max(conj Xs(logFields_refl s ev))Call))as(Ptr&Upper&_).
destruct(YGU s t ev rec h op(or_introl(YfKp op Cb))Fetch M Fr Low Gap(proj1 Live)H Max Call)as(_&Keys&Old).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Be&_).
assert(Pass:Ycb s t bs tx msg fence first).
{ intros owns R.
apply(YfSS s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact Be|].
intros hp Hp a _ Small;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Old a Small). }
assert(W:forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i).
{ intros i I;unfold Yl;apply Old;assert(i<=160)by(cbn in I;lia).
rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
pose proof(Yqs s t ev rec _ _ Spill(proj1(YqG _ _ _ _ _ Nest))Keep)as Sp.
refine(conj _(conj(proj2(YgMt s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h Tables(Pass _ Tables)H D Be(fun a _=>Old a))Marks)(conj _(YgX5 s t ev rec tail root stack Spill Nest Et Ct Keep Ptr(Creation ev rec tail(conj Ev(conj Cur Spill))))))).
- intros e Active;unfold YF in Active;rewrite Et in Active;injection Active as<-.
refine(YghS bs tx msg fence first s t ev _(conj(W 32(or_introl eq_refl))Upper)Ptr(Loc ev Ev)).
intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- refine(Ygha bs tx msg fence first s t ev rec tail root stack(conj Ev(conj Cur Spill)) (conj Et(conj Ct Sp))Nest Full Upper Pass W _ Saved).
intros p Edge Out.
destruct(YgWk root stack ev rec tail rec p Nest Edge)as(prev&I&Fit&_).
destruct(Ymd _ _ _ _ _ Nest p prev I)as(Above&Fp).
exact(proj2(proj2(YgWt s t ev rec p h(w2n op)Cb Fetch M Fr Fp Low Gap ltac:(lia)H Max(conj(proj1 Live)(conj(proj1(proj2 Live))Out))Call))).
Qed.
End Qbgl.
Module Qbgm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QLN QN4 QmI Qbfu Qb3 Qbbn Qas QZ Ql9 Qe0 QaF Qaa QaG QQ Qbz Qbd Qb5 QsB QaK Qnl QN Q8V Qgp Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Ygks(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (YsF s op \/Yss s op) ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros M(((B&X) &_) & (P&Rt&Prefix&_) &_)Tables Short Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
assert(Bank:YdO s t ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(YfeQ s t ev rec op E Fetch M Fr Gap Live Run).
- unfold YF in Active;rewrite Ev in Active;injection Active as<-.
exact(Yg2K s t ev rec op M Fr Gap Live Test Fetch Run). }
assert(Foot:(forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
{ destruct Short as[E|S0].
- exact(proj2(Yeqy s t ev rec op E Fetch M Fr Low Gap(proj1 Live)Run)).
- exact(proj2(Yeqr s t ev rec op S0 Fetch M Fr Low Gap(proj1 Live)Run)). }
destruct Foot as(Keys&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Pass:Ycb s t bs tx msg fence first)by(intros owns R;exact(Yje s t bs tx msg fence first owns R D Byte Keys W)).
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)Pass _ _ _ _ Saved).
- destruct Rt as(h&_&_&_&_&_&Max&_&_&_&Msg&Bound&_).
change(w2n h<=scratchStart)in Max.
intros i I;unfold Yl;apply W;assert(i<=160)by(cbn in I;lia).
rewrite Yo by(pose proof(w2n_lt h);lia);lia.
- intros i I;destruct(YBl ev rec i Fr Gap I)as(A&B).
exact(proj2(YfeS s t ev rec op Short Fetch M Fr Gap(proj1 Live)Run)_ A B).
- unfold Yl;apply(proj2(YfeS s t ev rec op Short Fetch M Fr Gap(proj1 Live)Run)).
+split.
*intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia.
*pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+split.
*intros i I E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia.
*intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- pose proof Tables as(hp&_&_&_&H&_&Limit&_);change(w2n hp<=scratchStart)in Limit.
apply(proj2(YgMt s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp Tables(Pass _ Tables)H D Byte(fun a _ Bnd=>W a(N.le_trans _ _ _ Bnd Limit)))).
Qed.
End Qbgm.
Module Qbgn.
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
Import Qbdg QV5 QbDO QZ Ql8 QdZ Qan QaF Qaa Qao QbE QaU Qfs Qns QCS QXL Qbn QTJ QQ QbCr Qnu QbDC Qmg QGv Q9i Qbd QhK Qac QJ Qaj QY QN QG Qmp QbCh Qar Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Ygkt {F}(x u:state 64 F)ev rec a v args p ls rt o:mapped x ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->cellP x ev rec a v ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yah o ->cellP u ev rec a v.
Proof.
intros Mx Fr Gap Cls Ra N32 N40(W&Ba&Old)Bx Ax En Ru Fl.
destruct(YfLm x u ev rec args p ls rt o Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_&_&Hu&_).
pose proof(proj1(YfL9 x x u ev rec args p ls rt o Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb&cc&top&Bb&Cc&T&Tr&_).
assert(N64:a<>(ev+n2w 64)%w)by(intro E;apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_&Hi&_);lia).
assert(N184:a<>(ev+n2w 184)%w)by(intro E;apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_&Hi&_);lia).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
- intros b0 c0 B0 C0;rewrite(YfLn x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YfLn x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
- rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
Qed.
Lemma Ygku {F}(e y:state 64 F)ev rec a v cur gas o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->cellP e ev rec a v ->evaluate(YdHv,e)=(o,y) ->YaZ o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfMl e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YgcJ root e ev rec a v M Fr Gap Cls site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(Ygkt x u ev rec a v args p ls rt o' Mx Fr Gap Cls Ra N32 N40 Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMq x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Theorem Ygkv {F}(s t:state 64 F)ev rec a cur gas:eval s Yaq=Some(ValWord(n2w 83)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->Ye9 ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena L G G2 Al Roof Live Call.
apply(YfLq s t ev rec(n2w 83)_ _ a(YfMf false)(YfMg false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(Ygku(set_locals FEMPTY(dec_clock(YaY s(n2w 83))))y ev rec a(memory s a)cur gas o M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Lemma Ygkw {F}(e y:state 64 F)ev rec a v cur gas o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->cellP e ev rec a v ->evaluate(wide_body,e)=(o,y) ->YaZ o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfN2 e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YgcJ root e ev rec a v M Fr Gap Cls site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(Ygkt x u ev rec a v args p ls rt o' Mx Fr Gap Cls Ra N32 N40 Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMq x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Theorem Ygkx {F}(s t:state 64 F)ev rec a cur gas:eval s Yaq=Some(ValWord(n2w 82)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->Ye9 ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena L G G2 Al Roof Live Call.
apply(YfLq s t ev rec(n2w 82)_ _ a(YfMf true)(YfMg true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(Ygkw(set_locals FEMPTY(dec_clock(YaY s(n2w 82))))y ev rec a(memory s a)cur gas o M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Lemma Ygky {F}(start e y:state 64 F)ev rec a v cur gas o:panSem.code start=Yi ->reached QG.entry_call start YOR e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->cellP e ev rec a v ->evaluate(YOR,e)=(o,y) ->YaZ o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(YfNm start e y YOR YfNb ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YgcJ _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Yqo u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
apply(YLh z ev rec a v Cls);split;[exact Sz|rewrite(Hz a Ra N32 N40);exact Old].
- intros q Mark x r z At Bx Body Fl;exact(YfNn e ev cur gas M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMq x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Theorem Ygkz input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 62)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->Ye9 ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae s ev ->YZ s ->cellP s ev rec a(memory s a) ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfNP input ctxt s0 k s t ev rec(n2w 62)(strlit "op_returndatacopy")YOR a D rdc_nullary rdc_lookup); [|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(Ygky start _ y ev rec a(memory s a)cur gas o Cs Inside M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.
Lemma Ygl0 {F}(start e y:state 64 F)ev rec a v cur gas bs o:panSem.code start=Yi ->reached QG.entry_call start YH8 e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->cellP e ev rec a v ->evaluate(YH8,e)=(o,y) ->YaZ o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(YfO1 start e y YH8(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YgcJ _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Yqo u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
apply(YLh z ev rec a v Cls);split;[exact Sz|rewrite(Hz a Ra N32 N40);exact Old].
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfNz e ev cur gas bs M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMq x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Theorem Ygl1 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec a cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(copy_code data)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->Ye9 ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfO6 s t ev rec _ a Fetch M Fr Gap Hand);[|exact Call].
intros z r Step Flow.
apply(YfO9 s t data _ z r M Fetch Call(fun x y E=>cellP_data x y ev rec a(memory s a)(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaZ o)by(destruct o;exact Good||contradiction).
exact(Ygl0 start e y ev rec a(memory s a)cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Cls Ra N32 N40 Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(cellP_data s e ev rec a(memory s a)MG Live)Body Fl).
Qed.
Lemma Ygl2 {F}(start e y:state 64 F)ev rec a v cur gas o:panSem.code start=Yi ->reached QG.entry_call start Ywy e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->cellP e ev rec a v ->evaluate(Ywy,e)=(o,y) ->YaZ o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Rlo Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfTr start e y ev rec hp0 cur gas _ o Cs Root M Fr Gap Rlo(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Lc Gc Gc2 Alc Rfc Ptr High Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YgcJ _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Yqo u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
apply(YLh z ev rec a v Cls);split;[exact Sz|rewrite(Hz a Ra N32 N40);exact Old].
- intros x z Gz Keep Sx Sz(W&Ba&Old).
assert(Fk:forall q,q<=232 ->Yl z ev q=Yl x ev q)by(intros q Q;unfold Yl;apply Keep;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Ba b0 c0 B0 C0)|rewrite Keep by(right;exact Ra);exact Old]].
Qed.
Theorem Ygl3 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 94)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->saved_slot ev rec a ->Ye9 ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae s ev ->YZ s ->cellP s ev rec a(memory s a) ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Rlo Cls Hand Ra N32 N40 Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfNP input ctxt s0 k s t ev rec(n2w 94)(strlit "op_mcopy")Ywy a D mcopy_nullary mcopy_lookup); [|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(Ygl2 start _ y ev rec a(memory s a)cur gas o Cs Inside M Fr Gap Rlo Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.
Lemma Ygl4 {F}(start e y:state 64 F)ev rec a v o:panSem.code start=Yi ->reached QG.entry_call start Ysn e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae e ev ->YZ e ->Y5Q e ->cellP e ev rec a v ->evaluate(Ysn,e)=(o,y) ->YaZ o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Rlo Cls Ra N32 N40 Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfOj start e y ev rec hp0 Yc1 Yc0 _ o Cs Root M Fr Gap Rlo(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YgcJ _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Yqo u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
apply(YLh z ev rec a v Cls);split;[exact Sz|rewrite(Hz a Ra N32 N40);exact Old].
- intros x z L32 Gz Keep Sx Sz(W&Ba&Old).
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Pf0,Rlo.
assert(Fk:forall q,q<=232 ->Yl z ev q=Yl x ev q)by(intros q Q;unfold Yl;apply Keep;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Ba b0 c0 B0 C0)|rewrite Keep by(right;lia);exact Old]].
Qed.
Theorem Ygl5 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 32)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->saved_slot ev rec a ->Ye9 ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae s ev ->YZ s ->cellP s ev rec a(memory s a) ->Y5Q s ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Rlo Cls Hand Ra N32 N40 Buf Arena Live Rdy Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfNP input ctxt s0 k s t ev rec(n2w 32)(strlit "op_keccak")Ysn a D YfWT YfWS); [|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(Ygl4 start _ y ev rec a(memory s a)o Cs Inside M Fr Gap Rlo Cls Ra N32 N40 Buf Arena Rdy Live Body Flow).
Qed.
End Qbgn.
Module Qbgo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgx Qbdg Qbgn Ql8 QdZ Ql9 QbW QaF Qao QbE Qfs Qns QXL QQ Qnu QGv Qbd Qgk QJ QN QG QkE Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Lemma Ygl6 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s ->Ynd s v -> ~(v=81 \/exists rev,v=YMO rev) ->QXL.Y5Q s ->mapped s ->YZ s ->YaB s ev rec ->Yae s ev ->eval s Yaq=Some(ValWord(n2w v)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\ forall x,saved_slot ev rec x ->Ye9 ev rec x ->w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->cellP s ev rec x(memory s x) ->memory t x=memory s x.
Proof.
intros Decl Site Kind Other Kready M A X Buf Fetch Fr Lo Gap Call.
pose proof(proj1 X)as St;pose proof(proj1 St)as E.
split.
{ destruct Kind as[->|[(Copy&Ready)|[Eq|[Rev|(Store&Check)]]]].
- exact(YfWX input ctxt s0 k s t ev rec Decl Site Fetch M Fr Gap Lo X Buf A Kready Call).
- destruct(Yvw s ev Buf A(Ready ev E))as(Lc&Gc&GM&Al&Roof).
destruct Copy as[->|[->|[->| ->]]].
+exact(YfOD input ctxt s0 k s t true ev rec _ _ Decl Site Fetch M Fr Gap X Buf A Lc Gc GM Al Roof Call).
+exact(YfOD input ctxt s0 k s t false ev rec _ _ Decl Site Fetch M Fr Gap X Buf A Lc Gc GM Al Roof Call).
+exact(YfNv input ctxt s0 k s t ev rec _ _ Decl Site Fetch M Fr Gap X Buf A Lc Gc GM Al Roof Call).
+exact(YfU2 input ctxt s0 k s t ev rec _ _ Decl Site Fetch M Fr Gap Lo X Buf A Lc Gc GM Al Roof Call).
- exfalso;apply Other;now left.
- exfalso;apply Other;now right.
- destruct(Ye2V s ev rec Fr St Buf(Check ev E))as(cur&gas&Lc&Gc&GM&Al&Roof).
destruct Store as[->| ->].
+exact(proj1(YfMi true s t ev rec cur gas Fetch M Fr Gap X Buf A Lc Gc GM Al Roof Call)).
+exact(proj1(YfMj s t ev rec cur gas Fetch M Fr Gap X Buf A Lc Gc GM Al Roof Call)). }
intros x Cls Out Rx N32 N40 Cp.
destruct Kind as[->|Kind].
- exact(Ygl5 input ctxt s0 k s t ev rec _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Kready Call).
- destruct Kind as[(Copy&Ready)|Kind].
+destruct(Yvw s ev Buf A(Ready ev E))as(Lc&Gc&GM&Al&Roof).
destruct Copy as[->|[->|[->| ->]]].
*exact(Ygl1 input ctxt s0 k s t true ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
*exact(Ygl1 input ctxt s0 k s t false ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
*exact(Ygkz input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
*exact(Ygl3 input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
+destruct Kind as[Eq|[Rev|(Store&Check)]].
*exfalso;apply Other;now left.
*exfalso;apply Other;now right.
*destruct(Ye2V s ev rec Fr St Buf(Check ev E))as(cur&gas&Lc&Gc&GM&Al&Roof).
destruct Store as[->| ->].
-- exact(Ygkx s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
-- exact(Ygkv s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
Qed.
End Qbgo.
Module Qbgp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbEB QLN Qbb2 Qgx QmI Qbfu Qb3 Qbdg Qbgo Qbbn QcI Qas QZ Qaw Ql9 Qe0 Qan QaF Qaa QaG Qah QmA QQ QWg Qbz Qbd QhK Qgk QJ QaK QN QG Qae Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Ygl7 input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start Yz s ->Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YbZ start s ->YZ s ->w2n YG<=w2n bs ->Ynd s(w2n op) ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) & (P&Rt&Prefix&_) &_)Site Tables BufHead Arena Sponge Test Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
destruct BufHead as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Max&BT&TF&FM&MF&FH&Bs&_).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YUi start s M0(Yac guestAst _ s0 D)Site)as KR.
destruct(YgE2 input ctxt s0 k s t(w2n op)ev rec hp D Site Test KR M Arena Live Buf Fetch Fr Low Gap Hp Max Run)as(_&Keys&Keep).
pose proof(proj2(proj2(YgVN input ctxt s0 k s t ev rec op bs hp D Site Test Fetch Hp Max Sponge M Arena Buf Fr Gap Live Run))_(or_introl eq_refl))as Ptr.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Pass:Ycb s t bs tx msg fence first).
{ intros owns R.
apply(YfSS s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h H a Bound A;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;apply Keep;lia. }
assert(Bank:YdO s t ev rec/\forall i,i=72 \/i=80 ->Yl t rec i=Yl s rec i).
{ split.
- destruct(classic(w2n op=81 \/exists rev,w2n op=YMO rev))as[[Hit|(rev&Hit)]|Other].
+rewrite Hit in Fetch;exact(YfLb s t ev rec Fetch M Fr Gap Live Buf Arena Run).
+rewrite Hit in Fetch;exact(YfNY input ctxt s0 k s t rev ev rec D Site Fetch M Fr Gap Live Buf Arena Run).
+exact(proj1(Ygl6 input ctxt s0 k s t(w2n op)ev rec D Site Test Other KR M Arena Live Buf Fetch Fr Low Gap Run)).
- intros i I;destruct(YBl ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
pose proof(YLh s ev rec a(memory s a)Slot(conj Live eq_refl))as Cell.
assert(Ne:forall j,j<=40 ->a<>(ev+n2w j)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(classic(w2n op=81 \/exists rev,w2n op=YMO rev))as[[Hit|(rev&Hit)]|Other].
+rewrite Hit in Fetch;exact(YgcM s t ev rec a Fetch M Fr Gap Slot Hand ltac:(lia) (Ne 32 ltac:(lia)) (Ne 40 ltac:(lia))Buf Arena Cell Run).
+rewrite Hit in Fetch;refine(YgcO input ctxt s0 k s t rev ev rec a D Site Fetch M Fr Gap Slot Hand ltac:(lia) (Ne 32 ltac:(lia)) (Ne 40 ltac:(lia))_ Buf Arena Cell Run).
intros j _;left;lia.
+destruct(Ygl6 input ctxt s0 k s t(w2n op)ev rec D Site Test Other KR M Arena Live Buf Fetch Fr Low Gap Run)as(_&Cells).
exact(Cells a Slot Hand ltac:(lia) (Ne 32 ltac:(lia)) (Ne 40 ltac:(lia))Cell). }
destruct Bank as(Bank&Words).
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)Pass _ Words Ptr _ Saved).
- intros i I;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- refine(proj2(YgMt s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp Tables(Pass _ Tables)Hp Dom Be _)).
intros a A B;apply Keep;lia.
Qed.
End Qbgp.
Module Qbgq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbFY QbEB QeU QbD2 Q9c Qbde Qbbs QfX QT QU Qf6 QdZ QaF Qao Qah QaU QQ Qbd Qff Qac Qaz Qaf QC7 Qaq QJ QbD Qaj QgH QY QN QbCw QG Qap QfN Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
  Lemma Ygl8 input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec a v site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->scratchStart<=w2n a ->YfZM f=true ->YN site f args ->YcR Yz s(fun x=>Y6E x ev rec a v)site f args.
Proof.
intros D start Root Fr Gap Cls Sa B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YcP f)eqn:Stack.
{ exact(YgXF Yz s ev rec a v Ms Fr Gap Cls site f args Stack Here). }
intros x p ls rt o z Visit(Words&Old)Enter Run Good.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
assert(Kernel:exists wide,p=arithmetic_kernel wide).
{ unfold YfZM,division_boundary in B;rewrite Stack in B.
repeat rewrite orb_true_iff in B;destruct B as[[[[Bad|Div]|Mul]|Add]|Blob];[discriminate Bad| | | |].
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
exists divide_words;exact(Yak _ _ _ _ _ _ _ _ _ C Fn Look).
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
exists multiply_mod;exact(Yak _ _ _ _ _ _ _ _ _ C Fn Look).
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
exists add_mod;exact(Yak _ _ _ _ _ _ _ _ _ C Fn Look).
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yh guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
exists blob_price;exact(Yak _ _ _ _ _ _ _ _ _ C Fn Look).
}
destruct Kernel as(wide& ->).
assert(Entry:reached Yz s(arithmetic_kernel wide)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSK input ctxt s0 k wide _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws&_&Sc&Keep).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b Bound;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y8X x x z ev rec Fr Gap G K(conj Words(fun _ _=>eq_refl))))|].
rewrite K by exact Sa;exact Old.
Qed.
Theorem Ygl9 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YfZN op=true ->eval s Yaq=Some(ValWord op) ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->Ye9 ev rec a ->scratchStart<=w2n a ->Y6E s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Check Fetch Fr Gap Cls Hand Fa Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>Y6E x ev rec a(memory s a)).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(YgcD x y ev rec a(memory s a)Eq)).
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Body Good.
unfold YfZN,Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YGY _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YlD _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(Yvj Yz s P Transport _(YpZ _ _ P Transport YfZM(fun site f args B H=>Ygl8 input ctxt s0 k s ev rec a(memory s a)site f args D Root Fr Gap Cls Fa B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaC YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
End Qbgq.
Module Qbgr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbFY QbEB Qzq Qbay QLN Qbax QmI Qgw Qbfu Qb3 Qbgq Qbdf Qbde Qbbn Qbbs Qbar Qas QOA QZ Ql9 Qe0 QaF Qaa QlC QVj Qxe QQ Qbz Qbd Qb5 QCR QJ QaK QN QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YglA input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached QG.entry_call start Yz s -> (w2n op=53 \/exists c,w2n op=YGK c) ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) & (P&Rt&Prefix&_) &_)Tables Site Test Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
assert(Price:Yfd s op)by(left;right;right;right;destruct Test as[Hit|Hit];[now left|right;now left]).
assert(Bank:YdO s t ev rec).
{ change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c&Jump)].
- rewrite Data in Fetch;exact(YfKm input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Run).
- rewrite Jump in Fetch;exact(YfJn c s t ev rec Fetch M Fr Gap Live Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Pass:Ycb s t bs tx msg fence first).
{ intros owns R;exact(proj1(YfKo s t ev rec op bs tx msg fence first owns Price Fetch M Fr Low Gap(proj1 Live)Run R)). }
pose proof(proj1(proj2(YgV4 input ctxt s0 k s t root stack ev rec tail l op D Site Test Fetch M Nest Xs Run)))as Ptr.
pose proof Rt as(hp&_&_&_&Hp0&_&Max0&_).
pose proof(proj2(proj2(YGU s t ev rec hp op Price Fetch M Fr Low Gap(proj1 Live)Hp0 Max0 Run)))as Keep.
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)Pass _ _ Ptr _ Saved).
- destruct Rt as(h&_&_&_&Hp&_&Max&_&_&_&Msg&Bound&_).
intros i I;unfold Yl;apply(proj2(proj2(YGU s t ev rec h op Price Fetch M Fr Low Gap(proj1 Live)Hp Max Run))).
assert(i<=160)by(cbn in I;lia);rewrite Yo by(pose proof(w2n_lt h);lia);lia.
- intros i I;destruct(YBl ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Watch:saved_observation ev rec a)by(left;exists i;split;[lia|reflexivity]).
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c&Jump)].
+rewrite Data in Fetch;destruct calldata_nullary_route as(R&Fn).
exact(YgcI input ctxt s0 k s t ev rec _ _ _ a D R Fn(YgcH input ctxt s0 k ev rec a(memory s a)D Fr Gap Watch ltac:(lia))Site Fetch M Fr Gap Hand(conj Live eq_refl)Run).
+rewrite Jump in Fetch.
refine(YgcF c s t ev rec a Fetch M Fr Gap Watch _ Hand(conj Live eq_refl)Run).
intro Eq;apply(f_equal w2n)in Eq;rewrite Off,Yo in Eq by(pose proof(w2n_lt ev);lia);lia.
- refine(proj2(YgMt s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp Tables(Pass _ Tables)Hp0 Dom Be _)).
intros a A B;apply Keep;lia.
Qed.
Lemma YglB input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached QG.entry_call start Yz s ->Yk3 op ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) & (P&Rt&Prefix&_) &_)Tables Site Test Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
destruct(YgVC op Test)as(Check&Priced).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Max&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Max.
destruct(Y73 input ctxt s0 k s D Site)as(bsg&ws&Bsg&W&Fit).
rewrite Bs in Bsg;injection Bsg as<-.
destruct(YfZT input ctxt s0 k s t ev rec _ ws D Site Check Fetch Fr Low Gap(proj1 Live)W Run)as(_&Keys&Keep).
pose proof(YU8 input ctxt s0 k s t ev rec(w2w op)D Site Priced Fetch M Fr Gap Live Run)as Bank.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Pass:Ycb s t bs tx msg fence first).
{ intros owns R;apply(YfSS s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h H a L A;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;apply Keep;lia. }
pose proof(proj2(proj2(YgVF input ctxt s0 k s t root stack ev rec tail l op bs D Site Test Fetch Bs ltac:(lia)Nest Xs Run))_(or_introl eq_refl))as Ptr.
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)Pass _ _ Ptr _ Saved).
- intros i I;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- intros i I;destruct(YBl ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Watch:saved_observation ev rec a)by(left;exists i;split;[lia|reflexivity]).
exact(Ygl9 input ctxt s0 k s t ev rec a _ D Site Check Fetch Fr Gap Watch Hand ltac:(lia) (conj Live eq_refl)Run).
- refine(proj2(YgMt s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp Tables(Pass _ Tables)Hp Dom Be _)).
intros a A B;apply Keep;lia.
Qed.
End Qbgr.
Module Qbgs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qtz Q0J Qbw QeU Qbdf Qbde Qbbs Qq0 QfX QT Qag QU Qf6 QdZ QaF Qao Qah Qa7 QaU QQ Qbd Qff Qac Qaz Qaf QC7 Qaq QJ QbD Qaj QgH QY QN QbCw QG Qap QnX QfN QbDH QU3 QbDF Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Example dispatch_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
  Import SourceSemantics.
Lemma YglC {F}(start s:state 64 F)ev rec a v bs site f args:mapped start ->reached QG.entry_call start Yz s ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->YfIC f=true ->YN site f args ->YcR Yz s(fun x=>Y6E x ev rec a v)site f args.
Proof.
intros M Root Fr Gap Cls Bs Lb Room Check Here.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply orb_true_iff in Check as[Stack|Action].
- exact(YgXF Yz s ev rec a v Ms Fr Gap Cls site f args Stack Here).
- apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(Dd:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);rewrite C in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Dd Look)as(off&_&Of& ->).
set(en:=set_locals ls(dec_clock x))in*.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yk6 _(YkE 6)(Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
pose proof(YXW en z bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(G&_).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B0;assert(X:w2n bs+72<=w2n b)by lia;exact(proj2(YXW en z bs off b ret Bx Of Bound(or_intror X)Run))).
destruct L as(W&Old).
split;[exact(proj1(Y8X x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|].
rewrite(proj2(YXW en z bs off a ret Bx Of Bound Room Run));exact Old.
Qed.
Theorem YglD {F}(start s t:state 64 F)ev rec a bs op:mapped start ->reached QG.entry_call start Yz s ->YfID op=true ->eval s Yaq=Some(ValWord op) ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->Ye9 ev rec a ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->Y6E s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Root Check Fetch Fr Gap Cls Hand Bs Lb Room Live Call.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 F=>Y6E x ev rec a(memory s a)).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(YgcD x y ev rec a(memory s a)Eq)).
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Body Good.
unfold YfID,Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YGY _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YlD _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(Yvj Yz s P Transport _(YpZ _ _ P Transport YfIC(fun site f args B H=>YglC start s ev rec a(memory s a)bs site f args M Root Fr Gap Cls Bs Lb Room B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaC YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Lemma YglE input ctxt s0 k ev rec a v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->scratchStart<=w2n a ->Yej QG.entry_call start(fun x=>Y6E x ev rec a v)(Yh guestFn_op_tload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>Y6E x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y)by(intros x y E;exact(YgcD x y ev rec a v E)).
assert(Ord:forall p,Yeh(effect_function YcP 2)p=true ->Yej QG.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(YgcG p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W&Old).
split;[exact(proj1(Y8X x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|].
rewrite K by exact Sa;exact Old. }
apply YbN9;[exact Same| |].
- apply(YgXF _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbN6.
+apply Ord;vm_compute;reflexivity.
+refine(YfLY input ctxt s0 k P D Same _ _).
*intros x y(G&H);exact(Scr x y G H).
*intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(YgXF Y9e x ev rec a v Mx Fr Gap Cls site f args);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.
Theorem YglF input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 92)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->Ye9 ev rec a ->scratchStart<=w2n a ->Y6E s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Sa Live Call.
destruct tload_nullary_route as(R&Fn).
exact(YgcI input ctxt s0 k s t ev rec(n2w 92)_ _ a D R Fn(YglE input ctxt s0 k ev rec a(memory s a)D Fr Gap Cls Sa)Root Fetch M Fr Gap Hand Live Call).
Qed.
End Qbgs.
Module Qbgt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QhV Q0J Qzq QLN QbSJ Qbaz QmI Qbfu Qb3 Qbgs Qbbn Qbbs Qas QZ Ql9 Qe0 Qb9F Qv8 QaF Qaa Qah QQ Qa9 Qbz Qbd QJ Qcy Qbi QaK QN Qat QG Qay QaT Qae QU3 QbEC QbC Qa0 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YglG {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s ->Yal bs tx -> (forall a,w2n bs+80<=w2n a ->w2n a+8<=w2n hp -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+64<=w2n a) ->memory t a=memory s a) ->YfW s t tx msg.
Proof.
intros(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_&_&_&Tx&_&G&_)R Ptr Dom Byte(Lo&Hi)Keep.
pose proof(Ydf s hp h Ptr H)as Eq;subst h.
refine(YgMs s t bs pl rows n bo arr tx log builder msg fence first R Dom Byte _ _ _).
- unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);try right;lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);try right;lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
pose proof(Ydf s hp h Ptr Ph)as Eq;subst h.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybq _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya9 s hp hp r q(proj1 Tr) (proj1(proj1 G q I))Same)as Id;subst q.
pose proof(Yf2W s bs pl rows n bo arr tx log builder fence first hp _ r b len G I Seg)as Low.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
assert(Buf:YS bs pl rows n bo arr tx log builder fence first(YD bs)64).
{ left;apply active_key_region. }
pose proof(proj2(proj1 G r I)_ 64 b len Buf Seg)as Away.
unfold YU in Away;unfold YC in Cell;apply Keep;lia.
Qed.
Lemma YglH input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached QG.entry_call start Yz s -> (w2n op=64 \/w2n op=92) ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start M(((B&X) &Chain) &Pre&_)Tables Site Test Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct(lookup_effects input ctxt s0 k s t ev rec _ bs tx msg fence first D Site Test Fetch M Fr Gap Live Pre Run)as(Order&Keys&Fields&Keep).
pose proof(proj2(proj2(YgVI input ctxt s0 k s t root stack ev rec tail l(w2n op)bs tx msg fence first D Site Test Fetch M Nest Xs(Chain ev rec tail(conj Ev(conj Cur Spill)))Pre Run))_(or_introl eq_refl))as Ptr.
destruct Pre as(P&Rt&Prefix&Key).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Max&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Max.
assert(Bank:YdO s t ev rec).
{ destruct Test as[E|E];rewrite E in Fetch.
- exact(YU8 input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Run).
- exact(YfSU input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Pass:Ycb s t bs tx msg fence first).
{ intros owns R;refine(YfSj s t bs tx msg fence first owns P R Rt Prefix Key Order _ _ _ Dom Be Fields Keep);apply Keys;cbn;tauto. }
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)Pass _ _ Ptr _ Saved).
- intros i I;destruct Order as(Lo&Hi);unfold Yl;apply(Keep hp Hp);rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;try right;lia.
- intros i I;destruct(YBl ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Watch:saved_observation ev rec a)by(left;exists i;split;[lia|reflexivity]).
destruct Test as[E|E];rewrite E in Fetch.
+exact(YglD start s t ev rec a bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Watch Hand Bs ltac:(lia)ltac:(right;lia) (conj Live eq_refl)Run).
+exact(YglF input ctxt s0 k s t ev rec a D Site Fetch M Fr Gap Watch Hand ltac:(lia) (conj Live eq_refl)Run).
- exact(proj2(YglG s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp Tables(Pass _ Tables)Hp Dom Be Order(Keep hp Hp))).
Qed.
End Qbgt.
Module Qbgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzq Qbay Qbbo Qbax Qbaz Qbb2 Qgx QmI Qgw Qbgo Qbar QcI QOA QZ Qaw Ql9 Qe0 Qan QaF QbN QaG Qah QVj Qxe QmA QQ QWg Qbz Qbd QhK Qgk QJ QN QG QU3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition YglI(s:S)(op:word 8):Prop:= (w2n op=53 \/exists c,w2n op=YGK c) \/ (w2n op=64 \/w2n op=92) \/Yk3 op \/Ynd s(w2n op).
Lemma YglJ input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start Yz s ->YbZ start s ->YZ s ->w2n YG<=w2n bs ->YglI s op ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->Yyk s ->Yyk t.
Proof.
intros D start M(((B&X) &Chain) &Pre&_)Site BufHead Arena Sponge Test Fetch Run Old.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
pose proof(conj Ev(conj Cur Spill):YaH s ev rec tail)as C.
destruct(X ev rec tail C)as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
pose proof Pre as(P& (hp&old&fresh&warm&Hp&Al&Max&BT&TF&FM&MF&FH&Bs&_) &_).
enough(Pair:YdO s t ev rec/\Yl t ev 112=Yl s ev 112).
{ destruct Pair as((((A&R&_) &_) &Obs) &Ptr).
exact(YgX5 s t ev rec tail root stack Spill Nest A R Obs Ptr(Old ev rec tail C)). }
destruct Test as[LoadCase|[Lookup|[Ar|Mem]]].
- split.
+change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct LoadCase as[Data|(c&Jump)].
*rewrite Data in Fetch;exact(YfKm input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Run).
*rewrite Jump in Fetch;exact(YfJn c s t ev rec Fetch M Fr Gap Live Run).
+exact(proj1(proj2(YgV4 input ctxt s0 k s t root stack ev rec tail l op D Site LoadCase Fetch M Nest Xs Run))).
- change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
split.
+destruct Lookup as[E|E];rewrite E in Fetch.
*exact(YU8 input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Run).
*exact(YfSU input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Run).
+exact(proj2(proj2(YgVI input ctxt s0 k s t root stack ev rec tail l(w2n op)bs tx msg fence first D Site Lookup Fetch M Nest Xs(Chain ev rec tail C)Pre Run))_(or_introl eq_refl)).
- destruct(YgVC op Ar)as(Check&Price).
split;[exact(YU8 input ctxt s0 k s t ev rec(w2w op)D Site Price Fetch M Fr Gap Live Run)|].
change(w2n hp<=scratchStart)in Max.
exact(proj2(proj2(YgVF input ctxt s0 k s t root stack ev rec tail l op bs D Site Ar Fetch Bs ltac:(lia)Nest Xs Run))_(or_introl eq_refl)).
- destruct BufHead as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
split.
2:{ exact(proj2(proj2(YgVN input ctxt s0 k s t ev rec op bs hp D Site Mem Fetch Hp Max Sponge M Arena Buf Fr Gap Live Run))_(or_introl eq_refl)). }
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct(classic(w2n op=81 \/exists rev,w2n op=YMO rev))as[[Hit|(rev&Hit)]|Other].
+rewrite Hit in Fetch;exact(YfLb s t ev rec Fetch M Fr Gap Live Buf Arena Run).
+rewrite Hit in Fetch;exact(YfNY input ctxt s0 k s t rev ev rec D Site Fetch M Fr Gap Live Buf Arena Run).
+assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YUi start s M0(Yac guestAst _ s0 D)Site)as KR.
exact(proj1(Ygl6 input ctxt s0 k s t(w2n op)ev rec D Site Mem Other KR M Arena Live Buf Fetch Fr Low Gap Run)).
Qed.
End Qbgu.
Module Qbgv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QTm Qbbp Qbbo Qbgu Qgx QbRv QmI QeO Qgw Qbbn QcI Qan QaF FrameIterationWork QbT Qam QQ Qbd QJ Qab QY QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import ListNotations.
Lemma YglK(s:S)(op:word 8):YgWx s op ->(forall v,~YgB5 s v) -> ~YglI s op ->List.In(w2n op)YfS.
Proof.
intros(Rem&_)Range No.
assert(In:List.In(w2n op)YgBA).
{ refine(YgBD(fun n=>negb(existsb(N.eqb n)YgB9)) (w2n op)YfT1 Rem _).
apply Bool.negb_true_iff;destruct(existsb _ _)eqn:E;[|reflexivity].
apply existsb_exists in E as(v&Iv&Eq);apply N.eqb_eq in Eq;subst v;exfalso;apply No.
unfold YgB9 in Iv;apply in_app_iff in Iv as[Bytes|Ar].
- destruct Bytes as[H|[H|[H|[H|[H|[]]]]]];symmetry in H.
+left;now left.
+right;left;now left.
+left;right;now exists false.
+left;right;now exists true.
+right;left;now right.
- right;right;left;now apply in_app_iff in Ar. }
assert(Case:YH7(w2n op)).
{ destruct(YgBC _ In)as[H|H];[right;right;now left|].
destruct(YgB4 _ H)as[A|[A|A]];[now left|right;now left|right;right;now right]. }
destruct(YgE5 s _(fun B=>No(or_intror(or_intror(or_intror B))))Case)as[Writers|(_&Fail)].
- exact Writers.
- exfalso;exact(Range _ Fail).
Qed.
Definition YglL(s t:S)(R:S->word 8->Prop):Prop:=exists pc(op:word 8)u,let en:=Ybj(YaX s)pc in eval s(Ybb(strlit "ev")0)=Some pc/\eval en Yaq=Some(ValWord(w2w op)) /\ reached YR s Yz en/\evaluate(Yz,en)=(None,u) /\ Yj t=Yj u/\YgWx en op/\R en op.
Lemma YglM input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start YR s ->YbZ start s ->YZ s ->w2n YG<=w2n bs -> (forall en,Yj en=Yj s ->forall v,~YgB5 en v) ->Yyk s ->~Yyk(dec_clock t) ->YgX8 s t ->YglL s t(fun _ op=>List.In(w2n op)YfS).
Proof.
intros D start M Sep At Bank Arena Sponge Range Old Bad(pc&op&u&Pc&Fetch&Site&Call&End&Long).
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long _)))))).
apply(YglK en op Long(Range en eq_refl));intro Test.
pose proof(Yt9 start s en eq_refl(N.le_refl _)Bank)as Bn.
apply Bad;apply(creation_frame u(dec_clock t)End).
exact(YglJ input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first lo op D M(YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl Bn Sep) (reached_trans _ _ _ _ _ _ At Site)Bn Arena Sponge Test Fetch Call(creation_frame s en eq_refl Old)).
Qed.
End Qbgv.
Module Qbgw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QnK QmI QzT Qbfu QbgY Qbga QbbM Q9e QbbL Qro QcI Qas QaF Qcp FrameIterationWork Qa4 QbT Qam Qcm QaE Qos Qbq QaR QQ Qac Qaz Qb5 QlQ QJ Qab QN Qap.
Import Qbgl Qbgm Qbbn QbSa Ql9 Qgp QbRv QgT Qbgp Qbgr Qbgt Qbgu Qan QG Qar Qgv QaH QY Qb6 Qbgv QeQ Qep QeO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64).
Theorem YglN(start head pre t:S)cell dir floor packet stop:mapped(dec_clock pre) ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock pre) ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->YbZ start pre ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->Ygm(dec_clock pre)tx ->w2n msg+176<=scratchStart ->Ycr t ->Ye2 bs tx msg fence first(dec_clock pre) -> ~Ye2 bs tx msg fence first t ->YgVt(dec_clock pre)t tx msg bs ->Ygko bs pl rows n bo arr tx log buf address msg fence first head cell dir floor packet stop(dec_clock pre)t.
Proof.
intros Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Links Limit Placed Live Lost Pop.
pose proof Live as(_&_&Old&_).
refine(Ygkp bs pl rows n bo arr tx log buf address msg fence first start head pre t cell dir floor packet stop Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Links Limit Placed(fun rec p E=>proj1(Old rec p E))_ Pop).
intros child rec p prev tail Chain Fields Slot Marks Target.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre Sep)as Tick.
apply Lost;exact(Ygjw start(dec_clock pre)t child rec p prev tail bs tx msg fence first(proj1(proj1 Tick))Chain Fields Slot(fun _=>Marks)Live).
Qed.
End Pop.
Section Driver.
Context(bs tx msg fence first:word 64).
Local Abbreviation Live:=(Ye2 bs tx msg fence first).
Definition YglO(head:S)cut:Prop:=forall z out,Qbq.driver_prefix head z ->Yan Yar z=true ->cut<=clock z ->evaluate(YR,dec_clock z)=(None,out) ->Yan Yar out=true ->cut<=clock out ->Live(dec_clock z) ->~Live out ->YgVr(dec_clock z)out ->YV2(dec_clock z)out.
Definition YglP(head:S)hi lo:Prop:=exists x y pc(op:word 8)u,let en:=Ybj(YaX(dec_clock x))pc in Qbq.driver_prefix head x/\Yan Yar x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yar y=true/\ lo<=clock y/\clock y<clock x/\clock x<=hi/\Live(dec_clock x) /\~Live y/\ eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\eval en Yaq=Some(ValWord(w2w op)) /\ reached YR(dec_clock x)Yz en/\evaluate(Yz,en)=(None,u) /\ Yj y=Yj u/\YgWx en op/\List.In(w2n op)YfS.
Theorem YglQ head hi lo:mapped head ->YglO head lo ->forall input ctxt s0 k pl rows n bo arr log buf address floor,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->w2n YG<=w2n bs -> (forall en,reached QG.entry_call start Yb8 en ->lo<=clock en ->YZ en) ->Yrc head lo -> (forall z,Qbq.driver_prefix head z ->Yan Yar z=true ->lo<=clock z ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first floor z/\ YbZ start z/\Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)) ->Ygjp bs tx msg fence first head hi lo ->YglP head hi lo.
Proof.
intros M Bound input ctxt s0 k pl rows n bo arr log buf address floor D start Root Sponge Arena Credit Past(x&y&Path&On&Run&Next&Low&Less&High&Old&Bad).
assert(Mx:mapped(dec_clock x))by exact(path_mapped _ _ _ _ M(Ycl head x Path)).
destruct(YaC YE YR(dec_clock x))as(j&W).
enough(Site:exists pc(op:word 8)u,let en:=Ybj(YaX(dec_clock x))pc in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\eval en Yaq=Some(ValWord(w2w op)) /\ reached YR(dec_clock x)Yz en/\evaluate(Yz,en)=(None,u) /\ Yj y=Yj u).
{ destruct Site as(pc&op&u&Site);exists x,y,pc,op,u.
destruct Site as(Pc&Fetch&At&Call&End).
refine(conj Path(conj On(conj Run(conj Next(conj Low(conj Less(conj High(conj Old(conj Bad(conj Pc(conj Fetch(conj At(conj Call(conj End _)))))))))))))).
set(en:=Ybj(YaX(dec_clock x))pc)in*.
destruct(Past x Path On ltac:(lia))as(Sep&Bank&J).
pose proof(YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first floor eq_refl(Yt9 start x en eq_refl ltac:(change(clock x-1<=clock x);lia)Bank)Sep)as Here.
pose proof(Yog bs tx msg fence first(dec_clock x)en eq_refl Old)as Init.
assert(Stop:~Live u)by(intro K;exact(Bad(Yog bs tx msg fence first u y End K))).
pose proof(Ycs(dec_clock x)en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1(proj1(proj1 J))))as Tables.
enough(Pair:YgWx en op/\~YglI en op).
{ destruct Pair as(Long&Ex);exact(conj Long(YglK en op Long(proj2(proj2(YrF x en(Credit x Path On ltac:(lia))eq_refl)))Ex)). }
split.
2:{ intro Reader;apply Stop.
pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head x Path))as Loop.
destruct(Yfe x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(reached_trans _ _ _ _ _ _ Iter At)as Site.
destruct Reader as[LoadOp|[Lookup|[Arith|Mem]]].
- exact(YglA input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first floor op D Mx Here Tables Site LoadOp Fetch Call Init).
- exact(YglH input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first floor op D Mx Here Tables Site Lookup Fetch Call Init).
- exact(YglB input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first floor op D Mx Here Tables Site Arith Fetch Call Init).
- refine(Ygl7 input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first floor op D Mx Here Site Tables(Yt9 start x en eq_refl ltac:(change(clock x-1<=clock x);lia)Bank) (Arena x Loop ltac:(lia))Sponge Mem Fetch Call Init). }
destruct(Yq0(w2n op))eqn:Test.
- exfalso;apply Stop.
refine(Ygkr start en u bs pl rows n bo arr tx log buf address msg fence first floor op Mx Here Tables Test Fetch Call Init).
- assert(Reject:~(YsF en op \/Yss en op)).
{ intro Early;apply Stop;exact(Ygks start en u bs pl rows n bo arr tx log buf address msg fence first floor op Mx Here Tables Early Fetch Call Init). }
exact(conj(YgBj op Test)(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E)))). }
destruct(classic(YbH(dec_clock x)y j))as[Clean|Non].
- destruct(Bound x y Path On ltac:(lia)Run Next Low Old Bad(ex_intro _ j(conj W(or_introl Clean))))as(pc&op&u&Pc&Fetch&_&_&Rest).
exists pc,op,u;exact(conj Pc(conj Fetch Rest)).
- destruct(YlZ(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(pc&u&op&fee&Pc&Fetch&Call&_&End&_)];[contradiction|].
exists pc,op,u;exact(conj Pc(conj Fetch(conj(Ykm _ _ _ _ j pc(proj1 Mx)(reached_root _ _)Run W Non Pc)(conj Call End)))).
Qed.
End Driver.
End Qbgw.
Module Qbgx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qlz Q71 QFj QbbF QbNe Qas QU QL7 Qw5 Qvx QgY QaE QQ Qko Qaf Qaq QbLq QJ QN QG Qay QaA QanD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Theorem YglR {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=YfwP::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya u(strlit "k")(YD bs) ->YbL u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yfm u t bs tx msg fence first.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y5g _ _ _ _ _ Call))). }
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeVT u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(YfwO u f YfwP rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcX u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(Yvp u z(empty_locals(set_locals(locals u)z))_ _ _ _ _ eq_refl _).
refine(Yqz u en z _ _ _ _ _ _ _).
{ intros owns R;exists owns;split;[exact(YTJ u en _ _ _ _ _ owns eq_refl R)|auto]. }
refine(YgVh start en z bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo L tab v M Inp Before After Slot T K _).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qko.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVV)as ->.
destruct(Yfqx false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVW)as ->.
right;exact(conj Visit Body).
Qed.
End Qbgx.
Module Qbgy.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbl Qdi QeG Qbi QaQ Qat Qae QbC Qa0 Qad.
Open Scope N_scope.
Theorem YglS {F}(s t:state 64 F)bs tx msg fence first hp stop owns(buf:word 64)bytes:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->(w2n bs+80<=w2n buf \/w2n buf+bytes<=w2n bs) ->w2n buf+bytes<=w2n tx -> (exists q len,owns q len/\ w2n q<=w2n buf/\ w2n buf+bytes<=w2n q+len) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+bytes<=w2n a ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span Before After(q&size&Own&Bot&End)BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r&b&n&I&Seg&Cell)]]];apply Write;unfold YC in*;try lia.
pose proof(proj2(proj1 Gr r I)q size b n Own Seg)as Ext;unfold YU in Ext;lia. }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Ylx s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Qbgy.
Module Qbgz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC Qbw Qbc QaD Qlz Q71 QFj QbNg QbIQ QbFK Qbgx Qey Qas QT Q8d QU Qxv Qec Qv8 Qvx QnJ QgY QaE QQ Qa9 Qax QxJ Qac QbG QIA Qko QJ Qab Qbgy QY QaQ QN SiteTracker QG Qay Qby QH0 Qae Qad.
Import QCO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Theorem YglT {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in let P:=fun s=>YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start YBq e ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YBq,e)=(Some(panSem.Return ret),t) ->Yfm e t bs tx msg fence first.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YGa in Hi;lia).
cbn[YBq Yh guestFn_set_transient_storage body]in Run.
destruct(Yxv YBq e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgY.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVZ)as ->.
destruct(YjT(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YFJ(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxv _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YD0 e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(Pair2:Yfm e x2 bs tx msg fence first).
{ intros extra Rt.
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 e bs tx msg fence first owns)by exact(Yrm e bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(G:globals x2=globals e)by exact(eq_trans G2 G1).
refine(YglS e x2 bs tx msg fence first h h owns(YD bs)64 RO Hp _ Al(conj(N.le_refl _)Hi) (or_introl Early)ltac:(lia)_ _ _(eq_trans Dom2 D1) (eq_trans B2 B1)_).
- unfold Yn;now rewrite G.
- exists(YD bs),64;split;[|lia]. right;left;left;unfold YbC;right;right;right;left;left;left;split;reflexivity.
- now rewrite G.
- now rewrite G.
- intros;apply W;lia. }
assert(K2:Ya x2(strlit "k")(YD bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Move:forall x y,Yj y=Yj x ->Yfm e x bs tx msg fence first ->Yfm e y bs tx msg fence first)by(intros x y;apply Yvp).
eapply(Move t2);[reflexivity|].
destruct(Yfgj _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(Yqz e x2 t2 _ _ _ _ _ Pair2 _).
exact(YglR start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxv _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yeb _ _ _ _ _ _ _ _ Yez D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdX(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeTF _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoU in D.
injection D as<-;injection E as<-;apply YeKy;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(stop:=Yab h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(YxE x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(K5:Ya x5(strlit "k")(YD bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(Yqz e x2 t4 _ _ _ _ _ Pair2 _).
refine(Yqz x2 x5 t4 _ _ _ _ _ _ _).
+intros owns R0;exists owns;split;[|auto].
refine(Yt7 x2 x5 _ _ _ _ _ owns h stop R0 _).
constructor.
*unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
*unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
*unfold stop,Yab;apply aligned_align.
*lia.
*apply RestG;discriminate.
*apply RestG;discriminate.
*exact(eq_trans D5 D4').
*exact(eq_trans B5 B4).
*exact Keep.
+exact(YglR start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qbgz.
Module Qbh0.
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
Import QaC Qk1 QeU Qbc Qlz QbYo Q71 QCi QbNk QtO QzC QNq QbNi QbgU Qbdg QFj QDp QbIP QbbF Qbgz QbNh QbTB QbIS QbOC QbIR Qas QZ QT Qag Q8d Qa2 QU QYJ Qf6 QdZ Ql9 QSn QKo Qayw Qayv QDD QJl Qvx QaF Qaa Qao QEJ Qayy Qzy QgY QaE QaxN QaU Qfs QrD QQ Qa9 QzB QfO Qbd QxJ Qac Qai Qaz QbG QdK Qko Qcn Qaf Qc4 QJ Qab Qaj QsB QfM Qbgy QgH Qb5R QY QaxM Qnl QaQ QN Qat QyK QKi SiteTracker QG Qap QLm Qay Qby QaT QfN Qae QdJ Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YglU {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:let builder:=BuilderKeyBuffer buf in let Q:=fun x=>YbL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCL ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx -> (forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab) ->scratchStart<=w2n rec ->YUM ev rec addr ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->Ylr h t bs tx msg fence first ev rec addr.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YC tx 72(tx+n2w 64)%w)by(unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfy6 bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YC in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\Yfm h x bs tx msg fence first/\(forall a,Yfy6 bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ refine(Yqz h x y _ _ _ _ _ PairX _).
intros owns Rt;exists owns;split;[|auto].
apply(Yje x y _ _ _ _ _ owns Rt D B);intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(YzC x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
assert(Id:Yfm h h bs tx msg fence first)by(intros owns Rt;exists owns;auto).
refine(Y3g(Yh guestFn_op_tstore)h P Move YMi _ M tstore_checked r t(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YMi in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAl f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yug;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YEH _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ refine(Yqz h x z _ _ _ _ _ PairX _).
intros owns Rt;exists owns;split;[|auto].
pose proof Rt as(top&_&_&_&Ptr&A&Lim&_).
refine(Yt7 x z _ _ _ _ _ owns top top Rt _).
constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YgcJ _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YxE x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbK key 7 f((proj1(forallb_forall _ _))Check f(YCs f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Yxk guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGL;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y7M x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+refine(Yqz h x z _ _ _ _ _ PairX _).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
intros extra Rt.
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 x bs tx msg fence first owns)by exact(Yrm x bs tx msg fence first extra _ Rt RM).
exists owns;split;[|intros;now left].
pose proof RO as(top&_&_&_&Ptr&A&Lim&_).
refine(YglS x z bs tx msg fence first top top owns kb 32 RO Ptr _ A(conj(N.le_refl _)Lim) (or_intror Kgap)ltac:(lia)_ _ _ D B Words).
*unfold Yn;now rewrite G.
*exists(n2w 88),(w2n bs+80-88);split;[right;left;left;unfold YbC;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
*now rewrite G.
*now rewrite G.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YPK x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current(YKQ x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeVi h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(Yfgl h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YPK x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current(YKQ x z ev rec Fr Gap(Yfgh x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:YeY(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QyK.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVj)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ At))as Hit.
destruct(YfwS start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qko.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfy7 bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(YcX x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+refine(Yqz h x z _ _ _ _ _ PairX _).
refine(Yqz x en z _ _ _ _ _ _ _).
{ intros owns Rt;exists owns;split;[exact(YTJ x en _ _ _ _ _ owns eq_refl Rt)|auto]. }
exact(YglT start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qko.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk)So(YcX x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
Theorem YglV input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yid s ev rec ->Yb7 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YUM ev rec addr ->Ye9 ev rec addr ->cellP s ev rec addr(memory s addr) ->YdO s t ev rec/\ Yfm s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Align Fields K0s Kpl PL(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows)Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeW9 input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as<-;rename K0s into Key.
destruct(YLM input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(proj1(proj1 Align))as Live.
split.
{ exact(proj1(YgEf s t ev rec bs pl rows n bo arr tx log builder msg fence first kb Ms Fr Gap Align R Key Low88 ltac:(lia)Before After Journal Cap K0 Order Fetch Call)). }
set(op:=93).
rename Key into Kbuf.
assert(Byte:List.In op YCf)by(unfold op;cbn;auto 9).
set(en:=YaY s(n2w op)).
pose proof(YiG _ sys s t _(proj1 Ms)Path Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuQ op))h ->Yj h=Yj s ->evaluate(Yh(YuQ op),h)=(r,y) ->Yah r ->Ylr s y bs tx msg fence first ev rec addr).
{
intros h y r Hit Eq Body Good.
change(reached main sys(Yh guestFn_op_tstore)h)in Hit.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiI s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YglU start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)as(Reg&Cy).
split;[|now rewrite Mem in Cy].
refine(Yqz s h y _ _ _ _ _(Yvp s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
clear - en op main BodyCell Ms Dispatch Fetch Call Byte Fr Gap Lo Hand.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Ylr s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main sys en z op _ _ ret(YG6 op Byte)(YG5 op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main sys en z op _ _ exn(YG6 op Byte)(YG5 op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaC YE Yz s)as(kk&W).
destruct(Yg2 s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&WorkDispatch& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(Reg&_&_&Keep).
split;[exact(Yvp s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg&Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(Yvp s u t _ _ _ _ _ End _).
refine(Yqz s z u _ _ _ _ _ Reg _).
destruct(Yux entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(Yt7 z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qbh0.
Module Qbh1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qlz QzC QmI Q8s Qbbi QbgU Qbdg Qbbn Qbh0 QDp QbbK Qas QZ QT Qaw QYJ Ql9 Qcl QaF Qaa QaG Qah QaE Qos QQ Qbd Qai QJ QN QG QdJ.
Import Qbfu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YglW input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yer s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sys ->w2n log+YP<=w2n tx ->Yb7 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
assert(Align:Yid s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzr in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdO s t ev rec/\Yfm s t bs tx msg fence first/\Yl t rec i=Yl s rec i).
{ intros i Choice;destruct(YBl ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YUM ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YglV input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YLh s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt&Obs) &Reg&_).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&_&_&Links) &_).
pose proof(proj1 Xt)as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
destruct Layout as(ws&item&items&_&_&_&_&_&_&Rows).
destruct(YgVn input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items D M Base Root Site Cut U P After Fr Gap Lo Live Fields Rows Fetch Call _(or_introl eq_refl))as((_&Rec) &_&Pointer).
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1 Xt)Obs(Y4z _ _ _ _ _ _ _ Reg)_(fun i Ch=>proj2(proj2(Watch i Ch)))Pointer(proj2 Rec)Saved).
intros i I;destruct I as[<-|I].
- exact(proj1 Rec).
- refine(YXu s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(YgcR s ev rec j Fr Gap Live H)as(Cls&Hand&Unt&Rx&Cell).
exact(proj2(proj2(YgVm input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items _ D M Base Root Site Cut U P After Fr Gap Lo St Fields Rows Fetch Call(conj Cls Rx)Hand Cell))).
Qed.
End Qbh1.
Module Qbh2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import QjI Qzq QbFU Qlz QbYo Q71 QCi QFG QbgU QbbB QZ QT QU Qky Qf6 QdZ Ql9 QbW Qan QaF Qah QqO Qm2 Qgo QaU Qfs QsY QdH QdD QQ Qa9 Qbz Qbd QeY QxJ Qac Qai Qaz QJ QaV Qab Qaj QsB QgH QY QN Qkl QKi QG Qap QfN Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YglX input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (YUM ev rec addr \/YeR ev rec addr) ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->YcG bs target ->let P:=fun s=>Ylr h s bs tx msg fence first ev rec addr/\rj_inv h ev rec tail l bs tx msg fence first s/\ YeZ s bs pl rows n bo arr tx log builder msg fence first/\ Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Clear N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
refine(YgVb body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Rows&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(watch_frame h x y _ _ _ _ _ _ _ _ F Rows)|].
exact(conj(Yj0 x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkH x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (proj2(Yhl x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Rows&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[destruct Clear as[Clear|Clear];[exact(YgjT stmt h x y ev rec fuel o _ _ _ _ _ addr Check Mx Fr Gap Clear Call Flow Rows)|exact(watch_stack stmt h x y ev rec fuel o _ _ _ _ _ addr Check Mx Fr Gap Clear Call Flow Rows)]|].
exact(conj(Yue x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(YrM stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (proj2(Ytl stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Rows&J&Ix&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yfq en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yem en bs tx target).
{ destruct TK as[Lo|Hi];[exact(YpS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygr en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
pose proof(YPJ input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)as Jz.
destruct(Y9r input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
assert(HighAddr:w2n rec<=w2n addr)by(destruct Clear as[Clear|Clear];exact(proj1(proj2(proj2 Clear)))).
split.
{ destruct Rows as(R&Cell).
exact(conj(Yqz h en z _ _ _ _ _ R Reg) (YPK en z ev rec addr _ Fr Gap HighAddr Cell(proj1(proj1 Jz))High)). }
split;[exact Jz|].
exact(YfZD input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
Theorem YglY input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->YcG bs target ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeZ s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) -> (YUM ev rec addr \/YeR ev rec addr) ->Ye9 ev rec addr ->cellP s ev rec addr(memory s addr) ->YdO s t ev rec/\Yfm s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=71).
assert(Byte:List.In op YCf)by(now left).
set(en:=YaY s(n2w op)).
pose proof(YiG _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuQ op))h ->Yj h=Yj s ->evaluate(Yh(YuQ op),h)=(r,y) ->Yah r ->YdO s y ev rec/\Ylr s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(YkH s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yhl s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
change(reached main sys(Yh guestFn_op_selfbalance)h)in Site.
change(evaluate(Yh guestFn_op_selfbalance,h)=(r,y))in Run.
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yl h ev 112=Word cm)by(unfold Yl;rewrite Mem;exact C).
assert(Th:Yl h cm 32=Word target)by(unfold Yl;rewrite Mem;exact Target).
assert(Bh:Ylr h h bs tx msg fence first ev rec addr).
{ split;[intros owns Q;exists owns;auto|rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)]. }
destruct(YglX input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr D Sys Site U V Time Floor Order Clear N Lim Ch Th TK(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(proj2 LF))))Run Good)as((Reg&Cy) &Jy&_).
split.
- destruct Jy as(Xy&_&Obs);split;[exact(proj1 Xy)|intros loc H;rewrite(Obs loc H);now rewrite Mem].
- split;[|now rewrite Mem in Cy].
refine(Yqz s h y _ _ _ _ _(Yvp s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YdO s z ev rec/\Ylr s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main sys en z op _ _ ret(YG6 op Byte)(YG5 op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
destruct(BodyCell h y _ Visit Eq Eval Logic.I)as((Ly&O) &Watch).
split;[split;[exact(YeA y z ev rec(f_equal(@Yx _)Fin)Ly)|intros loc A;rewrite(f_equal(@memory 64 _)Fin:memory z=memory y);exact(O loc A)]|exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin Watch)].
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main sys en z op _ _ exn(YG6 op Byte)(YG5 op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
destruct(BodyCell h y _ Visit Eq Eval eq_refl)as((Ly&O) &Watch).
split;[split;[exact(YeA y z ev rec(f_equal(@Yx _)Fin)Ly)|intros loc A;rewrite(f_equal(@memory 64 _)Fin:memory z=memory y);exact(O loc A)]|exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin Watch)]. }
split;[exact(Y7R s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Call)|].
destruct(YaC YE Yz s)as(kk&W).
destruct(Yg2 s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(_&Reg&_&_&Keep).
split;[exact(Yvp s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(_&Reg&Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(Yvp s u t _ _ _ _ _ End _).
refine(Yqz s z u _ _ _ _ _ Reg _).
destruct(Yux entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(Yt7 z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qbh2.
Module Qbh3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import lemmas.
Import Qb3 QbgI QbgJ QUO QZ Qaa Qao QfB QEJ QsY Qbz QgC QeC Qma QN QVr Qsf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma YglZ {F}(en z o:state 64 F)root stack ev rec tail l bs tx msg fence first sp:nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->Ygiv en z ->Ycb en z bs tx msg fence first ->YFN en z bs tx msg fence first ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx& (owns&Rt&Res) &Ox)Sp SpLo SpRec Protected Pass Words.
destruct(Protected sp Sp)as(Upper&Keys&Dom&Grows).
assert(High:forall a,w2n sp<=w2n a ->memory z a=memory en a)by(intros;apply Upper;lia).
pose proof(Words owns Rt)as Track.
pose proof Lx as(Sx&Px&_).
pose proof Px as(Act&Tl&_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r/\YC4 en p r).
{ intros p r[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(Yfh en ev rec Act))).
- destruct(Ymd _ _ _ _ _ N p r I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(Yfh en p r(Tl p r I))]]. }
assert(Hdr:forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,Yl en p 136=panSem.Word tab ->w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r I tab T;destruct(Frames p r I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite T in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&E);lia. }
destruct(YTb en ev rec tail Px)as(hp&Hp).
  assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;apply Keys;cbn[frame_keys List.map List.In]in Ik;cbn[List.In];tauto. }
split.
- apply(YfYI en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+exact Grows.
+intros a A;destruct(YzO en ev rec hp a(Yfh en ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
*destruct(YK6 en ev rec hp a(Yfh en ev rec Act)Fe Hp A Below)as(b&len&Rs&Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob&Mb);exact(Track b len Ob Mb a Cw).
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r b len I Rs a Cw;destruct(Res p r(or_intror I)b len Rs)as(Ob&Mb);exact(Track b len Ob Mb a Cw).
- split.
+exists owns;split;[exact(Pass owns Rt)|].
intros p r I b len Rsz.
destruct(Frames p r I)as(Fp&Sr&Pp).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab&keys&nodes&ord&cap&T136&_).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' &k1&n1&o1&c1&z1&t1&P136x&D1&Order&W1&Rb&L1);pose proof Order as(O1&O2&O3&O4&O5);lia. }
assert(P136:Yl en p 136=panSem.Word tab)by(unfold Yl in*;rewrite<-K136;exact T136).
destruct(Hdr p r I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YCb en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r I b len Rse)as(Ob&Mb);exact(conj Ob Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yo by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qbh3.
Module Q3e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeU QVg QfX QZ QT QU Qod Qaa Qao QaG QaU Qbn QQ Qbd Qff QJ Qab QN.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
  Theorem Ygla {F} root(start s t:state 64 F)ev msg target r(P:state 64 F->Prop):reached root start(Yh guestFn_op_selfbalance)s ->mapped s ->YH ev -> (w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->Yl s ev 112=Word msg ->Yl s msg 32=Word target -> (forall x,P x ->YF x ev) -> (forall x y,Yj y=Yj x ->P x ->P y) -> (forall stmt x y o fuel,Yeh(effect_function YcP fuel)stmt=true ->mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaZ o ->P y) -> (forall en z v,reached root start(Yh guestFn_get_account)en -> (exists mid,evaluate(YsC,s)=(None,mid) /\Yj en=Yj mid) ->Ya en(strlit "addr")target ->P en ->evaluate(Yh guestFn_get_account,en)=(Some(Return v),z) ->P z) ->P s ->evaluate(Yh guestFn_op_selfbalance,s)=(r,t) ->Yah r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YsC,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(Phrase YsC s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good||contradiction. }
pose proof(Phrase YsC s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yl mid ev 112=Word msg).
{ unfold Yl;rewrite(YfZF s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yl mid msg 32=Word target).
{ unfold Yl;rewrite(YfZF s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yo ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YGx]balance_tail)in*.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YGx])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfZG mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YGx](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(Getter en z v GetAt(ex_intro _ mid(conj Fee eq_refl))eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as<- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YI _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yis(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End Q3e.
Module Qbh4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import QVg QbYM Qlz QbYo QCi QgL Qbh3 Qbaf QbgK QbgU Q3e QZ QT Qky Qan Qaa Qah QqO QaU QsY QdH QdD QQ Qw1 Qa9 Qbz QeY Qac Qai QJ QaV QY QN Qkl QG QLm QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem Yglb input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (YUM ev rec addr \/YeR ev rec addr) ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Ycj h bs tx msg fence first target ->Yb7 h tx ->let P:=fun s=>Ylr h s bs tx msg fence first ev rec addr/\ YHz bs pl rows n bo arr tx log builder msg fence first h s/\rj_inv h ev rec tail l bs tx msg fence first s/\ YeZ s bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Clear N Lim C Target TK Fields P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(_&R0&J0&_).
refine(Ygla body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Rows&Rec&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(watch_frame h x y _ _ _ _ _ _ _ _ F Rows)|].
split;[exact(YgUj bs pl rows n bo arr tx log builder msg fence first h x y F Rec)|].
exact(conj(Yj0 x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkH x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (ex_intro _ a(ex_intro _ b(proj2(Yhl x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Rows&Rec&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[destruct Clear as[Clear|Clear];[exact(YgjT stmt h x y ev rec fuel o _ _ _ _ _ addr Check Mx Fr Gap Clear Call Flow Rows)|exact(watch_stack stmt h x y ev rec fuel o _ _ _ _ _ addr Check Mx Fr Gap Clear Call Flow Rows)]|].
split;[exact(YgUm bs pl rows n bo arr tx log builder msg fence first stmt h x y ev rec fuel o Check Mx Fr St Call Flow Rec)|].
exact(conj(Yue x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(YrM stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (ex_intro _ a(ex_intro _ b(proj2(Ytl stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid&Fee&Eq)Key(Rows&Rec&J&Ix&a&b&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yfq en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(FieldsE:Yb7 en tx).
{ apply(Yih h en tx Fields).
intros spec I;pose proof(YDd spec I)as Small.
pose proof(proj1 R0)as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Yub YsC h mid ev rec 2%nat None eq_refl(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YTX h en bs tx msg fence first target(proj1 Rows)TK)as KeyE.
destruct(YlY en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(Ygj0 input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)as(Iz&Linked&_&Protected&Pass&Marks&Words).
pose proof(YglZ en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
assert(HighAddr:w2n rec<=w2n addr)by(destruct Clear as[Clear|Clear];exact(proj1(proj2(proj2 Clear)))).
split.
{ destruct Rows as(R&Cell).
split;[refine(Yqz h en z _ _ _ _ _ R _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
refine(YPK en z ev rec addr _ Fr Gap HighAddr Cell(proj1(proj1 Jz))_).
intros a0 High;apply(proj1(Protected sp Sp));lia. }
exact(conj(Y4y bs pl rows n bo arr tx log builder msg fence first h en z Rec(conj(proj1(proj1 Iz))Marks))(conj Jz(conj Iz Linked))).
Qed.
End Qbh4.
Module Qbh5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qzq QbYM Qlz Q71 QLN QCi QgL QbbA QbgU Qbh4 QZ QT QU Qky Qf6 QdZ Ql9 QbW Qan QaF Qah QqO QaU Qfs QsY QdH QdD QQ Qa9 Qbz Qbd QeY QxJ Qac Qai Qaz QJ Qab Qaj QsB QgH QY QN QKi QG Qap QfN Qae QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem Yglc input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Ycj s bs tx msg fence first target ->Yb7 s tx ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeZ s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) -> (YUM ev rec addr \/YeR ev rec addr) ->Ye9 ev rec addr ->cellP s ev rec addr(memory s addr) ->YfW s t tx msg/\YdO s t ev rec/\Yfm s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Fields Lo J Ix L Fetch Call Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=71).
assert(Byte:List.In op YCf)by(now left).
set(en:=YaY s(n2w op)).
pose proof(YiG _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuQ op))h ->Yj h=Yj s ->evaluate(Yh(YuQ op),h)=(r,y) ->Yah r ->YHz bs pl rows n bo arr tx log builder msg fence first s y/\YdO s y ev rec/\Ylr s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(YkH s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yhl s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
change(reached main sys(Yh guestFn_op_selfbalance)h)in Site.
change(evaluate(Yh guestFn_op_selfbalance,h)=(r,y))in Run.
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yl h ev 112=Word cm)by(unfold Yl;rewrite Mem;exact C).
assert(Th:Yl h cm 32=Word target)by(unfold Yl;rewrite Mem;exact Target).
assert(Bh:Ylr h h bs tx msg fence first ev rec addr).
{ split;[intros owns Q;exists owns;auto|rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)]. }
assert(RegH:Yfm s h bs tx msg fence first).
{ refine(Yvp s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:Yb7 h tx).
{ apply(Yih s h tx Fields);intros;unfold Yl;now rewrite Mem. }
destruct(Yglb input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target addr D Sys Site U V Time Floor Order Clear N Lim Ch Th(YTX s h bs tx msg fence first target RegH TK)FieldsH(conj Bh(conj(YgQ7 bs pl rows n bo arr tx log builder msg fence first h h(proj1(proj2 LF))eq_refl) (conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b(proj2 LF)))))))Run Good)as((Reg&Cy) &Records&Jy&_).
split;[exact(Y4y bs pl rows n bo arr tx log builder msg fence first s h y(YgQ7 bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)Records)|].
split.
- destruct Jy as(Xy&_&Obs);split;[exact(proj1 Xy)|intros loc H;rewrite(Obs loc H);now rewrite Mem].
- split;[|now rewrite Mem in Cy].
refine(Yqz s h y _ _ _ _ _(Yvp s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
split.
{ refine(proj2(proj1(YgVa main sys s t ev rec op addr bs pl rows n bo arr tx log builder msg fence first Byte At Fetch Ms Fr Gap Lo Hand _ Call))).
intros h y r Site Eq Run Good.
destruct(BodyCell h y r Site Eq Run Good)as(Rec&_&_&Cy);exact(conj Rec Cy). }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YdO s z ev rec/\Ylr s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main sys en z op _ _ ret(YG6 op Byte)(YG5 op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
destruct(BodyCell h y _ Visit Eq Eval Logic.I)as(_& (Ly&O) &Watch).
split;[split;[exact(YeA y z ev rec(f_equal(@Yx _)Fin)Ly)|intros loc A;rewrite(f_equal(@memory 64 _)Fin:memory z=memory y);exact(O loc A)]|exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin Watch)].
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main sys en z op _ _ exn(YG6 op Byte)(YG5 op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
destruct(BodyCell h y _ Visit Eq Eval eq_refl)as(_& (Ly&O) &Watch).
split;[split;[exact(YeA y z ev rec(f_equal(@Yx _)Fin)Ly)|intros loc A;rewrite(f_equal(@memory 64 _)Fin:memory z=memory y);exact(O loc A)]|exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin Watch)]. }
split;[exact(Y7R s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Call)|].
destruct(YaC YE Yz s)as(kk&W).
destruct(Yg2 s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(_&Reg&_&_&Keep).
split;[exact(Yvp s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(_&Reg&Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(Yvp s u t _ _ _ _ _ End _).
refine(Yqz s z u _ _ _ _ _ Reg _).
destruct(Yux entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(Yt7 z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qbh5.
Module Qbh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlz QLN QCi Qbbr QmI Qbfu Q8s QbgU Qbdg Qbh2 Qbbn QbbD Qbh5 Qas QZ QT QdZ Ql9 Qan QaF Qaa QaG Qzy Qos Qfs QsY Qbd Qai QJ QY QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem Ygld input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb7 s tx ->Yfj bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(YUM ev rec a \/YeR ev rec a) ->Ye9 ev rec a ->cellP s ev rec a(memory s a) ->YfW s t tx msg/\YdO s t ev rec/\Yfm s t bs tx msg fence first/\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+refine(proj2(proj1(YgVd input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _(or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+exact(YglY input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(Yglc input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
assert(Watch:forall i,i=72 \/i=80 ->YdO s t ev rec/\Yfm s t bs tx msg fence first/\Yl t rec i=Yl s rec i).
{ intros i Choice;destruct(YBl ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YUM ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(W a(or_introl Clear)Hand(YLh s ev rec a _ Slot(conj Live eq_refl)))). }
destruct(Watch 72(or_introl eq_refl))as((Xt&Obs) &Reg&_).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&_&_&Links) &_).
pose proof(proj1 Xt)as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
destruct(YkL s ev rec 112 Fr Gap Live eq_refl)as(Cls0&Hand0&Unt0&Rx0&Cell0).
assert(Clear0:YeR ev rec(ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _(or_intror Clear0)Hand0 Cell0)as((Msg&Marks) &_&_&Slot).
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1 Xt)Obs(Y4z _ _ _ _ _ _ _ Reg)_(fun i Ch=>proj2(proj2(Watch i Ch)))Slot Marks Saved).
intros i I;destruct I as[<-|I].
- exact Msg.
- refine(YXu s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(YgcR s ev rec j Fr Gap Live H)as(Cls&Hand&Unt&Rx&Cell).
assert(Clear:YeR ev rec(ev+n2w j)%w).
{ refine(conj Cls(conj Unt(conj Rx _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(proj2(proj2(W _(or_intror Clear)Hand Cell)))).
Qed.
End Qbh6.
Module Qbh7.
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
Import QeU Qbc QbNB QtO QzC Qbdg Qx3 QbN8 QbYp QoP QbIT QbIO QbIC QbFL QbID QbFM QbIP QbN7 QbIa QbIb QbIZ QbCC QT Qag Qa2 QYJ Qf6 QdZ Qe0 FirstDirectRows QSn Qw5 Qayw Qayv QaF Qao QEJ Qayy Qzy QgY QaxN QaU Qxe Qfs QrD QdH QQ Qa9 QzB QfO Qbd Qac Qai Qaz QhN QdK Qaf Qc4 Qaq QJ QaV Qab QfM QY QaxM QN SiteTracker QG Qap Qay QuN Qby QfN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import extra.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YGB k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfV,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem Ygle {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r watch:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQ0 h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yid h ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->saved_slot ev rec watch ->w2n rec<=w2n watch ->cellP h ev rec watch(memory h watch) ->cellP t ev rec watch(memory h watch).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good Class High Init.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YD bs)+52<=scratchStart)by(destruct Order;lia).
destruct(Yfgq h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good)as(_&_&Sites).
set(P:=fun x:state 64 F=>cellP x ev rec watch(memory h watch)).
assert(Calls:forall site f args,YOZ f=true ->YN site f args ->YhW(Yh guestFn_op_sload)h P site f args).
2:{ refine(YfHm(Yh guestFn_op_sload)h P(fun x y H _ _=>cellP_data x y ev rec watch _ H)YOZ Calls M sload_checked r t Init Run _).
destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YOZ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAl f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yug.
exact(YgcJ _ h ev rec watch _ M Fr Gap Class site f args Stack Here).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(Yb3 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(cellP_data x z ev rec watch _ D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Yxk guestFn_op_sload h x z site args b ls rt o kb ltac:(unfold YGL;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YgRR x z ev rec watch _ Fr Gap High W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _(YcS x ev rec(proj1 W))A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeY f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
pose proof(All _ _(Yaa _ _ _ _ At))as K.
destruct(YLO(set_locals ls(dec_clock x))z v(YD bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(YgRR x z ev rec watch _ Fr Gap High W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _(YcS x ev rec(proj1 W))A)))).
+destruct(Yfgg h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(Yha x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Yw2)as ->.
apply(YgRR x z ev rec watch _ Fr Gap High W).
-- intros k In;exact(YbN k _(@YnJ F k)_(proj1(forallb_forall _ _)warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
-- intros loc Hloc;exact(YfYi(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx R' E Fr Links K Order Body loc(N.le_trans _ _ _(YcS x ev rec(proj1 W))Hloc)).
*pose proof(Frames site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(Sites _ _ At))as H.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1 W)))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(Yffi(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(YgRR x z ev rec watch _ Fr Gap High W).
-- exact(Yfgp(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfYm(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v Mx R' K Order(YcS x ev rec(proj1 W)) (Yffs(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcS x ev rec(proj1 W))H)Body).
Qed.
Theorem Yglf input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YO0 start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->saved_slot ev rec watch ->w2n rec<=w2n watch ->Ye9 ev rec watch ->cellP s ev rec watch(memory s watch) ->memory t watch=memory s watch.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Class High Hand Initial.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&_&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YLM input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YPO main sys s t _ _ _ sload_route Fn Path Fetch Ms Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 84)))).
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(YgED start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Ms Ready(proj1(proj1(proj1 Live)))Fr Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi(proj2(All _ _ Path))Order Head)as Entry.
pose proof(YfvD input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfus start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfh5 start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfh8 input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(Yfup input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfh3 input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
set(en:=YaY s(n2w 84)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec watch(memory s watch)).
{ intros z r Eval Good.
refine(YzX en z _ _ _(fun x=>cellP x ev rec watch(memory s watch))r sload_route(Yxw _ _ Fn)eq_refl Ms(fun x y=>cellP_data x y ev rec watch(memory s watch))_ Eval Good).
intros u o B0 Flow.
refine(Ygle h u bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o watch Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi _ Order Frames Live B0 Flow Class High Initial).
intros p u0 At;exact(proj2(All p u0(reached_trans _ _ _ _ _ _ Body At))). }
destruct(YaC YE Yz s)as(kk&W).
destruct(Yg2 s t(n2w(84))kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Act)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 watch Hand);exact Az.
Qed.
End Qbh7.
Module Qbh8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC Qb3 QeG Qa9 QaK Qat Qay Qae Qad.
Open Scope N_scope.
Lemma YJM {F}(x y:state 64 F)(kb:word 64)bs pl rows n bo arr tx log builder msg fence first:Yam x bs pl rows n bo arr tx log builder msg fence first ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n a+8<=w2n Yy -> (w2n a+8<=w2n kb \/w2n kb+32<=w2n a) -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory y a=memory x a) ->Ycb x y bs tx msg fence first.
Proof.
intros(hp&old&fresh&warm&Layout)K88 Fit(Lo&Hi)G D B W.
pose proof Layout as(P&Al&Lim&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
assert(Py:Yn y hp)by(unfold Yn;rewrite G;exact P).
refine(Y1N x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout Py Al(conj(N.le_refl _)Lim)ltac:(now rewrite G)ltac:(now rewrite G)D B _).
intros a Cell;pose proof(Yt4 x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a Cell)as End.
destruct Cell as[C|[C|[C|(r&b&len&I&S&C)]]];unfold YC in C;try solve[apply W;lia].
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away.
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early S)as Before.
unfold YU in Away,Before;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia.
Qed.
End Qbh8.
Module Qbh9.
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
Import QeF QaC QhV QbNG QbNH QzT QbNI Qb3 Qui QbNy QbNK Qas QZ QT QU QqS Qvx QaE QQ Qa9 QtS Qab Qkf QN Qau Qay QKR QaT Qae QbC Qa0 QcN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yglg {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yfn s bs key ->G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->Ycb s t bs tx msg fence first.
Proof.
intros builder G R M After Ready Before Rows K Run X Rx.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(YiT s bs tx msg fence first base X RM Rx)as Tables.
apply(Yd3 t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(Yfvm s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YpV s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj Rq(conj(YiL s en h r Entry Row)Q)). }
destruct(Yfvg en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YvF s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (Yfva en O tab key TargetE)T Key V Body)as(Final&Protected&_).
pose proof(YvF fin t bs tx msg fence first O Exit Final)as Own.
exact Own.
Qed.
Theorem Yglh {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yal bs tx ->G s ->R s ->Ya s(strlit "k")(YD bs) ->evaluate(Yec 24 "k",s)=(None,t) ->Ycb s t bs tx msg fence first.
Proof.
intros builder G R M After Order Before Rows K Run X Rx.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(YiT s bs tx msg fence first base X RM Rx)as Tables.
apply(Yd3 t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybq s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yq item).
set(key:=YD bs).
destruct(Yl4 s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 24=Word tab)by(change(Yl(Yj en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:Yfve en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:YfvZ en O tab key).
{ exact(Yfwz head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(Yfvg en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YvF s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final&Protected&_).
pose proof(YvF fin t bs tx msg fence first O Exit Final)as Own.
exact Own.
Qed.
End Qbh9.
Module QbhA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import Qbh8 QbNs QEg Qjo QbNO QbNN QzT Qb3 Qui QFj QbNr QbNz QbNg QbNy Qbh9 QbFM QbFK Qas QT QEr QU Qbe Qec FirstDirectRows Qw5 Qan Qvx QgY QaE QQ Qa9 QtS Qb9j Qab QN SiteTracker Qay Qby QH0 QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Ygli {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfn c bs addr ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfV c YCE mid/\ evaluate(YCE,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ycb c mid bs tx msg fence first/\ Ya mid(strlit "addr")addr/\Yfn mid bs addr/\YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(Yxv YfV c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YCg)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:Ycb c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
refine(YJM c x1(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rc0(N.le_refl 88)_ Order G1 D1 B1(fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
apply(Yfc c x1 mid bs tx msg fence first Pre).
assert(Gx:G x1).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
refine(Yglh head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaT _ _ _)Mark).
apply(YcX z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD0 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
- split.
+destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yfwm c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YiX c c1 bs addr eq_refl Key))as Kz.
exact(Yfwn x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs) (Yha z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (YiX z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaT _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y5f c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfx3 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaT _ _ _)Mark).
*refine(Yfx1 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaT _ _ _)Mark).
apply(YcX z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD0 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End QbhA.
Module QbhB.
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
Import QzT Qb3 Qb9e Qb9Q Qas Qcj QT Qag Qaw Qb9c Qb9F QSD Qan Qvx Qah QaE Qg0 QQ QcY Qac Qai Q6U Qaq QJ Qcv QY QN Qat QG Qar3 Qb9d QasH Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))YdzY.
Local Example storage_witness_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Ycu)Yf3Q=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yglj input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in let X:=Yf3Z s bs pl rows n bo arr tx log builder msg fence first L in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n pl ->YFT s X ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycb s t bs tx msg fence first.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time.
pose proof Rs as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yac _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yh2 Ycu s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:YgH s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(Ycu,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yn in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k Yf3Q ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Ycu,s)(proj1 Ms)AtKey _ _ Run). }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=YP)by reflexivity|| (vm_compute;discriminate).
assert(W:forall b len a,X b len ->YC b len a ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(Yf3Y input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
pose proof RM as(h&os&fs&ws&Lay).
pose proof(proj1 Lay)as H';unfold Yn in H,H';rewrite H in H';injection H' as<-.
refine(Y1N s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws Lay P Al' Span(Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))D Byte _).
intros a Hit.
assert(I:Yf3N s bs pl rows n bo arr tx log builder msg fence first L a).
{ destruct Hit as[C|[C|[C|(r&b&len&Rw&Sg&C)]]];[now left|right;now left|right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
exists hp,os,fs,ws;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror Rw)))). }
assert(Fp:Yea6 s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r&b&len&Rw&Sg&C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h&os0&fs0&ws0&Data);left;exists h,os0,fs0,ws0,L;exact Data. }
pose proof(Yf2Y s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B.
destruct I as[C|[C|[C|[C|(r&b&len&Lr&Sg&C)]]]].
+apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W log YP a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+destruct(Yf3X s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h&os0&fs0&ws0&Data);left;exists h,os0,fs0,ws0,L;exact Data)Sg)as(Lb&Sz&Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
Qed.
End QbhB.
Module QbhC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import QEg Qjo QzT Qb3 Qui QFj QbNx QbNw QbNz Qbh9 QbhA QbFM QbO4 QbhB Qas QT QU Qan Qvx QaE Qno QQ Qa9 QtS Qb9j Qac Qai Q6U Qgv QJ QbX Qab QY QN SiteTracker QG Qay QbO9 Qby Qd3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yglk {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfn c bs addr -> (forall before last,reached YfV c Ycu before ->Ya before(strlit "addr")addr ->YbS before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycu,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Ycb before last bs tx msg fence first) ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->Ycb c t bs tx msg fence first.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Ygli head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close&Prefix&A&Km&Cm&Gm&Rm).
apply(Yfc c mid t bs tx msg fence first Prefix).
refine(Yfc mid last t bs tx msg fence first _(Ya4 last t bs tx msg fence first Close)).
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yfxz YfV c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Ya4 mid last bs tx msg fence first Frame).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(Yfwy head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YiX mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Yfc mid mark last bs tx msg fence first(Ya4 mid mark bs tx msg fence first Entry)).
apply(Yfc mark marked last bs tx msg fence first(Yglg head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YiX mid mark bs addr Entry Km)Gk Rk K Write)).
apply(Yfc marked before last bs tx msg fence first(Ya4 marked before bs tx msg fence first Next)).
refine(Yfc before done_ last bs tx msg fence first _(Ya4 done_ last bs tx msg fence first Exit)).
pose proof(Yfx4 mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcT mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (YiX mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(YfV,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem Ygll input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yfn c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ycb c t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(Yglk head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb Sponge(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(Yglj input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End).
- destruct KeyOrd;lia.
- apply(YDQ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfww before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QbhC.
Module QbhD.
Import QcY Qd1 Qau Qb9e.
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
Import QEg Qjo QzT Qb3 Qui QbNu QbNv QFj QbNw QbhC Qh1 Qas QZ QT Qan Qvx Qao QaE QdH QQ Qa9 QtS Qb9j Qac Qai Qaq QJ QbX QY QN SiteTracker QG Qay Qby Qd3 Qad.
Import QbZl QbOA QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yglm input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) -> (Yr9 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yav(YKr pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ycb x t bs tx msg fence first/\G t/\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfwt head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top&Away)].
- exact(YgTV h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(Yfwu h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(Yfwv x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
apply(Yfc x c t bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)).
exact(Ygll input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YiX x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
exact(Yfy3 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YiX x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
End QbhD.
Module QbhE.
Import QCO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import QaC Qbh8 QbNO QbNN QzT Qb3 Qui QFj QbNg QbNn Qas QDX Qjm Qb0 QZ QT QEr QxH Qec FirstDirectRows Qw5 QE9 Qvx Qao QaE QIR QQ Qa9 Qg7 Qax QaB Qab Qbu Qkf QaK QN Qau Qay Qby QH0 QaT Qx7 Qa8 QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Lemma Ygln {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in 216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfs c fl ev a b ->Ybh c ev msg ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G c ->R c ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Ycb c t bs tx msg fence first.
Proof.
intros builder G R Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCg in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBf c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi2 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWw x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yq b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yl in Slot;rewrite Slot;reflexivity).
assert(Field:Yl e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yq b)).
{ unfold Yl in*;cbn[owner_record record_offset];rewrite Tb;exact(Y9c x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yha z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YV8 e hp fl ev msg old fresh warm a b _ Wm Gr(Yi2 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(YcX z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD0 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(Yl e msg 160=Word(Yq b))in Field.
pose proof Ge as(_& (WarmOrder&_) &_).
pose proof(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Q:YLp(Yq b)(array_order(table_arrays_at b))(Yc5(table_arrays_at b)) (YD bs)hp(Yau b)).
{ destruct WarmOrder as(A&B).
unfold Y8 in B;unfold Yl in Field;rewrite Field in B.
change(w2n(Y8(memory e)msg 152)+88<=w2n(Yq b))in B.
left;left;rewrite Wb0;lia. }
rewrite<-Tb in T.
assert(Final:Yj(YcU c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Pre:Ycb c e bs tx msg fence first).
{ refine(YJM c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
apply(Yfc c e _ bs tx msg fence first Pre).
refine(Yfc e u2 _ bs tx msg fence first _(Ya4 u2 _ bs tx msg fence first Final)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT e bs tx msg fence first base X Re RX)as Tables.
apply(Yd3 u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Yfwg e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables(or_intror Field)Tb2 Hp Q T K V Run2)).
Qed.
End QbhE.
Module QbhF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbh8 QNq QzT Qb3 QbIN Qui QbNj QbIO QFj QbIP QbhE Qas QT Qa2 QxH Qw5 QDD Qvx Qaa Qao QgY QaE QdH QQ Qa9 Qbb Qac QjF Qaq QJ QN SiteTracker Qay Qby Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yglo {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->lreach(Yh guestFn_op_sload)h site x ->YN site f args ->YHc f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->G x ->R x ->Ycb x y bs tx msg fence first.
Proof.
intros builder G R M Links Ev Fr Kb K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YHc in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Yw2)as ->.
pose proof(YVF h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Yfge h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
apply(Yfc x c y bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)).
exact(Ygln head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a' b' prior kbuf address lo items v ltac:(lia)Mx Fr Ex Sx(Yi2 x c fl ev a' b' eq_refl Car)L Order PL Gap After O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run). }
assert(Foot:globals y=globals x/\ ((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/YdV x y(w2n kb)32 \/YdV x y(w2n(YD bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YVa x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxk guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
destruct(YLO c y v(YD bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En QDD.charge_lookup)as ->.
destruct(YI6 c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YJM x y kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _).
intros u End A H;destruct W as[Heap|[Key|Block]];auto.
Qed.
End QbhF.
Module QbhG.
Import QcY Qd1 Qau Qb9e.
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
Import panLang.
Import Qk1 QeU Qbc Qbh8 Qjo QbNO QtO QzC QNq QbNi QzT Qb3 QbNj QbNm QbhD QbIT QbNu QbhF QFj QbNw QbIP QbOC Qh1 Qas QZ QT Qa2 Qan Qvx Qao QaE QaU QdH QQ QbM Qa9 QzB QfO QtS QxJ Qac Qai QdK QJ QbX Qaj Qb5R QY Qnl QN SiteTracker QG QLm Qay Qby Qae Qd3 Qad.
Import QbZl Ql9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5u=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yglp input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) -> (Yr9 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yav(YKr pl)cache ->G h ->R h ->w2n rec+104<=w2n ev ->Yid h ev rec ->YQ0 h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->Ycb h t bs tx msg fence first/\R t/\YdO h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfgq h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>Ycb h y bs tx msg fence first).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx&Gx&Rx).
split.
{ intros X RX;refine(Yje x y bs tx msg fence first X(Hx X RX)Dom Byte _ _).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:YlS x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YPt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx) (YzC x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(Y3g(Yh guestFn_op_sload)h Q Move YOZ _ M sload_checked r t(conj(fun X RX=>RX) (conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Yaa _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YOZ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAl f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YEH _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ intros X RX;pose proof(LiveX X RX)as Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(Yt7 x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
split.
{ refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbK _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCs f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YxE x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbK key 7 f((proj1(forallb_forall _ _))Check f(YCs f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(Yb3 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxk guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(Yfwc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
apply(Yfc h x z bs tx msg fence first LiveX).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YJM x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _).
intros u _ I _;exact(Words u I).
- apply bool_decide_spec in Ch.
assert(Quiet:YeY f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(Yglm input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yaa _ _ _ _ L))Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia))as(Keep&Rest).
exact(conj(Yfc h x z bs tx msg fence first LiveX Keep)Rest).
+assert(Allowed:YHc f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Yfws head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
apply(Yfc h x z bs tx msg fence first LiveX).
exact(Yglo head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx).
Qed.
End QbhG.
Module QbhH.
Import QbOH Qno Qb9f.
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
Import extra.
Import QbNB QEg Qjo QzC QzT QBe Qb3 Qui QbNE QbN8 QbhG QbNu QFj QbNw QbN7 QbIa QbIb QbIZ Qas QZ QT Qag QYJ Qe0 QSn Qayw Qayv Qan Qvx QaF Qao Qzy QaE QaxN QdH QQ QtS QxJ Qb9j Qac Qai Qcn Qaf Qc4 QJ QaV QbX Qaj QY QaxM QN SiteTracker Qds QG Qay Qby Qae Qd3.
Import QbZl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yglq input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->(YNI start pl \/w2n kb+128<=w2n pl) ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeu=Some(ValWord kb) -> (Yr9 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Yfn s bs target ->Ya6 start ws ->YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->Ylc pl bs msg cache ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->Ycb s t bs tx msg fence first.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Location Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as<-.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=Ycb s t bs tx msg fence first).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name YmU ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YVn x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya7 t ev rec).
2:{ destruct Result as(Rt&Qt&St);exact(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)). }
refine(YfvP Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(Gh:Ybz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
pose proof(Yka input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(proj1 Ready)as(hp0&_&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YBW pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Location)as InputGap.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:YfvB start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(Yfwt h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Yaa _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(YfZ0 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(YfvD input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfus start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfh5 start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfh8 input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(Yfup input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfh3 input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(Yglp input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(YiX s h bs target Eq Account)Ch Sep HeadNib InputGap Gh Rh Gap Stack Frames Eval Good End)as(Reserve&Ry&Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words X RX.
pose proof(Reserve X(Ya4 s h bs tx msg fence first Eq X RX))as RyX.
pose proof RyX as(top&_&_&_&H&A&Lim&_).
refine(Yt7 y t bs tx msg fence first X top top RyX _).
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim).
Qed.
End QbhH.
Module QbhI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjI QeF QaC QhV QgL QbZl QbNG QFG Qb91 QdA QbNK Qbl QZ Qlc QT QU Qaa Qao Qgo QaL QeG QQ Qa9 Qbb QgT Qab Qcy QXD QsM Qb8c Qbi QaK QN Qat Qau QrE Qay QaT Qae QbC Qa0 Qfk QcN Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Import lemmas.
  Definition Yhe {F}(s:state 64 F)bs addr:=exists hp item,Yn s hp/\Yao s bs 72(Yq item) /\YaR s hp item/\Yau item=20/\Y0j hp item addr.
Lemma Yio {F}(s t:state 64 F)bs addr:Yj t=Yj s ->Yhe s bs addr ->Yhe t bs addr.
Proof.
intros E(hp&item&H&S&Row&Size&Key);exists hp,item;split;[change(Yn(Yj t)hp);now rewrite E|].
split;[change(Yao(Yj t)bs 72(Yq item));now rewrite E|exact(conj(YiL s t _ _ E Row)(conj Size Key))].
Qed.
Lemma Yglr hp stop r key:w2n hp<=w2n stop ->Y0j hp r key ->Y0j stop r key.
Proof.
intros L[H|H];[now left|right;exact(Yf0p hp stop r key H L)].
Qed.
Lemma Ygls {F}(s:state 64 F)bs key hp:Yn s hp ->aligned 3 hp ->Yhe s bs key ->exists tab,Yao s bs 72 tab/\mark_key s tab key.
Proof.
intros _ _(h&r&H&Slot&R&W&Q).
exists(Yq r);split;[exact Slot|exists h,r;auto].
Qed.
Lemma Yglt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->Yhe s bs addr ->Yn s hp ->Ybi s hp r ->Yav owns r ->(forall q,YaR s hp q ->Yao s bs 72(Yq q) ->Yav(YV q)r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yhe t bs addr.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size&Pos)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Yla s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YpX s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L&N&End).
rewrite(W bs 80 _ L N End(proj1(YfK _ _)Outside bs 80 O));[exact Cell|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size(Yglr hp stop q addr(proj1 Span)Pos))];apply(Yrw t hp stop q(proj1 Span)).
apply(YeU s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcI s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfK _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem Yglu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yhe s bs addr ->List.In row tx_rows ->Yl s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yhe t bs addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&r&post&Ef& ((_&Cell) &_));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(Yglt s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya9 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yl s bs 72=Word(Yq actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq(old++pre))(map Yq(post++warm))(Yq r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
Lemma Yglv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm r key value ret:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r warm ->Yhe s bs addr ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yhe t bs addr.
Proof.
intros Lay I Key M T K V Run.
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&Block&_&_&Gr&ND&_).
assert(RM:Yam s bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,warm;exact Lay).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
destruct(proj1 Gr r Ir)as(R&Apart).
assert(Peer:forall q,YaR s hp q ->Yao s bs 72(Yq q) ->Yav(YV q)r).
{ intros q Row Slot.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;now left).
destruct(Ybq s bs _ old YaJ Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Io:List.In actual(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;now left).
assert(q=actual)by(apply(Ya9 s hp hp q actual(proj1 Row)(proj1(proj1 Gr actual Ia)));pose proof(proj2 Slot);change(Yl s bs 72=Word(Yq actual))in Cell;congruence).
subst q;apply(proj2 Gr r actual Ir Ia);intro Eq;exact(Yf0a _ _ _ _ ND Io I(eq_sym Eq)). }
exact(Yglt s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret RM Key H R Apart Peer M T K V Run).
Qed.
Lemma Yglw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n(YD bs))52 ->Yhe s bs addr ->Yhe t bs addr.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Gr&ND&Bounds) (Lo&End)Gl Dom Byte W.
assert(Keep:forall hp q,Yn s hp ->Yao s bs 72(Yq q) ->YaR s hp q ->Yn t hp/\Yao t bs 72(Yq q) /\YaR t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready&Away).
assert(q=actual)by(apply(Ya9 s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(Yl s bs 72=Word(Yq actual))in Cell;congruence).
subst q;split;[unfold Yn;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yl;rewrite W;[exact(proj2 Slot)|]].
left;rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
- apply(YeU s t hp actual Row Dom Byte).
intros b len a Seg[L U].
specialize(Away _ _ b len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg).
unfold YU in Away;apply W;lia. }
intros(hp&q&P&S&Tr&Size&Pos).
destruct(Keep hp q P S Tr)as(Pt&St&Tt).
exists hp,q;auto 7.
Qed.
Lemma Yglx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr(kb:word 64):Yam s bs pl rows n bo arr tx log builder msg fence first ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n Yy -> (w2n a+8<=w2n kb \/w2n kb+32<=w2n a) -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory t a=memory s a) ->Yhe s bs addr ->Yhe t bs addr.
Proof.
intros(h&old&fresh&warm&Layout)K88 Fit(Lo&End)Gl Dom Byte W.
pose proof Layout as(H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Keep:forall hp q,Yn s hp ->Yao s bs 72(Yq q) ->YaR s hp q ->Yn t hp/\Yao t bs 72(Yq q) /\YaR t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready&Away).
assert(q=actual)by(apply(Ya9 s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(Yl s bs 72=Word(Yq actual))in Cell;congruence).
subst q;split;[unfold Yn;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yl;rewrite W;[exact(proj2 Slot)| | |]].
all:rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
- apply(YeU s t hp actual Row Dom Byte).
intros b len a Seg Point.
pose proof(Yt4 s bs pl rows n bo arr tx log builder msg fence first h old fresh warm Layout a(or_intror(or_intror(or_intror(ex_intro _ actual(ex_intro _ b(ex_intro _ len(conj Ia(conj Seg Point)))))))))as Below.
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(Away _ _ _ _ Early Seg)as Before.
specialize(Away _ _ b len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg).
unfold YC,YU in*;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia. }
intros(hp&q&P&S&Tr&Size&Pos).
destruct(Keep hp q P S Tr)as(Pt&St&Tt).
exists hp,q;auto 7.
Qed.
Lemma Ygly {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yhe s bs addr ->mapped s ->Ya s(strlit "k")key ->evaluate(Yec 24 "k",s)=(None,t) ->Yhe t bs addr.
Proof.
intros G C M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t(record_offset row) "k" tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(Yio fin t _ _ Exit).
exact(Yglu en fin bs pl rows n bo arr tx log builder msg fence first addr row _ key(n2w 1)rv(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Yio s en _ _ Entry C)Member SlotE Me T K V Body).
Qed.
Lemma YFV(s:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log builder msg fence first kb:YH ev ->w2n kb+32<=w2n bs ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first s ev ->exists cm target,Yl s ev 112=Word cm/\Yl s cm 32=Word target/\ Yr9 ev cm kb/\Yhe s bs target.
Proof.
intros Fr Fit Ix(cm&target&Ptr&Cell&Key&Place).
exists cm,target;split;[exact Ptr|split;[exact Cell|split]].
- destruct Fr as(Lo&_&_);change(scratchStart<=w2n ev)in Lo.
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Max.
destruct Place as[->|High];unfold Yr9;[rewrite Yo by(pose proof(w2n_lt hp);lia)|];lia.
- pose proof(proj2(proj2 Ix))as Reads.
destruct Key as[Sep|Created].
+assert(Q:Yem s bs tx target).
{ destruct Sep as[Before|High];[exact(YpS s bs pl rows n bo arr tx log builder msg fence first target Ix Before)|now left]. }
pose proof(proj1 Ix)as(hp&_&_&_&H&Al&_).
destruct(Yfvm s bs target hp H Al(proj2(Ygr s bs tx target Reads Q)))as(tab&Slot&h&r&Ph&Addr&Row&K).
destruct(proj2 Reads)as(h0&r0&P0&Slot0&Row0&Size).
assert(r=r0)by(apply(Ya9 s h h0 r r0(proj1 Row)(proj1 Row0));pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
+destruct(proj2(YlY s bs tx msg fence first target Created Reads))as(h&r&H&Slot&Row&Size&Q).
exists h,r;exact(conj H(conj Slot(conj Row(conj Size(or_intror Q))))).
Qed.
End QbhI.
Module QbhJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbNs QmC QEg Qjo QLN QbYL QbZm QbZn QbZq QbNG QbhI QbNz QbFM QbZo QbO4 Qro QbFK QZ QT QEr QU Qbe QqS Qec FirstDirectRows Qw5 Qan Qaa Qah QgY QQ Qa9 Qac Qai Q6U Qgv QJ QbX QgT Qab QY QaK QN Qau SiteTracker QG Qay Qby QH0 QaT Qae QdJ Qa0 QcN Qd3 QaA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Lemma Y4v {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb key result:YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->YbS t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix Ready M K Run.
pose proof(YF5 s ws cache kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(Ygls s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YpV s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj Rq(conj(YiL s en h r Entry Row)Q)). }
apply(YcT fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(Yfx2 en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret(YcT s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix) (or_introl SlotE) (Yfva en _ tab key TargetE)Me T Key V Body).
Qed.
Theorem Yglz {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb:mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Yam c bs pl rows n bo arr tx log builder msg fence first ->Yb7 c tx ->Ygm c tx ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfV c YCE mid/\ evaluate(YCE,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ya mid(strlit "addr")addr/\Yhe mid bs addr/\ YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Yam mid bs pl rows n bo arr tx log builder msg fence first/\ Yl mid msg 32=Yl c msg 32/\Ygm mid tx.
Proof.
intros M Addr Sk Order Rc0 Fields Links Cache Key Run.
pose proof(proj1 M)as C.
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(Yxv YfV c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YCg)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yha z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(Yglw c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yio c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
split;[exact(Ygly x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs)Rx(Yio z1 x1 bs addr eq_refl Kz)Mx(YaT _ _ _)Mark)|].
pose proof(YgTW c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
assert(Fx:Yb7 x1 tx).
{ apply(Yih c x1 tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
pose proof Rc0 as(hp&_&_&_&_&_&_&_&TF&FM&Top&Fit0&_).
unfold Yl;apply U1;right;rewrite Yo by(pose proof(w2n_lt hp);lia);destruct Order;lia. }
pose proof(Y5f c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
split;[exact(YgTX x1 mid bs pl rows n bo arr tx log builder msg fence first ws cache kb Rx Fx Lx(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaT _ _ _)Mark)|].
destruct(YgTY x1 mid bs pl rows n bo arr tx log builder msg fence first(YD bs)Rx Fx Lx(proj2 Order)Mx(YaT _ _ _)Mark)as(Rm&Same&Lm).
exact(conj Rm(conj(eq_trans Same(proj1 Keep))Lm)).
Qed.
Theorem Ygm0 input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybd start pl ->Ya6 start ws ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yav(fun b n=>(b=tx/\n=72) \/(b=msg/\n=176))item ->Ya c(strlit "addr")addr ->Yhe c bs addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Yb7 c tx ->Ygm c tx ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YfW c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Sk Ord Fields Links Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mc.
assert(R:Yam c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&hp&o&f&w&Lay&_);exists hp,o,f,w;exact Lay. }
destruct(Yglz c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb Mc Addr Sk Ord R Fields Links Cache Key Run)as(mid&last&L&End&Close&A&Km&Cm&Rm&Same&Lm).
refine(Yho c mid t tx msg(conj Same(fun _=>Lm))_).
refine(Yho mid last t tx msg _(YgV last t tx msg Close)).
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yfxz YfV c mid last addr v Visit(proj1(path_mapped _ _ _ _ Mc Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(YgV mid last tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcT mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yio mid mark bs addr Entry Km)Mm K Write)as Ck.
assert(Rk:Yam marked bs pl rows n bo arr tx log builder msg fence first).
{ destruct Ck as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
refine(Yho mid mark last tx msg(YgV mid mark tx msg Entry)_).
refine(Yho mark marked last tx msg(YgQ6 mark marked bs pl rows n bo arr tx log builder msg fence first value(Ycs mid mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Rm)Rk Mm Write)_).
refine(Yho marked before last tx msg(YgV marked before tx msg Next)_).
refine(Yho before done_ last tx msg _(YgV done_ last tx msg Exit)).
refine(YgTa input ctxt s0 k sys before done_ bs pl rows n bo arr tx log builder msg fence first ws item kb lower v D Sys(reached_trans _ _ _ _ _ _ At AtWitness)U Pair Sponge PL Order Work(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gap Read _).
assert(Bound:clock(snd(evaluate(YfV,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact(N.le_trans _ _ _ Time Bound).
Qed.
End QbhJ.
Module QbhK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Q0s QcD Qjo QZ QT Qag QU Qav QQ Qg7 QYK QN Qau Qoq QaT Qae Qa8 QcN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import alignment.
Import QmC QoK QJw.
Local Example setter_ws:keeps_key(strlit "ws")Ynv(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygm1 {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpU(Yq r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r)) (array_order(table_arrays_at r))(Yc5(table_arrays_at r))(table_stride r)key(Yau r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbS t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field Row H Al Lim Sup M T K V Run.
pose proof(YF5 s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=Ynn ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof(YeIc s t hp r key value ret Row H Al Lim Sup M T K V Run)as Possible.
destruct(Yf3i s t bs pl rows n bo arr tx log builder msg fence first O o row r hp key value ret(fun _ _=>True)Tables BsR TxR MsgR Member Field Row H Al Lim(fun _ _=>Logic.I)ltac:(destruct Possible as[Same|(ns&ord&ht&Ht&Aligned&Moved)]; [now left|right;exists ns,ord,ht;exact(conj Ht(conj Aligned(conj Moved Logic.I)))])M T K V Run)as(stop&target&Ptr& (Grow&Cap) &_&_&_&_&Post&Keep).
destruct P as((h&Old&_&_&Low&C) &A&Gap&_).
refine(YQl t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yn in Old,H;rewrite H in Old;injection Old as<-.
destruct Post as(h' &_&_&_&Hp&Align&_).
unfold Yn in Hp,Ptr;rewrite Ptr in Hp;injection Hp as<-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiZ s t hp stop ws item C Grow _ D B _).
- exact(Yap _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
End QbhK.
Module QbhL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import QaC QbNs QEg Qjo QLN QbYL QQv QbZm QbZu QNq QbhI QbIN QbNj QbIO QbIP Qas QDX Qjm Qb0 QZ QT QEr Qa2 QxH Qcf Qec FirstDirectRows QCF Qw5 QDD QE9 Qaa Qao QgY QIR QdP QdH QQ Qa9 Qg7 QnO Qbb Qax Qac QjF QaB Qaq QJ Qab Qbu QsM QaK QN Qat Qau SiteTracker Qay Qby QH0 QaT Qa8 QdJ Qa0 QaA Qad.
Import QcN Qae QU QCO QbhK Q7z QoK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Lemma Ygm2 {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfs c fl ev a b ->Ybh c ev msg ->Yal bs tx ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) -> (exists e u hp rv,globals e=globals c/\memaddrs e=memaddrs c/\be e=be c/\ YdV c e(w2n(YD bs))52/\ mapped e/\Yl e msg 160=Word(Yq b) /\YaR e hp b/\Yn e hp/\ YpU(Yq b)hp(array_keys(table_arrays_at b))(array_nodes(table_arrays_at b)) (array_order(table_arrays_at b))(Yc5(table_arrays_at b))(table_stride b)(YD bs)(Yau b) /\ Ya e(strlit "t")(Yq b) /\Ya e(strlit "key")(YD bs) /\Ya e(strlit "value")(n2w 1) /\ evaluate(Yh guestFn_htab_set,e)=(Some(panSem.Return rv),u) /\Yj t=Yj u) /\ YfW c t tx msg/\(YbG c msg ->YbG t msg) /\(Yb7 c tx ->Yb7 t tx) /\ (forall addr,Yhe c bs addr ->Yhe t bs addr) /\ YbS t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
assert(Rx:Yam c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Prefix as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCg in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBf c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi2 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWw x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yq b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yl in Slot;rewrite Slot;reflexivity).
assert(Field:Yl e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yq b)).
{ unfold Yl in*;cbn[owner_record record_offset];rewrite Tb;exact(Y9c x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yha z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YV8 e hp fl ev msg old fresh warm a b _ Wm Gr(Yi2 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yl e msg 160=Word(Yq b))in Field.
pose proof Layout as(_&_&_&_&TF&FM&MF&FH&_).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Order)as Gap.
assert(Q:YpU(Yq b)hp(array_keys(table_arrays_at b))(array_nodes(table_arrays_at b)) (array_order(table_arrays_at b))(Yc5(table_arrays_at b))(table_stride b)(YD bs)(Yau b)).
{ assert(Own:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
refine(YecI hp b(YD bs)8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Own))).
- intros base len ptr width(-> & ->)Seg;exact(proj2(proj1 Gr b I)_ _ _ _ Own Seg). }
rewrite<-Tb in T.
assert(Final:Yj(YcU c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
split.
{ exists e,u2,hp,v2.
exact(conj G1(conj D1(conj B1(conj U1(conj Me(conj Field(conj Tb2(conj Hp(conj Q(conj T(conj K(conj V(conj Run2 Final))))))))))))). }
assert(Post:YbS u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(Y5f c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Order G1 D1 B1 U1)as Cz.
exact(Ygm1 e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp _ _ v2(YcT z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) (or_intror(or_introl eq_refl))Field Tb2 Hp Al Lim Q Me T K V Run2).
}
assert(Ru:Yam u2 bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
split.
- refine(Yho c e _ tx msg(YgTW c e bs pl rows n bo arr tx log builder msg fence first(proj1 Order)Gap G1 D1 B1 U1 Rx)_).
refine(Yho e u2 _ tx msg _(YgV u2 _ tx msg Final)).
assert(Bwarm:List.In b warm)by(rewrite Warm;right;now left).
exact(YgQ4 e u2 e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b _ _ v2 Layout Ru(or_intror(or_introl Bwarm))Me eq_refl eq_refl T K V Run2).
- split.
{ intro Warm0.
assert(WarmOrder:YbG e msg).
{ apply(Yr1 c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold YC in Cptr;lia|exact Warm0]. }
apply(Yr1 e _ msg ltac:(lia));[|exact WarmOrder].
intros ptr Cell.
change(memory(Yj(YcU c u1(strlit "k")))ptr=memory e ptr);rewrite Final.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
destruct(Bounds _ _ Own)as(Lb&Sz&Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd&Sep).
exact(Yla e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top(proj1(YfK _ _)Sep _ _ Own)ltac:(unfold YC in*;lia)). }
split;[|split].
+intro Fields;apply(Yih c _ tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
change(Yl(Yj(YcU c u1(strlit "k")))tx(record_offset spec)=Yl c tx(record_offset spec));rewrite Final.
assert(Own:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
destruct(Bounds _ _ Own)as(Lb&Sz&Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd&Sep).
change(Yl u2 tx(record_offset spec)=Yl c tx(record_offset spec));unfold Yl.
rewrite(Yla e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _(tx+n2w(record_offset spec))%w Lb Sz Top(proj1(YfK _ _)Sep _ _ Own)ltac:(unfold YC;rewrite Yo by lia;lia)).
apply U1;right;rewrite Yo by lia;lia.
+intros addr Key.
pose proof(Yglw c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yio c c1 bs addr eq_refl Key))as Kz.
apply(Yio u2 _ bs addr Final).
exact(Yglv e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2 Layout ltac:(rewrite Warm;right;now left) (Yio z1 e bs addr eq_refl Kz)Me T K V Run2).
+exact(YcT u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final Post).
Qed.
Lemma Ygm3 {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfs c fl ev a b ->Ybh c ev msg ->Yal bs tx ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->YfW c t tx msg/\(YbG c msg ->YbG t msg) /\(Yb7 c tx ->Yb7 t tx) /\ (forall addr,Yhe c bs addr ->Yhe t bs addr) /\ YbS t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Run.
exact(proj2(Ygm2 c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb M Fr Ev Sk Car Links Order Prefix Run)).
Qed.
Lemma Ygm4 {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfs c fl ev a b ->Ybh c ev msg ->Yal bs tx ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbG c msg ->Yb7 c tx ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->YfW c t tx msg/\YbG t msg/\Yb7 t tx/\ (forall addr,Yhe c bs addr ->Yhe t bs addr) /\ YbS t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Sk Car Links Order Prefix InitialWarm InitialFields Run.
destruct(Ygm3 c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb M Fr Ev Sk Car Links Order Prefix Run)as(Rec&W&Fld&End).
exact(conj Rec(conj(W InitialWarm)(conj(Fld InitialFields)End))).
Qed.
Lemma Ygm5 {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb:88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx ->YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> ((forall a,w2n a+8<=w2n Yy ->memory y a=memory x a) \/YdV x y(w2n kb)32 \/YdV x y(w2n(YD bs))52) ->YfW x y tx msg/\(YbG x msg ->YbG y msg) /\(Yb7 x tx ->Yb7 y tx) /\ (forall addr,Yhe x bs addr ->Yhe y bs addr) /\ YbS y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low High Ord Cache G D B Foot.
assert(W:forall a,w2n a+8<=w2n Yy ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
pose proof(YfZ1 x y ws cache kb bs pl rows n bo arr tx log builder msg fence first Cache Low High Ord G D B W)as Post.
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
assert(Ry:Yam y bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
pose proof Rx as(hp&_&_&_&H&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Ord)as Gap.
split.
- destruct Foot as[A|[A|A]].
+apply(YgMt x y bs pl rows n bo arr tx log builder msg fence first hp Rx Ry H D B);intros;apply A;lia.
+apply(YgMt x y bs pl rows n bo arr tx log builder msg fence first hp Rx Ry H D B);intros;apply A;right;lia.
+exact(YgTW x y bs pl rows n bo arr tx log builder msg fence first(proj1 Ord)Gap G D B A Rx).
- split;[|split;[|split]].
+intro Warm;apply(Yr1 x y msg ltac:(lia));[intros a[Start End];apply W;lia|exact Warm].
+intro Fields;apply(Yih x y tx Fields);intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
unfold Yl;apply W;rewrite Yo by lia;lia.
+intros addr;exact(Yglx x y bs pl rows n bo arr tx log builder msg fence first addr kb Rx Low High Ord G D B W).
+exact Post.
Qed.
Lemma Ygm6 {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb:88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx ->YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbG x msg ->Yb7 x tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> ((forall a,w2n a+8<=w2n Yy ->memory y a=memory x a) \/YdV x y(w2n kb)32 \/YdV x y(w2n(YD bs))52) ->YfW x y tx msg/\YbG y msg/\Yb7 y tx/\ (forall addr,Yhe x bs addr ->Yhe y bs addr) /\ YbS y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low High Ord Cache InitialWarm InitialFields G D B Foot.
destruct(Ygm5 x y bs pl rows n bo arr tx log builder msg fence first ws cache kb Low High Ord Cache G D B Foot)as(Rec&W&Fld&End).
exact(conj Rec(conj(W InitialWarm)(conj(Fld InitialFields)End))).
Qed.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)).
Hypothesis Order:Yal bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.
Local Abbreviation Cx:=(fun x:state 64 F=>YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygm7(x y:state 64 F)site f args body ls rt v:lreach(Yh guestFn_op_sload)h site x ->YN site f args ->YHc f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->Cx x ->YbG x msg ->Yb7 x tx ->FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\ YfW x y tx msg/\YbG y msg/\Yb7 y tx/\ (forall addr,Yhe x bs addr ->Yhe y bs addr) /\Cx y.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Fields.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YHc in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Yw2)as ->.
pose proof(YVF h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Yfge h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
split;[exact(eq_trans(YbN(strlit "ev")_(YbK _ 8)_ warm_ev c y _ C Run)Ex)|].
destruct(Ygm4 c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb Mx Fr Ex Sx(Yi2 x c fl ev a' b' eq_refl Car)L Order(YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Warm Fields Run)as(Keep&Wy&Fy&Key&Cy).
exact(conj(Yho x c y tx msg(YgV x c tx msg eq_refl)Keep) (conj Wy(conj Fy(conj(fun addr K=>Key addr(Yio x c bs addr eq_refl K))Cy)))). }
assert(Foot:globals y=globals x/\ ((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/YdV x y(w2n kb)32 \/YdV x y(w2n(YD bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YVa x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxk guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
destruct(YLO c y v(YD bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En QDD.charge_lookup)as ->.
destruct(YI6 c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W);split;[now rewrite Gl|].
exact(Ygm6 x y bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cache Warm Fields Gl D B W).
Qed.
Theorem Ygm8(x:state 64 F)site fn args: (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Cx h ->YbG h msg ->Yb7 h tx ->lreach(Yh guestFn_op_sload)h site x ->YN site fn args ->(YHc fn=true \/fn=strlit "get_storage") ->YfW h x tx msg/\YbG x msg/\Yb7 x tx/\Cx x/\ (forall addr,Yhe h bs addr ->Yhe x bs addr).
Proof.
intros All Ch Wh Fh At Here AllowedSite.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\YfW h u tx msg/\ YbG u msg/\Yb7 u tx/\Cx u/\ forall addr,Yhe h bs addr ->Yhe u bs addr).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z Eq(E&R&W&Fld&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Yho h u z tx msg R(YgV u z tx msg Eq))|].
split;[change(YbG(Yj z)msg);rewrite Eq;exact W|].
split;[change(Yb7(Yj z)tx);rewrite Eq;exact Fld|].
split;[exact(YcT u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yio u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(YgV h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
assert(Calls:YlE(Yh guestFn_op_sload)h P YHc).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yj u)u eq_refl Pre)as(E&Ru&Wu&Fu&Cu&K).
destruct(Ygm7 u z q f argv bdy ls rt v Visit Call Allowed En Run E(All q u Visit)Cu Wu Fu)as(Ez&Rz&Wz&Fz&Kz&Cz).
apply(Move z(Yj z)eq_refl).
exact(conj Ez(conj(Yho h u z tx msg Ru Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))). }
assert(End:P(Yj x)).
{ destruct AllowedSite as[AllowedSite| ->].
2:{ exact(proj1(YfwY h x P site args(proj1 M)(Move h(Yj h)eq_refl Initial)Calls At Here)). }
set(cut:=fun p=>forallb(fun q=>negb(YZT fn q))(subs p)).
assert(Test:contextual_prefix_check(fun _=>false)cut YHc(Yh guestFn_op_sload)=true).
{ unfold cut;apply existsb_exists in AllowedSite as(g&In&E);apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
destruct(YgTg(Yh guestFn_op_sload)h P(proj1 M)cut YHc Calls Test(Move h(Yj h)eq_refl Initial)site x At)as[End|(p&y&Hit&Tail)];[exact End|exfalso;exact(YkU _ _ _ _ _ _ Hit Tail Here)]. }
destruct(Move(Yj x)x eq_refl End)as(_&Rx&Wx&Fx&Cache&Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cache Kx)))).
Qed.
End Prelude.
End QbhL.
Module QbhM.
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
Import panLang.
Import QeU Qbc QbNB QEg Qjo QLN QbaT QbYD QbZl QbXB QtO QzC QbNi QbhI QbhJ QbhL QdA QbNj QbN8 QoP QbaS QbIT QbNv QDp QbIP Qro QbN7 QbIa QbIb QbIZ Qh1 Qas Qcj QZ QT Qag Qaw QYJ Qe0 QSn Qayw Qayv Qan QaF Qao Qch Qzy Qgo QaxN Qg0 QaU QdP QdH QQ QbM Qa9 QnO QzB QfO Qac Qai QdK Qcn Qaf Qc4 Qaq QJ QaV QbX Qab Qaj QY QaxM QN Qau SiteTracker QG QLm Qay Qby QdJ Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem Ygm9 input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Qau.Yav(fun base len=>(base=tx/\len=72) \/(base=msg/\len=176))cache ->YbG h msg ->Yb7 h tx ->Ygm h tx ->w2n rec+104<=w2n ev ->Yid h ev rec ->YQ0 h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->YfW h t tx msg/\YgH t/\Ya7 t ev rec.
Proof.
intros D start main Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache Sep Warm Fields Marks Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfgq h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
pose proof(proj1 Links)as(hp&_&_&_&HeadHp&Al&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
assert(Range:YgH h).
{ exists hp;split;[exact HeadHp|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
set(Q:=fun y=>YfW h y tx msg/\YgH y).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Keep&Hp).
split;[refine(Yho h x y tx msg Keep _)|apply(Yb2d x y);[now rewrite(f_equal snd Eq:globals y=globals x)|exact Hp]].
split;[unfold Yl;now rewrite(f_equal fst Eq:memory y=memory x)|exact(Y8h x y tx Eq Dom Byte)]. }
assert(Post:Q t);[|exact(conj(proj1 Post)(conj(proj2 Post)(proj1(proj1 Bank))))].
refine(Y3g(Yh guestFn_op_sload)h Q Move YOZ _ M sload_checked r t(conj(YgV h h tx msg eq_refl)Range)Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(Pre&Hx)En Body Flow.
pose proof(Yaa _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Early:YHc f=true \/f=strlit "get_storage" ->YfW h x tx msg/\YbG x msg/\Yb7 x tx/\ YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yhe h bs addr ->Yhe x bs addr)).
{ exact(Ygm8 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x site f args(fun q u L=>All q u(Yaa _ _ _ _ L))Cache Warm Fields Visit Here). }
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Enter))as Root.
pose proof(Qaw.Yac _ _ _ D)as Base.
assert(PostHeap:Yb2b 0 body(set_locals ls(dec_clock x))).
{ destruct(Yb2w _ _ _ _ _ _ _ Here En(proj1 Mx))as[SafeBody|Writer].
- exact(Yw8 QG.entry_call start 0(proj1 Map)Base(Ywo start Map Base) (body,set_locals ls(dec_clock x))Root SafeBody).
- exact(Yb2y QG.entry_call start 0(proj1 Map)Base(Ywo start Map Base)_ _ _ _(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit At))Writer). }
refine(PostHeap _ _ Body _(N.le_0_l _)Hx).
destruct o as[[]|];exact Logic.I||contradiction. }
refine(Yho h x z tx msg Pre _).
unfold YOZ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAl f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YEH _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
exact(YgPl x z tx msg ltac:(lia)ltac:(lia)Hx Dom Byte(Keys(strlit "heap_ptr")ltac:(cbn;tauto))LowW).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[unfold Yl;now rewrite(f_equal fst Eq:memory z=memory x)|exact(Y8h x z tx Eq Dom Byte)].
- apply bool_decide_spec in Ch;subst f.
destruct(Early(or_introl eq_refl))as(_&Wx&Fx&Cx&_).
destruct(Yxk guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb ltac:(lia)Visit Here En Body Flow)as(Gl&Words).
exact(proj1(Ygm6 x z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 ltac:(lia)Order Cx Wx Fx Gl Dom Byte(or_intror(or_introl Words)))).
- apply bool_decide_spec in Ch.
assert(Quiet:YeY f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+destruct(Early(or_intror eq_refl))as(_&Wx&Fx&Cx&Keys).
pose proof(proj2(YfwY h x(fun _=>True)site args(proj1 M)Logic.I ltac:(unfold QdP.YlE;intros;exact Logic.I)Visit Here))as Shape;subst site.
pose proof(YgTV h x ev cm target kb M Fr Ev Kb ltac:(lia)Safe Ptr Cell Visit)as T.
destruct(Yfwv x target args body ls rt(proj1 Mx)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
refine(Yho x c z tx msg(YgV x c tx msg eq_refl)_).
exact(Ygm0 input ctxt s0 k sys c z bs pl rows n bo arr tx log builder msg fence first target ws cache kb lower v D Sys(reached_trans _ _ _ _ _ _ Hit Enter)U P Sponge PL Nib Work(YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep Addr(Yio x c bs target eq_refl(Keys target Key)) (All _ _ At)Order Fx(Y8h x c tx eq_refl eq_refl eq_refl(proj2 Pre Marks))Body ltac:(lia)).
+assert(Allowed:YHc f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Early(or_introl Allowed))as(_&Wx&Fx&Cx&_).
exact(proj1(proj2(Ygm7 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x z site f args body ls rt v Visit Here Allowed En Body(proj1 Current) (All _ _ At)Cx Wx Fx))).
Qed.
Theorem YgmA input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first s ev ->Yb7 s tx ->YbG s msg ->Ygm s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
destruct Layout as(ws&cache&items&Work&_&_&_&Prefix&Sep&_).
destruct(YFV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)as(cm&target&Ptr&Cell&Safe&Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(linked_dispatch main sys s t ev rec 84 tx msg ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))ltac:(lia)ltac:(lia)_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(YgED start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 ltac:(lia) (Sk _ _(reached_root _ _))Order ltac:(rewrite Eq;exact Head))as Entry.
pose proof(YfvD input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfus start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfh5 start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfh8 input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(Yfup input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfh3 input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Hw:YbG h msg)by(change(YbG(Yj h)msg);rewrite Eq;exact Warm).
assert(Hf:Yb7 h tx)by(change(Yb7(Yj h)tx);rewrite Eq;exact Fields).
assert(Hm:Ygm h tx)by(exact(proj2(YgV s h tx msg Eq)Marks)).
destruct(Ygm9 input ctxt s0 k lower sys h y bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL Sk Safe Ptr Cell(Yio s h bs target Eq Account)Ch ltac:(intros base len c count[A|A]Seg;apply(Sep base len c count);tauto)Hw Hf Hm Gap Stack Frames Eval Good End)as(Records&Range&Startup).
exact(conj(Yho s h y tx msg(YgV s h tx msg Eq)Records)(conj Range Startup)).
Qed.
End QbhM.
Module QbhN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import QaC QbNs QmC QEg Qjo QbNO QbNk Qb9D QNq QbNN QzT QbhI QbIN Qui QbNj QbIO QFj QbNg QbIP QbNo QbNp Qas QDX Qjm Qb0 QZ QT QEr Qa2 QxH Qec FirstDirectRows Qw5 QDD QE9 Qvx Qaa Qao QgY QaE QIR QdP QdH QQ Qw1 Qa9 Qg7 QnO Qbb Qax Qac QjF QaB QbG Qaq QJ Qab Qbu QsM QaK QN Qat Qau SiteTracker Qay Qby QH0 QaT Qx7 Qa8 QdJ QaA Qad.
Import QCO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Lemma YgmB {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfs c fl ev a b ->Ybh c ev msg ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G c ->R c ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) -> (forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory c ptr) /\ G t/\R t/\ (forall addr,Yhe c bs addr ->Yhe t bs addr) /\ forall ws cache kb,YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbS t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCg in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBf c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi2 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWw x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yq b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yl in Slot;rewrite Slot;reflexivity).
assert(Field:Yl e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yq b)).
{ unfold Yl in*;cbn[owner_record record_offset];rewrite Tb;exact(Y9c x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yha z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YV8 e hp fl ev msg old fresh warm a b _ Wm Gr(Yi2 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(YcX z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD0 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(Yl e msg 160=Word(Yq b))in Field.
pose proof Ge as(_& (WarmOrder&_) &_).
pose proof(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Q:YLp(Yq b)(array_order(table_arrays_at b))(Yc5(table_arrays_at b)) (YD bs)hp(Yau b)).
{ destruct WarmOrder as(A&B).
unfold Y8 in B;unfold Yl in Field;rewrite Field in B.
change(w2n(Y8(memory e)msg 152)+88<=w2n(Yq b))in B.
left;left;rewrite Wb0;lia. }
rewrite<-Tb in T.
assert(Final:Yj(YcU c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
split.
{ intros ptr Lo Hi.
change(memory(Yj(YcU c u1(strlit "k")))ptr=memory c ptr);rewrite Final.
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold YbC;do 5 right;auto. }
destruct(Bounds _ _ Own)as(Lb&Sz&Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd&Sep).
change(memory u2 ptr=memory c ptr).
rewrite(Yla e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top(proj1(YfK _ _)Sep _ _ Own)ltac:(unfold YC;change(w2n(n2w 88:word 64))with 88;lia)).
apply U1;left;lia. }
split.
- apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 _ Final).
exact(Yfwh head e u2 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first b hp _ _ v2 Me Ge Before Low ltac:(lia)ltac:(lia) (or_intror Field)Tb2 Hp Q T K V Run2).
- split;[|split].
+apply(YcX u2 _ bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Final).
exact(Yfwk e u2 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp _ _ v2 Me After Rentry(or_intror Field)Tb2 Hp Q T K V Run2).
+intros addr Key.
pose proof(Yglw c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yio c c1 bs addr eq_refl Key))as Kz.
apply(Yio u2 _ bs addr Final).
exact(Yglv e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2 Layout ltac:(rewrite Warm;right;now left) (Yio z1 e bs addr eq_refl Kz)Me T K V Run2).
+intros ws cache kb Prefix.
pose proof(Y5f c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Order G1 D1 B1 U1)as Cz.
apply(YcT u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final).
exact(YfvI e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp _ _ v2(YcT z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) (or_intror(or_introl eq_refl))Field Tb2 Hp Al Lim Q Me T K V Run2).
Qed.
Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma YgmC(s t:state 64 F)(kb:word 64):mapped s ->G s ->w2n pl+64<=w2n bs ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n kb)32 ->G t.
Proof.
intros M Before PL KH Lo Hi BeforeLog L O BA Low Glo D B W.
pose proof Before as(Pair& (Warm&Fields) &Early).
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp&os&fs&ws&H&A&Max&BT&TF&FM&MF&FH&_).
split.
- refine(Yf2T s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 32 M Pair RM Low ltac:(lia)L ltac:(lia)ltac:(left;lia)_ Glo D B W).
exists(n2w 88),(w2n bs+80-88);split;[left;left;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(Yr1 s t msg ltac:(lia));[intros a[Start Limit];apply W;lia|exact Warm].
*apply(Yih s t tx Fields);intros spec I;pose proof(YDd spec I).
unfold Yl;apply W;rewrite Yo by lia;lia.
+intros a E;rewrite<-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[_[_[_[[_ Key]_]]]]];try rewrite Yo by lia;try lia.
specialize(Key kb KH);lia.
Qed.
  Lemma YgmD(x y:state 64 F)prior kbuf address lo items(kb:word 64):let builder:=BuilderKeyBuffer buf in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped x ->G x ->R x ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> ((forall a,w2n a+8<=w2n Yy ->memory y a=memory x a) \/YdV x y(w2n kb)32 \/YdV x y(w2n(YD bs))52) ->G y/\R y/\ (forall addr,Yhe x bs addr ->Yhe y bs addr) /\ forall ws cache,YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbS y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder R M Gx Rx KH K88 Kpl Order PL Gap After O BA Low Gl D B Foot.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(W:forall a,w2n a+8<=w2n Yy ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
assert(Base:G y/\R y).
{ destruct Foot as[H|[H|H]];split.
- exact(YPt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M(conj Gl(conj D(conj B H)))Gx).
- exact(YzC x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After(conj Gl(conj D(conj B H)))Rx).
- exact(YgmC x y kb M Gx PL KH K88 ltac:(lia)Before ltac:(lia)O BA Low Gl D B H).
- exact(Y7M x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb K88 ltac:(lia)Before After Gl D B H Rx).
- exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M Gx PL BL Gap ltac:(lia)O BA Low Gl D B H).
- exact(YD0 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After Gl D B H Rx). }
split;[exact(proj1 Base)|split;[exact(proj2 Base)|split]].
- intros addr;exact(Yglx x y bs pl rows n bo arr tx log builder msg fence first addr kb(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)K88 ltac:(lia)Order Gl D B W).
- intros ws cache C;exact(YfZ1 x y ws cache kb bs pl rows n bo arr tx log builder msg fence first C K88 ltac:(lia)Order Gl D B W).
Qed.
End Getter.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgmE {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->lreach(Yh guestFn_op_sload)h site x ->YN site f args ->YHc f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->G x ->R x ->FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\G y/\R y/\ (forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory y ptr=memory x ptr) /\ (forall addr,Yhe x bs addr ->Yhe y bs addr) /\ forall ws cache,YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbS y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YHc in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Yw2)as ->.
pose proof(YVF h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Yfge h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
destruct(YgmB head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a' b' prior kbuf address lo items v Mx Fr Ex Sx(Yi2 x c fl ev a' b' eq_refl Car)L Order PL Gap After O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run)as(Warm&Gy&Ry&Key&Cache).
split.
- exact(eq_trans(YbN(strlit "ev")_(YbK _ 8)_ warm_ev c y _ C Run)Ex).
- split;[exact Gy|split;[exact Ry|split;[intros ptr Lp Up;exact(Warm ptr ltac:(lia)Up)|split]]].
+intros addr K;exact(Key addr(Yio x c bs addr eq_refl K)).
+intros ws cache K;exact(Cache ws cache kb(YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl K)). }
assert(Foot:globals y=globals x/\ ((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/YdV x y(w2n kb)32 \/YdV x y(w2n(YD bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YVa x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxk guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
destruct(YLO c y v(YD bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En QDD.charge_lookup)as ->.
destruct(YI6 c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W);split;[now rewrite Gl|].
destruct(YgmD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B W)as(Gy&Ry&Rest).
split;[exact Gy|split;[exact Ry|split;[|exact Rest]]].
intros ptr Lp Up.
destruct W as[Heap|[Key|Block]].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
apply Heap;lia.
- apply Key;right;lia.
- apply Block;left;lia.
Qed.
Theorem YgmF {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->G h ->R h ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->G x/\R x/\YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yhe h bs addr ->Yhe x bs addr) /\site=YfwX/\ (forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch At Here.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u/\R u/\ (forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\ YbS u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ forall addr,Yhe h bs addr ->Yhe u bs addr).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z Eq(E&Gu&Ru&Sl&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(YcX u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[exact(YcT u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yio u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(exact(conj Ev(conj Gh(conj Rh(conj(fun _ _ _=>eq_refl)(conj Ch(fun addr A=>A))))))).
assert(Calls:YlE(Yh guestFn_op_sload)h P YHc).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yj u)u eq_refl Pre)as(E&Gu&Ru&Sl&Cu&K).
destruct(YgmE head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b q f argv bdy ls rt v M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low Visit Call Allowed En Run E(All q u Visit)Gu Ru)as(Ez&Gz&Rz&Wz&Kz&Cz).
apply(Move z(Yj z)eq_refl);split;[exact Ez|split;[exact Gz|split;[exact Rz|split]]].
- intros ptr Lp Up;rewrite(Wz ptr Lp Up);exact(Sl ptr Lp Up).
- exact(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))). }
destruct(YfwY h x P site args(proj1 M)(Move h(Yj h)eq_refl Initial)Calls At Here)as(End&Shape).
destruct(Move(Yj x)x eq_refl End)as(_&Gx&Rx&Sl&Cx&Kx).
exact(conj Gx(conj Rx(conj Cx(conj Kx(conj Shape Sl))))).
Qed.
End QbhN.
Module QbhO.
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
Import lemmas.
Import alignment.
Import asm.
Import QaC Qbh8 QbNs QEg Qjo QbNO Qb9A QbNG Qb9P QbNN QzT Qb9E QbNI QbhI Qb3 Qui QbO0 QFj QbNx QbNz QbNg QbFL QbNy Qbh9 QbFM QbFK QbNK Qas QZ QT QEr QU Qbe QqS Qec FirstDirectRows Qu3 Qv8 Qw5 Qan Qvx Qao QgY QaE QsF QQ Qa9 Qac QbG Qcn QJ Qab Qkf Qb8c QN Qat Qau SiteTracker Qay Qby QH0 QKR QbAC Qae QcN QaA QanD Qad.
Import QaQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem YgmG {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key result:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yhe s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&Bs&_).
destruct(Ygls s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YpV s t bs tab result(proj1 M)Bs Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj R(conj(YiL s en h r Entry Row)Q)). }
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(Yfvj head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key(n2w 1)ret Me Pre(or_introl SlotE)TargetE T Key V Body).
Qed.
Lemma YgmH {F}(s t:state 64 F)bs tx msg fence first key result(O:word 64->N->Prop):mapped s ->Yhe s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->Y7 s bs tx msg fence first O ->O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->Y7 t bs tx msg fence first O/\ forall b len a,O b len ->YC b len a ->memory t a=memory s a.
Proof.
intros M Ready K Run Tables BsR TxR MsgR.
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(Ygls s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YpV s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj Rq(conj(YiL s en h r Entry Row)Q)). }
destruct(Yfvg en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YvF s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (Yfva en O tab key TargetE)T Key V Body)as(Final&Protected&_).
pose proof(YvF fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YC b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
exact(conj Own Keep).
Qed.
Theorem YgmI {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo L key result:let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yhe s bs key ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) -> (forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory s ptr) /\R t.
Proof.
intros R M After Ready Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf2C s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YHp(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_).
destruct(YgmH s t bs tx msg fence first key result O M Ready K Run Tables BsR TxR MsgR)as(Own&Keep).
split.
{ intros ptr Lp Up;apply(Keep(n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold YbC;do 5 right;auto.
- unfold YC;change(w2n(n2w 88:word 64))with 88;lia. }
destruct(Yf6U(Yh guestFn_record_pre_state_read)s t hp(Some(panSem.Return result))ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf3I s t bs tx msg fence first O hp result Tables M Run H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YC b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf2D s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Ydf s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Ydf t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf2V s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf0W t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(Yfwx s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YP a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
Theorem YgmJ {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yhe s bs key ->G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) -> (forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory s ptr) /\G t/\R t.
Proof.
intros builder G R M After Ready Before Rows K Run.
destruct(YgmI s t bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo L key result M After Ready Rows K Run)as(Slab&Post).
exact(conj Slab(conj(YgmG head s t bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first key result M Before Ready K Run)Post)).
Qed.
Theorem YgmK {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yhe s bs key ->G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->Ycb s t bs tx msg fence first.
Proof.
intros builder G R M After Ready Before Rows K Run X Rx.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(YiT s bs tx msg fence first base X RM Rx)as Tables.
apply(Yd3 t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YgmH s t bs tx msg fence first key result O M Ready K Run Tables BsR TxR MsgR)).
Qed.
Theorem YgmL {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfV c YCE mid/\ evaluate(YCE,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ycb c mid bs tx msg fence first/\ Ya mid(strlit "addr")addr/\Yhe mid bs addr/\YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(Yxv YfV c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YCg)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:Ycb c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
refine(YJM c x1(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rc0(N.le_refl 88)_ Order G1 D1 B1(fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
apply(Yfc c x1 mid bs tx msg fence first Pre).
assert(Gx:G x1).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
refine(Yglh head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaT _ _ _)Mark).
apply(YcX z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD0 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
- split.
+destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yglw c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yio c c1 bs addr eq_refl Key))as Kz.
exact(Ygly x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs) (Yha z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (Yio z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaT _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y5f c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfx3 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaT _ _ _)Mark).
*refine(Yfx1 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaT _ _ _)Mark).
apply(YcX z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD0 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
Theorem YgmM {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfV c YCE mid/\ evaluate(YCE,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ (forall ev rec,YH ev ->Ya7 c ev rec ->Ya7 mid ev rec) /\ Ya mid(strlit "addr")addr/\Yhe mid bs addr/\YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(Yxv YfV c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YCg)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Bound:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Site))as Mx.
destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_=>assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y5g _ _ _ _ _ Mark))). }
pose proof(YeVr c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _ M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
refine(Yfx5 c(set_locals(locals x1)y)ev rec scratchStart Fr(proj1 Fr)_ _ Stack).
+intros key I.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qw5.YeWu)as ->.
exact(eq_trans(YYo(set_locals ls2(dec_clock x1))y _(proj1 Mx)E key I) (f_equal(fun gs=>FLOOKUP gs key)G1)).
+intros a High;exact(eq_trans(YfYg x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High) (U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yglw c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yio c c1 bs addr eq_refl Key))as Kz.
exact(Ygly x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs) (Yha z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (Yio z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaT _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y5f c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfx3 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaT _ _ _)Mark).
*refine(Yfx1 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaT _ _ _)Mark).
apply(YcX z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD0 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End QbhO.
Module QbhP.
Import Qau QcY Qd1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import QEg Qjo QzT QbhI QbhO QbhJ Qb3 Qui QFj QbNw QbFM QbO4 Qb9e QbhB Qas QT QU Qan Qvx QaE Qno QQ Qa9 Qac Qai Q6U Qgv QJ QbX Qab QY QN SiteTracker QG Qay QbO9 Qby Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem YgmN {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr -> (forall before last,reached YfV c Ycu before ->Ya before(strlit "addr")addr ->YbS before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycu,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->G last/\R last) ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->G t/\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YgmM head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close&_&A&Km&Cm&Gm&Rm).
apply(Move last t Close).
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yfxz YfV c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Move mid last Frame(conj Gm Rm)).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(YgmJ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Move done_ last Exit).
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcT mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yio mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(YfV,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YgmO input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhe c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yav(YKr pl)item ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t/\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YgmN head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(Yf3b input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib)_ _ Read End).
- destruct KeyOrd;lia.
- apply(YDQ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(YDQ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfww before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
Theorem YgmP {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr -> (forall before last,reached YfV c Ycu before ->Ya before(strlit "addr")addr ->YbS before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycu,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Ycb before last bs tx msg fence first) ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->Ycb c t bs tx msg fence first.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YgmL head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close&Prefix&A&Km&Cm&Gm&Rm).
apply(Yfc c mid t bs tx msg fence first Prefix).
refine(Yfc mid last t bs tx msg fence first _(Ya4 last t bs tx msg fence first Close)).
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yfxz YfV c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Ya4 mid last bs tx msg fence first Frame).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(YgmJ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Yfc mid mark last bs tx msg fence first(Ya4 mid mark bs tx msg fence first Entry)).
apply(Yfc mark marked last bs tx msg fence first(YgmK head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio mid mark bs addr Entry Km)Gk Rk K Write)).
apply(Yfc marked before last bs tx msg fence first(Ya4 marked before bs tx msg fence first Next)).
refine(Yfc before done_ last bs tx msg fence first _(Ya4 done_ last bs tx msg fence first Exit)).
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcT mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yio mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(YfV,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YgmQ input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhe c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ycb c t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YgmP head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb Sponge(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(Yglj input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End).
- destruct KeyOrd;lia.
- apply(YDQ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfww before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QbhP.
Module QbhQ.
Import Qno Qb9f QbOH QcY Qd1 Qau Qb9e.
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
Import Qk1 QeU Qbc Qbh8 QbNB QEg Qjo QbNO QbZl QtO QzC QNq QbNi QzT QBe QbhI QbhN QbhP Qb3 Qui QbNE QbNj QbN8 QbIT QbhF QbNv QFj QbNw QbIP QbOC QbN7 QbIa QbIb QbIZ Qh1 Qas QZ QT Qag Qa2 QU QYJ Ql9 Qe0 QSn Qayw Qayv Qan Qvx QaF Qao Qzy QaE QaxN QaU QdH QQ QbM Qa9 QzB QfO QxJ Qac Qai QdK Qcn Qaf Qc4 Qaq QJ QaV QbX Qaj Qb5R QY QaxM Qnl QN SiteTracker Qds QG QLm Qay Qby Qae Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem YgmR input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) -> (Yr9 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yav(YKr pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ycb x t bs tx msg fence first/\G t/\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YgmF head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top&Away)].
- exact(YgTV h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(Yfwu h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(Yfwv x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
apply(Yfc x c t bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)).
exact(YgmQ input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
exact(YgmO input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5u=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgmS input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) -> (Yr9 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yav(YKr pl)cache ->G h ->R h ->w2n rec+104<=w2n ev ->Yid h ev rec ->YQ0 h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->Ycb h t bs tx msg fence first/\R t/\YdO h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfgq h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>Ycb h y bs tx msg fence first).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx&Gx&Rx).
split.
{ intros X RX;refine(Yje x y bs tx msg fence first X(Hx X RX)Dom Byte _ _).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:YlS x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YPt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx) (YzC x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(Y3g(Yh guestFn_op_sload)h Q Move YOZ _ M sload_checked r t(conj(fun X RX=>RX) (conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Yaa _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YOZ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAl f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YEH _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ intros X RX;pose proof(LiveX X RX)as Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(Yt7 x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
split.
{ refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbK _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCs f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YxE x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbK key 7 f((proj1(forallb_forall _ _))Check f(YCs f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(Yb3 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxk guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(YgmD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
apply(Yfc h x z bs tx msg fence first LiveX).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YJM x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _).
intros u _ I _;exact(Words u I).
- apply bool_decide_spec in Ch.
assert(Quiet:YeY f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(YgmR input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yaa _ _ _ _ L))Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia))as(Keep&Rest).
exact(conj(Yfc h x z bs tx msg fence first LiveX Keep)Rest).
+assert(Allowed:YHc f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(YgmE head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
apply(Yfc h x z bs tx msg fence first LiveX).
exact(Yglo head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx).
Qed.
Theorem YgmT input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->(YNI start pl \/w2n kb+128<=w2n pl) ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeu=Some(ValWord kb) -> (Yr9 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Yhe s bs target ->Ya6 start ws ->YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->Ylc pl bs msg cache ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->Ycb s t bs tx msg fence first.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Location Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as<-.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=Ycb s t bs tx msg fence first).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name YmU ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YVn x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya7 t ev rec).
2:{ destruct Result as(Rt&Qt&St);exact(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)). }
refine(YfvP Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(Gh:Ybz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
pose proof(Yka input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(proj1 Ready)as(hp0&_&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YBW pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Location)as InputGap.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:YfvB start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(YgmF h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Yaa _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(YfZ0 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(YfvD input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfus start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfh5 start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfh8 input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(Yfup input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfh3 input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(YgmS input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(Yio s h bs target Eq Account)Ch Sep HeadNib InputGap Gh Rh Gap Stack Frames Eval Good End)as(Reserve&Ry&Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words X RX.
pose proof(Reserve X(Ya4 s h bs tx msg fence first Eq X RX))as RyX.
pose proof RyX as(top&_&_&_&H&A&Lim&_).
refine(Yt7 y t bs tx msg fence first X top top RyX _).
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim).
Qed.
End QbhQ.
Module QbhR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QzC QmI Q8s Qbbi Qbdg Qbbn Qbh7 QbbL QoP QbaR QbaS QDp QbY3 Qas QT Qaw QYJ Qan Qcl QaF Qaa QaG Qah QaE Qos QQ QnO Qbd Qai QJ QN QG Qay QdJ Qd3.
Import Qbbr Qbfu QbhI QbhM QbhQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YgmU input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yer s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n(YD bs)+64<=w2n log ->YbG s msg ->YgVo s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YP<=w2n tx ->Yb7 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Warm(head&cell&dir&floor&packet&stop&G&O&BA&Low&_)After Fields Key Kpl PL Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
assert(Align:Yid s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzr in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as Head.
destruct(YgEE input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower D M Base Root Site Fr Gap Align L Time U P Head Fetch Call)as((Xt&Obs) &_).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&_&_&Links) &_).
pose proof(proj1 Xt)as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
pose proof(YgmA input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec aa ak kb D M Base Root Site Time U P Sponge Nib Kpl PL Fr Gap Align L(proj1 Ix) (proj1 Saved ev Ev)Fields Warm(proj1(proj2 Saved))Key Layout Fetch Call)as Records.
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1 Xt)Obs _ _ _ _(proj2 Records)Saved).
- destruct Layout as(ws&cache&items&Work&_&_&CacheLoc&Prefix&Sep&Rows).
destruct(YFV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Saved ev Ev))as(cm&target&Ptr&Cell&Slot&Account).
exact(YgmT input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak ws kb cache items cm target D M Base Root Site Time U P Sponge Nib(or_intror Kpl)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl Slot)Ptr Cell Account Work Prefix Sep CacheLoc Rows G Fetch Call).
- intros i I;destruct I as[<-|I].
+exact(proj1 Records).
+refine(YXu s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(YgcR s ev rec j Fr Gap Live H)as(Cls&Hand&Unt&Rx&Cell).
exact(YgUR input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower _ D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Cls Rx Hand Cell).
- intros i Choice;destruct(YBl ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
exact(Yglf input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower a D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Slot(proj1 Slot)Hand(YLh s ev rec a _ Slot(conj Live eq_refl))).
- destruct(YkL s ev rec 112 Fr Gap Live eq_refl)as(Cls&Hand&Unt&Rx&Cell).
exact(YgUR input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower _ D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Cls Rx Hand Cell).
Qed.
End QbhR.
Module QbhS.
Import QcY Qd1.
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
Import QEg Qjo QLN QbYL Qhc QbZq Qyu QbTD QbTy QzT QbTh QbhI QbhO QbhJ Qb3 Qui QbOH QbO0 QFj QbNw QbTv QbTx Qb9e QbhB Qb9g Qas QT Qa2 QU FirstDirectRows Qan Qvx Qao Qah QaE Qno QQ Qa9 Qac Qai QhN Qcn Q6U Qgv QJ QaV QbX QgT Qab QEv QY QaK QN Qau QG Qay QbO9 Qby Qae Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgmV {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr -> (forall before last,reached original c Ycu before ->Ya before(strlit "addr")addr ->YbS before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycu,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->G last/\R last) ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->G t/\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Move c t Frame(conj Gc Rc)).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(YgmJ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Move done_ t Exit).
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcT c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yio c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YgmW input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhe c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yav(YKr pl)item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t/\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YgmV head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(Yf3b input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib)_ _ Read End).
- destruct KeyOrd;lia.
- apply(YDQ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(YDQ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfww before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
Theorem YgmX {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr -> (forall before last,reached original c Ycu before ->Ya before(strlit "addr")addr ->YbS before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycu,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Ycb before last bs tx msg fence first) ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->Ycb c t bs tx msg fence first.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Ya4 c t bs tx msg fence first Frame).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(YgmJ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Yfc c mark t bs tx msg fence first(Ya4 c mark bs tx msg fence first Entry)).
apply(Yfc mark marked t bs tx msg fence first(YgmK head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio c mark bs addr Entry Key)Gk Rk K Write)).
apply(Yfc marked before t bs tx msg fence first(Ya4 marked before bs tx msg fence first Next)).
refine(Yfc before done_ t bs tx msg fence first _(Ya4 done_ t bs tx msg fence first Exit)).
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcT c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yio c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YgmY input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhe c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ycb c t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YgmX head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(Yglj input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End).
- destruct KeyOrd;lia.
- apply(YDQ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfww before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
Theorem YgmZ input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybd start pl ->Ya6 start ws ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yav(fun b n=>(b=tx/\n=72) \/(b=msg/\n=176))item ->Ya c(strlit "addr")addr ->Yhe c bs addr ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YfW c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mc.
assert(R:Yam c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&hp&o&f&w&Lay&_);exists hp,o,f,w;exact Lay. }
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 Mc)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(YgV c t tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yio c mark bs addr Entry Key)Mm K Write)as Ck.
assert(Rk:Yam marked bs pl rows n bo arr tx log builder msg fence first).
{ destruct Ck as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
refine(Yho c mark t tx msg(YgV c mark tx msg Entry)_).
refine(Yho mark marked t tx msg(YgQ6 mark marked bs pl rows n bo arr tx log builder msg fence first value(Ycs c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry R)Rk Mm Write)_).
refine(Yho marked before t tx msg(YgV marked before tx msg Next)_).
refine(Yho before done_ t tx msg _(YgV done_ t tx msg Exit)).
refine(YgTa input ctxt s0 k sys before done_ bs pl rows n bo arr tx log builder msg fence first ws item kb lower v D Sys(reached_trans _ _ _ _ _ _ At AtWitness)U Pair Sponge PL Order Work(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gap Read _).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact(N.le_trans _ _ _ Time Bound).
Qed.
Theorem Ygma input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhe c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->Ych c ws bs ->Ylc pl bs msg item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ych t ws bs/\exists next,YbS t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yhi bs pl bo tx log msg fence items next/\Ylc pl bs msg next/\ forall base:word 64,(forall x,reached original c Ycu x ->exists h,Yn x h/\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- split;[exact(YoP c t ws bs Frame Placed)|].
exists item;exact(conj(YcT c t ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cache)(conj Sep(conj Loc(fun _ _ _ Clear _=>Clear)))).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(YgmJ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yio c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory c ptr).
{ intros ptr L H;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked), (Slab ptr L H).
rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c);reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
pose proof(Yhn c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Keep a ltac:(lia)H))as Pb.
destruct(YgGp input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (NibOrder nib Nib)Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd&next&Cn&Sn&Locations&Carry).
split;[exact(YoP done_ t ws bs Exit Pd)|].
exists next;split;[exact(YcT done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Cn)|split;[exact Sn|split;[exact Locations|]]].
intros base Reach X Clear Fit.
destruct(Reach before AtWitness)as(top&Pt&Growth).
apply(Carry top Pt X Clear);intros b z U0;specialize(Fit b z U0);lia.
Qed.
Theorem Ygmb input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycu before ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya7 mark ev rec ->mapped mark ->Yam mark bs pl rows n bo arr tx log builder msg fence first ->YbS mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhe mark bs addr ->Ya mark(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->Yj before=Yj marked ->evaluate(Ycu,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->Ya7 done_ ev rec.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Fr Stack Mk Tk Cache Key K Write Next Read End.
pose proof(YgHC mark marked bs pl rows n bo arr tx log builder msg fence first ev rec value Mk Fr Stack Tk Write)as Live.
pose proof(Yrh marked before ev rec Next Live)as Sb.
pose proof Sb as(_&_&_&base&sp&cap&fp&top&_&_&_&_&_&_&_&Ptr&_&_&_&Bound).
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value Cache Key Mk K Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp&Heap&_&Lim&_&WC).
refine(Yfx5 before done_ ev rec(w2n ev)Fr(N.le_refl _)_ _ Sb).
- exact(YgHD before done_ top v(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Visit))Ptr Read).
- exact(YgHH input ctxt s0 k sys before hp lower ws item done_ v top(w2n ev)bs D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr(proj1 Fr)Bound Read End).
Qed.
Theorem Ygmc input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya7 c ev rec ->Yam c bs pl rows n bo arr tx log builder msg fence first ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->Ya c(strlit "addr")addr ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya7 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Live R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yrh c t ev rec Frame Live).
- apply(Yrh done_ t ev rec Exit).
pose proof(YaP _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(Ygmb input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb ev rec D Map Base Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr(Yrh c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)_(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yio c mark bs addr Entry Key)K Write Next Read ltac:(lia)).
exact(Yha c mark _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry) (f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)).
Qed.
Theorem Ygmd input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb sp watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycu before ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YmF sp(globals mark) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->mapped mark ->Yam mark bs pl rows n bo arr tx log builder msg fence first ->YbS mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhe mark bs addr ->Ya mark(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->Yj before=Yj marked ->evaluate(Ycu,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->memory done_ watch=memory mark watch.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Ptr High Bound Mk Tk Cache Key K Write Next Read End.
assert(PtrB:YmF sp(globals before)).
{ rewrite(f_equal(@globals 64 _)Next:globals before=globals marked).
unfold YmF,scratch_key.
rewrite(YbN(strlit "scratch_ptr")_(@YnJ HostMemory(strlit "scratch_ptr")) (Yh guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)mark marked _(proj1 Mk)Write).
exact Ptr. }
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value Cache Key Mk K Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp&Heap&_&Lim&_&WC).
rewrite(YgHH input ctxt s0 k sys before hp lower ws item done_ v sp(w2n watch)bs D Map Base Sys Visit U P Work Heap Lim WC Bs Limit PtrB High Bound Read End watch(N.le_refl _)).
rewrite(f_equal(@memory 64 _)Next:memory before=memory marked).
exact(Yf3c mark marked bs pl rows n bo arr tx log builder msg fence first value Tk Mk Write watch High).
Qed.
Theorem Ygme input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb sp watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YmF sp(globals c) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->Yam c bs pl rows n bo arr tx log builder msg fence first ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->Ya c(strlit "addr")addr ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->memory t watch=memory c watch.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Ptr High Below R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory t=memory c).
- rewrite(f_equal(@memory 64 _)Exit:memory t=memory done_),<-(f_equal(@memory 64 _)Entry:memory mark=memory c).
pose proof(YaP _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(Ygmd input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb sp watch D Map Base Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Work Bs Limit ltac:(rewrite(f_equal(@globals 64 _)Entry:globals mark=globals c);exact Ptr)High Below(path_mapped _ _ _ _ M AtMark)_(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yio c mark bs addr Entry Key)K Write Next Read ltac:(lia)).
exact(Yha c mark _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry) (f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)).
Qed.
End QbhS.
Module QbhT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QEg Qjo QLN QQv QbZu QzT QbhI QbhN QbhL Qui QbUW QbUZ QbUa QFj QbUc Qas QT Qa2 QxH Qcf QCF Qw5 Qvx Qao QgY QaE QdP QdH QQ Qa9 QnO Qbb Qac Qaq QJ Qeh QgT Qab Qaj QaK QN SiteTracker Qay Qby QdJ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Ygmf {F}(head h:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->G h ->R h ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first -> (forall x site args,lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args -> (forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\ G x/\R x/\YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yhe h bs addr ->Yhe x bs addr) /\site=YpQ) /\ (forall x site args body ls rt v z,lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->(G z/\R z) /\(Yb2 x bs tx ->Yb2 z bs tx) /\ (exists c d,Ydh x bs pl rows n bo arr tx log builder msg fence first ev c d)).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\ FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u/\R u/\ YbS u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ forall addr,Yhe h bs addr ->Yhe u bs addr).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z Eq(Sl&E&Gu&Ru&Cu&K).
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(YcX u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[exact(YcT u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yio u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(split;[intros;reflexivity|exact(conj Ev(conj Gh(conj Rh(conj Ch(fun addr A=>A)))))]).
set(Q:=fun u:state 64 F=>P u/\exists c d,Ydh u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,Yj z=Yj u ->Q u ->Q z).
{ intros u z Eq(Prior&c&d&L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(YnM u z bs pl rows n bo arr tx log builder msg fence first ev c d(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(PrefixSlab:forall(u z:state 64 F), (forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) -> ((forall ptr,~YgIK ev ptr ->memory z ptr=memory u ptr) \/YdV u z(w2n kb)32 \/YdV u z(w2n(YD bs))52) ->forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory z ptr=memory h ptr).
{ intros u z Prior[S|[W|W]]ptr L H;rewrite<-(Prior ptr L H).
- apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
assert(Calls:YlE opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yj u)u eq_refl Pre)as((Sl&E&Gu&Ru&Cu&K) &c&d&Lu).
destruct(YH6 h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YgmD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)as(Gz&Rz&Kz&Cz).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
- apply(MoveQ z(Yj z)eq_refl).
split;[split;[exact(PrefixSlab u z Sl Eff)|]|];[exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E) (conj Gz(conj Rz(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))))))|].
pose proof Rz as(_& (_&_&_&_&_&Tables&_) &_).
exact(YgIL u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Whole:YlE opcode h P YYH).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yj u)u eq_refl Pre)as(Sl&E&Gu&Ru&Cu&K).
unfold YYH in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(YH6 h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)Visit Call Prefix En Run E(All q u Visit))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YgmD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)as(Gz&Rz&Kz&Cz).
+destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
+apply(Move z(Yj z)eq_refl).
split;[exact(PrefixSlab u z Sl Eff)|].
split;[rewrite Gl;exact E|exact(conj Gz(conj Rz(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))))) ].
- apply bool_decide_spec in Warm;subst f.
pose proof(YgID h u Q q argv(proj1 M)(MoveQ h(Yj h)eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ(Yj u)u eq_refl Ready)as(_&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Visit))as Mu.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yw2)as ->.
set(en:=set_locals ls(dec_clock u))in*.
destruct(YgmB head en z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior kbuf address lo items v Mu Fr E(All q u Visit) (Yi2 u en fl ev c d eq_refl Car)L Order PL Gap After O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u en eq_refl Gu) (YcX u en bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Run)as(Wz&Gz&Rz&Kz&Cz).
apply(Move z(Yj z)eq_refl).
split;[intros ptr Lp Up;rewrite(Wz ptr ltac:(lia)Up);exact(Sl ptr Lp Up)|].
split;[exact(eq_trans(YbN(strlit "ev")_(YbK _ 8)_ warm_ev en z _(proj1 Mu)Run)E)|].
split;[exact Gz|split;[exact Rz|split]].
+exact(Cz ws cache kb(YcT u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)).
+intros addr A;exact(Kz addr(Yio u en bs addr eq_refl(K addr A))). }
split.
2:{ intros u q argv bdy ls rt v z Visit Call En Run.
pose proof(YgID h u Q q argv(proj1 M)(MoveQ h(Yj h)eq_refl Qh)Calls Visit Call)as Ready.
pose proof(Whole q u(strlit "warm_storage_key")argv bdy ls rt Visit Call eq_refl En z v Run(proj1 Ready))as Post.
destruct(Move(Yj z)z eq_refl Post)as(_&_&Gz&Rz&_).
split;[exact(conj Gz Rz)|split].
2:{ exact(proj2(MoveQ(Yj u)u eq_refl Ready)). }
intros Iu.
destruct(MoveQ(Yj u)u eq_refl Ready)as((_&E&_) &c&d&Tables& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Visit))as Mu.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yw2)as ->.
set(en:=set_locals ls(dec_clock u))in*.
exact(YgIN en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Mu Fr E(All q u Visit) (Yi2 u en fl ev c d eq_refl Car)L Order(Ycs u en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables) (Yd1 u en bs tx eq_refl Iu)Run). }
intros x site args At Here.
destruct(YgIF h x P site args(proj1 M)(Move h(Yj h)eq_refl Initial)Whole At Here)as(End&Shape).
destruct(Move(Yj x)x eq_refl End)as(Sl&_&Gx&Rx&Cx&Kx).
split;[exact Sl|].
exact(conj Gx(conj Rx(conj Cx(conj Kx Shape)))).
Qed.
Theorem Ygmg {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->G h ->R h ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args -> (forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\ G x/\R x/\YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yhe h bs addr ->Yhe x bs addr) /\site=YpQ.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch.
exact(proj1(Ygmf head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch)x site args).
Qed.
Theorem Ygmh {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbG h msg ->Yb7 h tx -> (forall x site args,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->YfW h x tx msg/\YbG x msg/\Yb7 x tx/\ YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yhe h bs addr ->Yhe x bs addr) /\site=YpQ) /\ (forall x site args body ls rt v z,lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YfW h z tx msg) /\ (forall x site f args body ls rt v z,lreach opcode h site x ->YN site f args -> (f=strlit "u256_to_be32" \/f=strlit "is_warm_storage_key") ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YfW h z tx msg/\globals z=globals x).
Proof.
intros M Links Ev Fr Kb K88 Kpl Order PL All Ch Wh Fh.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\YfW h u tx msg/\ YbG u msg/\Yb7 u tx/\YbS u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ forall addr,Yhe h bs addr ->Yhe u bs addr).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z Eq(E&R&W&Fld&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Yho h u z tx msg R(YgV u z tx msg Eq))|].
split;[change(YbG(Yj z)msg);rewrite Eq;exact W|].
split;[change(Yb7(Yj z)tx);rewrite Eq;exact Fld|].
split;[exact(YcT u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yio u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(YgV h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
set(Q:=fun u:state 64 F=>P u/\exists c d,Ydh u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,Yj z=Yj u ->Q u ->Q z).
{ intros u z Eq(Prior&c&d&L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(YnM u z bs pl rows n bo arr tx log builder msg fence first ev c d(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(Buff:forall q u f argv bdy ls rt z v,lreach opcode h q u ->YN q f argv ->prefix_call f=true ->QJ.entry_call u f argv bdy ls rt ->evaluate(bdy,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z/\(forall c d,Ydh u bs pl rows n bo arr tx log builder msg fence first ev c d ->exists c' d',Ydh z bs pl rows n bo arr tx log builder msg fence first ev c' d')).
{ intros q u f argv bdy ls rt z v Visit Call Allowed En Run(E&R&W&Fld&Cu&K).
destruct(YH6 h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(Ygm6 u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu W Fld Gl D B)as(Rz&Wz&Fz&Kz&Cz).
- destruct Eff as[S|W0];[left|now right].
intros ptr High;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
- split.
+exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E) (conj(Yho h u z tx msg R Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))).
+intros c d Lu.
assert(Tables:Yam z bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cz as(_&_&_&top&o&f' &w&Lay&_);exists top,o,f',w;exact Lay. }
exact(YgIL u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Calls:YlE opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yj u)u eq_refl Pre)as(Pu&c&d&Lu).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as(Pz&Lz).
exact(MoveQ z(Yj z)eq_refl(conj Pz(Lz c d Lu))). }
assert(Whole:YlE opcode h P YYH).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yj u)u eq_refl Pre)as Pu.
unfold YYH in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- exact(Move z(Yj z)eq_refl(proj1(Buff q u f argv bdy ls rt z v Visit Call Prefix En Run Pu))).
- apply bool_decide_spec in Warm;subst f.
destruct Pu as(E&R&W&Fld&Cu&K).
pose proof(YgID h u Q q argv(proj1 M)(MoveQ h(Yj h)eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ(Yj u)u eq_refl Ready)as(_&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Visit))as Mu.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yw2)as ->.
set(en:=set_locals ls(dec_clock u))in*.
destruct(Ygm4 en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb Mu Fr E(All q u Visit) (Yi2 u en fl ev c d eq_refl Car)L Order(YcT u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)W Fld Run)as(Rz&Wz&Fz&Kz&Cz).
apply(Move z(Yj z)eq_refl).
split;[exact(eq_trans(YbN(strlit "ev")_(YbK _ 8)_ warm_ev en z _(proj1 Mu)Run)E)|].
refine(conj(Yho h u z tx msg R(Yho u en z tx msg(YgV u en tx msg eq_refl)Rz)) (conj Wz(conj Fz(conj Cz _)))).
intros addr A;exact(Kz addr(Yio u en bs addr eq_refl(K addr A))). }
split.
2:{ split.
2:{ intros u q f argv bdy ls rt v z Visit Call Kind En Run.
set(cut:=fun p=>forallb(fun stmt=>negb(YZT f stmt))(subs p)).
assert(Test:contextual_prefix_check(fun _=>false)cut prefix_call opcode=true).
{ unfold cut;destruct Kind as[->| ->];vm_compute;reflexivity. }
destruct(YgTg opcode h Q(proj1 M)cut prefix_call Calls Test(MoveQ h(Yj h)eq_refl Qh)q u Visit)as[End|(p&y&Hit&Tail)].
2:{ exfalso;exact(YkU _ _ _ _ _ _ Hit Tail Call). }
pose proof(proj1(MoveQ(Yj u)u eq_refl End))as Pu.
assert(Allowed:prefix_call f=true)by(destruct Kind as[->| ->];reflexivity).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as((_&Post&_) &_).
split;[exact Post|].
exact(proj1(YH6 h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Allowed En Run(proj1 Pu) (All q u Visit))). }
intros u q argv bdy ls rt v z Visit Call En Run.
pose proof(YgID h u Q q argv(proj1 M)(MoveQ h(Yj h)eq_refl Qh)Calls Visit Call)as Ready.
pose proof(Whole q u(strlit "warm_storage_key")argv bdy ls rt Visit Call eq_refl En z v Run(proj1 Ready))as Post.
exact(proj1(proj2(Move(Yj z)z eq_refl Post))). }
intros x site args At Here.
destruct(YgIF h x P site args(proj1 M)(Move h(Yj h)eq_refl Initial)Whole At Here)as(End&Shape).
destruct(Move(Yj x)x eq_refl End)as(_&Rx&Wx&Fx&Cx&Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cx(conj Kx Shape))))).
Qed.
End QbhT.
Module QbhU.
Import Qb9f QcY Qd1.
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
Import QEg Qjo QgL Qhc QbZl Qyu QzT QbhI QbhS QbhT QbhP Qb3 Qui QbOH QbUW QbUX QbUe QFj QbNw Qh1 Qas QZ QT QU Qan Qvx Qao QaE QdH QQ Qa9 Qac Qai Qaq QJ QbX Qeh QgT Qab QY QaK QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem Ygmi input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->Ycj h bs tx msg fence first target -> (Yam x bs pl rows n bo arr tx log builder msg fence first ->Ycb h x bs tx msg fence first) ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb2 x bs tx ->Yam x bs pl rows n bo arr tx log builder msg fence first/\Ycb x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Created Pre Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YNa h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(Ygmg head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpQ read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YN1 u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgmW input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(Yio u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(Ygma input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yio u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(Ycs z x bs pl rows n bo arr tx log builder msg fence first Close RMz)as RMx.
pose proof(Yci h x bs tx msg fence first target(Pre RMx)Created)as Kx.
destruct(proj2(YlY x bs tx msg fence first target Kx Ix))as(hq&item&Pq&Sq&Rq&Wq&Q).
assert(Kz:Yhe z bs target).
{ apply(Yio x z bs target(eq_sym Close)).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))). }
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIG x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
split;[exact(Ycs z x bs pl rows n bo arr tx log builder msg fence first Close RMz)|].
apply(Yfc x c t bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)).
exact(YgmQ input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yio z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
End QbhU.
Module QbhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaC QbU6 QZ QDN QL7 QPq Qaa QaE QeG Qg7 Qcy Qqv Qb8c Q0d QaK QaQ QN Qat Qau QaT Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygmj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated(X:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=fun b len=>base b len \/X b len in let items:=(old++fresh)++warm in Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yn t top -> (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n top) ->Yam t bs pl rows n bo arr tx log builder msg fence first -> (forall b len a,base b len ->YU b len log YP ->YC b len a ->memory t a=memory s a) ->Ydd t top owns(next++updated) -> (forall m,List.In m items ->exists q,List.In q updated/\Yq q=Yq m) -> (forall r m,List.In r next ->List.In m items ->Yq r<>Yq m) ->Yu9 t bs pl rows n bo arr tx log builder msg fence first next/\ Y7 t bs tx msg fence first X/\ (forall q,List.In q next ->Yav X q).
Proof.
intros base owns items Lay Before After Pt Bounds(h&os&fs&ws&Post)Keep Group Cover Ne.
split.
{ refine(YgHV s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated Lay Before After Pt _ _ Cover Ne).
- exact Keep.
- exact(Yf0W t top base owns _(fun b len I=>or_introl I)Group). }
pose proof Lay as(_&_&_&_&Tx&Fm&Mf&Fh&_&_&Bl&Tl&Wl&_).
pose proof Post as(Ph&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bo&To&Wo&Gr&ND&_).
unfold Yn in Pt,Ph;rewrite Pt in Ph;injection Ph as<-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->Yl t(owner_record o bs tx msg)(record_offset spec)=Yl s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(YeVN o spec I)as B.
pose proof(w2n_lt hp);unfold Yl;destruct o;cbn[owner_record]in*.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold YC;rewrite Yo by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold YC;rewrite Yo by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YC;rewrite Yo by lia;lia. }
assert(From:forall q,List.In q((os++fs)++ws) ->exists m,List.In m items/\Yq q=Yq m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+destruct(YeyU s t bs _ _ _ Bl Bo(Cells block_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+destruct(YeyU s t tx _ _ _ Tl To(Cells transaction_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(YeyU s t msg _ _ _ Wl Wo(Cells warm_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
split.
- exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bo(conj To(conj Wo(conj _(conj ND Bounds))))))))))))))).
apply(Yf0W t top X owns _(fun b len I=>or_intror I)).
apply(YxQ t top owns(next++updated));[|exact Group].
intros q I.
destruct(From q I)as(m&Im&E);destruct(Cover m Im)as(r&Ir&Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
rewrite(Ya9 t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)));exact Ir'.
- intros q I b len c k Owned Seg.
exact(proj2(proj1 Group q(List.in_or_app _ _ _(or_introl I)))b len c k(or_intror Owned)Seg).
Qed.
Import ListNotations.
Lemma Ygmk {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X:let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=fun b len=>base b len \/X b len in Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yu9 s bs pl rows n bo arr tx log builder msg fence first items ->Y7 s bs tx msg fence first X -> (forall q,List.In q items ->Yav X q) ->Ydd s hp owns(items++(old++fresh)++warm) /\ (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
Proof.
intros base owns Lay Ext(h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&G&_&Bounds)Away.
destruct(Ext hp old fresh warm Lay)as((Items&Pair) &_).
pose proof Lay as(P&_&_&_&_&_&_&_&_&_&L1&L2&L3&Gr&_&Bound).
assert(E1:old=os).
{ apply(YhX s hp h bs _ _ _ L1 Bl);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(YhX s hp h tx _ _ _ L2 Tr);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(YhX s hp h msg _ _ _ L3 Wa);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst os fs ws.
split.
- split;[|exact Pair].
intros q I;destruct(Items q I)as(R&A);split;[exact R|].
intros b len c k[Orig|X0]Seg;[exact(A b len c k Orig Seg)|].
apply List.in_app_or in I as[I|I].
+exact(Away q I b len c k X0 Seg).
+exact(proj2(proj1 G q I)b len c k X0 Seg).
- unfold Yn in H,P;rewrite P in H;injection H as<-.
intros b len[I|I];[exact(Bound b len I)|exact(Bounds b len I)].
Qed.
End QbhV.
Module QbhW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Parameters.
Import ListNotations.
Import QaC QbU8 QbUF QbhV QbUL QbUG QU QDN QPq QQJ Qvx QaE QaxR QQ Qcy QaK QaQ QN Qat Qau QGL QaT Qae QgL QbaG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
  Theorem Ygml {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:Y7 s bs tx msg fence first X ->Yam t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->YbL s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YG3 s tx floor log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->Ycj s bs tx msg fence first target ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first X.
Proof.
intros RX RMt M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
assert(NoneExt:Yu9 s bs pl rows n bo arr tx log builder msg fence first[]).
{ intros h os fs ws L;destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_);split;[exact Group|intros r0 m H0;contradiction]. }
destruct(Ygmk s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm[]X Lay NoneExt RX(fun q H=>False_rect _ H))as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeXK s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YUD outer active).
assert(Group:Ydd s hp owns(outer::rest)).
{ apply(YxQ s hp owns active);[|exact Gr].
intros q[<-|I0];[exact InO|exact(proj1(proj1(YsT _ _ _)I0))]. }
assert(Diff:forall q,List.In q rest ->Yq outer<>Yq q)by(intros q I0;exact(not_eq_sym(proj2(proj1(YsT _ _ _)I0)))).
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_&G&ND&_).
assert(Post:exists stop row,Yn t stop/\ w2n hp<=w2n stop/\ Yq row=Yq outer/\Ydd t stop owns(row::rest) /\ (forall b len a,owns b len ->YU b len log YP ->YC b len a ->memory t a=memory s a)).
{ destruct(YgHl s t hp log outer target kb ret owns rest M H Base Al Fit J Cap Ro(YgUA s bs tx msg fence first hp outer target Query(proj2 Slot)H Ro)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
exists stop,row;refine(conj Pt(conj _(conj Id(conj _ Keep))));[lia|].
exact(YxQ t stop owns(src::row::rest)(row::rest)(fun _ Iq=>or_intror Iq)Gt). }
destruct Post as(stop&row&Pt&Grow&Id&Gt&Keep).
refine(proj1(proj2(Ygmj s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop[] (row::rest)X Lay BLog After Pt _ RMt(fun b len a Part=>Keep b len a(or_introl Part))Gt _ _))).
+intros b len U;destruct(Bounds b len(or_intror U));lia.
+intros q Iq;destruct(bool_decide(Yq q=Yq outer))eqn:E.
*apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
*exists q;split;[right;apply YsT;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+intros r0 m H0;contradiction.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yq r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
destruct(Ext hp old fresh warm Lay)as(G0&_).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya9 s hp hp q r(proj1(proj1 G0 q Iq'))(proj1 Tr)Eq)as ->.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Group:Ydd s hp base(r::active)).
{ apply(YxQ s hp base(items++active));[|exact G0].
intros q[<-|I0];[exact Iq'|apply List.in_or_app;right;exact I0]. }
pose proof(YeJ7 s hp kb r Al Tr Earlier)as Q.
assert(Jbase:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
destruct(YgHX s t hp log r kb ret base active M H Fit J Cap Tr Q Pair K Group(fun q Im=>Ne r q Iq Im) (fun b len B=>Bounds b len(or_introl B))Jbase Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
refine(proj1(proj2(Ygmj s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop[]active X Lay BLog After Pt _ RMt Keep _ _ _))).
+intros b len U;destruct(Bounds b len(or_intror U));lia.
+split;[|intros m q Im Iq0;exact(proj2 Gr m q Im Iq0)].
intros m Im;exact(conj(proj1(proj1 Gt m(or_intror Im)))(proj2(proj1 Gr m Im))).
+intros m Im;exists m;auto.
+intros r0 m H0;contradiction.
Qed.
End QbhW.
Module QbhX.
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
Import lemmas.
Import alignment.
Import asm.
Import QeF QbNG QbNN QzT QbcE Qui QbNK QcX Qas QZ QT QU QqS QQ QJ Qab QnN QaK QN Qau QaT Qae QcN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Ygmm {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first name key:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfr s tx 8 20 key ->Ya s(strlit name)key ->evaluate(Yec 8 name,s)=(None,t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
destruct Ready as(h&r&Ptr&Slot&Row&_&Query).
set(tab:=Yq r)in*.
destruct(Yl4 s t 8 name tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 8=Word tab)by(change(Yl(Yj en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj eq_refl(conj(YiL s en h r Entry Row)(or_intror Query))). }
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(Yfvj head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key(n2w 1)ret Me Pre(or_intror(ex_intro _(Build_record_table 8 20 24 32)(conj(or_introl eq_refl)(conj(or_introl eq_refl)SlotE))))TargetE T Key V Body).
Qed.
Theorem Ygmn {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key result:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&Bs&_).
destruct Ready as(h&r&Ptr&Slot&Row&_&Query).
set(tab:=Yq r)in*.
destruct(YpV s t bs tab result(proj1 M)Bs Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj eq_refl(conj(YiL s en h r Entry Row)(or_intror Query))). }
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(Yfvj head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key(n2w 1)ret Me Pre(or_introl SlotE)TargetE T Key V Body).
Qed.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variables buf cell dir msg fence first:word 64.
Variable floor:N.
Variables packet stop:word 64.
Variable head:state 64 F.
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Move:=Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let RM:=fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first.
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->G en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->G t.
Lemma Ygmo(s t:state 64 F)key ret:reached root start(Yh guestFn_get_account_optional)s ->G s ->Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit State Tx Block Addr Run.
assert(Ready:forall x,G x ->RM x).
{ intros x H;exact(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x H). }
refine(proj2(YgYg bs pl rows n bo arr tx log builder msg fence first root start Map G _ _ _ _ s t key ret Visit(Ready s State)Tx Block Addr Run State)).
- intros x y _;exact(Move x y).
- intros x y k _ _ M Q K Ev H.
exact(Ygmm head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first "addr" k M H Q K Ev).
- intros x y k v _ _ M Q K Ev H.
exact(Ygmn head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first k v M H Q K Ev).
- intros x y v Hit _ Ev H;pose proof(Witness x y v Hit H Ev)as Post;exact(conj(Ready y Post)Post).
Qed.
End Account.
End QbhX.
Module QbhY.
Import QcY Qd1.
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
Import QgL QbhW QbNN QzT QbUR Qb3 QbhX Q0n QbcO Qui QbUG QFj QbTz QcX Qas QT QU Qan Qvx QaE Qno QSQ QQ QbM Qac Qai QJ Qeh QgT Qab QnN QY QaK QN QG QGL Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Ygmp input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kbuf address lo items key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t/\R t.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
split.
2:{ exact(YgYs input ctxt s0 k s t ret lower bs pl rows n bo arr tx prior log kbuf address(BuilderKeyBuffer buf)msg fence first lo items D Root U P Run Time ltac:(lia)B L key Phase Block Addr Rows). }
refine(Ygmo bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head(Yh guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)Tables Phase Block Addr Run).
intros x y rv AtW Gx Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' &nib&BG&Nib&_).
pose proof(Yka input ctxt s0 k sys after_block_read x D Sys(QY.reached_trans _ _ _ _ _ _ Path AtW))as Eq.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(YgI4 input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv D Map Hit U P Gx PL B ltac:(lia)O BA Low Sponge Nib(Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib))Read ltac:(lia)).
Qed.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem Ygmq input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ycj s bs tx msg fence first target ->Yb2 s bs tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YF7 s ->YF7 en) /\Ycb s en bs tx msg fence first/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YG3 en tx prior log kb address lo items hp outer registry count/\ evaluate(Yru,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHL s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(YcX x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya4 s account bs tx msg fence first Entry)as Pre.
destruct(YlY account bs tx msg fence first target(Yci s account bs tx msg fence first target Pre Created) (Yd1 s account bs tx Entry Ix))as(Phase&Block).
destruct(Ygmp input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead Phase Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Ycb s after bs tx msg fence first).
{ apply(Yfc s account after bs tx msg fence first(Ya4 s account bs tx msg fence first Entry)).
exact(YgYn input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase Block Arg(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgHm head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(Yfc s after x bs tx msg fence first Save(Ya4 after x bs tx msg fence first E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem Ygmr input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yb2 y bs tx ->Ycj y bs tx msg fence first target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n tx+72<=w2n address ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->Yam z bs pl rows n bo arr tx log builder msg fence first ->Ycb y z bs tx msg fence first.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Older Body Bound Post.
destruct(Ygmq input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
apply(Yfc y en z bs tx msg fence first Save).
refine(Yfc en fin z bs tx msg fence first _(Ya4 fin z bs tx msg fence first Frame)).
intros X RX.
exact(Ygml en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X RX(Ycs z fin bs pl rows n bo arr tx log builder msg fence first(eq_sym Frame)Post)Me We Selected Before ltac:(lia)After Older A K T(Yci y en bs tx msg fence first target Save Position)Update).
Qed.
End QbhY.
Module QbhZ.
Import QcY Qd1 Qau Qb9e.
Import SourceSemantics.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QEg Qjo QbZl QbNN QbTD QzT QbhI QbhS QbhT QbhO QbhJ Qui QbUe QFj QbNw QbUf Qh1 QajF Qas QZ QT QU Qan Qvx Qao Qg2 QaE Qno QdH QQ Qa9 Qac Qai Q6U Qgv Qaq QJ QbX Qeh Qab QnN QY QaK QN SiteTracker QG Qay QbO9 Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Lemma Ygms {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yhe s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YcO t bs.
Proof.
intros RM(h&r&H&Slot&Row&Size& [(High&Fit)|Low])M Addr Run.
- assert(Index:YcO s bs)by(exists h,r;auto).
rewrite Size in Fit.
exact(proj2(Yda1 s t bs pl rows n bo arr tx log builder msg fence first key ret RM Index High Fit M Addr Run)).
- destruct(Yg7d s t bs pl rows n bo arr tx log builder msg fence first key ret M RM(ex_intro _ h(ex_intro _ r(conj H(conj Slot(conj Row(conj Size Low))))))Addr Run)as(_&hp&item&P&S&R&W&_).
exists hp,item;auto.
Qed.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem Ygmt input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhe c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->G c ->R c ->Yb2 c bs tx ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yb2 t bs tx.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 KeyOrd);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yd1 c t bs tx Frame Idx).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(YgmJ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Yd1 done_ t bs tx Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:Yb2 marked bs tx).
{ split.
- exact(Ydbf mark marked bs pl rows n bo arr tx log builder msg fence first value Tk(proj1(Yd1 c mark bs tx Entry Idx))Mk Write).
- exact(Ygms mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk(Yio c mark bs addr Entry Key)Mk K Write). }
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yio c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock done_)by lia.
refine(YgIS input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End(Yd1 marked before bs tx Next Ik)).
apply(YDQ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfww before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
Theorem Ygmu input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yav(YKr pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(Yb2 x bs tx ->Yb2 t bs tx).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Ygmg head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YN1 x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(YgmW input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
- intros Ix.
exact(Ygmt input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) (Yd1 x c bs tx eq_refl Ix)Run Time).
Qed.
End QbhZ.
