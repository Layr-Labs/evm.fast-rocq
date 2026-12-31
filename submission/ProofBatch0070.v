From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0006 ProofBatch0002 ProofBatch0011 ProofBatch0046 ProofBatch0047 ProofBatch0010 ProofBatch0005 ProofBatch0001 ProofBatch0060 ProofBatch0021 ProofBatch0067 ProofBatch0028 ProofBatch0059 ProofBatch0039 ProofBatch0007 ProofBatch0040 ProofBatch0012 ProofBatch0013 ProofBatch0023 ProofBatch0069 ProofBatch0068 ProofBatch0024 ProofBatch0051 ProofBatch0054 ProofBatch0044 ProofBatch0045 ProofBatch0055 ProofBatch0038 ProofBatch0034 ProofBatch0025 ProofBatch0052 ProofBatch0041 ProofBatch0053 ProofBatch0049 ProofBatch0009 ProofBatch0057 ProofBatch0035 ProofBatch0036 ProofBatch0018 ProofBatch0056 ProofBatch0029 ProofBatch0032 ProofBatch0037 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0065 ProofBatch0063 ProofBatch0058 ProofBatch0061 ProofBatch0026 ProofBatch0062 ProofBatch0004.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
Module Qav5.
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
Import QN QT QU Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import QY.
Local Opaque guestAst.
Import Qat Qarr QBR QdB QatS Qac Qcw Qav0 Qav1 Qav2 Qiy Qav4 Qaf QbV Qat2 Qauq.
Theorem YeCn {F}(start before s t:state 64 F)cmd hp tab segments records zones rv:List.In cmd Y20 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba before ->reached Yba before cmd s ->YcW s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall key,Ya s(strlit "addr")key ->(forall a,YcM key 20 a ->exists b len,segments b len/\YC b len a) /\w2n key+20<=dimword 64) ->evaluate(cmd,s)=(Some(panSem.Return rv),t) ->exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy/\Yp1 hp segments records zones more rs zs/\YcW t stop tab more rs zs.
Proof.
intros Choices M Base Start At Dir Al High Query Run.
pose proof(YJ _ _(proj1 M)_ _ Start)as C;pose proof(reached_trans _ _ _ _ _ _ Start At)as Enter.
destruct Choices as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeCj before s C At)as(key&idx&K&I&V);destruct(Query key K)as(Q&Fit).
exact(YeCd BalanceRow BalanceList start s t hp tab segments records zones key idx rv(or_introl(conj eq_refl eq_refl))M Base Enter Dir Al High K Q Fit I V Run).
- destruct(YeCk before s C At)as(key&idx&v&K&I&V);destruct(Query key K)as(Q&Fit).
exact(YeCe start s t hp tab segments records zones key idx v rv M Base Enter Dir Al High K Q Fit I V Run).
- destruct(YeCl before s C At)as(key&idx&K&I&V);destruct(Query key K)as(Q&Fit).
exact(YeCd CodeRow CodeList start s t hp tab segments records zones key idx rv(or_intror(conj eq_refl eq_refl))M Base Enter Dir Al High K Q Fit I V Run).
- destruct(YeCm before s C At)as(key&idx&K&I).
destruct(YeCN before s C At)as(off&width&Shape&O&W).
exists hp,segments,records,zones;split;[lia|split;[apply Y5s|]].
destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply(YeCc s t hp tab segments records zones BalanceList key idx rv)|apply(YeCc s t hp tab segments records zones NonceList key idx rv)|apply(YeCc s t hp tab segments records zones CodeList key idx rv)];try assumption;exact(path_mapped _ _ _ _ M Enter).
Qed.
End Qav5.
Module QZb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau QbO Qa8 Qat Qae Qa0 Qdi QaT Qbl Qcq QQ QG QJ Qaf QY Qab Qac QU Qad QT QN Qag QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qaru QOZ Qeg Qat2 QaP QbI Qfe Qag Qeb Qg0 Qaq Qcj Qcv Qch QG Qan Qfj Qcz Qu6 Qyo Qav Qa7 QasS QatE QbV QGx QauQ QcA Qb2 QVf Qas Qauu QjQ Qauw QeN Qav5 Qauc Qf5 Qiy QdB Qav4 Qaui Qauo Qaut Q47 Qatd Qate QLi QUf.
Theorem YeCo {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->Y4h pins ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Ya3 u bs pl rows n bo arr tx log builder ->Yrr u bs pl rows n bo arr tx log builder buf segments records zones ->Ywf u tx pins ->YcW u hp directory segments records zones ->Ymr u hp bs pl rows n bo arr tx log builder segments records zones ->YcL segments records zones bs 80 ->YcL segments records zones tx 72 ->YcL segments records zones cell 8 -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxm u bs pl rows n bo arr tx log builder key 20) ->exists stop more rs zs,w2n hp<=w2n stop/\Yp1 hp segments records zones more rs zs/\ YcW z stop directory more rs zs/\Ymr z stop bs pl rows n bo arr tx log builder more rs zs/\ Ya3 z bs pl rows n bo arr tx log builder/\ Yrr z bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFD tx cell pins a ->memory z a=memory u a) /\YL9 u z bs pl rows n bo arr tx log builder.
Proof.
intros builder M Base Root Floor Before Off Names Look Bsite At Run Group Index Pin Dir Snapshot BlockOwned TxOwned CellOwned Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YJ _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye5Q)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QGx.YPg)by(cbn[QGx.YPg map List.In]in*;tauto).
pose proof(Ye7F f vs cmd ls rt Full Vec Look)as Vbody.
assert(Safe:check_marks[]cmd=true/\Yg5 cmd=true/\excludes_site YmH YmR cmd=true/\ keeps_key(strlit "bs")Ydx cmd=true/\keeps_key(strlit "ts")YBj cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change) |lookup_merge_table_body Look(Yh guestFn_add_nonce_change) |lookup_merge_table_body Look(Yh guestFn_add_code_change) |lookup_merge_table_body Look(Yh guestFn_add_storage_write) |lookup_merge_table_body Look(Yh guestFn_bal_remove_change) |lookup_merge_table_body Look(Yh guestFn_remove_storage_write)];repeat split;reflexivity. }
destruct Safe as(Marks&Pure&NoInit&Block&Tx).
pose proof Group as(front&old&fresh&H&A&Hi&BL&TL&_&_&B&T&_&Gr&_).
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as<-;pose proof(proj1 Dir)as H.
destruct(Yh2 cmd u z(w2n hp)rv C Marks Pure NoInit(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Grow).
assert(Range:YgH u).
{ exists hp;split;[exact H|unfold Yus;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi A)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(cmd,u) (reached_trans _ _ _ _ _ _ ToB At)Pure _ _ Run Logic.I(N.le_0_l _)Range)as(h&P&_&_&Align).
rewrite Ptr in P;injection P as<-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
set(frame:=Y8Y(YeCT bs tx cell pins(old++fresh)r)(memory u)).
assert(SafeWord:owned_below frame hp).
{ intros a[Inside|[Pinned|(q&len&Seg&Cell)]].
- destruct Inside as[[_ Bound]|[[_ Bound]|(peer&base&len&R&Seg&_&Bound)]];try lia.
pose proof(Ydo u hp peer base len(proj1(proj1 Gr peer R))Seg);lia.
- apply(proj2(Ye4Z u bs pl rows n bo arr tx log builder hp cell pins Group H ltac:(change(w2n YG)with 2701132496 in Floor;lia)Before ltac:(lia)Off(fun off tab I=>proj2(proj1(Pin off tab I)))a Pinned)).
- pose proof(Ydo u hp r q len Ready Seg);unfold YC in Cell;lia. }
assert(Keep:forall a,cells frame a ->memory z a=memory u a).
{ assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeCj en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeCk en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeCl en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeCm en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
assert(Bound:96<=w2n hp<=w2n Yy)by(change(w2n YG)with 2701132496 in Floor;lia).
pose proof(YeCY u hp directory segments records zones bs pl rows n bo arr tx log builder cell pins old fresh r key Dir Snapshot BlockOwned TxOwned CellOwned SeparatedRanges A Bound TL Off Pin K Fit Words B T Gr)as EntryDir.
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Ye8c x frame)by(intros x Here;exact(YeC8 cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeC1 false)x ->Ye8a x frame)by(intros x Here;apply Ye8d;exact(YeC8 cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeCG start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run).
intros x Here;exact(YeCS cmd start en u x frame Vbody(proj1 M)Root(reached_trans _ _ _ _ _ _ Bsite At)Removal Here). }
assert(Words:forall a,active_record_cells bs tx(old++fresh)a ->memory z a=memory u a)by(intros;apply Keep;left;assumption).
destruct(YeCn start en u z cmd hp directory segments records zones rv Vbody M Base Root(reached_trans _ _ _ _ _ _ Bsite At)Dir A Hi ltac:(intros key K;destruct(Operand key K)as(Fit&Q);split;[exact(YeA1 u hp bs pl rows n bo arr tx log builder segments records zones key 20 Snapshot Q)|exact Fit])Run)as(top&more&rs&zs&Large&Progress&Final).
pose proof(proj1 Final)as PFinal;unfold Yn in Ptr,PFinal;rewrite Ptr in PFinal;injection PFinal as<-.
assert(Kept:Ymr z stop bs pl rows n bo arr tx log builder more rs zs/\YL9 u z bs pl rows n bo arr tx log builder).
{ refine(YeBd u z hp stop bs pl rows n bo arr tx log builder segments records zones more rs zs Snapshot Progress(proj1 Grow)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _).
- split;[exact Dom|intros a Own;apply Words;left;exact Own].
- split;[exact Dom|intros a Own;apply Words;right;left;exact Own].
- intros xs ys X Y All peer base len a Inside Seg Own.
destruct(YqU u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-).
apply Words;right;right;exists peer,base,len;auto. }
exists stop,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Progress|split;[exact Final|split;[exact(proj1 Kept)|]]]].
split.
- refine(Ye4G u z bs pl rows n bo arr tx log builder hp stop Group H Ptr Align Grow _ _ Dom Byte _).
+exact(Yap _ _(proj1 block_pointer_after_init)(cmd,u)C Block _ _ Run).
+exact(Yap _ _(proj1 message_transaction_pointer)(cmd,u)C Tx _ _ Run).
+intros xs ys X Y All;destruct(YqU u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-);exact Words.
- split;[|split;[intros a Own;apply Keep;right;left;exact Own|exact(proj2 Kept)]].
intros h xs ys Ph B' T' Gr';unfold Yn in Ph;rewrite Ptr in Ph;injection Ph as<-.
destruct(YeBI u z bs tx hp stop _ old fresh xs ys ltac:(lia)TL(proj1 Grow)B T Gr Dom Byte Words B' T' Gr')as(<- & <-).
exists r;split.
+assert(Key:keeps_key(Yag false)YeCV cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];reflexivity. }
rewrite(Yap _ _ vector_index_closed(cmd,u)C Key _ _ Run);exact Name.
+split;[exact Width|split;[exact Order|split;[|split;[exact Apart|split;[exact Scratch|]]]]].
*destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf8 u z hp stop _ _ _(table_lanes r)_ Content(proj1 Grow)W eq_refl Dom Byte _).
intros base len a Seg Cell;apply Keep;right;right;exists base,len;auto.
*exact(YeBc u hp r segments records zones more rs zs Ready SeparatedRanges Progress).
Qed.
Theorem YeCp {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->map fst pins=[24;32;48] ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Ya3 u bs pl rows n bo arr tx log builder ->Yrr u bs pl rows n bo arr tx log builder buf segments records zones ->Ywf u tx pins ->YcW u hp directory segments records zones ->Ymr u hp bs pl rows n bo arr tx log builder segments records zones ->YcL segments records zones bs 80 ->YcL segments records zones tx 72 ->YcL segments records zones cell 8 -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxm u bs pl rows n bo arr tx log builder key 20) ->exists stop more rs zs,w2n hp<=w2n stop/\Yp1 hp segments records zones more rs zs/\ YcW z stop directory more rs zs/\Ymr z stop bs pl rows n bo arr tx log builder more rs zs/\ Ya3 z bs pl rows n bo arr tx log builder/\ Yrr z bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFD tx cell pins a ->memory z a=memory u a) /\YL9 u z bs pl rows n bo arr tx log builder.
Proof.
intros builder M B Root Low Before Off.
exact(YeCo start en b u z bs pl rows n bo arr tx log buf cell pins hp directory segments records zones f vs cmd ls rt rv M B Root Low Before(Ye4Y pins Off)).
Qed.
End QZb.
Module Qav6.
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
Import QN QT QU Qa1 QaD Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcG QfR Qab QaP QQ Qbe Qfn QJ Qaf Q8G QeD Qeg QasO QasP QKV QwA QaM.
Section BuilderIndex.
Context {F:Type}(storage:bool)(start:state 64 F)(buf:word 64)(P:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body storage).
Definition YeCq p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->P(Yj s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->P(Yj t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YBH p ->reached index_body start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yj s) ->locals t=locals s/\P(Yj t).
Hypothesis Miss:YeCq(YqP storage).
Lemma YeCr p q:YBH p ->falls_through p=true ->YeCq q ->YeCq(Seq p q).
Proof.
intros Piece Fall Next s t rv At K Live Run;destruct(YaE _ _ _ _ _ Fall Run)as(mid&Put&Tail).
destruct(Key p s mid Piece(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K Put Live)as(L&G).
apply(Next mid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold Ya;rewrite L;exact K|exact G|exact Tail].
Qed.
Lemma YeCs retshape args g e:YeCq(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(YqP storage))).
Proof.
intros s t rv At K Live Run;destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(YJ _ _(proj1 M)_ _ At)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(Ywu _ mid val(YJ _ _(proj1 M)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yj pre=Yj s)by(exact Frame);rewrite Exit.
destruct(Ye5H _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit&Body)].
- now rewrite H,Fr.
- apply(Miss pre last rv Visit);[unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.
Theorem YeCt {F}storage(start:state 64 F)(buf:word 64)(P:state 64 F->Prop):mapped start -> (forall p s t,YBH p ->reached(builder_index_body storage)start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yj s) ->locals t=locals s/\P(Yj t)) ->YeCq storage start buf P(YqP storage) ->forall t rv,FLOOKUP(globals start)Ybv=Some(ValWord buf) ->P(Yj start) ->evaluate(builder_index_body storage,start)=(Some(panSem.Return rv),t) ->P(Yj t).
Proof.
intros M Key Miss t rv B Live Run.
assert(At:reached(builder_index_body storage)start(builder_index_body storage)start)by(apply reached_root).
destruct storage;cbn[builder_index_body]in At,Run.
all:destruct(YC8 _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
all:rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
all:change(FLOOKUP(globals start)Ybv=Some x)in Read;rewrite B in Read;injection Read as<-.
all:rewrite Final;change(P(Yj last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>lazymatch type of Miss with YeCq ?mode _ _ _ _=>assert(Prefix:YeCq mode start buf P q); [|exact(Prefix en last rv Visit(YaT _ _ _)Live Tail)]end end.
all:repeat first[solve[eapply YeCs;[exact M|exact Miss]]|eapply YeCr;[exact Key|unfold YBH;auto 6|reflexivity|]].
Qed.
Theorem YeCu {F}(start:state 64 F)(buf:word 64)(P:state 64 F->Prop):mapped start -> (forall p s t,YBH p ->reached(builder_index_body false)start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yj s) ->locals t=locals s/\P(Yj t)) ->YeCq false start buf P(YqP false) ->forall t rv,FLOOKUP(globals start)Ybv=Some(ValWord buf) ->P(Yj start) ->evaluate(builder_index_body false,start)=(Some(panSem.Return rv),t) ->P(Yj t).
Proof. exact(YeCt false start buf P). Qed.
End Qav6.
Module Qav7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDs Qau Qa8 Qat Qae QcP QbG Qa0 Qdi QaT Qbl Qcq QQ QJ Qab QU QT QpS QR1 QVf.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qaru Q8G ProtectedGlobal QatA QOZ QaP.
Lemma YeCv {F}(s t:state 64 F)p buf bs pl rows n bo arr tx log builder cell pins:YBH p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->Ycxp builder buf ->w2n buf+64<=w2n tx ->w2n cell+8<=w2n bs ->Y4h pins ->Ya3 s bs pl rows n bo arr tx log builder ->Ywf s tx pins ->evaluate(p,s)=(None,t) ->locals t=locals s/\Ya3 t bs pl rows n bo arr tx log builder/\ (forall a,YFD tx cell pins a ->memory t a=memory s a).
Proof.
intros Piece M K Low Lo Hi Prior Off G Pins Run.
pose proof G as(hp&xs&ys&H&A&Max&BL&TL&_).
destruct(YMq s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(Loc&Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(YuO k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base0&size0&Cover&Bl&Bh).
assert(Region:YdF(YbC bs pl rows n log bo arr builder tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact Loc|split].
- refine(Ye4G s t bs pl rows n bo arr tx log builder hp hp G H _ A ltac:(lia) (Same _) (Same _)Dom Byte _).
+unfold Yn;rewrite Same;exact H.
+intros old fresh B T Gr a[Bound|[Bound|(r&base&len&R&Seg&Cell)]];apply Around.
*unfold YC in Bound;lia.
*unfold YC in Bound;lia.
*destruct(proj1 Gr r R)as(_&Apart);pose proof(Apart _ _ _ _ Region Seg)as Away.
unfold YU in Away;unfold YC in Cell;lia.
- assert(Scratch:exists b len,YdF(YbC bs pl rows n log bo arr builder tx)tx b len/\w2n b<=w2n buf/\w2n buf+64<=w2n b+len)by(exists base0,size0;split;[exact Region|lia]).
intros a Owned;apply Around;exact(proj2(Ye7Z s bs pl rows n bo arr tx log builder buf hp cell pins G H Scratch Hi ltac:(lia)Off(fun off tab I=>proj2(proj1(Pins off tab I)))a Owned)).
Qed.
End Qav7.
Module Qav8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl QJ Qab QU QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QX2 Qj9 QcX.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QXj QYi QX3 QKV QcX Qav6 Qav7 QatJ QatG Qau Qas.
Import alignment.
Import Parameters.
Definition YeCw {F}(en:state 64 F)bs pl rows n bo arr tx log builder:= (forall u,reached index_body en(YqP false)u ->exists item finish aw i addr value,Ya u(strlit "addr")addr/\YeAW item u bs pl rows n bo arr tx log builder aw/\ Ya item(strlit "t")aw/\Ya item(strlit "ordinal")i/\ evaluate(Yh guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish)).
End Qav8.
Module Qav9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDs Qau Qa8 Qat Qae Qaa QcP QbG Qa0 Qdi QaT Qbl QQ QJ Qab QU QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qaru Q8G ProtectedGlobal QOZ QaP.
Import Qauc QauE QtZ Qf5 QdB QqE QUf.
Lemma YeCx {F}(s t:state 64 F)p hp directory segments records zones buf bs pl rows n bo arr tx log:let builder:=BuilderKeyBuffer buf in YBH p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->YcW s hp directory segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->YxO segments buf 64 ->Ye9p records zones buf 64 ->evaluate(p,s)=(None,t) ->YcW t hp directory segments records zones/\ Ymr t hp bs pl rows n bo arr tx log builder segments records zones/\YL9 s t bs pl rows n bo arr tx log builder.
Proof.
intros builder Piece M Key Low High TxFit Dir Snap Covered(RecordsAway&ListsAway)Run.
destruct(YMq s t buf p Piece(proj1 M)Key ltac:(pose proof(w2n_lt hp);lia)Run)as(Loc&Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(YuO k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Ptr:Yn t hp)by(unfold Yn;rewrite Same;exact(proj1 Dir)).
destruct(Ye9a s t hp hp directory segments segments records zones(fun b len=>b=buf/\len=64)Dir M Dom Byte Ptr(N.le_refl _) (or_introl eq_refl) (Same _)ltac:(intros a Bound Out;apply Around;exact(Out buf 64(conj eq_refl eq_refl)))ltac:(intros b len(-> & ->);exact Covered)ltac:(intros ad b len R(-> & ->);exact(RecordsAway ad R))ltac:(intros ad k b len z cap A Z(-> & ->);exact(ListsAway ad k b len A Z)))as(Final&Grow).
split;[exact Final|].
refine(YeBd s t hp hp bs pl rows n bo arr tx log builder segments records zones segments records zones Snap Grow(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _).
- split;[exact Dom|intros a Bound;unfold YC in Bound;apply Around;lia].
- split;[exact Dom|intros a Bound;unfold YC in Bound;apply Around;lia].
- intros old fresh B Y Gr r b len a In Seg Bound.
assert(Reservation:YdF(YbC bs pl rows n log bo arr builder tx)tx buf 64).
{ left;unfold YbC,builder;cbn[builder_base YqX].
right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(proj2(proj1 Gr r In)buf 64 b len Reservation Seg)as Away.
unfold YU in Away;unfold YC in Bound;apply Around;lia.
Qed.
End Qav9.
Module QavA.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat Qae QcP QbG Qa0 Qbh Qdi QbC QaT Qbl Qcq QZ QQ QJ Qab QU QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qcw QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QqS QOZ QcA QauW Qf5 QdB Qiy QlT QjQ QWZ Qaue QUf.
Theorem YeCy {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder addr ret keybuf:mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->YcW s hp directory segments records zones ->Yrr s bs pl rows n bo arr tx log builder keybuf segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxm s bs pl rows n bo arr tx log builder addr 20 ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\ YcW t top directory more records zones/\Ymr t top bs pl rows n bo arr tx log builder more records zones/\ Yrr t bs pl rows n bo arr tx log builder keybuf more records zones/\YL9 s t bs pl rows n bo arr tx log builder.
Proof.
intros M G Dir Index Snapshot Addr Fit Query Run.
pose proof G as(front&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as<-.
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old row Block Member)as(pre&item&post&Cut& (Slot&_)).
destruct(YpV s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en bs(record_offset row)=Word(Yq item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Q:Yxm en bs pl rows n bo arr tx log builder addr 20)by(change(Yxm(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
assert(De:YcW en hp directory segments records zones)by(exact(YuU s en hp directory segments records zones Entry Dir)).
assert(Snap:Ymr en hp bs pl rows n bo arr tx log builder segments records zones)by(change(Ymr(Yj en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Entry;exact Snapshot).
destruct(Snap)as(os&fs&B&Y&Group&Sep).
assert(Cover:forall h xs ys,List.Forall2(YaV en bs)(block_rows++[YaJ])xs ->List.Forall2(YaV en tx)tx_rows ys ->Yd6 en h(YdF(YbC bs pl rows n log bo arr builder tx)tx)(xs++ys) ->forall x,YcM addr(record_key_size row)x ->exists b len, (YdF(YbC bs pl rows n log bo arr builder tx)tx b len \/exists q,List.In q(xs++ys) /\Yq q<>Yq item/\YV q b len) /\YC b len x).
{ intros h xs ys B' T' Gr' x Key.
destruct(Q h xs ys B' T' Gr' x Key)as(q&b&len&InQ&Seg&Cell).
assert(Gr0:Yd6 en hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh))by(change(Yd6(Yj en)hp(YdF(YbC bs pl rows n log bo arr builder tx)tx) (old++fresh));rewrite Entry;exact Gr).
assert(B0:List.Forall2(YaV en bs)(block_rows++[YaJ])old)by(change(List.Forall2(YaV(Yj en)bs)(block_rows++[YaJ])old);rewrite Entry;exact Block).
assert(T0:List.Forall2(YaV en tx)tx_rows fresh)by(change(List.Forall2(YaV(Yj en)tx)tx_rows fresh);rewrite Entry;exact Tx).
destruct(YqU en hp h bs tx _ _ old fresh xs ys _ _ B0 T0 Gr0 B' T' Gr')as(<- & <-).
exists b,len;split;[right;exists q;split;[apply in_or_app;right;exact InQ|split;[|exact Seg]]|exact Cell].
intros Eq;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq item)Unique).
apply in_or_app;right;rewrite<-Eq;apply in_map;apply in_or_app;right;exact InQ.
}
destruct(YeBT en fin hp directory segments records zones bs pl rows n bo arr tx log builder true row(Yq item)addr(n2w 1)rv De Ge Member Se Me T K V Fit Cover ltac:(intros xs ys B' Y' Gr';destruct(YqU en hp hp bs tx _ _ os fs xs ys _ _ B Y Group B' Y' Gr')as(<- & <-);exact Sep)Body)as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact(YuU fin t top directory more records zones Exit Final)|split]]].
- change(Ymr(Yj t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
- split.
2:{ intros r Present;change(YSl(Yj t)bs pl rows n bo arr tx log builder r);rewrite Exit.
apply Retains.
- change(YSl(Yj en)bs pl rows n bo arr tx log builder r);rewrite Entry;exact Present.
- assert(InR:List.In r fresh)by(exact(Ye9r s hp bs pl rows n bo arr tx log builder old fresh r Present Block Tx Gr)).
intro E;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq item)Unique).
apply in_or_app;right;rewrite<-E;apply in_map;apply in_or_app;right;exact InR. }
refine(YeBh fin t bs pl rows n bo arr tx log builder keybuf more records zones Exit _).
refine(YeBl en fin bs pl rows n bo arr tx log builder true row(Yq item)addr(n2w 1)rv keybuf segments more records zones Ge Member Se Me T K V Fit Cover _(proj1 Progress)Body).
exact(YeBh s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index).
Qed.
End QavA.
Module Qwt.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qac Qhf Qan Qcv Qag QbY Qab Qau Qfw QbO Qa8 Qat.
Import alignment.
Import QbG Qcq Qcv Qhp QhG QcY QcX.
Import alignment.
Import Qauc Qf5 QdB Qiy QkK Qel Qas.
Example witness_accounts_key:forallb(Qag.entry_ok(strlit "bal_accounts")Yrx)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")Yrx after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QUf.
Theorem YeCz input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya3 en bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->YcW en hp directory segments records zones ->Ymr en hp bs pl rows n bo arr tx log builder segments records zones -> (forall b len,YeK en hp directory segments records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->exists top,w2n hp<=w2n top/\YcW last top directory segments records zones/\ Ymr last top bs pl rows n bo arr tx log builder segments records zones/\YL9 en last bs pl rows n bo arr tx log builder.
Proof.
intros D start At Nib Nlo U P G Floor Dir Snap Geo Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj1 Me)as C.
pose proof G as(h&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yn in Hp;rewrite(proj1 Dir)in Hp;injection Hp as<-.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkF en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
destruct(Yh2 after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)Hi)))Run)as(top&Ptr&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;split;[lia|split].
- refine(Yp7 en last hp top directory segments segments records zones Dir Me Dom Byte Ptr(proj1 Grow) (or_introl eq_refl) (Yap _ _(proj1 witness_accounts_key)(after_block_read,en)C(proj2 witness_accounts_key)_ _ Run)_).
intros b len Piece a Cell;destruct(Geo b len Piece)as(NibFit&Old).
pose proof(Yn1 en hp directory segments records zones Dir b len Piece)as(_&_&End).
unfold YC in Cell;apply Keep;lia.
- refine(YeBd en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones Snap(Y5s _ _ _ _) (proj1 Grow)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _).
+split;[exact Dom|intros a Cell;unfold YC in Cell;apply Keep;lia].
+split;[exact Dom|intros a Cell;unfold YC in Cell;apply Keep;lia].
+intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready&Apart).
destruct(Ydo en hp r b len Ready Seg)as(Lo&End).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold YbC;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold YC in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base&_);unfold sourceBase in Base;lia.
Qed.
End Qwt.
Module QFq.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qhf Qan Qcv Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import Qcq QhD Ql1 Qg0 Qaq Qcj Qeb Qcv Qhp QhG QcY QcX.
Import alignment.
Import QauP QIT Qb2.
Example witness_preserves_index:forallb(Qag.entry_ok(Yag false)Yrx)(functions guestAst)=true/\keeps_key(Yag false)Yrx after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeD0 input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya3 en bs pl rows n bo arr tx log builder ->YFf en bs pl rows n bo arr tx log builder buf ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YFf last bs pl rows n bo arr tx log builder buf.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkF en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yh2 after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgH en).
{ exists hp;split;[exact Hp|unfold Yus;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y4X en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
apply(YeBH en last bs pl rows n bo arr tx log builder hp next buf G Hp H Align Span);try assumption.
- apply Gl;unfold YxH;cbn[List.map List.In];tauto.
- apply Gl;unfold YxH;cbn[List.map List.In];tauto.
- exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
Qed.
End QFq.
Module Qwq.
Import Qas Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qah Qbl QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qhf Qan Qcv Qag QbY Qab Qbh Qau Qfw QbO Qa0 QdQ Qa8 Qat.
Import alignment.
Import QcP QbG QbC Qcq QhD Qdi Ql1 Qg0 Qaq Qcj Qeb Qcv Qhp QhG QcY QcX.
Import alignment.
Import QcA Qb2 QjQ QFq.
Lemma YeD1 {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:Ya3 en bs pl rows n bo arr tx log builder ->Yn en hp ->Yn last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false) ->Yrr en bs pl rows n bo arr tx log builder buf segments records zones ->Yrr last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old Name Index.
unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
set(owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaV last bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaV last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Full:Yd6 last next owns(old++fresh)).
{ apply(Yyc en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Ydo en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold YbC;right;right;right;right;right;auto|exact Sg]. }
unfold YU in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold Yn in P;rewrite H in P;injection P as<-.
destruct(YqU last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r&Global&Width&Order&Ready&Apart&Scratch&Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf8 en last hp next _ _ _(table_lanes r)_ Content(proj1 Span)W eq_refl Dom Byte _).
intros b len x Seg[Cell End];pose proof(Ydo en hp r b len Ready Seg).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
Theorem YeD2 input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya3 en bs pl rows n bo arr tx log builder ->Yrr en bs pl rows n bo arr tx log builder buf segments records zones ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yrr last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkF en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yh2 after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgH en).
{ exists hp;split;[exact Hp|unfold Yus;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y4X en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
apply(YeD1 en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold YxH;cbn[List.map List.In];tauto.
- apply Gl;unfold YxH;cbn[List.map List.In];tauto.
- exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
Qed.
End Qwq.
Module QavB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl Qcq QQ QG QJ Qaf QY Qab Qac QU QT Qag QpS QVf.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QVf QX2 Qj9 QcX Qai Qan QcY Qah QaV.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QavA Qwt Qeu QlT QdB Qf5 Qiy Qel QjQ Qwq QWZ QUf.
Theorem YeD3 input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib(cell:word64)pins lower rv hp directory segments records zones floor keybuf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->FLOOKUP(globals entry)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->Y4h pins ->Ya3 s bs pl rows n bo arr tx log builder ->Ywf s tx pins ->YcW s hp directory segments records zones ->Yrr s bs pl rows n bo arr tx log builder keybuf segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->Yw3 directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxm s bs pl rows n bo arr tx log builder addr 20 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\ YcW t top directory more records zones/\Ymr t top bs pl rows n bo arr tx log builder more records zones/\ Yrr t bs pl rows n bo arr tx log builder keybuf more records zones/\YL9 s t bs pl rows n bo arr tx log builder.
Proof.
intros D start Root At Nib Nlo Floor Prior Off G Pin Dir Index Snap HeapFloor DirectoryNib DirectorySponge Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ Root)as Ce;pose proof(YJ _ _ Ce _ _ At)as Cs.
destruct(Yqm block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)].
- exists hp,segments;split;[lia|split;[apply Y5s|]].
split.
+exact(YuU s t hp directory segments records zones Fr Dir).
+split.
*change(Ymr(Yj t)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Fr;exact Snap.
*split.
-- exact(YeBh s t bs pl rows n bo arr tx log builder keybuf segments records zones Fr Index).
-- exact(Ye9x s t bs pl rows n bo arr tx log builder Fr).
- assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))as Me.
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:Yxm en bs pl rows n bo arr tx log builder addr 20)by(change(Yxm(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
destruct(YeAP en fin bs pl rows n bo arr tx log builder addr cell pins val Me Ge Low Prior Off ltac:(change(Ywf(Yj en)tx pins);rewrite Eq;exact Pin)Arg Fit Q Mark)as(New&Keep).
assert(Gb:Ya3 before bs pl rows n bo arr tx log builder)by(change(Ya3(Yj before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
destruct(YeCy en fin hp directory segments records zones bs pl rows n bo arr tx log builder addr val keybuf Me Ge(YuU s en hp directory segments records zones Eq Dir) (YeBh s en bs pl rows n bo arr tx log builder keybuf segments records zones Eq Index)ltac:(change(Ymr(Yj en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Eq;exact Snap)Arg Fit Q Mark)as(mid&more&Grow&Progress&Mid&Snapshot&MidIndex&MarkWrite).
assert(MidDir:YcW before mid directory more records zones)by(exact(YuU fin before mid directory more records zones Back Mid)).
assert(MidSnap:Ymr before mid bs pl rows n bo arr tx log builder more records zones)by(change(Ymr(Yj before)mid bs pl rows n bo arr tx log builder more records zones);rewrite Back;exact Snapshot).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_&_&_&Closed&Key).
assert(Nb:FLOOKUP(globals before)YaG=Some(ValWord nib))by(rewrite(proj2(Yai _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaP _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
assert(Geo:forall b len,YeK before mid directory more records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yvv before mid directory more records zones floor(proj2(proj2(proj2(proj2(proj2 MidDir)))))HeapFloor b len Piece);lia. }
destruct(YeCz input ctxt s0 k before last lower mid directory more records zones bs pl rows n bo arr tx log builder nib rv D Full Nb ltac:(lia)U P Gb ltac:(lia)MidDir MidSnap Geo Read Time)as(top&End&Final&Tables&WitnessWrite).
exists top,more;split;[lia|split;[exact Progress|split]].
+exact(YuU last t top directory more records zones Exit Final).
+split.
*change(Ymr(Yj t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
*split.
-- refine(YeBh last t bs pl rows n bo arr tx log builder keybuf more records zones Exit _).
refine(YeD2 input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv keybuf more records zones D Full Nb ltac:(lia)U P Gb _ ltac:(lia)Read Time).
exact(YeBh fin before bs pl rows n bo arr tx log builder keybuf more records zones Back MidIndex).
-- intros r Present;apply(Ye9x last t bs pl rows n bo arr tx log builder Exit).
apply WitnessWrite,(Ye9x fin before bs pl rows n bo arr tx log builder Back),MarkWrite.
exact(Ye9x s en bs pl rows n bo arr tx log builder Eq r Present).
Qed.
End QavB.
Module QavC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qae Qa0 Qdi QaT Qbl Qcq QQ QG QJ Qaf QY Qab Qac QU QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QVf QX2 Qj9 QcX Qai Qan QcY Qah QaV.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qaw QXj QYi QX3 QeD QzR QKV QcX Qav6 Qav7 QIT QatJ QatG Qau Qas.
Import alignment.
Import Parameters.
Import Qav8 Qav9 QavB QjQ QWZ QlT QdB Qf5 Qiy QeN Qeu QUf Q8G.
Theorem YeD4 input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor(I:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start index_body s ->FLOOKUP(globals s)Ybv=Some(ValWord buf) ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->Y4h pins ->Ya3 s bs pl rows n bo arr tx log builder ->Ywf s tx pins ->Yrr s bs pl rows n bo arr tx log builder buf segments records zones ->YcW s hp directory segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->YcL segments records zones buf 64 ->Yw3 directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeCw s bs pl rows n bo arr tx log builder ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->I(Yj s) -> (forall p x y,YBH p ->mapped x ->Ya x(strlit "kb")buf ->Ya3 x bs pl rows n bo arr tx log builder ->evaluate(p,x)=(None,y) ->I(Yj x) ->I(Yj y)) -> (forall x y addr val,reached index_body s block_lookup_tail x ->Ya3 x bs pl rows n bo arr tx log builder ->Ya x(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxm x bs pl rows n bo arr tx log builder addr 20 ->evaluate(block_lookup_tail,x)=(Some(panSem.Return val),y) ->I(Yj x) ->I(Yj y)) -> (forall x y val,reached index_body s(Yh0 false)x ->Ya x(strlit "kb")buf ->Ya3 x bs pl rows n bo arr tx log builder ->YFf x bs pl rows n bo arr tx log builder buf ->evaluate(Yh0 false,x)=(Some(panSem.Return val),y) ->I(Yj x) ->I(Yj y)) ->I(Yj t) /\exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\ Ya3 t bs pl rows n bo arr tx log builder/\ Yrr t bs pl rows n bo arr tx log builder buf more records zones/\ YcW t top directory more records zones/\ Ymr t top bs pl rows n bo arr tx log builder more records zones/\ (forall a,YFD tx cell pins a ->memory t a=memory s a) /\YL9 s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut InitialI KeyI ReadI AllocI.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
set(Pred:=fun x:state 64 HostMemory.HostMemory=>I x/\exists h more,w2n hp<=w2n h/\ Yp1 hp segments records zones more records zones/\ Ya3 x bs pl rows n bo arr tx log builder/\ Yrr x bs pl rows n bo arr tx log builder buf more records zones/\ Ywf x tx pins/\YcW x h directory more records zones/\ Ymr x h bs pl rows n bo arr tx log builder more records zones/\ YcL more records zones buf 64/\ (forall a,YFD tx cell pins a ->memory x a=memory s a) /\YL9 s x bs pl rows n bo arr tx log builder).
assert(Initial:Pred(Yj s)).
{ split;[exact InitialI|exists hp,segments];split;[lia|split;[apply Y5s|]].
split;[exact G|split;[exact Index|split;[exact Pin|split;[|split;[exact Snap|split;[exact BufOwned|split;[intros;reflexivity|intros r Present;exact Present]]]]]]].
exact(YuU s(Yj s)hp directory segments records zones(FrameId s)Dir). }
assert(Result:Pred(Yj t)).
{ refine(YeCu s buf Pred Ms _ _ t rv KB Initial Run).
- intros p x y Piece At Key Do(Ix0&h&more&Larger&Grow&Gu&Ix&Pu&DirX&SnapX&Owned&Previous&Retained).
pose proof(path_mapped _ _ _ _ Ms At)as Mx.
destruct(YeCv x y p buf bs pl rows n bo arr tx log builder cell pins Piece Mx Key Low eq_refl Hi Before Off Gu Pu Do)as(Loc&G1&Keep).
pose proof(YeBi x y p buf bs pl rows n bo arr tx log more records zones Piece Mx Key Low Hi Gu Ix Do)as I1.
pose proof Gu as(front&_&_&Ptr&_&_&_&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 DirX)in Ptr;injection Ptr as<-.
destruct(YeCx x y p h directory more records zones buf bs pl rows n bo arr tx log Piece Mx Key Low Hi TxFit(YuU(Yj x)x h directory more records zones(eq_sym(FrameId x))DirX)SnapX(proj1 Owned)(proj2 Owned)Do)as(DirY&SnapY&Retains).
split;[exact Loc|split;[exact(KeyI p x y Piece Mx Key Gu Do Ix0)|exists h,more]].
split;[exact Larger|split;[exact Grow|split;[exact G1|split;[exact I1|split]]]].
+exact(Ye4V x y tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Do))Keep).
+split;[exact(YuU y(Yj y)h directory more records zones(FrameId y)DirY)|split;[exact SnapY|split;[exact Owned|]]].
split;[intros a Own;exact(eq_trans(Keep a Own)(Previous a Own))|].
intros r Present;exact(Retains r(Retained r Present)).
- intros u z v At Key(Iu0&current&parts&Earlier&SoFar&Gu&Iu&Pu&DirU&SnapU&BufU&Previous&Retained)Do.
destruct(Source u At)as(item&finish&aw&i&addr&value&Addr&Row&Tab&Ord&Item).
destruct(YeAX item finish u bs pl rows n bo arr tx log builder aw i addr value Gu Row Tab Ord Item)as(Fit&Words).
destruct(Ye5F false index_body s u z addr buf v(proj1 Ms)At Addr Key Do)as(getter&mid&pre&last&got&Get&Entry&Arg&Read&A&After&Buf&Alloc&Exit&Cl&Time).
assert(Time0:lower<=clock mid)by(pose proof(YaP _ _ _ _ Get)as E;rewrite Run,Read in E;cbn[snd]in E;lia).
destruct(YeAT input ctxt s0 k s getter mid bs pl rows n bo arr tx log builder addr nib cell pins lower got D Root Get Nib NL Floor Before Off ltac:(change(Ya3(Yj getter)bs pl rows n bo arr tx log builder);rewrite Entry;exact Gu)ltac:(change(Ywf(Yj getter)tx pins);rewrite Entry;exact Pu)Arg Fit ltac:(change(Yxm(Yj getter)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Words)U P Read Time0)as(New&Keep).
assert(Gp:Ya3 pre bs pl rows n bo arr tx log builder)by(change(Ya3(Yj pre)bs pl rows n bo arr tx log builder);rewrite After;exact New).
assert(Pp:Ywf pre tx pins).
{ change(Ywf(Yj pre)tx pins);rewrite After;change(Ywf mid tx pins).
apply(Ye4V getter mid tx cell pins);[change(Ywf(Yj getter)tx pins);rewrite Entry;exact Pu|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact Keep]. }
assert(Gg:Ya3 getter bs pl rows n bo arr tx log builder)by(change(Ya3(Yj getter)bs pl rows n bo arr tx log builder);rewrite Entry;exact Gu).
assert(Pg:Ywf getter tx pins)by(change(Ywf(Yj getter)tx pins);rewrite Entry;exact Pu).
assert(Q:Yxm getter bs pl rows n bo arr tx log builder addr 20)by(change(Yxm(Yj getter)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Words).
destruct(YeD3 input ctxt s0 k s getter mid bs pl rows n bo arr tx log builder addr nib cell pins lower got current directory parts records zones floor buf D Root Get Nib NL Floor Before Off Gg Pg(YuU(Yj u)getter current directory parts records zones ltac:(rewrite FrameId;exact Entry)DirU) (YeBh u getter bs pl rows n bo arr tx log builder buf parts records zones Entry Iu)ltac:(change(Ymr(Yj getter)current bs pl rows n bo arr tx log builder parts records zones);rewrite Entry;exact SnapU)FloorHeap NibHeap SpongeHeap Arg Fit Q U P Read Time0)as(h&more&Later&Growth&DirM&SnapM&IxM&ReadWrite).
assert(IndexAt:Yrr pre bs pl rows n bo arr tx log builder buf more records zones)by(exact(YeBh mid pre bs pl rows n bo arr tx log builder buf more records zones After IxM)).
assert(Ip:YFf pre bs pl rows n bo arr tx log builder buf)by(exact(YeBe pre bs pl rows n bo arr tx log builder buf more records zones IndexAt)).
pose proof(reached_trans _ _ _ _ _ _ Root A)as ToAlloc.
assert(LowBs:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;unfold sourceBase;lia).
assert(Site:Ye7k pre bs pl rows n bo arr tx log builder cell pins).
{ apply(Ye7n pre bs pl rows n bo arr tx log builder cell pins(YJ _ _(proj1 M)_ _ ToAlloc)ltac:(change(w2n YG)with 2701132496 in Floor;lia)Before Off Gp Pp).
apply(Ye7w pre bs pl rows n bo arr tx log builder buf(path_mapped _ _ _ _ M ToAlloc)Buf ltac:(pose proof(w2n_lt tx);lia)Gp).
exact(Ye7x pre bs pl rows n bo arr tx log builder buf Ip). }
destruct(Ye7l start pre last bs pl rows n bo arr tx log builder buf cell pins v M(Yac _ _ _ D)ToAlloc Floor Before Low eq_refl Hi Buf Off Gp Pp Site Alloc)as(End&Frame).
pose proof Gu as(front&_&_&Ph&_&_&_&TxFit&_).
unfold Yn in Ph;rewrite(proj1 DirU)in Ph;injection Ph as<-.
assert(Protected:YcL more records zones buf 64)by(exact(YZs current parts records zones more records zones buf 64 BufU ltac:(lia)Growth)).
destruct(YeBf start pre last h directory more records zones bs pl rows n bo arr tx log buf v M(Yac _ _ _ D)ToAlloc LowBs Low Hi Align Buf Gp IndexAt(YuU mid pre h directory more records zones After DirM)ltac:(change(Ymr(Yj pre)h bs pl rows n bo arr tx log builder more records zones);rewrite After;exact SnapM) (proj1 Protected)(proj2 Protected)Alloc)as(top&final&Larger&Extend&DirLast&Tables&Idx&AllocWrite).
assert(Kept:forall a,YFD tx cell pins a ->memory z a=memory u a).
{ intros a Own;change(memory(Yj z)a=memory(Yj u)a);rewrite Exit,<-Entry;change(memory last a=memory getter a).
rewrite(Frame a Own);change(memory(Yj pre)a=memory getter a);rewrite After;exact(Keep a Own). }
assert(Im:I(Yj mid)).
{ apply(ReadI getter mid addr got Get Gg Arg Fit Q Read);now rewrite Entry. }
split;[rewrite Exit;apply(AllocI pre last v A Buf Gp Ip Alloc);now rewrite After|].
exists top,final;split;[lia|split].
+exact(Ye9I hp h segments records zones more records zones final records zones ltac:(lia) (Ye9I hp current segments records zones parts records zones more records zones Earlier SoFar Growth)Extend).
+split;[change(Ya3(Yj z)bs pl rows n bo arr tx log builder);rewrite Exit;exact End|split].
*exact(YeBh last(Yj z)bs pl rows n bo arr tx log builder buf final records zones ltac:(rewrite FrameId;exact Exit)Idx).
*split;[exact(Ye4V u z tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Do))Kept)|split].
-- exact(YuU last(Yj z)top directory final records zones ltac:(rewrite FrameId;exact Exit)DirLast).
-- split.
++change(Ymr(Yj z)top bs pl rows n bo arr tx log builder final records zones);rewrite Exit;exact Tables.
++split.
**exact(YZs h more records zones final records zones buf 64 Protected ltac:(lia)Extend).
**split;[intros a Own;exact(eq_trans(Kept a Own)(Previous a Own))|].
intros r Present;apply(Ye9x last z bs pl rows n bo arr tx log builder Exit).
apply AllocWrite,(Ye9x mid pre bs pl rows n bo arr tx log builder After),ReadWrite.
exact(Ye9x u getter bs pl rows n bo arr tx log builder Entry r(Retained r Present)). }
destruct Result as(It0&top&more&Grow&Progress&Gt&It&Pt&DirT&Tables&Owned&Kept&Retains).
split;[exact It0|exists top,more];split;[exact Grow|split;[exact Progress|split;[exact Gt|split;[exact It|split;[|exact(conj Tables(conj Kept Retains))]]]]].
exact(YuU(Yj t)t top directory more records zones(eq_sym(FrameId t))DirT).
Qed.
Theorem YeD5 input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start index_body s ->FLOOKUP(globals s)Ybv=Some(ValWord buf) ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->Y4h pins ->Ya3 s bs pl rows n bo arr tx log builder ->Ywf s tx pins ->Yrr s bs pl rows n bo arr tx log builder buf segments records zones ->YcW s hp directory segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->YcL segments records zones buf 64 ->Yw3 directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeCw s bs pl rows n bo arr tx log builder ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\ Ya3 t bs pl rows n bo arr tx log builder/\ Yrr t bs pl rows n bo arr tx log builder buf more records zones/\ YcW t top directory more records zones/\ Ymr t top bs pl rows n bo arr tx log builder more records zones/\ (forall a,YFD tx cell pins a ->memory t a=memory s a) /\YL9 s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut.
exact(proj2(YeD4 input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor(fun _=>True)D Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut I ltac:(intros;exact I)ltac:(intros;exact I)ltac:(intros;exact I))).
Qed.
Theorem YeD6 input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start index_body s ->FLOOKUP(globals s)Ybv=Some(ValWord buf) ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->map fst pins=[24;32;48] ->Ya3 s bs pl rows n bo arr tx log builder ->Ywf s tx pins ->Yrr s bs pl rows n bo arr tx log builder buf segments records zones ->YcW s hp directory segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->YcL segments records zones buf 64 ->Yw3 directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeCw s bs pl rows n bo arr tx log builder ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\ Ya3 t bs pl rows n bo arr tx log builder/\ Yrr t bs pl rows n bo arr tx log builder buf more records zones/\ YcW t top directory more records zones/\ Ymr t top bs pl rows n bo arr tx log builder more records zones/\ (forall a,YFD tx cell pins a ->memory t a=memory s a) /\YL9 s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off.
exact(YeD5 input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor D Root KB Nib NL Floor Before Low Align Hi(Ye4Y pins Off)).
Qed.
End QavC.
Module QZY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl Qcq QZ QQ QG QJ Qaf QY Qab QU QT QN Qag QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QX2 Qj9 QcX Qai Qan QcY Qah QaV.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QYi QX3 QcX QXj QZL QVL QVv QV2 Qks Qjb QeD Qeg QbV Qcz QEK Qai Qag Qfy Qav8 QUq Qas.
Import alignment.
Import QavC QjQ QdB Qf5 QeN Qeu Qiy QUf.
Theorem YeD7 input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Yba en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybv=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yba,en)=(None,fin) ->lower<=clock fin ->reached Yba en Ybs b ->reached Ybs b Ycz x ->reached Ycz x index_body u -> (forall aw,Ya x(strlit "aw")aw ->Yl x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya3 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywf u(w_ts w)pins ->Yrr u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcW u hp directory segments records zones ->Ymr u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->YcL segments records zones buf 64 ->Yw3 directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\ Ya3 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ Yrr z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones/\ YcW z top directory more records zones/\ Ymr z top(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)more records zones/\ (forall a,YFD(w_ts w)cell pins a ->memory z a=memory u a) /\ YL9 u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ Cs _ _ Root)as Ce;pose proof(YJ _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybv=Some(ValWord buf)).
{ rewrite(YeAk body u _ Ce Full),<-(YeAk body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaG Ytq Yba=true)Hit));exact Nib. }
destruct(Y9m en bo arr idx w W(YMG input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(YeD6 input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val hp directory segments records zones floor D(reached_trans _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi Off G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(YeBG start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
- pose proof(YaP _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia.
Qed.
End QZY.
Module QavD.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat QcP QbG Qa0 Qbh Qdi QaT Qbl QJ Qab QU QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qcw QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qart QLi QnE Qd6 QaDv.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q6B Qab QcA.
Lemma YeD8 {F}(x item finish:state 64 F)hp row ordinal addr value:YaD x hp row ->Yau row=20 ->Yj item=Yj x ->Ya item(strlit "t")(Yq row) ->Ya item(strlit "ordinal")ordinal ->evaluate(item_body,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->w2n addr+20<=dimword 64/\forall a,YcM addr 20 a ->exists b len,YV row b len/\YC b len a.
Proof.
intros R Width Entry T I Run.
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(Yj item)=memaddrs(Yj x));now rewrite Entry).
pose proof(Ye4C x hp row R item Dom ltac:(intros b len a Seg Cell;change(memory(Yj item)a=memory(Yj x)a);now rewrite Entry))as Classified.
destruct(YblI item finish(Yq row)ordinal _ _ T I Classified Run)as[Bad|(key&v&Match&Fit&Words)];[discriminate Bad|].
injection Match as A V;subst key;rewrite Width in Fit,Words;exact(conj Fit Words).
Qed.
Lemma YeD9 {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh row key:List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) ->List.In row fresh -> (forall a,YcM key 20 a ->exists b len,YV row b len/\YC b len a) ->Yxm s bs pl rows n bo arr tx log builder key 20.
Proof.
intros B T G Member Cover h xs ys X Y All a Q.
destruct(YqU s hp h bs tx _ _ old fresh xs ys _ _ B T G X Y All)as(<- & <-).
destruct(Cover a Q)as(b&len&Seg&Cell);exists row,b,len;auto.
Qed.
End QavD.
Module QavE.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qav.
Section Gate.
Context(gate mark:prog 64->bool) (allowed:funname->bool).
Fixpoint excludes_before_gate p:=if gate p then true else negb(mark p) &&match p with|Seq x y|If _ x y=>excludes_before_gate x&&excludes_before_gate y|While _ x|Dec _ _ _ x=>excludes_before_gate x|DecCall _ _ f _ x=>allowed f&&excludes_before_gate x|Call(Some(_,Some(_,(_,x))))f _=>allowed f&&excludes_before_gate x|Call _ f _=>allowed f|_=>true end.
Lemma YeDA p:excludes_site mark allowed p=true ->excludes_before_gate p=true.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[excludes_site excludes_before_gate];destruct(gate _)eqn:G;try reflexivity;intros Check;try exact Check;repeat match goal with|H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[? ?]end;repeat(apply andb_true_iff;split);try assumption;try(now apply IH).
match goal with k:option _|- _=>destruct k as[[dst[[tag[key body]]|]]|]end;try assumption;repeat match goal with|H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[? ?]end;repeat(apply andb_true_iff;split);try assumption;apply IH;assumption.
Qed.
Hypothesis closed:forallb(YaF mark allowed)(functions guestAst)=true.
Lemma YeDB {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->gate p=false ->excludes_before_gate p=true ->excludes_before_gate q=true.
Proof.
intros C Step;destruct Step;cbn[excludes_before_gate];intros Before;rewrite Before;intros Q;try exact Q;apply andb_true_iff in Q as[_ Q];try exact Q.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply YeDA;eapply YeP;[exact closed|exact C|eassumption|].
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply YeDA;eapply YeP;[exact closed|exact C|eassumption|];apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem YeDC {F} root(start:state 64 F)q u:code start=Yi ->excludes_before_gate root=true ->reached root start q u ->mark q=true ->exists p s,gate p=true/\reached root start p s/\reached p s q u.
Proof.
intros C Root Run M;assert(Path:excludes_before_gate q=true \/exists p s,gate p=true/\reached root start p s/\reached p s q u).
{ clear M;induction Run as[|p s x y Visit IH Edge];[left;exact Root|].
destruct IH as[Old|(pc&st&G&A&B)].
- destruct(gate p)eqn:G.
+right;exists p,s;repeat split;try assumption;exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge).
+left;exact(YeDB p s x y(YJ _ _ C _ _ Visit)Edge G Old).
- right;exists pc,st;exact(conj G(conj A(reached_child _ _ _ _ _ _ B Edge))). }
destruct Path as[Check|Path];[|exact Path].
destruct(gate q)eqn:G.
- exists q,u;exact(conj G(conj Run(reached_root _ _))).
- destruct q;cbn[excludes_before_gate]in Check;rewrite G,M in Check;discriminate Check.
Qed.
End Gate.
End QavE.
Module QavF.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import Qav.
Import string.
Import Qeg QH8 QU QaX QG.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Import Qfy QaDu.
Import extra.
Import list.
Import asm.
Import QauK QanK QaDv QbL QY QavE QH8 QUq QaW Qd2 QdV QauM.
Definition YeDD(p:prog 64):=match p with|panLang.Call _ f(Var Local k::_)=>bool_decide(k=strlit "addr") &&existsb(fun g=>bool_decide(f=g))(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) |_=>false end.
Definition YeDE:=Eval vm_compute in call_closure 5000[] [strlit "htab_item"].
Definition YeDF f:=existsb(fun k=>bool_decide(k=f))YeDE.
Example account_scan_vector_gate:forallb(YaF YeDD YeDF)(functions guestAst)=true/\ excludes_before_gate YeAl YeDD YeDF Ycz=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YeDG:=Eval vm_compute in call_closure 5000[] (map strlit["idx_start_account";"u256_eq";"memeq";"get_code";"add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]).
Definition YeDH f:=existsb(fun k=>bool_decide(k=f))YeDG.
Example account_scan_vector_addr:forallb(YaF YeDD YeDH)(functions guestAst)=true/\ local_path_check(strlit "addr")YeDH YeAq=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YeDI {F}(initial x st:state 64 F)p:code initial=Yi ->reached QG.entry_call initial Ycz x ->reached Ycz x p st ->YeAl p=true ->p=YeAq.
Proof.
intros C Start Visit Mark;assert(A:invokes_name(strlit "idx_start_account")p=true).
{ destruct p;cbn[YeAl]in Mark;try discriminate Mark.
apply bool_decide_spec in Mark;subst;reflexivity. }
assert(In:List.In p(YUL(strlit "idx_start_account"))).
{ unfold YUL.
exact(Yc3(invokes_name(strlit "idx_start_account"))QG.entry_call initial st p C(reached_trans _ _ _ _ _ _ Start Visit)A). }
destruct account_index_caller_checked as(_&Only&_).
rewrite Only in In;destruct In as[<-|[]];reflexivity.
Qed.
Theorem YeDJ {F}(initial x st:state 64 F)p addr:code initial=Yi ->reached QG.entry_call initial Ycz x ->reached Ycz x p st ->YeDD p=true ->Ya st(strlit "addr")addr ->exists en finish aw i value,Ya x(strlit "aw")aw/\Ya en(strlit "t")aw/\Ya en(strlit "ordinal")i/\ evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\ Yj en=Yj x.
Proof.
intros C Start Visit Mark Key;pose proof(YJ _ _ C _ _ Start)as Cx.
destruct(YeDC YeAl YeDD YeDF(proj1 account_scan_vector_gate)Ycz x p st Cx(proj2 account_scan_vector_gate)Visit Mark)as(pc&ix&G&A&B).
pose proof(YeDI initial x ix pc C Start A G)as ->.
assert(K:Ya ix(strlit "addr")addr).
{ unfold Ya in*.
rewrite(Ybkn YeDD YeDH(strlit "addr")YeAq ix(proj1 account_scan_vector_addr)(YJ _ _ Cx _ _ A)(proj2 account_scan_vector_addr)p st B Mark)in Key;exact Key. }
destruct(YeB8 Ycz initial x ix addr iteration_index_scope C Start A K)as(x' &en&finish&aw&i&value&Back&Aw&T&I&Item&Origin&_).
pose proof(YeBE x x' Cx Back)as ->;exists en,finish,aw,i,value;auto.
Qed.
End QavF.
Module QQd.
Import Base.
Import words.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import Qav.
Import string.
Import Qeg Qaq QcC QU QaX QG.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Import Qfy QaDu.
Import extra.
Import list.
Import asm.
Import QauK QanK QaDv QbL QY QavE QaW QdV QauM QavF Qav3 Qav4.
Definition Yst:list(funname*prog 64):= [(strlit "add_balance_change",Yh guestFn_add_balance_change); (strlit "add_nonce_change",Yh guestFn_add_nonce_change); (strlit "add_code_change",Yh guestFn_add_code_change); (strlit "bal_remove_change",Yh guestFn_bal_remove_change)].
Definition YeDK f body:=YeCh f body&&excludes_site(Yip(YeCg body)(fun _=>false))(fun _=>true)Ycz&&negb(YeCg body Ycz) &&forallb YeDD(YUL f).
Example scan_vector_origins:forallb(fun item=>YeDK(fst item)(snd item))Yst=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeDL f(vs:list(panSem.v 64))body ls rt arg:List.In(f,body)Yst ->lookup_code Yi f(arg::vs)=Some(body,(ls,rt)) ->FLOOKUP ls(strlit "addr")=Some arg.
Proof.
intros Choices Look.
unfold Yst in Choices;cbn[List.In]in Choices.
destruct Choices as[E|[E|[E|[E|[]]]]];inversion E;subst f body;clear E;unfold lookup_code in Look.
all:match goal with H:context[FLOOKUP Yi ?f] |- _=>let value:=eval vm_compute in(FLOOKUP Yi f)in let Decl:=fresh in assert(Decl:FLOOKUP Yi f=value)by(vm_compute;reflexivity);rewrite Decl in Look end.
all:unfold lookup_code in Look;try(destruct(_&&_)%bool in Look;[|discriminate Look]);inversion Look;subst ls.
all:rewrite FLOOKUP_FUPDATE_LIST;destruct vs as[|a[|b[|c[|d rest]]]];reflexivity.
Qed.
Local Opaque guestAst Yi Ycz QG.entry_call.
Lemma YeDM {F}(caller:state 64 F)site f args body ls rt(vals:list(panSem.v 64))addr:YeDD site=true ->YN site f args ->List.In(f,body)Yst ->extra.OPT_MMAP(eval caller)args=Some vals ->lookup_code Yi f vals=Some(body,(ls,rt)) ->FLOOKUP ls(strlit "addr")=Some(ValWord addr) ->Ya caller(strlit "addr")addr.
Proof.
intros Sites Here Target A Look Key.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[<- <-];cbn[YeDD]in Sites;try discriminate Sites.
lazymatch type of A with|extra.OPT_MMAP _ ?es=_=>destruct es as[|first rest];[discriminate Sites|]end.
destruct first;cbn[YeDD]in Sites;try discriminate Sites.
match goal with kind:varkind|-_=>destruct kind;cbn in Sites;try discriminate Sites end.
apply andb_true_iff in Sites as[VarName _];apply bool_decide_spec in VarName;subst.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[v|]eqn:Binding in A;[|discriminate A].
destruct(extra.OPT_MMAP(eval caller)rest)as[tail|]in A;[|discriminate A];injection A as<-.
rewrite(YeDL _ _ _ _ _ _ Target Look)in Key;injection Key as ->;exact Binding.
Qed.
Theorem YeDN {F}(initial x u:state 64 F)f body addr:code initial=Yi ->reached QG.entry_call initial Ycz x ->List.In(f,body)Yst ->reached Ycz x body u ->Ya u(strlit "addr")addr ->exists en finish aw i value,Ya x(strlit "aw")aw/\Ya en(strlit "t")aw/\Ya en(strlit "ordinal")i/\ evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\ Yj en=Yj x.
Proof.
intros C Start Target At Key.
pose proof scan_vector_origins as Checked;rewrite forallb_forall in Checked;specialize(Checked(f,body)Target).
cbn[fst snd]in Checked;unfold YeDK,YeCh in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as(((Origin&Scope) &Off) &Sites).
destruct Origin as((((D&Parents) &_) &_) &Head).
apply negb_true_iff in Off.
pose proof(YJ _ _ C _ _ Start)as Cx.
destruct(Ygi(YeCg body)(fun _=>false)(fun g=>bool_decide(g=f))D Parents Ycz x u body Cx Scope Off At Head)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
rewrite(YJ _ _ Cx _ _ Visit)in Look.
assert(Mark:invokes_name f site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
assert(In:List.In site(YUL f)).
{ unfold YUL;exact(Yc3(invokes_name f)QG.entry_call initial caller site C(reached_trans _ _ _ _ _ _ Start Visit)Mark). }
rewrite forallb_forall in Sites;specialize(Sites site In).
assert(W:Ya caller(strlit "addr")addr)by(exact(YeDM caller site f args body ls rt vals addr Sites Here Target A Look Key)).
exact(YeDJ initial x caller site addr C Start Visit Sites W).
Qed.
Import QX3.
End QQd.
Module QZZ.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 QcP QbG Qa0 Qbh Qdi QbC QaT Qbl Qcq QZ QG QJ Qab QU QT QN QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QnE Qd6 QaDv.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q6B Qab QavD QQd Qfy.
Theorem YeDO {F}(initial x u:state 64 F)f body addr bs pl rows n bo arr tx log builder:code initial=Yi ->reached QG.entry_call initial Ycz x ->List.In(f,body)Yst ->reached Ycz x body u ->Ya u(strlit "addr")addr -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Ya3 x bs pl rows n bo arr tx log builder -> (forall h before after r,List.Forall2(YaV x bs)(block_rows++[YaJ])before ->List.Forall2(YaV x tx)tx_rows after ->Yd6 x h(YdF(YbC bs pl rows n log bo arr builder tx)tx)(before++after) ->List.In r after ->Yl x tx 16=Word(Yq r) ->Yau r=20 ->exists hp old fresh,List.Forall2(YaV u bs)(block_rows++[YaJ])old/\ List.Forall2(YaV u tx)tx_rows fresh/\ Yd6 u hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) /\List.In r fresh) ->w2n addr+20<=dimword 64/\Yxm u bs pl rows n bo arr tx log builder addr 20.
Proof.
intros C Start Target At Key Captured Group Retained.
destruct(YeDN initial x u f body addr C Start Target At Key)as(en&finish&aw&i&value&Aw&Table&Ordinal&Item&Origin).
destruct Group as(hp&old&fresh&Ptr&Align&High&BlockFit&TxFit&Bs&Ts&Bl&Tx&Unique&Groups&Bounds).
set(spec:=Build_record_table 16 20 24 32).
assert(Spec:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybq x tx tx_rows fresh spec Tx Spec)as(pre&r&post&Cut& ((_&Slot) &Size&_)).
change(Yl x tx 16=Word(Yq r))in Slot;change(Yau r=20)in Size.
assert(Name:aw=Yq r)by(pose proof(Captured aw Aw)as Eq;rewrite Slot in Eq;congruence).
assert(InFresh:List.In r fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(In:List.In r(old++fresh))by(apply in_or_app;right;exact InFresh).
destruct(YeD8 x en finish hp r i addr value(proj1(proj1 Groups r In))Size Origin ltac:(now rewrite<-Name)Ordinal Item)as(Fit&Words).
destruct(Retained hp old fresh r Bl Tx Groups InFresh Slot Size)as(top&os&fs&B&Y&All&Member).
split;[exact Fit|exact(YeD9 u top bs pl rows n bo arr tx log builder os fs r addr B Y All Member Words)].
Qed.
End QZZ.
Module Qe3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl QJ Qab QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QX2 Qj9 QcX.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QYi QX3 QcX QXj Qeg QEK QUq Qfy Qas QZK QCN QZh QZL.
Import alignment.
Import QZb QZY QUf QZZ QWZ Qay QlT QdB Qf5 Qiy QeN Qeu QjQ Qab.
Definition YTA segments records zones bs tx buf cell:=YcL segments records zones bs 80/\ YcL segments records zones tx 72/\ YcL segments records zones cell 8/\ YcL segments records zones buf 64/\ YcL segments records zones(YD bs)52.
Lemma YeDP hp segments records zones more rs zs bs tx buf cell:Yp1 hp segments records zones more rs zs ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n cell+8<=w2n hp ->w2n buf+64<=w2n hp ->w2n(YD bs)+52<=w2n hp ->YTA segments records zones bs tx buf cell ->YTA more rs zs bs tx buf cell.
Proof.
intros Grow Bs Tx Cell Buf Code(B&T&C&S&K).
unfold YTA in*;repeat first[solve[eapply YZs;eassumption]|apply conj].
Qed.
Definition withdrawal_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones,YcW s hp directory segments records zones/\ Ymr s hp bs pl rows n bo arr tx log builder segments records zones/\ Yrr s bs pl rows n bo arr tx log builder buf segments records zones/\ Yw3 directory records zones floor/\floor<=w2n hp/\ YTA segments records zones bs tx buf cell.
Lemma withdrawal_scan_catalog_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yj t=Yj s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
exists hp,segments,records,zones;split.
- exact(YuU s t hp directory segments records zones Frame Dir).
- split.
+change(Ymr(Yj t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+split;[|exact(conj Floor(conj Bound Regions))].
exact(YeBh s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qe3.
Module Qln.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qel QdB QCh QdN Qat Qaa QZ Qgl QBR.
Open Scope N_scope.
Lemma YeDQ {F}(s:state 64 F)hp tab segments records:Yov s hp tab 20 24 segments(fun _ p=>records p) ->exists keys nodes order pos cap,YdQ s tab keys nodes order pos 20 24 cap/\ w2n order+(cap+1)*8<=w2n hp/\2<=cap/\ Yl s tab 80=Word(n2w cap) /\Ywl segments tab 24 keys nodes order cap.
Proof.
intros[Empty|(Full&Rows)].
- destruct Empty as(ks&ns&ord&half&Layout&Head&_&Min&_&_&_&End&Sep).
exists ks,ns,ord,(n2w 0),(2*half).
split;[exact Layout|split;[exact End|split;[lia|split;[|exact Sep]]]].
exact(proj2(Head 80 _ ltac:(auto))).
- destruct Full as(ks&ns&ord&half&pos&next&Sep& ((Layout&Head) &_) &_&_&Min&_&_&_&End).
exists ks,ns,ord,pos,(2*half).
split;[exact Layout|split;[exact End|split;[lia|split;[|exact Sep]]]].
exact(proj2(Head 80 _ ltac:(auto))).
Qed.
Theorem YwP {F}(s t:state 64 F)hp top tab segments more records zones:YcW s hp tab segments records zones -> (forall b len,YeK s hp tab segments records zones b len ->forall a,YC b len a ->memory t a=memory s a) ->forall b len,YeK t top tab more records zones b len ->YeK s hp tab segments records zones b len.
Proof.
intros Dir Keep b len[Table|[Record|(ad&kind&R&Slot& ->)]];[left|right;now left|right;right].
- pose proof Dir as(_&_&_&_&Index&_).
destruct(YeDQ s hp tab segments records Index)as(ks&ns&ord&pos&cap&Layout&End&Min&Cap&Sep).
assert(HeadPiece:YeK s hp tab segments records zones tab 88).
{ left;exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep(or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->Yl t tab off=Yl s tab off).
{ intros off Off;unfold Yl;apply(Keep tab 88 HeadPiece);unfold YC.
pose proof(Yn1 s hp tab segments records zones Dir tab 88 HeadPiece)as(_&_&Fit).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct Table as(ks' &ns' &ord' &pos' &cap' &Layout' &End' &_&Cap' &_&Piece).
pose proof Layout as(_&_&_&_&_&_&_& (_&Keys) & (_&Nodes) &_& (_&Order)).
destruct Layout' as(_&_&_&_&_&_&_& (_&Keys') & (_&Nodes') &_& (_&Order')).
rewrite(Header 32)in Keys' by lia.
rewrite(Header 40)in Nodes' by lia.
rewrite(Header 48)in Order' by lia.
rewrite(Header 80)in Cap' by lia.
rewrite Keys in Keys';injection Keys' as<-.
rewrite Nodes in Nodes';injection Nodes' as<-.
rewrite Order in Order';injection Order' as<-.
rewrite Cap in Cap';injection Cap' as CapEq.
assert(CapFit:cap<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(CapFit':cap'<dimword 64)by(pose proof(w2n_lt top);lia).
rewrite !N.mod_small in CapEq by lia;subst cap'.
exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep Piece))))).
- exists ad,kind;split;[exact R|split;[|reflexivity]].
assert(Piece:YeK s hp tab segments records zones ad 40)by(right;left;auto).
unfold Yl in*;rewrite<-(Keep ad 40 Piece(ad+n2w(Yvg kind))%w).
+exact Slot.
+assert(Off:Yvg kind<=32)by(destruct kind;cbn;lia).
pose proof(Yn1 s hp tab segments records zones Dir ad 40 Piece)as(_&_&Fit).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qln.
Module Qo0.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qln Qel QdB Qau Qat Qa8 Qb2 Qcy QcA.
Open Scope N_scope.
Definition Y7p {F}(s:state 64 F)hp directory segments records zones ceiling:= (forall b len,YeK s hp directory segments records zones b len ->w2n b+len<=ceiling) /\ (forall item,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq item)) ->YaD s hp item ->forall b len,YV item b len ->w2n b+len<=ceiling).
Lemma YeDR {F}(s:state 64 F)hp directory segments records zones ceiling:YcW s hp directory segments records zones ->w2n hp<=ceiling ->Y7p s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split.
- intros b len Piece;pose proof(Yn1 s hp directory segments records zones Dir b len Piece)as(_&_&End);lia.
- intros item _(Floor&Width&Stride&Contents)b len Piece.
pose proof(YhM _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_&_&End);lia.
Qed.
Lemma YeDS {F}(s t:state 64 F)hp top directory segments more records zones ceiling index:YcW s hp directory segments records zones ->Y7p s hp directory segments records zones ceiling -> (forall b len,YeK s hp directory segments records zones b len ->forall a,YC b len a ->memory t a=memory s a) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaD s hp index ->YaD t top index ->Y7p t top directory more records zones ceiling.
Proof.
intros Dir(Directory&Index)Keep Global Same Old New;split.
- intros b len Piece;apply Directory.
exact(YwP s t hp top directory segments more records zones Dir Keep b len Piece).
- intros item Name Ready b len Piece.
assert(At:Yq item=Yq index).
{ rewrite Same,Global in Name;now injection Name. }
pose proof(Ya9 t top top item index(YaQ t top item Ready)(YaQ t top index New)At)as ->.
exact(Index index Global Old b len Piece).
Qed.
End Qo0.
Module Qvz.
Import Base Classical.
Import words.
Import panSem.
Import Qo0 Qe3 Qf5 Qeu QdB QjQ Qas Qae Qab QlT QWZ.
Open Scope N_scope.
Definition YgD {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones,YcW s hp directory segments records zones/\ Ymr s hp bs pl rows n bo arr tx log builder segments records zones/\ Yrr s bs pl rows n bo arr tx log builder buf segments records zones/\ Yw3 directory records zones floor/\floor<=w2n hp/\ YTA segments records zones bs tx buf cell/\ Y7p s hp directory segments records zones ceiling.
Lemma YTz {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&_).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma YeDT {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->w2n hp<=ceiling ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Hp End.
pose proof(proj1 Dir)as H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions(YeDR s hp directory segments records zones ceiling Dir End))))))).
Qed.
Lemma YBr {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Yj t=Yj s ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YgD t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segments,records,zones;split.
- exact(YuU s t hp directory segments records zones Same Dir).
- split.
+change(Ymr(Yj t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+split.
*exact(YeBh s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Same Ix).
*split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(Y7p(Yj t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End Qvz.
Module QBT.
Import Base Classical.
Import words.
Import panSem.
Import Qo0 Qe3 Qeu QdB Qas Qae Qab.
Open Scope N_scope.
Import finite_map.
Import Qb2 QmV Ql5 Qvz QaK Qa0 Qbh QaT Qau Qae QcP QbG Qbl QZ.
Definition YFK {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Prop:=let builder:=BuilderKeyBuffer buf in let regular:=YdF(YbC bs pl rows n log bo arr builder tx)tx in exists hp segments records zones old fresh index,Yn s hp/\YcW s hp directory segments records zones/\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\ List.Forall2(YaV s tx)tx_rows fresh/\ Ydd s hp regular(old++fresh) /\ (forall r,List.In r(old++fresh) -> (List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)) ->YaD s hp r) /\ (forall r,List.In r(old++fresh) ->YuV segments records zones r) /\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) /\ Yau index=28/\w2n arr+128<=w2n(Yq index) /\YaD s hp index/\ Yav(YOe bs tx(old++fresh))index/\Yav(fun b len=>b=buf/\len=64)index/\ YuV segments records zones index/\Yw3 directory records zones floor/\floor<=w2n hp/\ YTA segments records zones bs tx buf cell/\Y7p s hp directory segments records zones ceiling.
Theorem YeDU {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YFK s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp&segments&records&zones&Dir& (old&fresh&B&T&Group&Sep) &Ix&Floor&Bound&Regions&Reads).
pose proof Dir as(Ptr&_).
destruct(Ix hp old fresh Ptr B T Group)as(index&Name&Width&Order&Ready&Apart&Scratch&SepIndex).
exists hp,segments,records,zones,old,fresh,index.
split;[exact Ptr|split;[exact Dir|split;[exact B|split;[exact T|split;[exact(Y6H s hp _ _ Group)|]]]]].
split;[intros r In _;exact(proj1(proj1 Group r In))|].
exact(conj Sep(conj Name(conj Width(conj Order(conj Ready(conj Apart(conj Scratch(conj SepIndex(conj Floor(conj Bound(conj Regions Reads))))))))))).
Qed.
End QBT.
Module Qqv.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qit QeG Qab QJ QaK Qat Qae Qad.
Open Scope N_scope.
Import Qbi Qbh Qbl QbC Qdi Qa0 Qa8 QaQ Qcy QaT.
Lemma YhX {F}(s:state 64 F)hp top base specs xs ys:List.Forall2(YaV s base)specs xs ->List.Forall2(YaV s base)specs ys -> (forall r,List.In r xs ->Ybi s hp r) ->(forall r,List.In r ys ->Ybi s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaV s base spec ?peer|-_=>assert(E:r=peer)by(apply(Ya9 s hp top r peer(Rx r(or_introl eq_refl)) (Ry peer(or_introl eq_refl)));destruct Bound as((_&A) &_);destruct Other as((_&B) &_);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Theorem YeDV {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n msg+176<=w2n packet ->owns packet bytes ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span After Own BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r&b&n&I&Seg&Cell)]]];apply Write;unfold YC in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcI s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b n Own Seg)as Ext;unfold YU in Ext;destruct Ext;[right|left];lia. }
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
End Qqv.
Module QIo.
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
Import Qe3 Qau QbO Qbh QbG Qa0 QcP QmV Qat Qfw Qae QaK QBT QaT Qa8 QQ QT QJ QZ QaP Qb2 QkK Qel Qbi QaQ Qit QdB Qbl QbC Qdi Qo0 Qeu Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qit QQ QbG Qab QJ QaK Qat Qae.
Open Scope N_scope.
Import Qbi Qbh Qbl QbC Qdi Qa0 Qa8 QaQ Qqv Ql5 Qln.
Definition YzH {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor packet bytes:Prop:=let builder:=BuilderKeyBuffer buf in let regular:=YdF(YbC bs pl rows n log bo arr builder tx)tx in exists hp segments records zones old fresh index,Yn s hp/\YcW s hp directory segments records zones/\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\ List.Forall2(YaV s tx)tx_rows fresh/\ Ydd s hp regular(old++fresh) /\ (forall r,List.In r(old++fresh) -> (List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)) ->YaD s hp r) /\ (forall r,List.In r(old++fresh) ->YuV segments records zones r) /\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) /\ Yau index=28/\w2n arr+128<=w2n(Yq index) /\YaD s hp index/\ Yav(YOe bs tx(old++fresh))index/\Yav(fun b len=>b=buf/\len=64)index/\ YuV segments records zones index/\Yw3 directory records zones floor/\floor<=w2n hp/\ YTA segments records zones bs tx buf cell/\(forall b len,YeK s hp directory segments records zones b len ->YU b len packet bytes) /\ (forall b len,YV index b len ->YU b len packet bytes).
Theorem YeDW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:mapped s ->YzH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n msg+176<=w2n packet ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->YzH t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&DirAway&IndexAway)Ptr Stop Grow Tables Own Packet Accounts K Dom Byte Write.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
destruct Tables as(hh&os&fs&ws&Hh&Al&Max&Before&TxEnd&Fence&Msg&FF&_&_&Bo&Tx&Warm&Gr&ND&Bounds).
change(Yn s hh)in Hh;unfold Yn in Hh;rewrite Ptr in Hh;injection Hh as<-.
assert(Full:forall r,List.In r(os++fs) ->Ybi s hp r/\Yav owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(YhX s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply(proj1(Full r(in_or_app _ _ _(or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(YhX s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply(proj1(Full r(in_or_app _ _ _(or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcI s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
pose proof(proj2(Full r I)packet bytes b len Own Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,YeK s hp dir parts records zones b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(Yvv s hp dir parts records zones floor Cat Floor b len Piece).
destruct(Yn1 s hp dir parts records zones Dir b len Piece)as(_&_&End);pose proof(DirAway b len Piece)as Far;apply Write;[lia|destruct Far;[left|right];lia]. }
assert(Ix:YaD t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(IndexAway b len Seg)as Far;destruct(Ydo s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|destruct Far;[left|right];lia]. }
pose proof(Yp7 s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(Ylx s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(YwP s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.
Theorem YeDX {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:mapped s ->YzH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n msg+176<=w2n packet ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->YFK t bs pl rows n bo arr tx log buf cell dir floor(w2n top).
Proof.
intros M C H T Grow Tables Owned After Names Index Dom Byte Write.
destruct(YeDW s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes M C H T Grow Tables Owned After Names Index Dom Byte Write)as(h&parts&records&zones&old&fresh&index&Ptr&Dir&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Gap).
unfold Yn in Ptr,T;rewrite T in Ptr;injection Ptr as<-.
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(YeDR t top dir parts records zones(w2n top)Dir(N.le_refl _)).
Qed.
Lemma YeDY {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling packet bytes:YFK s bs pl rows n bo arr tx log buf cell dir floor ceiling ->ceiling<=w2n packet ->YzH s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(h&parts&records&zones&old&fresh&index&H&D&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)L.
exists h,parts,records,zones,old,fresh,index.
do 17(split;[assumption|]).
split;intros b len Piece;left;[pose proof(proj1 Reads b len Piece)|pose proof(proj2 Reads index Name Ready b len Piece)];lia.
Qed.
End QIo.
Module QavG.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QEK QhD QaE Qit Qcq QdQ QbC Qdi Qbl Qa0 Qad Qae QbG.
Open Scope N_scope.
Lemma YeDZ {F}(s t:state 64 F)pl rows n bo arr idx w builder hp next:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->Y4X s t ->memaddrs t=memaddrs s ->be t=be s ->Yyo s t hp log ->Ya3 t bs pl rows n bo arr tx log builder.
Proof.
intros bs tx log(h&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)State H Ht Al Span Gl D B W;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof State as(hp0&a&d&e&Ph&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_&Bgap&Bt&Lr&Lw&Ls&End&_&_&_&_&_&_&Sep&Rest).
assert(SepB:=Sep log YP(or_intror(conj eq_refl eq_refl))).
exists next,old,fresh;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite(Gl(strlit "bs")ltac:(cbn;auto 8));exact Bs|split;[rewrite(Gl(strlit "ts")ltac:(cbn;auto 8));exact Ts|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;[lia|destruct SepB;unfold bs in*;lia]]|exact Block].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;unfold tx,log in*;lia]|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(Ycxm s t hp next _ _ Gr(proj1 Span)D B);intros x Earlier Apart;apply(W x Earlier).
apply(Apart log YP);left;unfold YbC;right;right;right;left;right;auto.
Qed.
End QavG.
Module QavH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import Qbk.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS Qan QaNk QMA QaNl Qmu Q9U QaNn QO3 QG Qs8 QaT QaP QaZT QbO QaZU Qa8 Qau QEK QdQ Qag QhD Qit Qaak Qaal Qac Qaap QDH Qbk QSv Qaaq Qg0 Qaq Qcj Qeb.
Import SourceSemantics.
Import QtL QC3.
Definition empty_account_family(f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Example empty_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst)&&keeps_key k empty_account_family YgN)YxH=true.
Proof. vm_compute;reflexivity. Qed.
Import QavG Qcq.
Theorem YeDa {F}(start s t:state 64 F)bo arr idx w pl rows n builder:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgN s ->withdrawal_tables s bo arr idx w ->Ya3 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->evaluate(YgN,s)=(None,t) ->Ya3 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M Base Site St Group Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:YgH s).
{ exists hp;split;[exact Hp|unfold Yus;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(YgN,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Ydi s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbWF(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Pn).
unfold Yn in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YeDZ s t pl rows n bo arr idx w builder hp next Group St Hp Pt Align(conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,s)(proj1 Ms)Check _ _ Run).
- intros x Old _;apply(Ycau s t hp Ms Hp Hi Run);lia.
Qed.
End QavH.
Module QwH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qe3 Qcq Qas Qwq QkK Qel Qauc Qiy QhX QcP QbG Qau Qat Qa8 QdB Qb2 QQ QG QT QJ Qac Qae Qad QeS Qo0 Qvz.
Open Scope N_scope.
Theorem YeDb {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya3 t bs pl rows n bo arr tx log builder/\ YgD t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yn in H,OldHp;rewrite OldHp in H;injection H as<-.
pose proof Group as(h&old&fresh&Ptr&_&_&BsEnd&TxEnd&_&_&_&_&_&Gr&Range).
unfold Yn in Ptr;rewrite OldHp in Ptr;injection Ptr as<-.
assert(Region:YdF(YbC bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,YeK s hp directory parts records zones b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len Part a(Lo&End).
destruct(Yn1 s hp directory parts records zones Dir b len Part)as(Begin&_&Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;right;right;left;reflexivity).
split.
- exact(Yd3P s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+refine(Yp7 s t hp top directory parts parts records zones Dir M Dom Byte NewHp(proj1 Span)(or_introl eq_refl)_ _).
*apply Names;right;right;left;reflexivity.
*exact DirectoryKeep.
+split.
*refine(proj1(YeBd s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones Snap(Y5s _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo&End).
destruct(proj1(proj1 All r Mem))as(Base&Width&Wide&Live).
destruct(YhM _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
*split.
-- exact(YeD1 s t bs pl rows n bo arr tx log builder hp top buf parts records zones Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix hp os fs OldHp Block Tx Full)as(index&Global&_&_&Ready&_).
apply(YeDS s t hp top directory parts parts records zones ceiling index Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(YhM _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
Qed.
Theorem active_catalog_older_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya3 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(YeDT s hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog OldHp(N.le_refl _))as Before.
destruct(YeDb s t hp top bs pl rows n bo arr tx log buf cell directory floor(w2n hp)M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated&Bound).
exact(conj Updated(YTz t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.
Import QC3 Qbk Qg0 Qcj Qaq Qeb QtL QavH QGR Qab Qan Qag Qbs.
Example empty_catalog_globals:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst) &&keeps_key k empty_account_family YgN) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_empty_account_heap_frame {F}(start s t:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgN s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n hp ->evaluate(YgN,s)=(None,t) ->exists top,table_heap_frame s t hp top/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:YgH s).
{ exists hp;split;[exact Ptr|unfold Yus;change(w2n hp<=scratchStart)in Limit;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)B(Ywo start M B) (YgN,s)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&P&_&_&Align).
destruct(Ydi s t(Some(strlit "a"))(strlit "acct_empty")_ Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look.
destruct(YbWF(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Ptr|lia])Body)as(other&Q&Size&Upper).
assert(Q':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Q).
unfold Yn in Q',P;rewrite Q' in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C&Key).
exact(Yap _ _ C(YgN,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(Ycau s t hp Ms Ptr Limit Run);lia.
Qed.
Theorem YeDc {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgN s ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n YG<=w2n bs ->evaluate(YgN,s)=(None,t) ->Ya3 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&_).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia)Run)as(top& [Old New Align Span _ _ Domain Byte Keep] &Names).
exact(active_catalog_older_frame s t hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)Group Catalog Old New Align Span Domain Byte(fun a _ H=>Keep a H)Names).
Qed.
End QwH.
Module QZ3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qb2 QDW QIy QN QT QJ Qab QaH QaM Qbs QaX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example wrapper_catalog_globals:forallb(fun k=>forallb(Qag.entry_ok k YdMK)(functions guestAst)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
End QZ3.
Module QavI.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbv QCZ QxA QnS QjV Qd8 Qpk Qul QDW QZ3 Qgq QaX QaM Qgb Qak Qba Qae Qbs Qb2 QjP QaH QcG QRE QZ QTX QU Qad QN QT QJ Qaf QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YeDd {F}(s t:state 64 F)packet msg:code s=Yi ->Ya s(strlit "out")packet ->Ya s(strlit "msg")msg ->eval s YM3=Some(ValWord(n2w 0)) ->evaluate(YdR,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame post,reached YdR s Yco en/\evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Yj en=Yj s/\Ya en(strlit "msg")msg/\reached YdR s Yk0 post/\Yj post=Yj mid/\ Ya post(strlit "out")packet/\evaluate(Yk0,post)=(Some(panSem.Return(ValWord packet)),t).
Proof.
intros C Out Msg Guard E;rewrite(proj2 YrY)in E.
set(sel:=If YM3 create_branch YLb).
assert(Route:evaluate(sel,s)=evaluate(YLb,s)).
{ unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity. }
change(evaluate(Seq sel Yk0,s)=(Some(panSem.Return(ValWord packet)),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Route in E.
destruct(evaluate(YLb,s))as[[r|]post]eqn:Call.
{ injection E as -> ->;exfalso;exact(YiD YLb eq_refl _ _ _ Call). }
rename E into Results.
destruct(Yql _ _ _ _ _ Call)as(vs&p&ls&rt&value&mid&Args&Look&Exec& ->).
assert(D:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yco,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
set(post:=set_var(strlit "frame")value(set_locals(locals s)mid))in*.
destruct(YbDN post t _ Results)as(out&frame&Word&Fr).
assert(Ret:value=ValWord frame).
{ unfold post,Ya in Fr;cbn[set_var set_locals locals]in Fr;rewrite FLOOKUP_UPDATE in Fr;now injection Fr. }
subst value.
assert(Tick:clock s<>0)by exact(YA6 _ _ _ _ _ Call).
assert(Left:reached YdR s sel s)by(unfold sel;rewrite(proj2 YrY);eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Enter:reached YdR s Yco en).
{ eapply reached_child;[eapply reached_child;[exact Left|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ Yco ls rt);exists vs;auto. }
assert(At:reached YdR s Yk0 post).
{ rewrite(proj2 YrY);eapply reached_child;[apply reached_root|].
exact(seq_right_run sel Yk0 s post Route). }
assert(Bind:Ya post(strlit "out")packet).
{ unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(Message:Ya en(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Msg;rewrite Msg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as LocalShape _;unfold en;rewrite<-LocalShape;reflexivity. }
exists en,mid,frame,post;exact(conj Enter(conj Exec(conj eq_refl(conj Message(conj At(conj eq_refl(conj Bind Results))))))).
Qed.
Theorem YeDe {F}(s t:state 64 F)msg ptr packet:code s=Yi ->Ya s(strlit "msg")msg ->YpJ s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame post last stop,reached Ybe s Yco en/\evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) /\ reached Ybe s Yk0 post/\Yj post=Yj mid/\ Ya post(strlit "out")packet/\evaluate(Yk0,post)=(Some(panSem.Return(ValWord packet)),last) /\ Yj t=Yj last/\Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\ table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(Yhc _ _ _ _(proj1 YrY)_ _ _ _ _(reached_root Ybe s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y7m _ _ _ _ _ Path)as Steps;change(follows_route Ypn YhK s YdR route)in Steps.
destruct(YRW s route YdR msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQi(strlit "out")YdR ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
destruct(YeDd route last packet msg(YJ _ _ C _ _ Visit)Out Arg(Ycz1 route last msg ptr _ Arg Read Low E)E)as(en&mid&frame&post&Enter&Body&EnFrame&Message&At&Frame&Bind&Results).
destruct(Ykp _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(Yza s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yn in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(YMP s route YdR packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
pose proof(reached_trans _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:Yn en stop)by(change(Yn(Yj en)stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yj en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(YBi key(Reflected key In)s route YdR packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbJ _ _ _ _ Full).
- exact(QTX.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(Yj en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At) (conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End QavI.
Module QavJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qak Qaj Qam QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qax Qam Qak Qaj Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import QasO Qeg Qgv Qhx Qarr QaP Qhl QnS Qv9 QaI QaN Qdb Qaj.
Lemma YeDf {F} copies tail(s t:state 64 F)out a ret:Ya s(strlit "out")out ->(forall d src,List.In(d,src)copies ->a<>(out+n2w d)%w) ->evaluate(copy_fields copies tail,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\code u=code s/\Ya u(strlit "out")out/\memory u a=memory s a.
Proof.
revert s;induction copies as[|[d src]tl IH];intros s O Away Run.
- exists s;auto.
- destruct(YcV _ _ _ _ _ _ Run)as(v&Write&Next).
destruct(Yuq _ _ _ _ Write)as(x&Read);destruct(Yg4 s _ x Read)as(w& ->).
destruct(YbQ _ _ _ _ _ _(Ybg s _ out(n2w d)O)Read Write)as(_&_&Keep).
pose proof(proj1(Ybm _ _ _ _ Write))as Loc.
assert(Ov:Ya v(strlit "out")out)by(unfold Ya;rewrite Loc;exact O).
destruct(IH v Ov(fun d src I=>Away d src(or_intror I))Next)as(u&E&C&U&Mem).
exists u;split;[exact E|split;[rewrite C;exact(evaluate_code_invariant _ _ _ _ Write)|split;[exact U|rewrite Mem;exact(Keep a(Away d src(or_introl eq_refl)))]]].
Qed.
Theorem YeDg {F}(s t:state 64 F)out a ret:code s=Yi ->Ya s(strlit "out")out -> (forall i,i<96 ->a<>(out+n2w i)%w) ->evaluate(Yk0,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C O Away Run;rewrite(proj1 result_shape)in Run.
assert(Safe:forall d src,List.In(d,src)YbDI ->a<>(out+n2w d)%w).
{ intros d src I;apply Away;cbn[YbDI List.In]in I;repeat destruct I as[I|I];try contradiction;injection I as<- <-;lia. }
destruct(YeDf YbDI YbDJ s t out a ret O Safe Run)as(x&E&Cx&Out&Kept).
rewrite(proj1(proj2 result_shape))in E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&value&mid&u&_&Look&Body&Tail& ->).
assert(D:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
assert(Code:code x=Yi)by congruence.
pose proof(Yak _ _ _ _ _ _ _ _ _ Code D Look)as ->.
assert(M:memory mid=memory x).
{ exact(f_equal fst(@Ygp F(fun _=>false)ltac:(intros f H;discriminate H) (Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock x))mid _ Code Body)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Oe:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sep:forall i,List.In i[72;16;24;8;80;88] ->a<>(out+n2w i)%w).
{ intros i I;apply Away;repeat destruct I as[<-|I];try contradiction;lia. }
destruct(YbDH _ _ _(proj2(proj2 result_shape))entry u _ out _ Oe Sep(or_intror(ex_intro _ ret eq_refl))Tail)as(_&W).
change(memory u a=memory s a);rewrite W;change(memory mid a=memory s a);now rewrite M.
Qed.
End QavJ.
Module QavK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qvz Qo0 QkK Qel QdB Qb2 QUf QcA Qdl QaC Qas Qau QdQ Qa8 Qat Qae QbC QaT QJ QQ.
Open Scope N_scope.
Theorem YeDh {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns(packet protected:word64) (size bytes:N): (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yn s hp ->Yn t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Ptr Top Domain Byte DirectoryName IndexName Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct Tables as(h&os&fs&ws&Hw&_&_&BsEnd&TxEnd&LowMsg&HighMsg&FirstEnd&_&_&B&X&_&All&_).
unfold Yn in Hw;rewrite Ptr in Hw;injection Hw as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Full:Yd6 s hp owns(os++fs)).
{ apply(Ycxl s hp owns((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(YqU s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->YV r b len ->YC b len a ->memory t a=memory s a).
{ intros r b len a Mem Seg(Lo&End).
destruct(proj1 Full r Mem)as((FloorT&Width&Stride&Contents) &Apart).
pose proof(YhM _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_&_&Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:YoL s t bs 80).
{ split;[exact Domain|intros a(L&H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:YoL s t tx 72).
{ split;[exact Domain|intros a(L&H);apply Keep;[lia|left;lia]]. }
destruct(Ye9v s t hp hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)old fresh Bo Tx Group(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,YeK s hp directory parts records zones b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len D a(L&H);pose proof(proj1 Reads b len D).
apply Keep;[lia|left;lia]. }
destruct(Ix hp old fresh Ptr Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexReady:YaD t hp item).
{ pose proof Ready as(B0&W&Stride&Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(Yf8 s t hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)W eq_refl Domain Byte).
intros b len a S(L&H);pose proof(proj2 Reads item Index Ready b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(Yp7 s t hp hp directory parts parts records zones Dir M Domain Byte Top(N.le_refl _)(or_introl eq_refl)DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+intros top post fresh' H' B' T' G';unfold Yn in H';unfold Yn in Top.
rewrite Top in H';injection H' as<-.
destruct(YqU t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(YeDS s t hp hp directory parts parts records zones(w2n fence)item Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
Theorem YeDi {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yn s hp ->Yn t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Keep.
pose proof Tables as(h&old&fresh&warm&_&_&_&_&_&Low&High&_).
exact(YeDh s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns msg fence 176(w2n first-w2n fence)Cover M Tables C Ptr Top D B Names Index ltac:(apply Cover;right;auto)Low Low ltac:(lia)Keep).
Qed.
End QavK.
Module QUE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfN Qd7 ProtectedGlobal Qa2 Qhy QbK Qao Qaa Qbs Qae Qad QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YeDj {F}(s t:state 64 F)child rec ret hp keys:forallb(fun k=>call_global_check k(preserves_key k 5)Yns)keys=true -> (forall k,List.In k Yd8j ->List.In k keys) ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ykr s child ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->table_heap_frame s t hp hp/\ (forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Check Cover M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run.
destruct(Yd8l s t child rec ret keys Check M Empty Ev Cur Fr Gap Q Run)as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:forall k,List.In k Yd8j ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;exact(Keys k(Cover k I))).
split;[constructor|exact Keys].
- exact Ptr.
- unfold Yn;rewrite Names by(cbn;tauto);exact Ptr.
- exact Align.
- exact(conj(N.le_refl _)High).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- exact Dom.
- exact Byte.
- intros a Bound;apply Keep;destruct Fr as(_&Limit&_);change(w2n child+280<=2965299200)in Limit.
change(w2n Yy)with scratchStart in High;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QUE.
Module QavL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbs QDg Qdl QaC Qacc QwH Qas Qb2 Qvz QQ.
Open Scope N_scope.
Theorem YeDk {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first ceiling owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index.
split.
- exact(YIF s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(Ypg s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(YeDb s t hp top bs pl rows n bo arr tx log buf cell directory floor ceiling M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.
Theorem YeDl {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(YeDk s t hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first(w2n fence)owns).
Qed.
End QavL.
Module QKn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QfN QUE Qd7 QavL Qdl Qvz QaC Qas Qb2 Qbs Qao QbK QQ QN QT QJ ProtectedGlobal Qa2 Qhy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YrX:= [strlit "bs";strlit "ts";strlit "heap_ptr";strlit "bal_accounts";Yag false].
Example handler_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Yns)YrX=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeDm {F}(s t:state 64 F)child rec ret bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ykr s child ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Empty Ev Cur Fr Floor Gap Q Group Catalog Run.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeDj s t child rec ret hp YrX handler_catalog_keys ltac:(intros k I;cbn[Yd8j YrX List.In List.map]in*;tauto)M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run)as(Frame&Keys).
apply(YeDl s t hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover M Group Catalog Frame);apply Keys;cbn;tauto.
Qed.
End QKn.
Module QavM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavJ QnS Qaau QavK Qat Qdl QaC Qvz Qas QKn ProtectedGlobal Qa2 Qae QU Qaa QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Example result_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Yk0)YrX=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeDn {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns protected bytes: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns protected bytes ->w2n protected<=w2n packet ->w2n packet+96<=w2n protected+bytes ->mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yk0,s)=(Some(panSem.Return rv),t) ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover Owned Low End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k YrX ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbN k _(YbK k 5)Yk0(Check k K)s t _(proj1 M)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds protected bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ intros a Bound Apart;refine(YeDg s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yo in*by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(Yd3u s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover hp hp packet 96 protected bytes Tables Ptr Top Align(conj(N.le_refl _)High)_ _ Domain Byte Owned Low End _ _ _ _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+unfold YU;right;lia.
+unfold YU;right;lia.
+unfold YU;right;lia.
+intros a _;exact(Keep a).
- refine(YeDh s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet protected 96 bytes Cover M Tables Catalog Ptr Top Domain Byte _ _ Owned ltac:(lia)Low End Keep).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
Qed.
End QavM.
Module QFw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf QbY Qab Qay Qbh Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import Qas QcP QbG Qcq QdB QBR QauW Qe3 Qaue Qo0 Qvz Qeu QcA Qay.
Theorem YeDo {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop)ceiling:let builder:=BuilderKeyBuffer buf in let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s h owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav external item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YgD t bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (forall b len a,external b len ->YC b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions&Reads)Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_&_&BsFit&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
destruct Snap as(os&fs&B&Y&Gr&Sep).
destruct(YeBS s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart ltac:(intros xs ys B' Y' Gr';destruct(YqU s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)as(top&more&Grow&Progress&Final&Tables&Retains&Keep&DirKeep).
destruct(YeBj s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)as(Index' &h&dest&index&OldHp&NewHp&Name&Same&Old&New).
unfold Yn in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as<-.
rewrite(proj1 Final)in NewHp;injection NewHp as<-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(Ye9e hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(YeDP hp parts records zones more records zones bs tx buf cell Progress ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(YeDS s t hp top directory parts more records zones ceiling index Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New).
Qed.
Theorem withdrawal_catalog_owned_record_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s h owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav external item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ (forall b len a,external b len ->YC b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_).
pose proof(YeDT s h bs pl rows n bo arr tx log buf cell directory floor(w2n h)Catalog Ptr(N.le_refl _))as Before.
destruct(YeDo s t bs pl rows n bo arr tx log buf cell directory floor in_block row tab key value ret external(w2n h)Group Before Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run)as(Updated&Keep).
exact(conj(YTz t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.
Theorem YeDp {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret:let builder:=BuilderKeyBuffer buf in let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s h owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(YaV s bs)(block_rows++[YaJ])os ->List.Forall2(YaV s tx)tx_rows fs ->Yd6 s h owns(os++fs) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/False \/exists q,List.In q(os++fs) /\Yq q<>tab/\YV q b len) /\YC b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(withdrawal_catalog_owned_record_set s t bs pl rows n bo arr tx log buf cell directory floor in_block row tab key value ret(fun _ _=>False)Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Run)).
Qed.
End QFw.
Module QavN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QFw Qvz QaC Qdl Qg7 Qacc Qau QdQ QcA QcP QbG Qa0 Qbh Qbl QaT Qas Qay QZ QU QN QT QJ QQ Qae Qcw Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeDq {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:let builder:=BuilderKeyBuffer buf in let base:=YS bs pl rows n bo arr tx log builder fence first in(forall b len,base b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->List.In row(if block then block_rows++[YaJ]else tx_rows) ->Yl s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,owns b len/\YC b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(Ypg s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp&old&fresh&warm&Ptr&A&Hi&Bf&Tf&Mf&Top&Hf&B&X&Block&Tx&W&Group&ND&Bounds).
assert(Extent:forall h,Yn s h ->forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-;exact Bounds. }
set(regular:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(Ready:Yd6 s hp owns(old++fresh))by(eapply Ycxl;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])os ->List.Forall2(YaV s tx)tx_rows fs ->Yd6 s h regular(os++fs) ->forall item,List.In item(os++fs) ->Yav owns item).
{ intros h os fs P Bl Tr All item I.
destruct(YqU s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaW t bs tx msg fence first owns/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a).
{ destruct block.
- exact(Yd3W s t bs tx msg fence first owns block_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Yd3W s t bs tx msg fence first owns transaction_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables&Words).
split;[exact Tables|].
exact(YeDo s t bs pl rows n bo arr tx log buf cell directory floor block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))Extent Apart Run).
Qed.
End QavN.
Module QJC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QavN Qas Qvz QaC Qdl Qau QeF QqS QbC Qa0 QaT Qbl Qay QZ QU Qab QN QT QJ QQ Qcw Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Definition query_owned(addr:word 64):=w2n addr+20<=dimword 64/\forall a,YcM addr 20 a ->exists b len,owns b len/\YC b len a.
Definition Yt0 ceiling(s:state 64 F):=YaW s bs tx msg fence first owns/\ YgD s bs pl rows count bo arr tx log buf cell directory floor ceiling.
Lemma YFk ceiling(s t:state 64 F):Yj t=Yj s ->Yt0 ceiling s ->Yt0 ceiling t.
Proof.
intros Frame(Tables&C);split.
- change(YaW(Yj t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(YBr s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.
Theorem YeDr ceiling(s t:state 64 F)addr:mapped s ->Yt0 ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->evaluate(Yec 8 "addr",s)=(None,t) ->Yt0 ceiling t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybq s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 8 "addr" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(YFk ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yq item))by(change(Yl(Yj ent)tx 8=Word(Yq item));rewrite En;exact(proj2 Slot)).
destruct(YeDq ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false row(Yq item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(YFk ceiling fin t Exit(conj Warm Final)).
Qed.
Theorem YeDs ceiling(s t:state 64 F)addr ret:mapped s ->Yt0 ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yt0 ceiling t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block In)as(pre&item&post&_& (Slot&_)).
destruct(YpV s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(YFk ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yq item))by(change(Yl(Yj ent)bs 72=Word(Yq item));rewrite En;exact(proj2 Slot)).
destruct(YeDq ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true YaJ(Yq item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(YFk ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End QJC.
Module QavO.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QavI QavM QaX QaH Qbv QjV Qas Qbs Qdl QbU Qacc QaC QwH Qvz QZ QU Qab Qac QQ QJ.
Open Scope N_scope.
Theorem YeDt {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YpJ s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,reached Ybe s Yco en/\evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\ YaW en bs tx msg fence first(Yaj owns packet stop) /\ YgD en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (YaW mid bs tx msg fence first(Yaj owns packet stop) ->YgD mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW t bs tx msg fence first(Yaj owns packet stop) /\ YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YeDe s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Ypg s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeDb s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a)Keys))as Retained.
pose proof(YcyT s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
intros Mt Mc.
assert(Pt:YaW post bs tx msg fence first(Yaj owns packet stop)).
{ change(YaW(Yj post)bs tx msg fence first(Yaj owns packet stop));rewrite Post;exact Mt. }
pose proof(YBr mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(YeDn post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yaj owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own)) (or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia) (path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaW(Yj t)bs tx msg fence first(Yaj owns packet stop));rewrite Final;exact Lt.
- exact(YBr last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End QavO.
Module QKM.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG Qee.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf Qag QbY Qab Qay Qbh Qau Qfw QbO Qa0 Qas QcP QjO Qee Qa8.
Import alignment.
Import QIY QI4 Qcq Qfw Qat QhY QcA QIT QdB Qauc QoN Qe3 QeN Qeu Qiy QD2 QauF.
Theorem YeDu {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YIA s bs pl rows n bo arr ->YcW s hp0 directory parts records zones ->Y5d s hp0 bs parts records zones ->Yw3 directory records zones floor ->floor<=w2n hp0 ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->w2n cell+8<=w2n bs ->w2n(YD bs)+64<=w2n arr+128 ->YcL parts records zones bs 80 ->YcL parts records zones cell 8 ->YcL parts records zones keybuf 64 ->YcL parts records zones(YD bs)52 ->exists tx log,Yn s tx/\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf/\w2n arr+128<=w2n keybuf/\w2n keybuf+64<=w2n tx/\ Ya3 t bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ withdrawal_scan_catalog t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs(hp&log&buf&old&r&H&J&Buf&Align&Arr&Fit&Bl&Gr&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch)Dir LayoutFloor HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as SameHeap;subst hp0;pose proof(proj1 Dir)as H.
rewrite Buf in BufName;injection BufName as<-.
destruct(Ytx start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T&Bg&Dom&Byte&Cells).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPI start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(Yclk t hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
pose proof(Ycxy s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bl)as B.
pose proof(Ycxs s t hp stop _ old fresh Gr(fun b len O=>proj2(proj2(Bounds b len O)))ltac:(lia)ltac:(lia)Dom Byte Cells Layout)as Group.
destruct(Ye9b start s t lower hp directory parts records zones M Base At Prior Saved Cut Run Dir)as(last&_&_&_&FinalDir).
pose proof(proj1 FinalDir)as Last;unfold Yn in Last,Q;rewrite Q in Last;injection Last as<-.
set(more:=Yqj parts hp stop).
assert(Progress:Yp1 hp parts records zones more records zones).
{ split;[intros b len R;left;exact R|split;[auto|intros b len R;left;exact R]]. }
assert(After:forall b len,w2n hp<=w2n b ->w2n b+len<=w2n stop ->YcL more records zones b len).
{ intros b len Min Max;pose proof Dir as(_&_&_&Bound&_&Cat).
split;[exists hp,(w2n stop-w2n hp);split;[right;auto|lia]|split].
- intros ad A;destruct(catalog_records _ _ _ _ _ Cat ad A)as(p&cap&P&L&R);specialize(Bound p cap P);left;lia.
- intros ad k p cap A R;pose proof(catalog_limit _ _ _ _ _ Cat ad k p cap A R);left;lia. }
assert(Active:Ya3 t bs pl rows n bo arr hp log(BuilderKeyBuffer buf)).
{exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[now rewrite Bg|split;[exact T|split;[exact B|split;[exact Slots|]]]]]]]]].
split;[exact(Ycxo s t hp stop _ old fresh Gr ND ltac:(lia)Layout)|split;[exact Group|]].
intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia. }
exists hp,log;split;[exact H|split;[exact J|split;[exact Align|split;[exact Arr|split;[exact Fit|split;[exact Active|]]]]]].
exists stop,more,records,zones;split;[exact FinalDir|split].
- exists old,fresh;split;[exact B|split;[exact Slots|split;[exact Group|]]].
intros q In;apply in_app_or in In as[Earlier|New].
+exact(YeBc s hp q parts records zones more records zones(proj1(proj1 Gr q Earlier)) (proj1 LayoutFloor old Bl(fun r In=>proj1(proj1 Gr r In))q Earlier)Progress).
+intros b len Seg.
destruct(Yclm t stop fresh _ q Layout New)as(hq&Start&_&Rq).
pose proof(Yt3 t hq q Rq b len Seg)as Low.
pose proof(Ydo t stop q b len(proj1(proj1 Group q(in_or_app _ _ _(or_intror New))))Seg)as(_&End).
apply After;lia.
- split.
2:{ split;[exact HeapFloor|split;[lia|]].
split;[exact(YZs hp parts records zones more records zones bs 80 BRegion BsFit Progress)|].
split;[apply After;lia|].
split;[exact(YZs hp parts records zones more records zones cell 8 CellRegion ltac:(lia)Progress)|].
split;[exact(YZs hp parts records zones more records zones buf 64 BufRegion Fit Progress)|].
exact(YZs hp parts records zones more records zones(YD bs)52 CodeRegion ltac:(lia)Progress). }
intros h xs ys Heap Bx Ty G;unfold Yn in Heap;rewrite Q in Heap;injection Heap as<-.
assert(X:old=xs)by(refine(Yvu t stop stop bs _ old xs B Bx _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In))))]).
assert(Y:fresh=ys)by(refine(Yvu t stop stop hp _ fresh ys Slots Ty _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In))))]).
subst xs ys;exists r;split.
+rewrite(Yap _ _(proj1 fresh_keeps_index_global) (_,s)(YJ _ _(proj1 M)_ _ At)(proj2 fresh_keeps_index_global)_ _ Run);exact Index.
+split;[exact Width|split;[exact Order|split]].
*destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf8 s t hp stop _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(YhM s hp _ _ _ _ Content L Wide b len Seg)as(Lb&_&End).
unfold YC in Cell;apply Cells;lia.
*split.
2:{ exact(conj Scratch(YeBc s hp r parts records zones more records zones Ready(proj2 LayoutFloor r Index Ready)Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- apply in_app_or in In as[O|N];[exact(Apart b len c k(or_intror(or_intror(ex_intro _ q(conj O Sq))))Seg)|].
destruct(Yclm t stop fresh _ q Layout N)as(hq&Start&_&Rq).
pose proof(Ydo t hq q b len Rq Sq);pose proof(Ydo s hp r c k Ready Seg);right;lia.
Qed.
End QKM.
Module Qoy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcc QKM Qe3 Qc4 Qcq Qas Qak QG QN QT QJ QQ Qai QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YTx(system:bool):prog 64:=if system then Yh guestFn_process_unchecked_system_transaction else Yaf.
Definition Ydn(system:bool):prog 64:=match YTx system with Seq _ tail=>tail|_=>Skip end.
Example checked_transaction_fresh_prefix system:YTx system=Seq Qc4.fresh_tx_call(Ydn system).
Proof. destruct system;reflexivity. Qed.
Theorem YeDv {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start(YTx system)s ->evaluate(YTx system,s)=(Some(panSem.Return rv),t) ->YbT s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists mid tx log keybuf directory floor,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ reached(YTx system)s(Ydn system)mid/\ evaluate(Qc4.fresh_tx_call,s)=(None,mid) /\ evaluate(Ydn system,mid)=(Some(panSem.Return rv),t) /\ lower<=clock mid/\ YbT mid bo arr pl rows n bs cell/\ w2n arr+128<=floor/\ w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\ Ya3 mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(YaE Qc4.fresh_tx_call(Ydn system)s t rv eq_refl Run)as(mid&Fresh&Rest).
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(YeAO start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh C)as Kept.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key).
destruct(YeDu start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor M B Site U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj Active Buf)))))))))).
Qed.
Theorem YeDw {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start(YTx system)s ->evaluate(YTx system,s)=(Some(panSem.Return rv),t) ->YbT s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists mid tx log keybuf directory floor,reached(YTx system)s(Ydn system)mid/\ evaluate(Qc4.fresh_tx_call,s)=(None,mid) /\ evaluate(Ydn system,mid)=(Some(panSem.Return rv),t) /\ lower<=clock mid/\ YbT mid bo arr pl rows n bs cell/\ w2n arr+128<=floor/\ w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\ Ya3 mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
destruct(YeDv start s t system lower bo arr pl rows n bs cell rv M B U P Cut At Run C CellOrder)as(w_mid&w_tx&w_log&w_keybuf&w_directory&w_floor&_&Result).
exists w_mid,w_tx,w_log,w_keybuf,w_directory,w_floor;exact Result.
Qed.
End Qoy.
Module QIp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qe3 QFw QDH Qcq Qkv Qa0 Qbl QaT QbG Qas Qay Qab QaA QQ QN QT QJ QZ Qau QbC QcP QaL QU Qcw Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Y9D(block:bool):prog 64:=YFd(if block then BlockRead else TransactionRead)(Var Local(strlit "addr"))(Const(n2w 1)).
Theorem YeDx {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)addr:let builder:=BuilderKeyBuffer buf in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Y9D block,s)=(None,t) ->Ya3 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ (forall b len a,YdF(YbC bs pl rows n log bo arr builder tx)tx b len ->YC b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then YaJ else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaJ]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yao s base(record_offset row)(Yq r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybq s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybq s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YFe kind)=Some(ValWord(Yq r))).
{ destruct block;cbn[kind base row]in*.
- exact(YDf s "bs" bs 72(Yq r)Bs Slot).
- exact(YDf s "ts" tx 8(Yq r)Ts Slot). }
change(evaluate(YFd kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YFe kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yj en=Yj s)by(reflexivity).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
assert(De:Yl en base(record_offset row)=Word(Yq r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcM addr(record_key_size row)a ->exists b len,owns b len/\YC b len a).
{ intros a In;rewrite Width in In.
refine(Yyv bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yq r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(Ycyu en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Keep).
split;[exact Tables|split].
- apply(withdrawal_scan_catalog_frame last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(YeDp en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.
Theorem YeDy {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)addr:let builder:=BuilderKeyBuffer buf in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Y9D block,s)=(None,t) ->Ya3 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(YeDx s t bs pl rows n bo arr tx log buf cell directory floor block addr M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables&Final&Keep).
split;[exact Tables|split;[exact Final|]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold YbC;right;right;right;right;right;split;reflexivity.
- unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QIp.
Module QEU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QIp Qe3 Qwt Qwq Qeu Qel QdB Qas Qcq Qay QDH QeF QGh Qj9 QcX QaV Qab QhJ QaY QxO Qcb Qah Qan Qqu Qai QaD QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya3 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Lemma YHL {F}(s t:state 64 F):Yj t=Yj s ->active_catalog s ->active_catalog t.
Proof.
intros Frame(Group&Catalog);split.
- change(Ya3(Yj t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame:=YHL.
Theorem YeDz {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop): (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->evaluate(Y9D block,x)=(None,y) ->active_catalog y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YeDy x y bs pl rows count bo arr tx log buf cell directory floor block addr Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(YaE(Yec 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YnI opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3N _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqm _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
destruct(YaE(Y9D true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(Ykd _ _ _ _ Returned))as Before.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YeE0 input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out opt s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YeDz s t addr rv observe Preserve(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFA input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd6C input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,YeK en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yvv en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeCz input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeD2 input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End QEU.
Module QKF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QwH QtL Qfn Qaw QbB Qe3 Qbs QdB Qas Qcq Qay QDH QcX Qab QhJ Qcb Qah Qan Qai QaD QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya3 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHL bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeE1 input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YwS in Run,Site,Witness.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YeE0 bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykd _ _ _ _ End))as Result.
destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yas out YgN b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(Yac _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(YeDc start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.
End ActiveAccountLookup.
End QKF.
Module QkX.
Import Base.
Import panLang.
Import panSem.
Import QJ QaM Qbo Qaq.
Section Prefix.
Variable mark:prog 64->bool.
Definition YeE2 p q:=p=q \/q=before_mark mark p.
Lemma YeE3 {F} p q(s t:state 64 F)a:YeE2 p q ->child_run q s a t ->exists b,child_run p s b t/\YeE2 b a.
Proof.
intros[->| ->]Step;[exists a;split;[exact Step|left;reflexivity]|].
destruct p;cbn[before_mark]in Step;match type of Step with context[if ?cond then _ else _]=>destruct cond eqn:Test end;try solve[inversion Step];try solve[exists a;split;[exact Step|left;reflexivity]].
all:inversion Step;subst;try first[eexists;split;[eapply dec_run;eassumption||reflexivity|right;reflexivity]|eexists;split;[apply seq_left_run|left;reflexivity]|eexists;split;[eapply seq_right_run;eassumption|right;reflexivity]|eexists;split;[eapply bound_run;eassumption|left;reflexivity]|eexists;split;[eapply continuation_run;eassumption||reflexivity|right;reflexivity]].
Qed.
Lemma YeE4 p q f args:YeE2 p q ->YN q f args ->YN p f args.
Proof.
intros[->| ->]Call;[exact Call|];destruct p;cbn[before_mark]in Call;match type of Call with context[if ?cond then _ else _]=>destruct cond end;exact Call||contradiction.
Qed.
Theorem YgX {F} root(start s:state 64 F)p u q f args:reached root start p s ->reached(before_mark mark p)s q u ->YN q f args ->exists site,reached root start site u/\YN site f args.
Proof.
intros Orig R.
assert(Images:exists site,reached root start site u/\YeE2 site q).
{ induction R as[|a v b t At(site&Path&Rel)Step].
- exists p;split;[exact Orig|right;reflexivity].
- destruct(YeE3 _ _ _ _ _ Rel Step)as(next&Edge&More).
exists next;split;[eapply reached_child;eassumption|exact More]. }
destruct Images as(site&Path&Rel);intro Call;exists site;split;[exact Path|exact(YeE4 _ _ _ _ Rel Call)].
Qed.
End Prefix.
End QkX.
Module QqP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKF QIk Qxu QeN Qcg Qa7 Qbg Qag Qu6 Qun QDZ QaW QEU Qfn Qe3 QdB Qas Qcq Qay QDH QcX Qab QhJ Qcb Qah Qan Qai QN QT Qaf QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yo1 input ctxt s0 k out p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out p s ->installed_key_address s.
Proof.
intros D start Out Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Good Bad Out)as(q&st&Mark&Visit&Tail).
pose proof(Yc3 Yea _ _ _ _ C Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&Sk).
pose proof(reached_trans _ _ _ _ _ _ Tail Site)as Full.
pose proof(YJ _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keys&_).
exists bs;split.
- rewrite(proj2(Yai _ _(proj1 Qu6.block_pointer_after_init)_ _ _ _ Cs(proj2 Qu6.block_pointer_after_init)Full));exact B.
- rewrite(proj2(Yai _ _ Keys _ _ _ _ Cs Stable Full));exact Sk.
Qed.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YD bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya3 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHL bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YsY:= (Yh guestFn_get_code).
Theorem YeE5 input ctxt s0 k out s t rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YsY s ->active_catalog s ->evaluate(YsY,s)=(Some(panSem.Return rv),t) ->active_catalog t/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start Out Site(Group&Catalog)Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo1 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Ywd input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
pose proof Regions as(_&_&_&_&Code).
destruct(YeBo s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv Ms Dir Group Ix Snap Sk ltac:(lia)ltac:(lia)KeyEarly(proj1 Code)(proj2 Code)Run)as(top&more&Grow&Growth&Final&New&Group' &Index' &_).
split.
2:{ intros a Low Early;exact(YdZQ s t bs pl rows count bo arr tx log builder rv a Ms Group Sk ltac:(lia)ltac:(lia)Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,YcL parts records zones b n ->YcL more records zones b n).
{ intros b n((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YTA in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem YeE6 input ctxt s0 k out s t rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YsY s ->active_catalog s ->evaluate(YsY,s)=(Some(panSem.Return rv),t) ->active_catalog t.
Proof.
intros D start Out Site Catalog Run.
exact(proj1(YeE5 input ctxt s0 k out s t rv D Out Site Catalog Run)).
Qed.
Theorem YeE7 input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeE1 bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)input ctxt s0 k out account_entry mid addr lower a observe D Out(reached_trans _ _ _ _ _ _ Site Account) (AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen) (fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(YeE5 input ctxt s0 k out code_entry post v D Out(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Ykd _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
Theorem YeE8 input ctxt s0 k out s t addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Run Time.
exact(proj1(YeE7 input ctxt s0 k out s t addr lower rv(fun _=>True)D Out Site C Bound Front Lo Near Addr U P(fun _ _ _ H=>H)I(fun _ _ _ _ _ _ _ H=>H)Run Time)).
Qed.
End ExternalCode.
End QqP.
Module QavP.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import QjO Qc4 QhY Qae Qai QG QQ QT QJ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeE9 {F}(start s t:state 64 F)lower bs pl rows n bo arr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->YIA s bs pl rows n bo arr ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M B At U P Time I Run a Low Early.
destruct(Ytx start s t lower M B At U P Time Run)as(base&H&_&_&_&_&Keep).
destruct I as(hp&log&buf&items&r&H' &_&_&_&_&_&_&_&_&Ranges&_).
assert(Top:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Ranges bs 80(or_introl(conj eq_refl eq_refl)))))).
unfold Yn in H,H';rewrite H in H';injection H' as<-.
exact(Keep a Low ltac:(lia)).
Qed.
End QavP.
Module QavQ.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qai1 Qjb QuP Qa5 QcY Qhp QhG Qae Qad QcX Qag ProtectedGlobal QU Qai Qah Qaw Qab QY QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeEA input ctxt s0 k sys s t hp target lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->reached body sys after_block_read s ->Ya sys(strlit "target")target ->Yn s hp ->w2n target+8<=w2n hp ->w2n hp<=w2n Yy ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t target=memory s target.
Proof.
intros D start Sys At Target Hp Fit Top U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Y68 start sys target M(Yac _ _ _ D)Sys Target)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YJ _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(YlT _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals s)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked)body sys after_block_read s Cs ltac:(vm_compute;reflexivity)At)), (proj2(Yai _ _(proj1 nibble_key_checked)YD8 post _ _ Cp ltac:(vm_compute;reflexivity)Post)).
exact Nib. }
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
apply(YkF s t target rv(YJ _ _(proj1 M)_ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib target lower rv D Root Hp Top Fit N Nlo Sp U P Run Time).
Qed.
End QavQ.
Module Qt8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QaRa Qab QeD Qa9 Qay Qag QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ycbk.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Example system_builder_key_checked:keeps_key Ybv YhP body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YSe {F}(s t:state 64 F)p:code s=Yi ->reached body s p t ->FLOOKUP(globals t)Ybv=FLOOKUP(globals s)Ybv.
Proof.
intros C At.
exact(proj2(Yai _ _(proj1 builder_key_checks)_ _ _ _ C system_builder_key_checked At)).
Qed.
Record system_builder_geometry {F}(s:state 64 F)(bs tx arr buf:word 64)(floor:N):Prop:={
system_builder_key:FLOOKUP(globals s)Ybv=Some(ValWord buf);system_builder_storage_key:Yal bs tx;system_builder_storage_key_bound:w2n(YD bs)+64<=w2n arr+128;system_builder_buffer_order:w2n arr+128<=w2n buf;system_builder_buffer_alignment:aligned 3 buf;system_builder_buffer_bound:w2n buf+64<=w2n tx;system_builder_floor:w2n arr+128<=floor }.
End Qt8.
Module QavR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qoy QqP QEU Qcc Qe3 Qcq Qas Qai1 QHK QjY Qc4 Qy0 Qfn QavP QavQ QaY Qan Qcb QG QN QT QJ QQ Qac QY Qai QU Qab Qah Qaw Qun Qa9 Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation Yy3:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yl5).
Theorem YeEB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last tx log buf directory floor,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Yl5 ready/\ evaluate(Yl5,ready)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock ready/\w2n YG<=w2n bs/\Yal bs tx/\w2n arr+128<=floor/\ w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog ready bs pl rows n bo arr tx log buf cell directory floor/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeDv start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(Yy3,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys Yy3 mid)in Mid.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yig _ _ _ _ Fresh)in Target;exact Target. }
destruct(Ycup input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y68 start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo1 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Ywd input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YTx true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(YeE9 start sys mid lower bs pl rows n bo arr M Base FreshSite U P ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed: (Ya3 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YeE7 bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out(reached_trans _ _ _ _ _ _ Site Visit) (YHL bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeEA input ctxt s0 k sys u finish hp target lower res D At(reached_trans _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yal bs tx)by(unfold Yal;lia).
destruct(YHL bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.
End QavR.
Module QavS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavR QqP Qcc QwH Qcq Qas QaC QEH Qb2 Qa9 Qcb QR6 QLQ QQi QQ5 Qbx QjY QdV QaX Qba QTX QG QN QT QJ QQ Qac QY Qah Qai QU Qab Qae Qaw Qan Qvz QaL QZ QahV QdW QbH QaiV Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Example system_constructor_catalog_globals:forallb(fun k=>tail_key_check k 6 YHt Yl5) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeEC input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YhS wrapper/\ evaluate(YhS,wrapper)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\ w2n YG<=w2n bs/\Yal bs tx/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgD wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao wrapper msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeEB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(ready&extlast&tx&log&buf&directory&floor&JournalName&Ready&Ext&Exit&Cl&_&Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd6H YHt Yl5 YhS ready extlast rv returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdH _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
destruct(Y3v sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6L start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(Ycxw input ctxt s0 k wrapper msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbJ _ _ _ _ From).
pose proof(QTX.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YIS _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(YeDT ready hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(YeDb ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(Ycy1 ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdXe _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(parent&Self&Path).
pose proof(Yctp sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(Ym5 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdZS start wrapper msg target lower M Base Full U P Time Name Target)as Address.
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
Theorem YeED input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first,reached body sys YhS wrapper/\ evaluate(YhS,wrapper)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\ w2n YG<=w2n bs/\Yal bs tx/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgD wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao wrapper msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(YeEC input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(w_wrapper&w_last&w_msg&w_tx&w_log&w_buf&w_directory&w_floor&w_fence&w_first&_&Result).
exists w_wrapper,w_last,w_msg,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End QavS.
Module QavT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavO Qdl QbU QavS Qcc QaC Qcq Qas QqK QKv Qnh QDm Qa9 QAw QbV Qbv QaH QfV QcU Qfn Qbe Qan Qcb Qai QaD Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qbs Qaa QbL QaV Qvz QaL Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YeEE input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Ybe wrapper/\ evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybe wrapper Yco process/\ evaluate(Yco,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys YeJ before/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yhv process msg te/\ Yal bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ygt process msg bs/\ YgD process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaW process bs tx msg fence first owns/\ (YaW mid bs tx msg fence first owns ->YgD mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW returned bs tx msg fence first owns/\ YgD returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeEC input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first&JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd25 input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6U input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yff _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfD val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YeDt wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YBr call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)R)as(process&mid&frame&top&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y7Q wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YDr wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YQK wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y2W wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yao process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact CellOld|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yl process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yl in*;rewrite Keep;[exact TargetWord|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:Yhv process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned, (set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exact JournalName|].
assert(ExitFrame:Yj fin=Yj last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|].
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\ memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaT _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
Theorem YeEF input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,reached body sys Ybe wrapper/\ evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybe wrapper Yco process/\ evaluate(Yco,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys YeJ before/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yhv process msg te/\ Yal bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ygt process msg bs/\ YgD process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaW process bs tx msg fence first owns/\ (YaW mid bs tx msg fence first owns ->YgD mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW returned bs tx msg fence first owns/\ YgD returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(YeEE input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(w_process&w_mid&w_frame&w_msg&w_te&w_wrapper&w_returned&w_before&w_last&w_packet&w_tx&w_log&w_buf&w_directory&w_floor&w_fence&w_first&_&Result).
exists w_process,w_mid,w_frame,w_msg,w_te,w_wrapper,w_returned,w_before,w_last,w_packet,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End QavT.
Module QavU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qhf QbY Qab Qbh Qau Qfw Qa8.
Import alignment.
Import QbC QaC.
Import QaK Qg7 ProtectedGlobal.
Theorem YeEG {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->exists hp r,Yn s hp/\w2n hp<=w2n Yy/\Yq r=tab/\Ybi s hp r/\ Yav owns r/\forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaV s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&r&post&ListEq&Bind);pose proof Bind as((_&Field) &Size&Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
destruct(proj1 Group r R)as(Ready&Sep).
exists hp,r;repeat first[assumption|split|congruence].
Qed.
End QavU.
Module QavV.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8 Qat.
Import alignment.
Import alignment.
Import Qas2 QasG QasO Qeg Qgv Qhx Qbs.
Definition YeEH {F}(s:state 64 F)bs bo out address:=forall hp r,Yn s hp ->Ypq s hp bo out bs r ->Yq r=address ->forall b n,YGl bs r b n ->YU b n out 96.
End QavV.
Module QavW.
Import Qbs Qad Qaa Qae QPp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfR Qgn Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnS Qak Qbv QfA QY QaM QQ QaH QJ Qgb.
Local Opaque Ybe YdR Yk0 evaluate Yi guestAst.
Import QbL Qao QcU QCQ QdR Qj2 Qaf QfG Qeo QY Qah Qai QaH Qf0 Qfv Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qnh QxA QaX QZ Qcq QLQ Qa2 Qac.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Yco&&call_global_check k(preserves_key k 10)YfN.
Definition YeEI:=map strlit["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts"].
Example opening_catalog_names_kept:forallb opening_group_key YeEI=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbu Qac9 Qmm QacA QaC Qaw Qp4 Qk6 QBa QjP Qfn.
Lemma YeEJ input ctxt s0 k lower s t frame msg hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start Yco s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yco,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Yco s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ lower<=clock last/\Yj t=Yj last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\YmY after frame/\ Yl after frame 112=panSem.Word msg/\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp/\(forall key,List.In key YeEI ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/i=160 ->exists tab,Yl s msg i=Word tab/\w2n tab+88<=scratchStart) ->Ydu after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yhc _ _ _ _ process_open_site _ _ _ _ _(reached_root Yco s)Run)as(b&z&Path&At&_&E).
destruct(Ysl _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Ykp _ _ _ _ _ Path _ _ E)as(post2&Same2&Frame2);rewrite Run in Same2;injection Same2 as<-.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(YJ _ _ C _ _ Root)as Cb;pose proof(Yak _ _ _ _ _ _ _ _ _ Cb YbqP L)as ->.
destruct(YfD v(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQl 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y0v _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfN ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbSF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YCu _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y15 input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd24 s b msg Path Msg)as(Bm&Mem).
destruct(YS8 input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg Bm Sized)as(Link&Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YXd e mid _ Body)as Spent.
pose proof(Y56 start e(lower+1)M(Yac _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YH2 e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h&fp&sp& (_&_&S) &_&_&Lo&Bound&ScratchHi&_).
pose proof(proj1(Ybq9 e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y7m _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Yco s root_open b)in Steps.
assert(Keys:forall key,List.In key YeEI ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbN key _(YbK key 10)YfN Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YIS _ _ _ _ _ _ _(YJ _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact Tl|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[|]]]]]]]]]].
{ intros a Low;change(memory mid a=memory s a);rewrite Heap by exact Low;rewrite Mem;reflexivity. }
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite<-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact Fr|split;[exact Keys|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Y8;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl b msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
exact(Yd71 input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab Sized Bm Slot Tabs).
Qed.
Lemma YeEK input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start Yco s ->Ya s(strlit "msg")msg ->Yhv s msg te ->Ya3 s bs pl rows n bo arr tx log builder ->evaluate(Yco,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Yco s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\YmY after frame/\ Yl after frame 112=panSem.Word msg/\Yhv after msg te/\Ya3 after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\(forall key,List.In key YeEI ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Ydu after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp&old&fresh&H&Al&Hi&_).
destruct(YeEJ input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg(proj1 Fields)H Al Hi Run Time)as(after&last&At&Ev&Cut&Exit&Cur&Names&Layout&Packet&Link&Keep&Fr&Keys&Handles).
assert(Env:Yhv after msg te).
{ destruct Fields as(Sized&OrderEnv&Cell&Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yl;rewrite Keep;[exact Cell|rewrite Yo by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yo by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(Y7Q s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(Yd72 s bs tx msg fence first _ Warm)]].
Qed.
End QavW.
Module QavX.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavW Q7e QavL Qdl Qacc Qcq Qas Qvz QaL Qaa QaC Qbs Qmm QfG Qeo Qnh Qfv QaH QDm Qb2 Qai Qab QU QZ Qah QN QT QJ QQ QG Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeEL input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Yco s ->Ya s(strlit "msg")msg ->Yhv s msg te ->YaW s bs tx msg fence first owns ->Ygt s msg bs ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yco,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Yco s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\ (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\YmY after frame/\Yl after frame 112=panSem.Word msg/\ Yhv after msg te/\Ydu after frame msg/\Ygt after msg bs/\ Ya3 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaW after bs tx msg fence first owns/\ YgD after bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yao s msg 152 first ->Yao after msg 152 first) /\ (forall i,i<=168 ->Yl after msg i=Yl s msg i) /\ (forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(Ypg s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YB7 s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeEK input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)as(after&last&At&Body&Exit&Cur& (Child&Message) &Layout&Packet&Field&Env&Active&hp&Frame&Keys&Handles).
pose proof(YQK s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(Y2W s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;cbn;tauto).
pose proof(YeDk s after hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yao s msg 152 first ->Yao after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact W|].
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter&Final).
assert(MessageFields:forall i,i<=168 ->Yl after msg i=Yl s msg i).
{ intros i Offset;unfold Yl;apply Keep.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm) (conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem YeEM input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Yco s ->Ya s(strlit "msg")msg ->Yhv s msg te ->YaW s bs tx msg fence first owns ->Ygt s msg bs ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yco,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Yco s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\ (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\YmY after frame/\Yl after frame 112=panSem.Word msg/\ Yhv after msg te/\Ydu after frame msg/\Ygt after msg bs/\ Ya3 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaW after bs tx msg fence first owns/\ YgD after bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yao s msg 152 first ->Yao after msg 152 first) /\ (forall i,i<=168 ->Yl after msg i=Yl s msg i) /\ (forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(YeEL input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after&last&At&E&Exit&Cur&Child&Msg&Layout&Packet&Slot&Env&Handle&Inputs&Group&Warm&Scans&Leaf&Fields&Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp&os&fs&ws&_&_&_&L&R&Fence&_);intros a Bound;apply Keep;lia.
Qed.
End QavX.
Module QavY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavL QJC Qdl Qacc Qb2 Qcq Qas Qvz QaL QEU QaC Qbs Qmm QfG Qnh QhA Qlh Qfv QaH QDm QET QxQ Qbm QwB QhN Qa2 Qdg Qca QaG Qaj QTX Qba Qae QZ QN QT QJ QQ Qac QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeEN {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:mapped s ->opened_child_layout s child ->Yl s child 112=Word msg ->Yhv s msg te ->Ygt s msg bs ->Ydu s child msg -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->YC0 false s s t(ValWord child) \/exists raised dispatch ended val finish, (reached YaA s YaM dispatch/\ evaluate(YaM,dispatch)=(YdN raised val,ended) /\Yj finish=Yj ended/\ YC0 raised s finish t(ValWord child) /\ FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\Yl dispatch child 112=Word msg/\ Ygt dispatch msg bs/\Ydu dispatch child msg/\ Ya3 dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaW dispatch bs tx msg fence first owns/\ YgD dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yao s msg 152 first ->Yao dispatch msg 152 first) /\ YF finish child/\ FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\ (exists depth,reached YaA s preparation s/\ reached preparation s Ya1 depth/\Yx depth=Yx s/\ reached Ya1 depth YaM dispatch/\Yj dispatch=Yj depth)) /\ (raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t)).
Proof.
intros M(Rec&Ev&_)Link(Size&Gap&Env&Zero)Inputs Handle Cover Warm C Run.
destruct(Yd83 s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)];[now left|right].
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycn depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:Yl depth child 112=Word msg)by(unfold Yl;now rewrite Mem).
assert(E:Yl depth msg 8=Word te)by(unfold Yl;now rewrite Mem).
assert(Z:Yl depth te 152=Word(n2w 0))by(unfold Yl;now rewrite Mem).
destruct(YRz raised depth finish child msg te rv(proj1 Md)Ed Dom L E Z PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof Warm as(hp&old&fresh&warm&Ptr&Align&Hi&_).
assert(Top:Yn depth hp)by(unfold Yn;now rewrite Globals).
pose proof(YbJ _ _ _ _ Depth)as Domain.
pose proof(QTX.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame s depth hp hp).
{ constructor.
- exact Ptr.
- exact Top.
- exact Align.
- exact(conj(N.le_refl _)Hi).
- now rewrite Globals.
- now rewrite Globals.
- exact Domain.
- exact Byte.
- intros;now rewrite Mem. }
pose proof(YeDk s depth hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first ceiling owns Cover M Warm C Fr(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals) (f_equal(fun g=>FLOOKUP g(Yag false))Globals))as Kept.
destruct(@YFk F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns ceiling depth dispatch Frame Kept)as(WarmE&Bound).
pose proof(Ypg dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover WarmE)as Active.
assert(Ready:Ygt dispatch msg bs).
{ change(Ygt(Yj dispatch)msg bs);rewrite Frame;change(Ygt depth msg bs).
unfold Ygt,Yl in*;now rewrite Mem. }
assert(WarmHandle:Ydu dispatch child msg).
{ change(Ydu(Yj dispatch)child msg);rewrite Frame;change(Ydu depth child msg).
unfold Ydu,Yl in*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yj dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;assumption).
assert(Dl:Yl dispatch child 112=Word msg)by(change(Yl(Yj dispatch)child 112=Word msg);now rewrite Frame).
assert(FirstAtDispatch:Yao s msg 152 first ->Yao dispatch msg 152 first).
{ intros Slot;change(Yao(Yj dispatch)msg 152 first);rewrite Frame.
change(Yao depth msg 152 first).
destruct Slot as[D F'];split;[now rewrite Domain|unfold Yl in*;now rewrite Mem]. }
assert(ChildFinish:YF finish child).
{ unfold YF.
rewrite(YbN _ _(@YnJ F _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ed. }
assert(DepthSlots:Yd9 child).
{ apply Ylv;rewrite<-(proj2 Md);apply(Ycn depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
assert(Journal:FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ rewrite<-Globals;apply(Yd85 depth finish child msg te _ Md Ed Rec DepthSlots L Size E Z PrepRun).
destruct raised;reflexivity. }
exists raised,dispatch,ended,val,finish;split;[|exact Outcome].
split;[exact(reached_trans _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[exact End|].
split;[exact Exit|].
split;[exact De|].
split;[exact Dl|].
split;[exact Ready|].
split;[exact WarmHandle|].
split;[exact Active|split;[exact WarmE|split;[exact Bound|split;[exact FirstAtDispatch|]]]].
split;[exact ChildFinish|split;[exact Journal|exists depth;exact(conj Prep(conj Visit(conj Eq(conj At Frame)))) ]].
Qed.
End QavY.
Module QavZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdl Qcq Qas Qvz QaL QEU QaC Qbs Qmm QfG Qnh QhA Qlh Qfv QaH QDm QET Qdg QaG Qaj QZ QN QT QJ QQ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QavY.
Theorem YeEO {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:mapped s ->opened_child_layout s child ->Yl s child 112=Word msg ->Yhv s msg te ->Ygt s msg bs ->Ydu s child msg -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->YC0 false s s t(ValWord child) \/exists raised dispatch ended val finish,reached YaA s YaM dispatch/\ evaluate(YaM,dispatch)=(YdN raised val,ended) /\Yj finish=Yj ended/\ YC0 raised s finish t(ValWord child) /\ FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\Yl dispatch child 112=Word msg/\ Ygt dispatch msg bs/\Ydu dispatch child msg/\ Ya3 dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaW dispatch bs tx msg fence first owns/\ YgD dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yao s msg 152 first ->Yao dispatch msg 152 first) /\ YF finish child/\ FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\ (exists depth,reached YaA s preparation s/\ reached preparation s Ya1 depth/\Yx depth=Yx s/\ reached Ya1 depth YaM dispatch/\Yj dispatch=Yj depth).
Proof.
intros M Layout Link Empty Inputs Handle Cover Warm Catalog Run.
destruct(YeEN s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns M Layout Link Empty Inputs Handle Cover Warm Catalog Run)as[Skip|(raised&dispatch&ended&val&finish&Facts&Outcome)].
- now left.
- right;exists raised,dispatch,ended,val,finish;exact Facts.
Qed.
End QavZ.
Module Qava.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QJC QaC Qas QeF Qay QGh QcX Qj9 QaD QaV Qab QaY QN QT QJ QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Lemma owned_catalog_optional_observer(Catalog:state 64 F->Prop) (AtFrame:forall s t,Yj t=Yj s ->Catalog s ->Catalog t) (TransactionMark:forall s t addr,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yec 8 "addr",s)=(None,t) ->Catalog t) (BlockMark:forall s t addr ret,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Catalog t) (s t:state 64 F)addr rv:mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->Catalog en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Catalog last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Catalog t.
Proof.
intros M W Ticket A Witness Run.
destruct(YaE(Yec 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(TransactionMark s u addr M W Ticket A Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YnI opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3N _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof(TransactionMark m z addr Mm(AtFrame u m Frame U)Ticket Key Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqm _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(AtFrame z t(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(BlockMark en f addr r Me(AtFrame z en Entry Zt)Ticket Ae Record)as Ft.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t(eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.
Theorem YeEP ceiling(s t:state 64 F)addr rv:mapped s ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer(Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling) (YFk bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling) (YeDr bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling) (YeDs bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)s t addr rv).
Qed.
End OwnedAccountLookup.
End Qava.
Module Qavb.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qwt Qwq Qvz Qo0 Qeu Qel QdB Qb2 Qcq Qas Qau Qat Qa8 Qae QcY Qhp QhG QcX QFq Qan Qah Qai QN QT Qaf QJ QQ QG Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeEQ input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya3 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs ->w2n bs<=floor ->YgD en bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YgD last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as Code.
destruct C as(hp&parts&records&zones&Dir&Snap&Ix&Address&Bound&Regions&Reads).
pose proof G as(h&old&fresh&Ptr&_&Hi&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Geo:forall b len,YeK en hp directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yvv en hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YeCz input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)as(top&Span&Final&Snapshot&_).
pose proof(YeD2 input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkF en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,YeK en hp directory parts records zones b len ->forall a,YC b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo&End).
destruct(Geo b len Piece)as(Nibble&Sponge).
pose proof(Yn1 en hp directory parts records zones Dir b len Piece)as(_&_&Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Group&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
assert(SameName:FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)Code(proj2 witness_preserves_index)_ _ Run). }
apply(YeDS en last hp top directory parts parts records zones ceiling item Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf8 en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(YhM _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End Qavb.
Module Qavc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJC Qava Qavb QaC Qacc QWe QdB Qas Qay QxO Qcb Qah Qan Qai QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeER input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
refine(YeEP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling s t addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Ypg en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFA input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(Yd74 input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(reached_trans _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YeEQ input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End Qavc.
Module Qavd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavc QJC QwH QtL Qfn Qaw QaC QDg Qbs Qacc Qas Qay Qcb Qah Qan QbB Qab QhJ Qai QaD QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeES input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YFk HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite YwS in Run,Site.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Catalog z).
{ apply(YeER input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling Cover CellFit BufFit KeyFit D Out(reached_trans _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(AtFrame mid t(eq_trans Exit(Ykd _ _ _ _ End))).
destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached sys_body sys YgN b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Ypg b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
- exact(YIF b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeDb b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
End Qavd.
Module Qave.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qvz QFw Qcq Qau Qas Qkv Qay QhV QbC QcP QbG Qa0 QaT Qcw Qat QeF Qab QZ QU QN QT QJ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YeET {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in let addr:=YD bs in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yec 40 "k",s)=(None,t) ->Ya3 t bs pl rows n bo arr tx log builder/\ YgD t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcM addr(record_key_size row)a ->exists b len,owns b len/\YC b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YC;rewrite(YoB addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(YBr s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(Ycyu en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(YeDo en fin bs pl rows n bo arr tx log buf cell directory floor false row(Yq item)addr(n2w 1)rv(fun _ _=>False)ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)Member Se Me T K V Fit ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W))ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final&_).
split.
- change(Ya3(Yj t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(YBr fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End Qave.
Module Qavf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QauV QqP Qave QtZ Qaud Qf5 Qo0 Qvz Qel QdB QhV Qcq Qas Qay QbO Qa8 Qau Qat Qbb Qae Qun Qcb Qah QN QT QJ QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YeEU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in let key:=YD bs in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n key)52 ->Ya3 t bs pl rows n bo arr tx log builder/\ YgD t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder key M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Low End Early Globals Domain Byte Around.
pose proof Group as(h&old&fresh&Ptr&_&_&_&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
pose proof Regions as(_&_&_&_&Covered&Disjoint).
assert(DirKeep:forall b len,YeK s hp directory parts records zones b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len D a(L&H).
pose proof(YCS s hp directory parts records zones key 52(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered(proj1 Disjoint) (proj2 Disjoint)b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(Y67 s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(Ye9q s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(YeA0 s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(YeBg s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Full&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Full)as(item&Name&_&Order&Ready&_).
refine(YeDS s t hp hp directory parts parts records zones ceiling item Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf8 s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Ydo s hp item b len Ready Seg)as(L&H).
apply Around;right;lia.
Qed.
Theorem YeEV input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell directory floor ceiling:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_code)s ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->Ya3 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo1 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Ywd input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeBQ s t(YD bs)rv Ms Sk Fit Run)as[(Data&Domain&Byte)|(u&mid&At&Key&Globals&Domain&Byte&Around&Mark&Final&DomainFinal&ByteFinal)].
- exact(YeEU s t bs pl rows n bo arr tx log buf cell directory floor ceiling Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(YeEU s u bs pl rows n bo arr tx log buf cell directory floor ceiling Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr&Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(YeET u mid bs pl rows n bo arr tx log buf cell directory floor ceiling Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked&Done).
pose proof(YI _ _ _ _ Mark Mu)as Mm.
exact(YeEU mid t bs pl rows n bo arr tx log buf cell directory floor ceiling Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End Qavf.
Module Qavg.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavd QJC Qavf Qvz QZU QaC Qa9 Q6h QhA Qacc Qas Qay Qcb Qah Qan Qfn QhJ Qab Qai QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YsY:=(Yh guestFn_get_code).
Theorem YeEW input ctxt s0 k out sys dispatch s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaM dispatch ->reached YaM dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\ (forall a,Yll dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YFk HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(YeES input ctxt s0 k out sys account_entry mid addr lower a bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(Yff _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Ypg code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(YeEV input ctxt s0 k out code_entry post v bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd D Out(reached_trans _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(Yd81 input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YBr post t bs pl rows count bo arr tx log buf cell directory floor ceiling(eq_trans Exit(eq_trans Exit'(Ykd _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qavg.
Module Qavh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QqP QEU Qcq Qas QDm Q7l QhA Qlh QND Qod QjY Qao QaL Qbm Qcb Qan Qay QZ Qab Qai QaV Qah QU QN QT QJ QQ QG Qac QY QaC QZU Qavg Qacc Qvz Qaa Qow Qmm QkG QEB Qck Qag Qdl Qa9 Qba Qcw Qat QbC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Definition Yxo:=local_tail YHy.
Theorem YeEX input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YaM s ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->Ygt s msg bs ->Ydu s child msg ->YgG s(child+n2w 168)%w ->Yal bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yao s msg 152 first ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(YaM,s)=(YdN raised rv,t) ->lower<=clock t ->exists post last YJQ,reached YaM s Yxo post/\ evaluate(Yxo,post)=(YdN raised rv,last) /\Yj t=Yj last/\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YJQ/\ Ya3 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao post msg 152 first/\Ydu post child msg/\ YaW post bs tx msg fence first owns.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yao s child 112 msg)by(split;[apply(Ycn s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YFp raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YFW s msg bs Inputs)Run)as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Yxo,call)=(YdN raised rv,end_))in R.
destruct(YFX raised YaM s call end_ _ _ _ _ _ _ _ ptr rv(proj1 Mc) (Yis(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaW ent bs tx msg fence first owns).
{ change(YaW(Yj ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,YcM ptr 20 a ->exists b len,owns b len/\YC b len a).
{ intros a A;destruct(Yyv bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:YgD ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YBr s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence) (eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeEW input ctxt s0 k out sys s ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaW post bs tx msg fence first owns).
{ change(YaW(Yj post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Ypg post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YBr ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(Observed:forall a,Yll s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yj ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbJ _ _ _ _ Next).
+unfold Yl in*;rewrite Observed;[exact Value|left;unfold YC].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yo by(pose proof(w2n_lt first);lia);lia.
- split;[|exact FinalTables].
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yai _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yl in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(YtQ child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YC.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yo by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qavh.
Module Qavi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QacD QZs QwH Qcq Qvz Qas Qao Qaa Qae QQ QJ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeEY {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yd6q fee,s)=(None,t) ->Ya3 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_&Globals&Words).
pose proof G as(hp&old&fresh&Ptr&A&Limit&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(YeDb s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qavi.
Module Qavj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacE Q5x Qdl QaC Qbl Qau Qa0 QbC Qbh Qa8 Qat Qae QaL QZs Qab QU QZ QJ QQ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeEZ {F}(s t:state 64 F)child tab key bs tx msg fence first owns:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yl s msg 152=Word tab ->YaW s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->exists hp old fresh warm,Yn s hp/\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\ List.Forall2(YaV s tx)tx_rows fresh/\ List.Forall2(YaV s msg)message_access_rows warm/\ Yd6 s hp owns((old++fresh)++warm) /\ List.NoDup(map Yq((old++fresh)++warm)) /\ forall peer b len a,List.In peer((old++fresh)++warm) ->Yq peer<>tab ->YV peer b len ->YC b len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G Run.
destruct(Yd6r s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
destruct G as(hp&old&fresh&warm&Ptr&A&Limit&Bs&Tx&Msg&Top&End&Bg&Tg&Block&Tr&Warm&Group&Unique&Bounds).
destruct(Ybq _ _ _ _ _ Warm(or_introl eq_refl))as(pre&item&post&Found&Row).
pose proof Row as((_&Field) &Width&Stride).
change(Yl s msg 152=Word(Yq item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(InItem:List.In item((old++fresh)++warm)).
{ apply in_or_app;right;rewrite Found;apply in_or_app;right;left;reflexivity. }
pose proof(proj1(proj1 Group item InItem))as Ready.
assert(R:YaD setter hp item).
{ change(YaD(Yj setter)hp item);rewrite Input;exact Ready. }
assert(Ms:mapped setter).
{ change(mapped(Yj setter));rewrite Input;exact M. }
assert(P:Yn setter hp).
{ change(Yn(Yj setter)hp);rewrite Input;exact Ptr. }
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact Block|split;[exact Tr|split;[exact Warm|split;[exact Group|split;[exact Unique|]]]]]].
intros peer b len a InPeer Diff Segment Cell.
pose proof(proj1(proj1 Group peer InPeer))as ReadyPeer.
pose proof ReadyPeer as(Floor&W&Str&Contents).
destruct(YhM _ _ _ _ _ _ Contents Floor Str b len Segment)as(Low&Length&High).
assert(Away:forall c bytes,YV item c bytes ->YU b len c bytes).
{ intros c bytes Chosen.
exact(proj2 Group item peer InItem InPeer ltac:(congruence)b len c bytes Segment Chosen). }
change(memory(Yj t)a=memory(Yj s)a);rewrite Output,<-Input.
exact(Yd7A setter last hp item key(n2w 1)rv b len R Ms P Limit ltac:(now rewrite<-Addr)Key V Low Length High Away SetRun a Cell).
Qed.
End Qavj.
Module Qavk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q5x QacF Qavj Qacc Qdl QaC Qcq Qas Qe3 QdB QkK Qel QjQ Qo0 Qvz QUf QcA Qbl QbG Qa0 QcP QbC Qau Qa8 Qcw Qat Qae QaL QZs Qjq Qvo QaS Qag Qb2 Qab QU QZ QN QJ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YeEa f:=bool_decide(f=strlit "warm_address") ||setter_family f.
Example warm_catalog_globals_checked:forallb(fun k=>forallb(Qag.entry_ok k YeEa)(functions guestAst) &&keeps_key k YeEa delegated_warm) [strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeEb {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory ceiling: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor ceiling ->ceiling<=w2n tab ->mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yl s msg 152=Word tab ->w2n key+20<=dimword 64 -> (forall a,YcM key 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(delegated_warm,s)=(None,t) ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover G(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in*.
set(base:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(Yd6s s t child tab key bs tx msg fence first owns M K Ev Frame Slot G BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
split;[exact Updated|].
destruct(Yd6r s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yj setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaK(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yn(Yj setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YHF(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yn t top)by(change(Yn(Yj t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C&P).
exact(Yap _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->forall a,YC b len a ->memory t a=memory s a)by(intros b len Low Length Below;exact(Yd7B s t child tab key bs tx msg fence first owns hp b len M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YeEZ s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)as(h&os&fs&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Active:Ya3 s bs pl rows n bo arr tx log builder)by(exact(Ypg s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:Yd6 s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R&A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(YqU s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yq r<>tab).
{ destruct(Ybq _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yl s msg 152=Word(Yq selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yq pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yq(old++fresh)++map Yq pre) (map Yq post)(Yq selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h&oq&fq&H&_&_&BoundsBs&BoundsTx&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct(Ye9v s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO)) (fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,YeK s hp directory segments records zones b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(Yn1 s hp directory segments records zones Dir b len D)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1 Reads b len D);lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;left;reflexivity).
assert(IndexReady:YaD t top item).
{ pose proof Ready as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(Yf8 s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(YhM _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj2 Reads item Index Ready b len S);lia|exact C]. }
exists top,segments,records,zones;split.
- exact(Yp7 s t hp top directory segments segments records zones Dir M Domain Byte Top(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+intros high post fresh' H' B' T' G';unfold Yn in H';unfold Yn in Top.
rewrite Top in H';injection H' as<-.
destruct(YqU t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(YeDS s t hp top directory segments segments records zones ceiling item Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End Qavk.
Module Qavl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacG Qavi Qavk Qvz QwH QaC Qdl Qacc Qas Qao QaL QZs QxD Qae Qcw Qat QT QJ QQ QU Qab.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeEc {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 first ->Yao copied msg 152 first ->YaW copied bs tx msg fence first owns ->YgD copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcM key 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(Yld,copied)=(None,last) ->exists warmed fin,reached Yld copied YjU warmed/\evaluate(YjU,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaW warmed bs tx msg fence first owns/\ YgD warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(Ypg copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
refine(Yd7C copied last child first key bs tx msg fence first owns(fun s=>YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) (fun s=>YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence))M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yn mid h)by(unfold Yn;now rewrite Globals).
exact(proj2(YeDb copied mid h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge Before.
pose proof(Ypg s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
exact(proj2(YeEY s t child fee bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Ms Fr Es G Before Charge)).
- intros s t Ms Name Es Ss Field Tables Write Before.
exact(proj2(YeEb s t child first key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write)).
- intros s Before;exact Before.
Qed.
End Qavl.
Module Qavm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qavh Qcq Qas QwH Qvz QaL Qaa Qmm Qao Qbm Qb2 QMu Q9I QZs QacN QacH Qac7 QbU Qlh QxD Qbb Qab QJ QQ QT Qavl Qdl QaC QZ Qae QTX Qba QU Qac.
Open Scope N_scope.
Local Opaque evaluate.
Definition YeEd {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=exists gate ended,reached Yxo s YfL gate/\Yj t=Yj ended/\ Ya gate(strlit "msg")msg/\Yao gate msg 152 first/\ YaW gate bs tx msg fence first owns/\ evaluate(YfL,gate)=(YdN raised rv,ended) /\ ((raised=false/\Yd7F gate ended gate false rv/\ Ya3 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) \/exists end_arm key stop copied last,reached YfL gate Yld copied/\ evaluate(Yld,copied)=(delegation_outcome(if raised then Some rv else None),last) /\ Yj end_arm=Yj last/\Ya copied(strlit "daddr")key/\aligned 3 key/\ w2n key+24<=w2n stop/\ YaW copied bs tx msg fence first(Yaj owns key stop) /\ Ya3 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao copied msg 152 first/\Ydu copied child msg/\Yd7F gate ended end_arm raised rv/\ (raised=false ->exists warmed fin,reached Yld copied YjU warmed/\evaluate(YjU,warmed)=(None,fin) /\ Yj last=Yj fin/\Ya warmed(strlit "daddr")key/\ YaW warmed bs tx msg fence first(Yaj owns key stop) /\ YgD warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Theorem YeEe {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YH child ->Ydu s child msg ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yao s msg 152 first ->YaW s bs tx msg fence first owns ->evaluate(Yxo,s)=(YdN raised rv,t) ->YeEd s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold YeEd.
change(evaluate(Yd2f,s)=(YdN raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd2f s YfL gate/\ Ya gate(strlit "msg")msg/\Yj gate=Yj s/\ evaluate(YfL,gate)=(YdN raised rv,ended) /\Yj t=Yj ended).
{ destruct raised;[eapply Yd6j|eapply YLf]; [exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya3 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya3(Yj gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YBr s gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yao gate msg 152 first).
{ change(Yao(Yj gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydu gate child msg).
{ change(Ydu(Yj gate)child msg);now rewrite Frame. }
assert(WarmGate:YaW gate bs tx msg fence first owns)by(change(YaW(Yj gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]].
destruct(YIv gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)as[(Normal&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yn copied stop)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yn in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbJ _ _ _ _ At)as Domain.
pose proof(QTX.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YeDb gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yao copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yl;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YMs gate copied child bs tx msg fence first owns hp stop Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yao copied child 168 first).
{ split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(YeEc copied last child hp bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yaj owns hp stop) (fun b len Own=>or_introl(Cover b len Own))Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(YsX hp stop owns Al Room).
Qed.
End Qavm.
Module Qavn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg QJC QacC QacN QEQ QZs QaC QbU Qas Qay QhA Qa9 Qcb Qah QaV QJ Qac QN QT QU QQ QG QY Qab Qai Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Theorem YeEf input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaM dispatch ->reached YaM dispatch YjU warmed ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yaj base key stop in Yt0 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjU,warmed)=(None,fin) ->exists post last,reached YjU warmed Ypd post/\ evaluate(Ypd,post)=(None,last) /\Yj fin=Yj last/\clock fin=clock last/\ Yt0 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root YjU warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YsX key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YFk bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ex eq_refl Catalog)as Before.
destruct(YeEW input ctxt s0 k out sys dispatch ex ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) (fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
exact(YFk bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End Qavn.
Module Qavo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QavK Qvz Qb2 QacK QacM Qace QacC QhA Qca Qao Qaa Q2s ProtectedGlobal Qa2 QZ Qdl QaC Qas Qae Qab Qai QaP Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";Yag false].
Example delegated_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 0)Ypd)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example final_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 6)Yf1)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:Yd9 child.
Hypothesis Fr:YH child.
Hypothesis Link:Yl en child 112=Word msg.
Local Lemma dispatch_catalog_message_frame(s t:state 64 F)p res depth:forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->reached YaM en p s ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(p,s)=(res,t) -> (forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) -> (forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(YbN k _(YbK k depth)p(Check k In)s t _(YJ _ _(proj1 M)_ _ At)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(YeDi s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover(path_mapped _ _ _ _ M At)G Bound Ptr Top Domain Byte(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.
Theorem YeEg(s t:state 64 F):reached YaM en Ypd s ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ypd,s)=(None,t) ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(Yd7N en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem YeEh(start s t:state 64 F)lower rv:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaM en ->reached YaM en Yf1 s ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yf1,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(Yd7Q start en s t lower child bs tx msg fence first owns rv Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(YT7 start en s t lower child msg rv a Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End Qavo.
Module Qavp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavm Qavn Qavo Qavh Qvz Q7e Q2s Qca Qao Qbm QhA QaC Qdl QbU Qas Qa9 Qay Qcb Qah Qaw QZ Qan Qai QaV Qab Qac QN QT QJ QQ QG QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeEi input ctxt s0 k out sys dispatch ended post resumed lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaM dispatch ->reached YaM dispatch Yxo post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yl dispatch child 112=Word msg ->evaluate(YaM,dispatch)=(Some(panSem.Return rv),ended) ->Yj ended=Yj resumed -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->YeEd post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->YaW ended bs tx msg fence first base/\ YgD ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:Yd9 child).
{ apply Ylv;rewrite<-(proj2 Md);apply(Ycn dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaP _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaM dispatch Yf1 s ->YaW s bs tx msg fence first base ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yf1,s)=(Some(panSem.Return rv),last) ->YaW ended bs tx msg fence first base/\ YgD ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ intros s At Tables Catalog Final.
destruct(YeEh dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split.
- change(YaW(Yj ended)bs tx msg fence first base);now rewrite Frame.
- exact(YBr last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before). }
destruct Cases as[(_& (At&Eval) &Group&Catalog)| (end_arm&key&stop&copied&result&Copied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&Message&Handle& (AfterArm&Eval) &Warm)].
- exact(Observe gate(reached_trans _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaP _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(YeEf input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)as(done_&tail&At&Tail&TailFrame&_&Tables&Code).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yaj base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YeEg dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
apply(Observe end_arm(reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval].
+change(YaW(Yj end_arm)bs tx msg fence first base);rewrite Frame.
exact(YB7 tail bs tx msg fence first owns base Cover AfterTables).
+exact(YBr tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End Qavp.
Module Qavq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import QET QavL Qdl Qb2 Qvz QaC Qas QaG Qbs Qae Qfv QaH QTX Qab Qba QT QJ QQ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeEj {F}(after finish final:state 64 F)child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YC0 false after finish final(ValWord child) ->YF finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->YaW finish bs tx msg fence first owns ->YgD finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\ YF launch child/\ YaW launch bs tx msg fence first owns/\ YgD launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish.
Proof.
intros Cover(launch&At&Data&Run)Child M Domain Byte Tables Catalog.
pose proof(f_equal fst Data:memory launch=memory finish)as Mem.
pose proof(f_equal snd Data:globals launch=globals finish)as Names.
assert(Dom:memaddrs launch=memaddrs finish)by(rewrite(YbJ _ _ _ _ At);symmetry;exact Domain).
assert(Order:be launch=be finish)by(rewrite(QTX.reached_byte_order _ _ _ _ At);symmetry;exact Byte).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Top:Yn launch hp)by(unfold Yn;now rewrite Names).
assert(Frame:table_heap_frame finish launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
intros;now rewrite Mem. }
destruct(YeDl finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover M Tables Catalog Frame(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names) (f_equal(fun g=>FLOOKUP g(Yag false))Names))as(Warm&Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold YF;now rewrite Names|]]].
exact(conj Warm(conj Before Mem)).
Qed.
End Qavq.
Module Qavr.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Qavm QacI Q7e QxD Qvz QwH QaC Qas Qdl Qae Qac QQ QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeEk {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YeEd s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M(gate&ended&Here&Exit&Name&First&Warm&Guard&Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
split.
- change(YaW(Yj t)bs tx msg fence first owns).
rewrite Exit;exact(Yd7K gate ended rv bs tx msg fence first owns Mg Warm Guard).
- destruct Cases as[(Bad&_)|(end_arm&key&stop&copied&last&At&Tail&End&Addr&Align&Room&Group&Block&Catalog&_&_&Back&_)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Yld,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd7J copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
pose proof(f_equal snd Data:globals last=globals copied)as Globals.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof Group as(h&old&fresh&ws&Ptr&Al&High&_).
assert(Top:Yn last h)by(unfold Yn;rewrite Globals;exact Ptr).
pose proof(proj2(YeDb copied last h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mc Block Catalog Ptr Top Al(conj(N.le_refl _)High)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(YBr last t bs pl rows n bo arr tx log buf cell directory floor _(eq_trans Exit End)Last).
Qed.
End Qavr.
Module Qavs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qao Qaa QZ Qeo QaG QadX Qak Qam QaN QaI QaP QaD QaA QJ Qf9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->YmY s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->YmY t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbQ _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yl in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QadZ Qa2 QdZ.
Lemma heap_away_child child a:YH child ->w2n a<scratchStart ->forall i,i<=200 ->a<>(child+n2w i)%w.
Proof. intros(L&Bound&_)Low i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(change(w2n child+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma YeEl {F}(s t:state 64 F)child a:mapped s ->YH child ->YF s child ->w2n a<scratchStart ->evaluate(YdCd,s)=(None,t) ->locals t=locals s/\YF t child/\memory t a=memory s a.
Proof.
intros M Fr Ev Low Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&_&L&Body&_& ->).
assert(D:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->;split;[reflexivity|].
set(en:=set_locals ls(dec_clock s))in*.
destruct(YDN en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L0).
destruct(YDN en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill&S).
assert(Check:call_global_check(strlit "ev")(preserves_key(strlit "ev")0)(Yh guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[change(YF mid child);unfold YF;rewrite(YbN _ _(YbK _ 0)_ Check en mid _(proj1 M)Body);exact Ev|].
apply(Yayd en mid child left spill v Ev L0 S Body);intros i I;apply(heap_away_child child a Fr Low);destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma YeEm {F}(s t:state 64 F)child err a:mapped s ->YH child ->YF s child ->Ya s(strlit "perr")err ->w2n a<scratchStart ->evaluate(YdCe,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Low Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&A&L&Body&_& ->).
assert(D:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Err;rewrite Err in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YDN en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L0).
destruct(YDN en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent&S).
apply(Yaye en mid child spent left err v Ev eq_refl S L0 Body);intros i I;apply(heap_away_child child a Fr Low);destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma YeEn {F}(s t:state 64 F)child msg bank err rv a:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->w2n a<scratchStart ->a<>(msg+n2w 48)%w ->evaluate(YyD,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Away Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir"))) (Seq(Store(YfH(strlit "ev")200)(Const(n2w 0)))(Seq YdCd(Seq YdCe YdCh))),s)= (Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaE a b st t rv eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaE a b st t rv eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaE a b st t rv eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaE a b st t rv eq_refl End)as(last&Halt&Restore)end.
destruct(Ybm _ _ _ _ First)as(Lu&Gu),(Ybm _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YbQ _ _ _ _ _ _(Ybg s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_&_&Wu).
destruct(YbQ _ _ _ _ _ _(YdJ u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_&_&Wy).
pose proof(YI _ _ _ _ First M)as Mu;pose proof(YI _ _ _ _ Second Mu)as My.
destruct(YeEl y z child a My Fr Ey Low Refill)as(Lz&Ez&Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YeEm z last child err a(YI _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(Ybkk YdCh last a(proj1(YI _ _ _ _ Halt(YI _ _ _ _ Refill My))) (fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdCh eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy,Wu;[reflexivity|exact Away|apply(heap_away_child child a Fr Low);lia].
Qed.
End Qavs.
Module Qavt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qao QZ Qeo QaG QadX QaI QaP QaD QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->YmY s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->YmY t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbQ _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yl in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QadZ QacJ Qdl Qae Qac Qa2 Qavs Qab Qdg QadX QadY Qada QFJ Qai.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)YyD)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeEo {F}(s t:state 64 F)child bs tx msg fence first owns bank err rv:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->owns fence(w2n first-w2n fence) ->YaW s bs tx msg fence first owns ->evaluate(YyD,s)=(Some(panSem.Return rv),t) ->YaW t bs tx msg fence first owns.
Proof.
intros M Fr Ev Msg Bank Err Reg G Run;pose proof G as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof cleanup_table_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbN k _(YbK k 4)YyD Checks s t _(proj1 M)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yd7L s t bs tx msg fence first owns hp hp[48]_ Reg G H _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- intros i[<-|[]];lia.
- unfold Yn;rewrite Keys by(cbn;tauto);exact H.
- intros a Bound Away;exact(YeEn s t child msg bank err rv a M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) (Away 48(or_introl eq_refl))Run).
Qed.
Theorem YeEp {F}(start h t:state 64 F)lower child bs tx msg fence first owns rv:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start YkP h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YBm h ->owns fence(w2n first-w2n fence) ->YaW h bs tx msg fence first owns ->evaluate(YkP,h)=(Some(panSem.Return rv),t) ->YaW t bs tx msg fence first owns.
Proof.
intros M B U P At Time Fr Ev Msg Snap Reg G Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdCc start h lower M B U P At Time)as(other&bank&_&_&Bank).
destruct(YdCb h t _ Run)as(err&Err).
destruct(YdCa h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaE journal_call YyD h t _ eq_refl End)as(u&Call&Rest).
destruct(YdCk h u(proj1 Mh)Snap Call)as(Frame&Names).
assert(Gu:YaW u bs tx msg fence first owns)by(change(YaW(Yj u)bs tx msg fence first owns);now rewrite Frame).
apply(YeEo u t child bs tx msg fence first owns bank err rv(YI _ _ _ _ Call Mh)Fr);try assumption.
- change(YF(Yj u)child);now rewrite Frame.
- unfold Ya;rewrite Names;exact Msg.
- unfold Ya;rewrite Names;exact Bank.
- unfold Ya;rewrite Names;exact Err.
Qed.
End Qavt.
Module Qavu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qavs QadY QadX Qada QFJ Qdg QaG Qai Qao Qa2 ProtectedGlobal QU QaD QG QQ Qac QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeEq {F}(start h t:state 64 F)lower child msg rv keys:forallb(fun k=>call_global_check k(preserves_key k 4)YyD)keys=true ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start YkP h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YBm h ->evaluate(YkP,h)=(Some(panSem.Return rv),t) -> (forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\ (forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
Proof.
intros Check M B U P At Time Fr Ev Msg Snap Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdCc start h lower M B U P At Time)as(other&bank&_&_&Bank).
destruct(YdCb h t _ Run)as(err&Err).
destruct(YdCa h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaE journal_call YyD h t _ eq_refl End)as(u&Call&Rest).
destruct(YdCk h u(proj1 Mh)Snap Call)as(Frame&Names).
pose proof(YI _ _ _ _ Call Mh)as Mu.
split.
- intros k I;rewrite forallb_forall in Check.
rewrite(YbN k _(YbK k 4)YyD(Check k I)u t _(proj1 Mu)Rest).
now rewrite(f_equal(@globals _ _)Frame:globals u=globals h).
- assert(Evu:YF u child)by(change(YF(Yj u)child);now rewrite Frame).
assert(Msgu:Ya u(strlit "msg")msg)by(unfold Ya;now rewrite Names).
assert(Banku:Ya u(strlit "prep_reservoir")bank)by(unfold Ya;now rewrite Names).
assert(Erru:Ya u(strlit "perr")err)by(unfold Ya;now rewrite Names).
intros a Older Away;rewrite(YeEn u t child msg bank err rv a Mu Fr Evu Msgu Banku Erru Older Away Rest).
now rewrite(f_equal(@memory _ _)Frame:memory u=memory h).
Qed.
End Qavu.
Module Qavv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qavt Qavu QavK Qvz QaC Qas Qb2 Qai QaG QadX Qdg QFJ Qae Qao Qaa Qdl Qa2 ProtectedGlobal QU QG QQ Qac QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Definition YeEr:=[strlit "heap_ptr";strlit "bal_accounts";Yag false].
Example cleanup_checks_catalog:forallb(fun k=>call_global_check k(preserves_key k 4)YyD)YeEr=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeEs {F}(start h t:state 64 F)lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first rv owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start YkP h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YBm h ->YaW h bs tx msg fence first owns ->YgD h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YkP,h)=(Some(panSem.Return rv),t) ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(YeEp start h t lower child bs tx msg fence first owns rv M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(YeEq start h t lower child msg rv YeEr cleanup_checks_catalog M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&MsgTop&FirstEnd&_).
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YeDi h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Mh Group Catalog Ptr Top Dom Byte(Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left))_).
intros a Older Away;apply Words.
+change(w2n hp<=scratchStart)in Hi;lia.
+intro Eq;subst a;rewrite Yo in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qavv.
Module Qavw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavS Qcc Qas QqK QAw QbV QaH QfV QcU Qfn Qbe Qcb Qai QaD Qab QU QN QT QJ Qaf QQ QG Qac QY Qah Qaw Qbs QbL Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QbV QXB QavI Qbg QIS Qav QJk.
Local Definition outside_incorporation:=outside_names(strlit "process_unchecked_system_transaction"::YCj).
Local Lemma YeEt {F} mark p(sys s t:state 64 F):forallb(YaF mark outside_incorporation)(functions guestAst)=true ->forallb(YaF(fun q=>negb(separated mark outside_incorporation q))(outside_names YCj))(functions guestAst)=true ->excludes_site(fun q=>negb(separated mark outside_incorporation q))(outside_names YCj)(Yh guestFn_process_unchecked_system_transaction)=true ->mark p=true ->code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->reached(Yh guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_unchecked_system_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside_incorporation q=true).
{ intros q u At;pose proof(YaU(fun q=>negb(separated mark outside_incorporation q)) (outside_names YCj)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside_incorporation p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdZJ mark outside_incorporation Closed root sys p s(YVJ mark outside_incorporation Closed root sys p s C Safe A Live)Hit C p t(YVJ mark outside_incorporation Closed root sys p t C Safe B Live)Hit)).
Qed.
Example incorporate_once_checks:forallb(YaF YKu outside_incorporation)(functions guestAst)=true/\ forallb(YaF(fun q=>negb(separated YKu outside_incorporation q))(outside_names YCj))(functions guestAst)=true/\ excludes_site(fun q=>negb(separated YKu outside_incorporation q))(outside_names YCj)body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeEu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv before packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YeJ before ->Ya before(strlit "out")packet ->w2n arr+128<=w2n packet/\w2n bs+80<=w2n packet.
Proof.
intros D start Out Site U P Cut Run S CellFit Seen Held.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeED input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yff _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfD val Shape)as(packet0& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YeDe wrapper returned msg ptr packet0(proj1 Mw)Message Region Field Lo R)as(proc&mid&child&post&ended&stop&_&_&_&_&_&_&_&_&MsgEnd&_).
rewrite system_tail_shape in Post,Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(pre&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct incorporate_once_checks as(One&Two&Three).
pose proof(YeEt YKu YeJ sys _ before One Two Three eq_refl(YJ _ _(proj1 M)_ _ At)Next Seen)as<-.
unfold Ya in Held;rewrite YaT in Held;injection Held as<-.
destruct Warm as(h&os&fs&ws&_&_&_&BsEnd&TxEnd&Fence&_).
lia.
Qed.
End Qavw.
Module Qavx.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIS Qbg QJk Qavw QXB QaH.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YeEv(p:prog 64):=match p with|Seq(If _(Raise k _)panLang.Skip)(Seq panLang.Skip(Dec _ _ _(Dec _ _ _(DecCall _ _ f _ _))))=>bool_decide(k=strlit "EvmErr") &&bool_decide(f=strlit "frame_open") |_=>false end.
Local Abbreviation bad:=(fun p=>negb(separated YeEv Y38 p)).
Example process_entry_unique_checks:forallb(YaF YeEv Y38)(functions guestAst)=true/\ forallb(YaF bad(outside_names YCj))(functions guestAst)=true/\ excludes_site bad(outside_names YCj)body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeEw {F}(s x y:state 64 F):code s=Yi ->reached body s Yco x ->reached body s Yco y ->x=y.
Proof.
destruct process_entry_unique_checks as(Closed&Scopes&Body).
exact(YdZc YeEv Yco s x y Closed Scopes Body eq_refl).
Qed.
End Qavx.
Module Qavy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT QavX Qcc Qcq Qas QDm QfG Qfv QZ QaH Qa9 Qcb Qai Qab QaV Qah QU QN QT QJ QQ QG Qac QY Qavp QaC Qdl QbU Qvz QaL Qmm Qow Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qavx Qnh Qan Qa9 QaV.
Definition YeEx {F}(sys:state 64 F)lower bs pl rows n bo arr cell(protect:word 64->Prop):Prop:=forall after last frame msg te tx log buf directory floor fence first target owns, (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->Ya sys(strlit "target")target ->Yl after msg 24=Word target ->w2n YG<=w2n bs ->Yal bs tx ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl after frame 112=panSem.Word msg ->Yhv after msg te ->Yao after msg 152 first ->Ydu after frame msg ->Ygt after msg bs ->Ya3 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YaW after bs tx msg fence first owns ->YgD after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->forall a,protect a ->w2n a+8<=w2n msg ->memory last a=memory after a.
Theorem YeEy input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(protect:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->YeEx sys lower bs pl rows n bo arr cell protect ->forall en end_ frame msg,reached body sys Yco en ->evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),end_) ->Ya en(strlit "msg")msg ->forall a,protect a ->w2n a+8<=w2n msg ->memory end_ a=memory en a.
Proof.
intros D start Out Site U P Cut Run S CellFit Preserve en end_ frame message Enter Call Arg a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(YeEF input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Yco process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEL input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
assert(CutTail:lower<=clock tailfin).
{ pose proof(YaP _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:Yl after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(en=process)by(exact(YeEw sys en process(proj1(path_mapped _ _ _ _ Mo Site))Enter Body));subst en.
rewrite Call in Process;injection Process as<- <-.
unfold Ya in Name;rewrite Arg in Name;injection Name as<-.
change(memory(Yj end_)a=memory process a);rewrite MidFrame.
change(memory tailfin a=memory process a).
rewrite(Preserve after tailfin frame message te tx log buf directory floor fence first target owns Cover(reached_trans _ _ _ _ _ _ Body TailAt)Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env(FirstChild First)Handle Recipient Ga Wa Ca a Protected Low).
apply BeforeBlock;exact Low.
Qed.
End Qavy.
Module Qavz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT QavZ Qas QDm QfG Qfv QhA Qlh QET QZ QaH Qa9 Qai Qab QaV Qah QU QN QT QJ QQ QG Qac QY Qavp QaG Qaw QaC Qdl Qvz QaL Qmm QA0 QkG Qow Qaa Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qavx Qa9 QaV Qavy Qao Qavu QaG.
Theorem YeEz input ctxt s0 k sys lower bs pl rows n bo arr cell(protect:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,protect a ->memory t a=memory s a) -> (forall raised s t val child msg tx log buf directory floor fence first target owns, (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached body sys YaM s ->evaluate(YaM,s)=(YdN raised val,t) ->lower<=clock t ->Ya sys(strlit "target")target ->Yl s msg 24=Word target ->YH child ->YF s child ->Yao s msg 152 first ->YgG s(child+n2w 168)%w ->Yl s child 112=Word msg ->Ygt s msg bs ->Ydu s child msg ->Yal bs tx ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->forall a,protect a ->w2n a+8<=w2n msg ->memory t a=memory s a) ->YeEx sys lower bs pl rows n bo arr cell protect.
Proof.
intros D start Sys U P Prepared Dispatch s t child msg te tx log buf directory floor fence first target owns Cover At Run Time Target TargetWord Sponge Order Floor BufLo BufFit Child Msg Layout Link Empty First Handle Inputs Group Tables Catalog a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as From.
pose proof(path_mapped _ _ _ _ M From)as Ms.
assert(Normal:forall finish,YC0 false s finish t(ValWord child) ->YF finish child ->memory finish a=memory s a ->memory t a=memory s a).
{ intros finish(post&Site&Equal&Ready)Ev Same.
assert(Active:YF post child)by(unfold YF;rewrite(f_equal snd Equal:globals post=globals finish);exact Ev).
rewrite(Prepared post t child(reached_trans _ _ _ _ _ _ At Site)Active Ready Time a Protected), (f_equal(fun pair=>fst pair a)Equal:memory post a=memory finish a);exact Same. }
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEO s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns Ms Layout Link Empty Inputs Handle Cover Tables Catalog Run)as[Skip|(raised&dispatch&ended&val&finish&Enter&Eval&End&Journal&Ev&Slot&Recip&HandleD&Gr&Warm&Scans&Leaf&Active&Stable&depth&Prep&Depth&Same&DepthDispatch&Frame)].
- exact(Normal s Skip(proj1(proj2 Layout))eq_refl).
- assert(Dmem:memory dispatch=memory s).
{ change(memory(Yj dispatch)=memory s);rewrite Frame;exact(f_equal fst Same). }
pose proof(YaP _ _ _ _ Enter)as Limit;rewrite Run,Eval in Limit;cbn[snd]in Limit.
assert(Tgt:Yl dispatch msg 24=Word target)by(unfold Yl;rewrite Dmem;exact TargetWord).
assert(SlotOrder:YgG dispatch(child+n2w 168)%w).
{ apply(Yu0 start s depth dispatch lower child _ M(Yac _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ From Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Layout Depth Same DepthDispatch).
destruct(YtQ child(proj1 Layout))as(High&_);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Dispatch raised dispatch ended val child msg tx log buf directory floor fence first target owns Cover(reached_trans _ _ _ _ _ _ At Enter)Eval ltac:(lia)Target Tgt(proj1 Layout)Ev(Leaf First)SlotOrder Slot Recip HandleD Order Floor BufLo BufFit Warm Scans a Protected Low)as Kept.
assert(Fin:memory finish a=memory s a).
{ change(memory(Yj finish)a=memory s a);rewrite End;change(memory ended a=memory s a);now rewrite Kept,Dmem. }
destruct raised;[|exact(Normal finish Journal Active Fin)].
destruct Journal as(h&last&Visit&HF&EvalH&Tail&Names&Snap).
pose proof(YaP _ _ _ _ Visit)as HTime;rewrite Run,EvalH in HTime;cbn[snd]in HTime.
pose proof(evaluate_clock _ _ _ _ EvalH)as StartH.
assert(Ah:YF h child)by(change(YF(Yj h)child);now rewrite HF).
assert(Mh:Ya h(strlit "msg")msg)by(unfold Ya;now rewrite Names).
destruct(YeEq start h last lower child msg(ValWord child) []eq_refl M(Yac _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ From Visit)ltac:(lia) (proj1 Layout)Ah Mh(Snap Stable)EvalH)as(_&Words).
pose proof Tables as(hp&os&fs&ws&_&_&High&_&_&_&Room&Fit&_).
change(w2n hp<=scratchStart)in High.
change(memory(Yj t)a=memory s a);rewrite Tail;change(memory last a=memory s a).
rewrite(Words a ltac:(lia)ltac:(intros E;subst a;rewrite Yo in Low by(pose proof(w2n_lt hp);lia);lia)).
change(memory(Yj h)a=memory s a);rewrite HF;exact Fin.
Qed.
End Qavz.
Module Qaw0.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIS QaW QG Qbg QJk Qh9.
Definition YeF0(p:prog 64):=match p with|Seq(Call _ f _)_=>bool_decide(f=strlit "execute_block") |_=>false end.
Definition YeF1:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt"]).
Example execute_suffix_unique_check:forallb(YaF YeF0 YeF1)(functions guestAst)=true/\ YeM(fun p=>negb(separated YeF0 YeF1 p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeF2 {F}(start s t:state 64 F):code start=Yi ->reached QG.entry_call start Yzw s ->reached QG.entry_call start Yzw t ->s=t.
Proof.
intros C A B;destruct execute_suffix_unique_check as[Closed Static].
exact(YdZK _ _ Closed QG.entry_call start Yzw s t C Static eq_refl A B).
Qed.
End Qaw0.
Module Qaw1.
Import Qab Qbe Qdc Qai.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QY Qgy Qg4 QbH QaX QG.
Import SourceSemantics.
Import QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcH Qbp Qak Qhf QaD QbY QeV QaZB QaZ8 Qdb Qef Qfz Qcb QaM QZ.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F)si pl bs:Ya entry(strlit "si")si ->Ycwv entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached Yi8 entry(Yh guestFn_process_unchecked_system_transaction)sys ->exists s rows n,reached Yi8 entry Yas s/\reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys/\ Yj s=Yj entry/\withdrawal_inputs s pl rows n bs.
Proof.
intros Si(Obj&rows&n&Rslot&Nslot&Rlow&End)Bs Gap Size Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v|- _=>destruct(Yg4 _ _ _ Read)as(w& ->);destruct(YMJ _ _ _ _ Read)as(x&X&W);unfold Ya in X;rewrite Si in X;injection X as<-;unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
destruct(Ya5 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply Yat;[discriminate|apply YaT]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import Qgt Qay QaiO Qaw0.
Theorem YeF3 input ctxt s0 k sys lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya sys(strlit "target")target ->exists s hdr pl rows n bs,w2n target+16<=w2n pl/\reached QG.entry_call start Yas s/\reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys/\ YaK(w2n hdr)(globals s) /\YcB s hdr/\w2n bs<=w2n hdr/\withdrawal_inputs s pl rows n bs/\w2n(YD bs)+64<=w2n hdr/\YsG s bs.
Proof.
intros D start Sys Cut Prior Saved Target.
destruct(Ycx1 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Visit&Next&Floor&T&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
destruct(YdZF input ctxt s0 k sys lower target D Sys Target Cut Prior Saved)as(s' &si' &unused_pl&unused_bs&unused_hp&_&_&Visit' &_&Slot&Front' &Bound&_).
assert(s'=s)by(exact(YeF2 start s' s(evaluate_decls_functions _ guestAst s0 D)Visit' Visit));subst s'.
unfold Ya in Slot;rewrite Si in Slot;injection Slot as<-.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YJ _ _ Cs _ _ Visit)as C.
change(reached(Seq Yo6 YavJ)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi8,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in*end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start Yi8 entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out&rows&n&R&Rsys&Eq&W).
exists out,hdr,pl,rows,n,bs;split;[lia|];split;[exact(reached_trans _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(YsG(Yj out)bs);rewrite Eq;exact Group]]]]]]].
+change(YaK(w2n hdr)(globals(Yj out)));rewrite Eq;exact Floor.
+change(YcB(Yj out)hdr);rewrite Eq;exact T.
- pose proof(YaU _ _(proj1 header_excludes_system)YavJ _ _ sys(YfB _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qaw1.
Module Qaw2.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ Qgy Qg4 QbH QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU QcH Qbp Qac Qhf QaJ Qar QbY QeV QaY5 Qcb Qci Qai QBy Qtb QaZD Qfz QGg Qaa Qad QaXK QaL.
Import alignment.
Import Qjd.
Import Qgt Qay Qaw1.
Theorem YeF4 input ctxt s0 k sys lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya sys(strlit "target")target ->exists t hdr bo hp fp sp pl rows n bs,w2n target+16<=w2n pl/\reached QG.entry_call start YsO t/\reached YsO t(Yh guestFn_process_unchecked_system_transaction)sys/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaI t hp fp sp/\YbA hp fp sp/\YcB t hdr/\w2n bs<=w2n hdr/\withdrawal_inputs t pl rows n bs/\Yao t bo 64(n2w 0) /\w2n(YD bs)+64<=w2n hdr/\YsG t bs.
Proof.
intros D start Sys Cut Prior Saved Target;destruct(YeF3 input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s&hdr&pl&rows&n&bs&Earlier&At&R2&Floor&T&Below&W&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ eapply(Yli Yim start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yac _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtK(Seq Yqv YsO))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtK _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yqv _ _ sys(YfB _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtK,_)=(None,_),B:evaluate(Yqv,_)=(None,_) |- _=>destruct(YctX _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab);pose proof(YcxC _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia)W A B)as Wt;destruct(YcxB _ _ _ hdr bo fp sp Ms P O Low A B)as(_&_&Keep)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yab bo(n2w 88)));lia).
assert(Z:Yl t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(YtK,s)=(None,?allocated),Clear:evaluate(Yqv,?allocated)=(None,t) |- _=>destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);exact(Ycth allocated t bo(proj1(YI _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yao t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yo;lia).
apply Y5G;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:YsG t bs).
{ apply(Yclg s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End Qaw2.
Module Qaw3.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qbp Qac Qhf QaJ QbY QeV QhF Qb8 QeB Qid Qjg Qix Qjj Qi9 Qfz Qgd Qgt Qay Qaw2.
Theorem YeF5 input ctxt s0 k sys lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya sys(strlit "target")target ->exists b hdr bo arr pl rows n bs,w2n target+16<=w2n pl/\reached QG.entry_call start YaO b/\reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys/\YJL b hdr bo/\w2n bo+88<=w2n arr/\Yph b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs/\w2n(YD bs)+64<=w2n hdr/\YsG b bs/\YUh b(w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved Target;destruct(YeF4 input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s&hdr&bo&hp&fp&sp&pl&rows&n&bs&Earlier&At&From&Bo&Low&Room&P&O&Tab&Below&W&Zero&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YJL s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:Yph s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(Ycvx s sys bo Ms F0 From)as(u&First&Ru&Fu).
destruct(Ycvz u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v&arr&Second&Rv&Gap&Fv).
pose proof(reached_trans _ _ _ _ _ _ First Second)as Both.
destruct(Ycw0 v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb&Third&Rb&Fb).
pose proof(reached_trans _ _ _ _ _ _ Both Third)as ReachB.
destruct(YcxA _ s sys hdr bo Ms L From)as(b&B&Next&Kept& (Pl&Bs&Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(Ycx3 s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:YsG b bs).
{ apply(Yclg s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(Ycw2 s b bb(proj1 Ms)B ReachB)as Eq;subst bb.
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yctf start b lower M(Yac _ _ _ D)Prior Saved Full ltac:(pose proof(Yay _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPl _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPl,_)=(None,_) |- _=>pose proof(Yctg _ _ hdr bo Mb A Kept H)as Layout;pose proof(Ycw3 _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(YcxE _ _ _ Mb A(proj1(proj2(proj2 Fb)))H)as(Builder&lo&Limit&Pt&Bt&Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with YUh ?st _=>set(post:=st)in*end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(Ycx3 b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:YsG post bs)by(apply(Yclg b post bs Gb Dom);intros;apply Kt;lia).
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfB _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End Qaw3.
Module Qaw4.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qai1 Qjb QuP Qa5 QcY Qag ProtectedGlobal QU Qai Qah Qaw Qab QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qaw3 Qk7 Qb8 Qan.
Theorem YeF6 input ctxt s0 k b sys p s pl target lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached QG.entry_call start body sys ->Ya sys(strlit "target")target ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached body sys p s ->exists nib,FLOOKUP(globals s)YaG=Some(ValWord nib) /\ w2n nib+64<=w2n target/\w2n YG<=w2n target/\w2n target+16<=w2n pl.
Proof.
intros D start Beacon Local Root T Cut U P At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YeF5 input ctxt s0 k sys lower target D Root Cut U P T)as(b' &hdr&bo&arr&pl' &rows&n&bs&Earlier&Visit&_&_&_&_& (Pl&_) &_).
assert(b'=b)by(exact(Yfo start b' b(proj1 M)Visit Beacon));subst b'.
unfold Ya in Pl;rewrite Local in Pl;injection Pl as<-.
destruct(Y68 start sys target M(Yac _ _ _ D)Root T)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(YlT _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(Yai _ _(proj1 nibble_key_checked)body sys p s Cs ltac:(vm_compute;reflexivity)At)), (proj2(Yai _ _(proj1 nibble_key_checked)YD8 post _ _ Cp ltac:(vm_compute;reflexivity)Post)).
exact Nib.
Qed.
End Qaw4.
Module Q5y.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY Qgy QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf Qan QbY Qb8 Qfz QcJ QdW QdG Qab Qay QfU Qau Qcg Qfw QbG.
Import alignment.
Import QhY QoN QdB Qeu QeN Qay Qan.
Theorem YeF7 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists b first bo arr pl rows n bs,reached QG.entry_call start YaO b/\ reached YaO b(Yh guestFn_process_unchecked_system_transaction)first/\ Yj first=Yj b/\(first=sys \/Y28 Yk7 b Yon first sys) /\ YFw first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\ YIA first bs pl rows n bo arr/\ exists hp directory parts buf,YcW first hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\ Yw3 directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\ w2n arr+128<=w2n hp/\ FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\ Y5d first hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\ YcL parts(fun _=>False)(fun _ _ _ _=>False)bs 80/\ YcL parts(fun _=>False)(fun _ _ _ _=>False)buf 64/\ YcL parts(fun _=>False)(fun _ _ _ _=>False)(YD bs)52/\ forall cell,w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->YcL parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros D start Sys Cut U P.
destruct(Ycxi input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(Ym4 input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(Ycxr b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_&_&_&_&Rlow&Rhi&_);pose proof(proj1(proj2 Group))as Gap.
pose proof J as(hp&key&log&owner&tab&_&_&_&_&_&_&_&After&_).
pose proof(Ye4d first bs pl rows n bo arr ltac:(lia)ltac:(lia)Builder Prepared)as Indexed.
destruct(YeA3 first bs pl rows n bo arr ltac:(lia)Gap ltac:(lia)Prepared)as(front&directory&last&buf&Catalog).
exists b,first,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact Indexed|]]]]]]].
exists front,directory,(Q4K.Y7J directory last front),buf;exact Catalog.
Qed.
End Q5y.
Module QYj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcJ QJ QN QT Qab Qan Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qcq Qas Qau QbO Qbh QdB Qat Qfw Qae Qan Qa8 QaP Qmu Qbl.
Lemma YeF8 {F}(s:state 64 F)bs rows members spec:List.Forall2(YaV s bs)rows members ->List.In spec rows ->exists r,List.In r members/\YaV s bs spec r.
Proof.
intros P;induction P as[|q r qs rs B Rest IH];intros In;[contradiction|].
destruct In as[<-|In];[exists r;auto using in_eq|].
destruct(IH In)as(item&I&R);exists item;split;[now right|exact R].
Qed.
Theorem YeF9 {F}(s:state 64 F)bs pl rows n bo arr tx log buf hp:Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn s hp ->w2n YG<=w2n bs -> (forall b k,journal_output_regions(YD bs)log bo arr b k ->YU b k bs 80) ->exists tab,Yzd s hp bs tab(journal_output_regions(YD bs)log bo arr).
Proof.
intros(top&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&B&_&Bl&Tr&Unique&Gr&Bounds)Hp Floor Sep.
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YeF8 s bs _ _ YaJ Bl(ltac:(apply in_or_app;right;now left)))as(r&In&Slot&Width&Stride).
change(Yau r=20)in Width;change(table_stride r=24)in Stride.
destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as(Ready&Apart).
assert(Shape:r=Ynm(Yq r)(table_arrays_at r)).
{ destruct r as[t w lanes arrays];cbn in Width;change(8*lanes=24)in Stride;subst w.
assert(lanes=3)by lia;now subst. }
assert(Head:YV r(Yq r)88)by(left;auto).
pose proof(proj2(Ydo s hp r _ _ Ready Head))as Bound.
pose proof(proj1 Ready)as Low.
assert(Gap:w2n bs+80<=w2n(Yq r)).
{ pose proof(Apart(n2w 88)(w2n bs+80-88)(Yq r)88(or_introl(or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))))Head)as S.
unfold YU in S;change(w2n(n2w 88:word 64))with 88 in S;change(w2n YG)with 2701132496 in Floor;unfold sourceBase in Low;lia. }
exists(Yq r);split;[exact B|split;[exact Slot|split;[exact Floor|split;[exact Gap|split;[exact Bound|split;[exact Sep|]]]]]].
apply(Ycld s hp(Yq r)(table_arrays_at r)).
- now rewrite<-Shape.
- rewrite<-Shape;intros b k p m R S;exact(Apart b k p m(or_introl(or_intror(or_intror(or_intror(or_introl R)))))S).
Qed.
End QYj.
Module Qaw5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcc QcJ QJ QN QT Qab Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qe3 Qcq Qas Qf5 QjQ QcA Qcy Qau QbO QoN QdB Qfw Qae.
Theorem YeFA {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf parts records zones:Yn s hp ->Ymr s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)parts records zones ->Yrr s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf parts records zones ->Y5d s hp bs parts records zones.
Proof.
intros Hp(old&fresh&B&T&G&Sep)Index.
destruct(Index hp old fresh Hp B T G)as(r&Key&_&_&Ready&_&_&Safe).
split.
- intros items Bind All.
assert(E:items=old).
{ apply(Yvu s hp hp bs _ items old Bind B All).
intros x In;exact(proj1(proj1 G x(in_or_app _ _ _(or_introl In)))). }
subst items;intros x I;exact(Sep x(in_or_app _ _ _(or_introl I))).
- intros q K Q;rewrite Key in K;injection K as Eq.
assert(r=q)by(exact(Ya9 s hp hp r q(YaQ s hp r Ready) (YaQ s hp q Q)Eq));now subst.
Qed.
Theorem YeFB {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->YeAJ s pl rows n bs ->(exists idx,YFw s bo arr idx) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) ->aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n(YD bs)+64<=w2n arr+128 ->YbT s bo arr pl rows n bs cell.
Proof.
intros(hp&old&fresh&H&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&G&Bounds) (top&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Payload Journal Log Buf Al Lo End Before KeyEnd.
pose proof(proj1 Dir)as H';unfold Yn in H,H';rewrite H in H';injection H' as<-.
destruct(Ix hp old fresh H Bl Tr G)as(r&Name&Width&Start&Ready&Apart&Scratch&Safe).
split;[exact Payload|split;[exact Journal|split]].
- exists hp,log,buf,old,r;split;[exact H|split;[exact Log|split;[exact Buf|split;[exact Al|split;[exact Lo|split;[lia|split;[exact Bl|split]]]]]]].
+split.
*intros x I;destruct(proj1 G x(in_or_app _ _ _(or_introl I)))as(Q&Sep).
split;[exact Q|intros b k p m R S;exact(Sep b k p m(or_introl R)S)].
*intros x y X Y Ne;exact(proj2 G x y(in_or_app _ _ _(or_introl X))(in_or_app _ _ _(or_introl Y))Ne).
+split;[rewrite map_app in Unique;exact(NoDup_app_remove_r _ _ Unique)|split;[intros b k R;exact(Bounds b k(or_introl R))|]].
refine(conj Name(conj Width(conj Start(conj Ready(conj _ Scratch))))).
intros b len p bytes[Prefix|[(-> & ->)|(peer&In&Segment)]]Piece.
*exact(Apart b len p bytes(or_introl Prefix)Piece).
*pose proof(proj2(Ydo s hp r p bytes Ready Piece));right;lia.
*apply(Apart b len p bytes);[right;right;exists peer;split;[apply in_or_app;now left|exact Segment]|exact Piece].
- exists hp,directory,parts,records,zones,buf,floor;split;[exact Dir|split].
+exact(YeFA s hp bs pl rows n bo arr tx log buf parts records zones H Snap Ix).
+destruct Regions as(B&_&Cell&K&S).
exact(conj Floor(conj(conj Before Bound)(conj Buf(conj KeyEnd(conj B(conj Cell(conj K S))))))).
Qed.
End Qaw5.
Module QfQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qas Qau QbG QdB Qat Qfw Qa8 QaP Qaa Qt8 QJ Qab.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YgA(pl bo a:word 64):Prop:=List.In a[(pl+n2w 48)%w;(pl+n2w 56)%w;(bo+n2w 56)%w;(bo+n2w 64)%w].
Lemma Yy2 bs pl rows n log bo arr builder tx a:w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->YgA pl bo a ->exists b len,YbC bs pl rows n log bo arr builder tx b len/\YC b len a.
Proof.
intros P B[<-|[<-|[<-|[<-|[]]]]].
all:first[exists pl,64;split;[right;left;auto|unfold YC;rewrite Yo by lia;lia] |exists bo,72;split;[right;right;right;left;left;right;left;auto|unfold YC;rewrite Yo by lia;lia]].
Qed.
Lemma YeFC {F}(s t:state 64 F)bs pl rows n log bo arr builder tx:w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 -> (forall b len a,YbC bs pl rows n log bo arr builder tx b len ->YC b len a ->memory t a=memory s a) ->forall a,YgA pl bo a ->memory t a=memory s a.
Proof.
intros P B Keep a Cell;destruct(Yy2 bs pl rows n log bo arr builder tx a P B Cell)as(b&len&R&Own).
exact(Keep b len a R Own).
Qed.
End QfQ.
Module Qaw6.
Import Base Classical.
Import words.
Import QfQ Qaa.
Open Scope N_scope.
Lemma YeFD(pl bs scratch bo:word 64):w2n pl+64<=w2n bs ->w2n bs<=w2n scratch ->w2n scratch+52<=w2n bo ->w2n bo+72<=dimword 64 ->forall a,YgA pl bo a ->w2n pl<=w2n a/\ (w2n a+8<=w2n scratch \/w2n scratch+52<=w2n a).
Proof.
intros P B S E a[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
Qed.
End Qaw6.
Module QLw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QIp Qe3 Qwt Qwq Qeu Qel QdB Qas Qcq Qay QDH QeF QGh Qj9 QcX QaV Qab QhJ QaY QxO Qcb Qah Qan Qqu Qai QaD QN QT QJ QU QQ QG Qac QY QcP QbG Qat QEU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya3 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (QEU.YHL bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeFE {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop): (forall x y,(forall b len a,YdF(YbC bs pl rows count log bo arr builder tx)tx b len ->YC b len a ->memory y a=memory x a) ->observe x ->observe y) ->mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->evaluate(Y9D block,x)=(None,y) ->active_catalog y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YeDx x y bs pl rows count bo arr tx log buf cell directory floor block addr Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(YaE(Yec 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YnI opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3N _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqm _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
destruct(YaE(Y9D true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(Ykd _ _ _ _ Returned))as Before.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YeFF input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out opt s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall x y,(forall b len a,YdF(YbC bs pl rows count log bo arr builder tx)tx b len ->YC b len a ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YeFE s t addr rv observe Preserve(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFA input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd6C input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,YeK en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yvv en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeCz input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeD2 input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End QLw.
Module QLx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QwH QtL Qfn Qaw QbB Qe3 Qbs QdB Qas Qcq Qay QDH QcX Qab QhJ Qcb Qah Qan Qai QaD QN QT QJ QU QQ QG Qac QY QcP QbG Qat QLw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya3 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHL bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeFG input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall x y,(forall base len a,YdF(YbC bs pl rows count log bo arr builder tx)tx base len ->YC base len a ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros base len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YwS in Run,Site,Witness.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YeFF bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykd _ _ _ _ End))as Result.
destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yas out YgN b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(Yac _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(YeDc start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_&_&_&_&_&_&Range).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros base len a R[Low HighWord];destruct(Range _ _ R)as(Bottom&_&Ceiling);exact(Keep a ltac:(lia)).
Qed.
End ActiveAccountLookup.
End QLx.
Module QKW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKF QIk Qxu QeN Qun QEU Qfn Qe3 QdB Qas Qcq Qay QDH QcX Qab QhJ Qcb Qah Qan Qai QN QT QJ QU QQ QG Qac QY QbG Qat QLx QqP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YD bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya3 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHL bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YsY:= (Yh guestFn_get_code).
Theorem YeFH input ctxt s0 k out s t rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YsY s ->active_catalog s ->evaluate(YsY,s)=(Some(panSem.Return rv),t) ->active_catalog t/\ (forall base len a,YbC bs pl rows count log bo arr builder tx base len ->YC base len a -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory t a=memory s a).
Proof.
intros D start Out Site(Group&Catalog)Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo1 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Ywd input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
pose proof Regions as(_&_&_&_&Code).
destruct(YeBo s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv Ms Dir Group Ix Snap Sk ltac:(lia)ltac:(lia)KeyEarly(proj1 Code)(proj2 Code)Run)as(top&more&Grow&Growth&Final&New&Group' &Index' &_).
split.
2:{ intros base len a Region Own Apart;exact(YdZP s t bs pl rows count bo arr tx log builder rv a Ms Group Sk ltac:(lia)ltac:(lia)Run base len Region Own Apart). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,YcL parts records zones b n ->YcL more records zones b n).
{ intros b n((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YTA in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem YeFI input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall x y,(forall base len a,YbC bs pl rows count log bo arr builder tx base len ->YC base len a -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros base len a _ _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeFG bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)input ctxt s0 k out account_entry mid addr lower a observe D Out(reached_trans _ _ _ _ _ _ Site Account) (AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P(fun x y Keep=>Preserve x y(fun base len a R W _=>Keep base len a(or_introl R)W)) (Frames s account_entry eq_refl Seen) (fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(YeFH input ctxt s0 k out code_entry post v D Out(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Ykd _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End QKW.
Module Qaw7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QqP QEU Qcc Qe3 Qcq Qas Qai1 QjY QavQ Qcb QG QN QT QJ Qaf QY Qai QU Qay Qab Qun Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation Yy3:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yl5).
Import Qaw4 QfQ Qaw6 QKW Qat Qay Qb8 QhG Qhp QaJ.
Theorem YeFJ input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys ext_body en ->Ya sys(strlit "target")target ->Ya en(strlit "addr")target ->YbT sys bo arr pl rows n bs cell ->Ya3 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->sourceBase<=w2n target ->w2n target+20<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall a,YgA pl bo a ->memory last a=memory en a.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut a Field.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(Yay _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YeF6 input ctxt s0 k b sys ext_body en pl target lower D Beacon Local Root T Time U P Visit)as(nib0&N0&Nlow&Sponge&PlLow).
destruct Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo1 input ctxt s0 k out body sys D Out Site)as(owner' &B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(Ywd input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(YeFD pl bs(YD bs)bo PlEnd ltac:(lia)ltac:(lia)ltac:(lia)a Field)as(Above&Apart).
destruct(Yy2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Field)as(base&len&R&W).
refine(proj2(YeFI bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr input ctxt s0 k out en last target lower rv(fun st=>memory st a=memory en a)D Out Ext(conj Tables Cat)Floor ltac:(lia)Low Near Addr U P(fun x y Keep Seen=>eq_trans(Keep base len a R W Apart)Seen)eq_refl _ Run Cut)).
intros v z ret AtV(Group&_)TimeZ Witness Seen.
destruct Group as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len(or_introl R))as(_&_&Top).
pose proof(reached_trans _ _ _ _ _ _ Visit AtV)as AtW.
destruct(YeF6 input ctxt s0 k b sys _ v pl target lower D Beacon Local Root T Time U P AtW)as(nib&Nib&NibLow&Sp&_).
pose proof(reached_trans _ _ _ _ _ _ Root AtW)as AtRoot.
assert(Room:w2n a+8<=w2n h)by(unfold YC in W;lia).
refine(eq_trans _ Seen).
apply(YkF v z a ret(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ AtRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k v z h nib a lower ret D AtRoot Hp High Room Nib ltac:(lia)ltac:(lia)U P Witness TimeZ).
Qed.
End Qaw7.
Module Qaw8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QqP QEU Qcq Qas QDm Q7l QhA Qlh Qod Qao QaL Qbm Qcb Qan Qay QZ Qab Qai QaV Qah QU QN QT QJ QQ QG Qac QY QaC QZU Qavg Qacc Qvz Qaa Qow Qmm QkG QEB Qck Qag Qdl Qa9 Qba Qcw Qat QbC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Import Qavh Qaw7 QfQ Qb8 Qcc.
Theorem YeFK input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->Yl s msg 24=Word target ->YbT sys bo arr pl rows n bs cell ->reached QG.entry_call start Yas out ->reached Yas out YaM s ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->Ygt s msg bs ->Ydu s child msg ->YgG s(child+n2w 168)%w ->Yal bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yao s msg 152 first ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(YaM,s)=(YdN raised rv,t) ->lower<=clock t ->exists post last YJQ,reached YaM s Yxo post/\ evaluate(Yxo,post)=(YdN raised rv,last) /\Yj t=Yj last/\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YJQ/\ Ya3 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (Yao post msg 152 first/\Ydu post child msg) /\ YaW post bs tx msg fence first owns/\ forall a,YgA pl bo a ->memory post a=memory s a.
Proof.
intros D start Beacon PlLocal TargetName TargetWord Prior Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yao s child 112 msg)by(split;[apply(Ycn s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YFp raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YFW s msg bs Inputs)Run)as(call&end_&recipient&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
rewrite TargetWord in Word;injection Word as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Yxo,call)=(YdN raised rv,end_))in R.
destruct(YFX raised YaM s call end_ _ _ _ _ _ _ _ target rv(proj1 Mc) (Yis(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaW ent bs tx msg fence first owns).
{ change(YaW(Yj ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a).
{ intros a A;destruct(Yyv bs pl rows n log bo arr(BuilderKeyBuffer buf)tx target 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(base&len&Region&W).
exists base,len;exact(conj(Cover base len(or_introl Region))W). }
assert(Before:YgD ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YBr s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence) (eq_trans En Same)C). }
assert(CopyFit:w2n target+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeEW input ctxt s0 k out sys s ent ef target lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaW post bs tx msg fence first owns).
{ change(YaW(Yj post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Ypg post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YBr ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(Handles:Yao post msg 152 first/\Ydu post child msg).
{ assert(Observed:forall a,Yll s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yj ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbJ _ _ _ _ Next).
+unfold Yl in*;rewrite Observed;[exact Value|left;unfold YC].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yo by(pose proof(w2n_lt first);lia);lia.
- destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yai _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yl in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(YtQ child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YC.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yo by(pose proof(w2n_lt first);lia);lia.
}
split;[exact Handles|split;[exact FinalTables|]].
intros a FieldA.
pose proof(Ypg ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as Group.
pose proof(YTz ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Before)as Scans.
pose proof(YeFJ input ctxt s0 k b out sys ent ef lower bs pl rows n bo arr tx log buf cell directory floor target val D Beacon PlLocal Out Sys(reached_trans _ _ _ _ _ _ Dispatch Visit)TargetName Addr Prior Group Scans CellFit BufFit ArrEnd Base Lo ltac:(lia)U P Call Cut a FieldA)as Saved.
change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);rewrite Saved.
change(memory(Yj ent)a=memory s a);now rewrite En,Same.
Qed.
End Qaw8.
Module Qaw9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qavh Qcq Qas QwH Qvz QaL Qaa Qmm Qao Qb2 QMu Q9I QacH QbU Qlh QxD Qbb Qab QY QJ QQ QG QT Qdl QZ Qae QTX Qba QU Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import Qace Qao QaG QQ QG Qai QaV Qbs Qae.
Import Parameters.
Import Qfv QacI Qca QhA Q2s.
Theorem YeFL {F}(start en s t:state 64 F)lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns(protect:word 64->Prop):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaM en ->reached YaM en Yxo s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YF en child ->Yd9 child ->YH child ->Yl en child 112=Word msg ->Ya s(strlit "msg")msg ->Yao s msg 152 first ->Ydu s child msg ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW s bs tx msg fence first owns ->evaluate(Yxo,s)=(YdN raised rv,t) ->lower<=clock t -> (forall copied last key stop,reached YaM en Yld copied ->evaluate(Yld,copied)=(None,last) ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->YaW copied bs tx msg fence first(Yaj owns key stop) ->Ya3 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgD copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yao copied msg 152 first ->Ydu copied child msg ->forall a,protect a ->w2n a+8<=w2n msg ->memory last a=memory copied a) ->forall a,protect a ->w2n a+8<=w2n msg ->memory t a=memory s a.
Proof.
intros M0 Base Root Site U P Ev Cells Fr Link Msg First Handle G C Warm Run Time Rest a Protected Low.
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Root Site))as M.
change(evaluate(Yd2f,s)=(YdN raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd2f s YfL gate/\ Ya gate(strlit "msg")msg/\Yj gate=Yj s/\ evaluate(YfL,gate)=(YdN raised rv,ended) /\Yj t=Yj ended).
{ destruct raised;[eapply Yd6j|eapply YLf]; [exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya3 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya3(Yj gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YBr s gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yao gate msg 152 first).
{ change(Yao(Yj gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydu gate child msg).
{ change(Ydu(Yj gate)child msg);now rewrite Frame. }
assert(WarmGate:YaW gate bs tx msg fence first owns)by(change(YaW(Yj gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(Older:memory gate a=memory s a)by(change(memory(Yj gate)a=memory s a);now rewrite Frame).
pose proof WarmGate as(h0&os&fs&ws&H0&A0&Max&BsEnd&TxEnd&Gap0&MsgEnd&FEnd&_).
assert(EndTime:lower<=clock ended).
{ pose proof(YaP _ _ _ _ Here)as T;rewrite Run,Eval in T;cbn[snd]in T;lia. }
assert(Final:forall arm,reached YfL gate Yf1 arm ->evaluate(Yf1,arm)=(Some(panSem.Return rv),ended) ->memory ended a=memory arm a).
{ intros arm FinalAt FinalRun.
change(w2n h0<=scratchStart)in Max.
refine(YT7 start en arm ended lower child msg rv a M0 Base U P Root Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Here FinalAt))ltac:(lia)_ _ FinalRun EndTime);intros Eq;subst a;rewrite Yo in Low by(pose proof(w2n_lt h0);lia);lia. }
change(memory(Yj t)a=memory s a);rewrite Exit;change(memory ended a=memory s a).
destruct(YIv gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)as[(Normal&Skip)|(arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ subst raised;destruct Skip as(Next&Finish);rewrite(Final gate Next Finish);exact Older. }
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yn copied stop)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yn in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbJ _ _ _ _ At)as Domain.
pose proof(QTX.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YeDb gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yao copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yl;rewrite Keep;[exact V|left].
pose proof WarmGate as(head0&os1&fs1&ws1&H&_&_&_&_&_&Fit&End0&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YMs gate copied child bs tx msg fence first owns hp stop Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(CopyFrame:memory copied a=memory gate a).
{ unfold Yn in H0,Ptr;rewrite H0 in Ptr;injection Ptr as<-;apply Keep;left;lia. }
assert(Write:memory last a=memory gate a).
{ destruct raised.
- change(evaluate(Yld,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd7J copied last rv(proj1(path_mapped _ _ _ _ Mg At))Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory;now rewrite Memory.
- rewrite(Rest copied last hp stop(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Here At))Tail Key Al Room New Gc Cc FirstCopied WarmHandle a Protected Low);exact CopyFrame. }
assert(Arm:memory arm a=memory gate a)by(change(memory(Yj arm)a=memory gate a);now rewrite End).
unfold Yd7F in Back;destruct raised;[subst arm|destruct Back as(Next&Finish);rewrite(Final arm Next Finish)];now rewrite Arm.
Qed.
End Qaw9.
Module QawA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QavN Qas QaC Qau QeF QqS QbC Qa0 QaT Qbl Qay QZ QU Qab QN QT QJ QQ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QJC.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation CBefore:= (Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
Theorem YeFM ceiling(s t:state 64 F)addr:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yec 8 "addr",s)=(None,t) ->CBefore ceiling t/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a).
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybq s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 8 "addr" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(YFk bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yq item))by(change(Yl(Yj ent)tx 8=Word(Yq item));rewrite En;exact(proj2 Slot)).
destruct(YeDq ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false row(Yq item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&Words).
split.
2:{ intros b len a Owned Cell;change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yj ent)a=memory s a);now rewrite En. }
exact(YFk bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
Theorem YeFN ceiling(s t:state 64 F)addr ret:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a).
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block In)as(pre&item&post&_& (Slot&_)).
destruct(YpV s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(YFk bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yq item))by(change(Yl(Yj ent)bs 72=Word(Yq item));rewrite En;exact(proj2 Slot)).
destruct(YeDq ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true YaJ(Yq item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&Words).
split.
2:{ intros b len a Owned Cell;change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yj ent)a=memory s a);now rewrite En. }
exact(YFk bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End QawA.
Module QawB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QJC QaC Qas Qay QcX Qab QN QT QJ QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Qava QawA Qat.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation CBefore:= (Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
Theorem YeFO ceiling(s t:state 64 F)addr rv base len a:owns base len ->YC base len a ->mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->CBefore ceiling last/\memory last a=memory en a) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->CBefore ceiling t/\memory t a=memory s a.
Proof.
intros Owned Cell M Cat Q Addr Witness Run.
refine(owned_catalog_optional_observer owns(fun u=>CBefore ceiling u/\memory u a=memory s a)_ _ _ s t addr rv M(conj Cat eq_refl)Q Addr _ Run).
- intros u v Frame[Cu Word];split;[exact(YFk bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
change(memory(Yj v)a=memory s a);now rewrite Frame.
- intros u v key Mu[Cu Word]Query Key Mark.
destruct(YeFM bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv&Keep).
exact(conj Cv(eq_trans(Keep base len a Owned Cell)Word)).
- intros u v key r Mu[Cu Word]Query Key Mark.
destruct(YeFN bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv&Keep).
exact(conj Cv(eq_trans(Keep base len a Owned Cell)Word)).
- intros u v r Here[Cu Word]End Time;destruct(Witness u v r Here Cu End Time)as(Cv&Keep);exact(conj Cv(eq_trans Keep Word)).
Qed.
End OwnedAccountLookup.
End QawB.
Module QawC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJC Qava Qavb QaC Qacc QWe QdB Qas Qay QxO Qcb Qah Qan Qai QN QT Qaf QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8 QawB Qaw4 Qhp QhG QaJ Qat.
Theorem YeFP input ctxt s0 k b out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->owns base len ->YC base len a ->w2n pl<=w2n a ->reached QG.entry_call start Yas out ->reached Yas out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned Word Low Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
refine(YeFO bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling s t addr rv base len a Owned Word(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Ypg en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFA input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(Yay _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
destruct(YeF6 input ctxt s0 k b sys _ en pl target lower D Beacon Pl Sys Target Tsys U P AtW)as(nib0&N0&Nlow&Sponge&PlLow).
pose proof Warm as(h0&os&fs&ws&Hp&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Owned)as(_&_&Top).
apply(YkF en last a v(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Visit));[|exact End].
exact(initialized_witness_word input ctxt s0 k en last h0 nib0 a lower v D Visit Hp Hi ltac:(destruct Word;lia)N0 ltac:(lia)ltac:(lia)U P End Ct'). }
split.
- exact(Yd74 input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(reached_trans _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YeEQ input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End QawC.
Module QawD.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavc QJC QwH QtL Qfn Qaw QaC QDg Qbs Qacc Qas Qay Qcb Qah Qan QbB Qab QhJ Qai QaD QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QawC Qae Qb8 QbG Qat.
Theorem YeFQ input ctxt s0 k b0 out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->owns base len ->YC base len a ->w2n pl<=w2n a ->reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned Word Low Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YFk HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite YwS in Run,Site.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Zw:Catalog z/\memory z a=memory s a).
{ apply(YeFP input ctxt s0 k b0 out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a Cover CellFit BufFit KeyFit D Beacon Pl Target Owned Word Low Out(reached_trans _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z&Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykd _ _ _ _ End))as Result.
assert(Lift:Catalog mid/\memory mid a=memory b a ->Catalog t/\memory t a=memory s a).
{ intros[Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
change(memory(Yj t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite Keep;exact Saved. }
apply Lift.
destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj B eq_refl)].
assert(E:reached sys_body sys YgN b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Ypg b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
2:{ pose proof Warm as(h0&os&fs&ws&Hp0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,Hp0;rewrite Ptr in Hp0;injection Hp0 as<-.
destruct(Bounds base len Owned)as(_&_&Limit);apply Keep;destruct Word;lia. }
split.
- exact(YIF b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeDb b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
Theorem YeFR input ctxt s0 k b0 out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->owns base len ->YbC bs pl rows count log bo arr(BuilderKeyBuffer buf)tx base len ->YC base len a ->w2n pl<=w2n a ->reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned _ Word Low.
exact(YeFQ input ctxt s0 k b0 out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a Cover CellFit BufFit KeyFit D Beacon Pl Target Owned Word Low).
Qed.
End QawD.
Module QawE.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavd QJC QaC Qa9 QhA Qacc Qas Qay Qcb Qah Qan Qfn QhJ Qab Qai QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YsY:=(Yh guestFn_get_code).
Import QawD QIk QqP Qun Qb8 QbG Qat.
Theorem YeFS input ctxt s0 k b0 out sys dispatch s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a0: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->owns base len ->YbC bs pl rows count log bo arr(BuilderKeyBuffer buf)tx base len ->YC base len a0 ->w2n pl<=w2n a0 -> (w2n a0+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a0) ->reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaM dispatch ->reached YaM dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a0=memory s a0.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Beacon Pl Target Owned Region Word Low Apart Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YFk HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(MidWord:Catalog mid/\memory mid a0=memory s a0).
{ apply(YeFR input ctxt s0 k b0 out sys account_entry mid addr lower a bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a0 Cover CellFit BufFit ltac:(lia)D Beacon Pl Target Owned Region Word Low Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid&Saved).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Ypg code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(Yo1 input ctxt s0 k out _ code_entry D Out Full)as(owner&Bs&Sk).
pose proof Active as(hp&os&fs&Ptr&A1&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Ywd input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(YdZP code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0(path_mapped _ _ _ _ Mo Full)Active Sk ltac:(lia)ltac:(lia)CodeRun base len Region Word Apart)as Post.
pose proof(eq_trans Exit(eq_trans Exit'(Ykd _ _ _ _ Ret)))as Result.
change(memory(Yj t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
rewrite Post;exact Saved.
Qed.
End QawE.
Module QawF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacG Qavi Qavk Qvz QwH QaC Qdl Qacc Qas Qao QaL QZs QxD Qae Qcw Qat QT QJ QQ QU Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Parameters.
Import QacF QacD Qaa.
Theorem YeFT {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns(observe:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 first ->Yao copied msg 152 first ->YaW copied bs tx msg fence first owns ->YgD copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcM key 20 a ->exists b len,owns b len/\YC b len a) -> (forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n first/\w2n b+len<=scratchStart) ->evaluate(Yld,copied)=(None,last) ->exists warmed fin,reached Yld copied YjU warmed/\evaluate(YjU,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaW warmed bs tx msg fence first owns/\ YgD warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ forall b len a,observe b len ->YC b len a ->memory warmed a=memory copied a.
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Ranges Run.
set(W:=fun s:state 64 F=>forall b len a,observe b len ->YC b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->evaluate(Yd6q fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&_&Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Ypg copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
refine(Yd7C copied last child first key bs tx msg fence first owns(fun s=>YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\W s) (fun s=>YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\W s)M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte;split;[|intros b len a Seen Cell;now rewrite Mem].
assert(TopPtr:Yn mid h)by(unfold Yn;now rewrite Globals).
exact(proj2(YeDb copied mid h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge[Before Saved];split;[|intros b len a Seen Cell;rewrite(FeeKeep s t fee Ms Es Charge a ltac:(pose proof(Ranges b len Seen);destruct Cell;lia));apply Saved with b len;assumption].
pose proof(Ypg s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
exact(proj2(YeEY s t child fee bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Ms Fr Es G Before Charge)).
- intros s t Ms Name Es Ss Field Tables Write[Before Saved];split.
2:{ intros b len a Seen Cell;specialize(Ranges b len Seen)as(L&Size&Below&Limit).
pose proof Tables as(hp&old1&fresh1&warm1&Ptr&_).
rewrite(Yd7B s t child first key bs tx msg fence first owns hp b len Ms Name Es Ss Field Tables Ptr L Size Below Write a Cell);exact(Saved b len a Seen Cell). }
exact(proj2(YeEb s t child first key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write)).
- intros s Before;exact Before.
Qed.
End QawF.
Module QawG.
Import QaC QaV Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac Qhf Qan QbY Qcb Qb8 Qab Qay Qau Qfw Qa8 Qat.
Import alignment.
Import QbG.
Import alignment.
Import Qa9 Qdl QbU QZs QacC QEQ Qg7 QacN Qas Qbm QxD Qca QawE QawF Qvz QJC QaG QhA Qmm Qb8 QbG Qao QacK QZ.
Theorem YeFU input ctxt s0 k b0 out sys dispatch copied last key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first parent target base len a:let owns:=Yaj parent key stop in(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->parent b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch Yld copied ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YF dispatch child ->Yd9 child ->YH child ->Yl dispatch child 112=Word msg ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yal bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->Yao copied msg 152 first ->Ydu copied child msg ->YaW copied bs tx msg fence first owns ->YgD copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len ->YC base len a ->w2n pl<=w2n a ->(w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->88<=w2n a ->w2n a+8<=w2n msg ->evaluate(Yld,copied)=(None,last) ->memory last a=memory copied a.
Proof.
intros owns Cover D start Beacon Pl Target Out Sys Scope Site U P Time Ev Cells Fr Link Cell Buf Early Arr Order Floor Front K Al Gap First Handle Group Catalog Region Word Above Apart Bottom Low Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope)))as Me.
pose proof(path_mapped _ _ _ _ Me Site)as Mc.
destruct Handle as(tab&Ec&Wc&Fd);rewrite(proj2 First)in Fd;injection Fd as<-.
assert(Slot:Yao copied child 168 first)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof Group as(h&old&fresh&warm&Hp&_&Max&BsEnd&TxEnd&GapF&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max.
assert(Obs:forall(b:word 64)len,b=n2w 88/\len=w2n msg-88 ->88<=w2n b/\24<=len/\w2n b+len<=w2n first/\w2n b+len<=scratchStart).
{ intros b len0[-> ->];change(w2n(n2w 88:word 64))with 88.
assert(112<=w2n YG)by(vm_compute;discriminate);repeat split;lia. }
assert(Query:query_owned owns key)by(split;[pose proof(w2n_lt stop);lia|exact(YsX key stop parent Al Gap)]).
destruct(YeFT copied last child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns _(fun b len Own=>or_introl(Cover b len Own))Mc Fr K Ec Slot First Group Catalog(proj1 Query)(proj2 Query)Obs Run)as(warmed&fin&Warm&TailRun&Back&Kw&Gw&Cw&WarmKeep).
pose proof(path_mapped _ _ _ _ Mc Warm)as Mw.
pose proof(reached_trans _ _ _ _ _ _ Site Warm)as At.
rename Run into CopyRun,TailRun into Run,K into CopyKey,Kw into K.
pose proof(reached_root YjU warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last0&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>set(YQs:=ex)in*end.
assert(Tm:lower<=clock ef).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ At Entry)))as Bound;rewrite Call in Bound;cbn[snd]in Bound;lia. }
assert(Ce:Yt0 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)YQs)by(exact(YFk bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed YQs eq_refl(conj Gw Cw))).
pose proof(YeFS input ctxt s0 k b0 out sys dispatch YQs ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)target base len a(fun b len Own=>or_introl(Cover b len Own))Cell Buf Early Arr Order D Beacon Pl Target(or_introl(Cover base len(or_introl(or_introl Region))))Region Word Above Apart Out Sys Scope(reached_trans _ _ _ _ _ _ At Entry)Time Ce Floor Front Query eq_refl U P Call Tm)as Keep.
lazymatch type of Tail with evaluate(_,?post)=_=>set(post_state:=post)in*end.
assert(Stores:memory last0 a=memory post_state a).
{ refine(delegated_result_away dispatch child msg a(memory post_state a)Me Ev Cells Link _ _ post_state _ last0(reached_trans _ _ _ _ _ _ At Resume)eq_refl Tail Logic.I).
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite Yo in Eq by(pose proof(w2n_lt h);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
change(memory(Yj last)a=memory copied a);rewrite Back;change(memory last0 a=memory copied a).
rewrite Stores;change(memory ef a=memory copied a);rewrite Keep.
apply(WarmKeep(n2w 88)(w2n msg-88)a(conj eq_refl eq_refl));unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QawG.
Module QawH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QqP QEU Qas QDm QhA Qlh Qao QaL Qbm Qcb Qan Qay QZ Qab Qai QaV Qah QU QN QT QJ QQ QG Qac QY QaC Qavg Qvz Qow Qmm QkG Qdl Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Import Qavh QfQ Qb8 Qcc.
Import Qaw8 Qaw9 QawG Qaw6 QqP Qun Qca Qaw.
Theorem YeFV input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->Yl s msg 24=Word target ->YbT sys bo arr pl rows n bs cell ->reached QG.entry_call start Yas out ->reached Yas out YaM s ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->Ygt s msg bs ->Ydu s child msg ->YgG s(child+n2w 168)%w ->Yal bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yao s msg 152 first ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(YaM,s)=(YdN raised rv,t) ->lower<=clock t ->forall a,YgA pl bo a ->w2n a+8<=w2n msg ->memory t a=memory s a.
Proof.
intros D start Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time a Field Low.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Cells:Yd9 child).
{ apply Ylv;rewrite<-(proj2 Ms);apply(Ycn s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(YeFK input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns D Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time)as(post&last&val&Next&Tail&End&Msg&Code&Gr&Cat& (Slot&Wh) &Ready&Prefix).
pose proof(YaP _ _ _ _ Next)as Tpost;rewrite Run,Tail in Tpost;cbn[snd]in Tpost.
change(memory(Yj t)a=memory s a);rewrite End;change(memory last a=memory s a).
rewrite<-(Prefix a Field).
refine(YeFL start s post last lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns(YgA pl bo)M(Yac _ _ _ D)Root Next U P Ev Cells Fr Link Msg Slot Wh Gr Cat Ready Tail ltac:(lia)_ a Field Low).
intros copied ending key stop At Copy Key Al Gap Gc Ac Cc Fc Hc x F L.
pose proof Prior as((Bs&PlLow&PlEnd&_) & (index&previous_heap&key0&j&owner&tab&_&Key0&_&_&_&LogStart&LogEnd&BoEnd&_) &_&_).
destruct(Yo1 input ctxt s0 k out _ sys D Out Sys)as(owner1&B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key0;injection Key0 as<-.
pose proof(Ywd input ctxt s0 k out _ sys _ _ D Out Sys Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(YeFD pl bs(YD bs)bo PlEnd ltac:(lia)ltac:(lia)ltac:(lia)x F)as(Above&Apart).
destruct(Yy2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)F)as(base&len&R&W).
exact(YeFU input ctxt s0 k b out sys s copied ending key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns target base len x Cover D Beacon Pl Target Out Sys Path At U P SystemTime Ev Cells Fr Link Cell Buf KeyEarly Arr Order Bound Front Key Al Gap Fc Hc Gc Cc R W Above Apart ltac:(lia)L Copy).
Qed.
End QawH.
Module QawI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QVq Qcx QhC QhN Qx1 Qcd QaM Qaa QaD Qbs Qae Qad Qba Qfv QaH QN QT Qaf QJ QG Qab Qbj QS4 Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YeFW input ctxt s0 k lower s u hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(YkY "frame_start")Yce u prepared s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->globals u=globals s/\table_heap_frame s u hp hp.
Proof.
intros D start U P Site Time Path Ptr Align High.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ybe6 start s C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd8P input ctxt s0 k lower en D U P At ltac:(lia))as(rec&Cur&Floor&Room).
pose proof(YMN en s(YJ _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(YfM _ _ _ _ _ Path)as(last&E&Data).
destruct(YWh s last rec(YJ _ _ C _ _ Site)Key E)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence.
pose proof(YMR _ _ _ _ _ Path _ _(reached_root prepared s))as Visits.
split;[exact Gl|constructor].
- exact Ptr.
- unfold Yn;now rewrite Gl.
- exact Align.
- exact(conj(N.le_refl _)High).
- now rewrite Gl.
- now rewrite Gl.
- exact(YbJ _ _ _ _ Visits).
- exact(Qbj.reached_byte_order _ _ _ _ Visits).
- intros a Bound;rewrite<-Mt;apply Keep;intro Eq;subst a.
rewrite Yo in Bound by lia;change(w2n Yy)with scratchStart in High;lia.
Qed.
End QawI.
Module QawJ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QawI Qcd QaM QaD QavL Qdl Qb2 Qvz QaC Qas Qbs Qfv QaH Qah Qac QN QT QJ QQ QG Qab Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YeFX input ctxt s0 k lower s u bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(YkY "frame_start")Yce u prepared s -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->globals u=globals s/\ YaW u bs tx msg fence first owns/\ YgD u bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros D start U P Site Time Path Cover Group Catalog.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeFW input ctxt s0 k lower s u hp D U P Site Time Path Ptr Align High)as(Gl&Frame).
split;[exact Gl|].
exact(YeDl s u hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Ms Group Catalog Frame(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl) (f_equal(fun g=>FLOOKUP g(Yag false))Gl)).
Qed.
End QawJ.
Module QawK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QXl QKn Qg1 Qd7 QaC Qdl Q7e QJC Qvz Qas Qao QbJ QaG Qcd Qai Qab QaH QY Qah Qac QN QT QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeFY input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YF s child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->exists head last out,reached Yce s driver head/\evaluate(driver,head)=(Some(panSem.Return out),last) /\Yj t=Yj last/\ (Ykr s child ->YaW head bs tx msg fence first owns/\ YgD head bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start U P Site Time Ev Cover Group Catalog Run.
pose proof(YB7 s bs tx msg fence first owns _ Cover Group)as Narrow.
destruct(Yd8o input ctxt s0 k lower s t child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site Time Ev Narrow Run)as(en&mid&rv&head&last&out&Entry&In&Init&Head&Framed&Drive&End&Tables).
exists head,last,out;split;[exact Head|split;[exact Drive|split;[exact End|]]].
intro Quiet.
destruct(YYr input ctxt s0 k lower s child D U P Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Entry))as Me.
pose proof(YeV input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Site Entry)ltac:(cbn;auto))as Empty.
assert(Ev':YF en child)by(change(YF(Yj en)child);now rewrite In).
assert(Cur':FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)).
{ change(FLOOKUP(globals(Yj en))(strlit "cur_cont")=Some(ValWord rec));now rewrite In. }
assert(Quiet':Ykr en child)by(change(Ykr(Yj en)child);now rewrite In).
assert(Group':YaW en bs tx msg fence first owns).
{ change(YaW(Yj en)bs tx msg fence first owns);now rewrite In. }
pose proof(YBr s en bs pl rows n bo arr tx log buf cell directory floor _ In Catalog)as Before.
pose proof(YeDm en mid child rec rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Me Empty Ev' Cur' Fr Floor Gap Quiet' Group' Before Init)as After.
exact(@YFk _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)mid head Framed After).
Qed.
End QawK.
Module QawL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QVq Qcx QhC QhN Qx1 Qcd QaM Qaa QaD Qbs Qfv QaH QN QT Qaf QJ QG Qab Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YeFZ input ctxt s0 k lower s u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(YkY "frame_start")Yce u prepared s ->globals u=globals s/\forall a,w2n a<scratchStart ->memory u a=memory s a.
Proof.
intros D start U P Site Time Path.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ybe6 start s C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd8P input ctxt s0 k lower en D U P At ltac:(lia))as(rec&Cur&Floor&Room).
pose proof(YMN en s(YJ _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(YfM _ _ _ _ _ Path)as(last&E&Data).
destruct(YWh s last rec(YJ _ _ C _ _ Site)Key E)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence.
split;[exact Gl|];intros a Low;rewrite<-Mt;apply Keep;intro Eq;subst a;rewrite Yo in Low by lia;lia.
Qed.
End QawL.
Module QawM.
Import QaH Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QY QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa Qac Qak Qhf QaD QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL Qfv QfG.
Import QbK QfN Qg1 Qd7 Qbk Qcd QaH QbJ QaG Qao Qaa Qow.
Theorem YeFa input ctxt s0 k lower s t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YF s child ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->exists en mid rv head last out,reached Yce s(Yh guestFn_frame_start)en/\Yj en=Yj s/\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\ reached Yce s driver head/\Yj head=Yj mid/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\Yj t=Yj last/\ (Ykr s child ->forall a,w2n a<scratchStart ->memory head a=memory s a).
Proof.
intros D start U P Site Time Ev Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YYr input ctxt s0 k lower s child D U P Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
destruct(YaE start_call YpL s t _ eq_refl Run)as(next&Call&Tail).
destruct(Ydi s next None _ _ Call)as(p&ls&sh&rv&mid&Ent&Body&End&_).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ren:reached Yce s(Yh guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Yce s YpL next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaE drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Ydi next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Yce s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:Yj t=Yj back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-;reflexivity|discriminate Ret]).
exists en,mid,rv,head,last,out;split;[exact Ren|split;[reflexivity|split;[exact Body|split;[exact Rhead|split;[exact End|split;[exact Dr|split;[exact(eq_trans Last Exit)|]]]]]]].
intros Quiet a Low;change(memory(Yj head)a=memory s a);change(Yj head)with(Yj next);rewrite End.
assert(Empty:empty_word en)by(exact(YeV input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Site Ren)ltac:(cbn;auto))).
apply(proj2(Yd8m en mid child rec rv Ms Empty Ev Cur Fr Gap Quiet Body));split.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I.
destruct(YtQ child Fr)as(High&Base);change scratchEnd with 2965299200 in High.
rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt child);lia);lia.
Qed.
End QawM.
Module QawN.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qd7 Qas Qao QaG Qai Qcd QaM QjP QY Qab QaV QaH QaD QN QT QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QawL QawM.
Theorem YeFb input ctxt s0 k lower s t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock t ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->exists launch head last out,caller_path(YkY "frame_start")Yce launch prepared s/\ reached prepared s Yce launch/\reached Yce launch driver head/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\Yj t=Yj last/\ (Ykr launch child ->forall a,w2n a<scratchStart ->memory head a=memory s a).
Proof.
intros D start U P At Time Ev Run.
destruct(Yhc _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Run)as(launch&launched&Path&Visit&_&Actual).
destruct(Ykp _ _ _ _ _ Path _ _ Actual)as(z&Back&Frame);rewrite Run in Back;injection Back as<-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(YaP _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(YeFZ input ctxt s0 k lower s launch D U P At ltac:(lia)Path)as(Names&Keep).
assert(Active:YF launch child)by(unfold YF;now rewrite Names).
destruct(YeFa input ctxt s0 k lower launch launched child D U P(reached_trans _ _ _ _ _ _ At Visit)ltac:(lia)Active Actual)as(en&mid&rv&head&last&out&Entry&In&Init&Head&From&Drive&End&Saved).
exists launch,head,last,out;split;[exact Path|split;[exact Visit|split;[exact Head|split;[exact Drive|split;[exact(eq_trans Frame End)|]]]]].
intros Q a Bound;exact(eq_trans(Saved Q a Bound)(Keep a Bound)).
Qed.
End QawN.
Module QawO.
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
Import Qzk.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qaa Qab.
Local Opaque evaluate.
Import QaH Qcd.
Import SourceSemantics.
Import Qd7 QhC Qcx Qcd QaM QaD Qao Qaa Qa3 Q8Q.
Import Parameters.
Lemma YeFc {F}(post launch:state 64 F)child rec msg target:code post=Yi ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n child+280<=dimword 64 ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->caller_path(YkY "frame_start")Yce launch prepared post ->Yl post child 112=panSem.Word msg ->Yl post msg 136=panSem.Word(n2w 0) -> (Yl post msg 168=panSem.Word(n2w 1) \/(Yl post msg 104=panSem.Word target/\ (memory launch target=memory post target ->YST launch target))) ->Ykr launch child.
Proof.
intros C Cur Low Gap Room Ext Ptr Path Link Flag Choices.
destruct(YfM _ _ _ _ _ Path)as(z&Prefix&Data);destruct(YWh _ _ _ C Cur Prefix)as(_&Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yo;lia).
assert(Heap:forall a,w2n a<scratchStart ->memory launch a=memory post a)by(intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia).
assert(H:forall i,i<=168 ->Yl launch msg i=Yl post msg i).
{ intros i I;unfold Yl;apply Heap;rewrite Yo by lia;lia. }
assert(L:Yl launch child 112=panSem.Word msg).
{ unfold Yl;rewrite ML,Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by lia;lia]. }
destruct Choices as[Dis|(Code&Test)].
- destruct(Yl launch msg 104)as[w]eqn:A;exists msg,w;split;[exact L|split;[now rewrite H by lia|split;[exact A|right;right;now rewrite H by lia]]].
- exists msg,target;split;[exact L|split;[now rewrite H by lia|split;[now rewrite H by lia|right;left;exact(Test(Heap target Ptr))]]].
Qed.
End QawO.
Module QawP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT QavX Qavh Qcc Qcq Qas QDm QfG Qfv QhA Qlh QET Qacn Qacm Qaih QZ Qbm Qca QbV Qbv QaH Qa9 Qcb Qai Qab QaV Qah QU QN QT QJ QQ QG Qac QY Qavp Qavq Qavr Qavv QaG Qaw Qba QTX QaC Qdl QbU Q7e Qavm Qvz QaL Qmm QA0 QkG Qow Qaa Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QavY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdl QbU QavS Qcc QaC Qcq Qas Qnh QDm Qa9 QbV Qbv QaH Qan Qcb Qai Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qbs Qaa QbL QaV Qvz QaL Qt8.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YeFd input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs -> (exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Ybe wrapper/\ evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybe wrapper Yco process/\ evaluate(Yco,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys YeJ before/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yhv process msg te/\ Yal bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ygt process msg bs/\ YgD process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaW process bs tx msg fence first owns/\ Publish tx log buf directory msg fence first floor packet stop mid returned) ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys YeJ before/\Ya before(strlit "out")packet/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl after msg 24=Word target/\memory after target=memory sys target/\ system_builder_geometry sys bs tx arr buf floor/\ let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(exists mid returned,Yj mid=Yj tailfin/\Yj before=Yj returned/\Publish tx log buf directory msg fence first floor packet stop mid returned) /\ (YC0 false after after tailfin(ValWord child) /\ Ya3 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaW launch bs tx msg fence first owns/\ YgD launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) \/exists raised dispatch ended val finish post end_ YJQ, (raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\ reached YaA after YaM dispatch/\ YgD dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao dispatch msg 152 first/\ reached YaM dispatch Yxo post/\ evaluate(Yxo,post)=(YdN raised val,end_) /\ Yj ended=Yj end_/\Yj finish=Yj ended/\ YC0 raised after finish tailfin(ValWord child) /\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YJQ/\ Ya3 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yao post msg 152 first/\ Ydu post child msg/\ YaW post bs tx msg fence first owns/\ YeEd post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns/\ (raised=false ->YaW finish bs tx msg fence first owns/\ YgD finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaW launch bs tx msg fence first owns/\ YgD launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\ (raised=true ->YaW tailfin bs tx msg fence first owns/\ YgD tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Proof.
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Yco process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEM input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:Yl after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(TargetBounds:sourceBase<=w2n target/\w2n target+24<=w2n bs).
{ destruct Recipient as(ptr&Low&High&To&_);rewrite TargetAtChild in To;injection To as<-;auto. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop;split;[exact JournalName|].
split;[exact(reached_trans _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(YeEN after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)as[Skip|(raised&dispatch&ended&val&finish& (Dispatch&Eval&End&Journal&Ev&Field&Recipients&W&Group&Gr&Catalog&FirstDispatch&FinishChild&JournalStable& (depth&Prep&Depth&DepthData&DepthDispatch&DispatchFrame)) &RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(YeEj after after tailfin child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Skip(proj1(proj2 Layout))Ma eq_refl eq_refl Wa Ca)as(launch&AtLaunch&LaunchRun&ActiveChild&Tables&Bound&Memory).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&Flag&_).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
exists launch;split;[exact AtLaunch|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact Tables|split;[exact Bound|]]]]].
split.
- unfold dispatch_startup_fields,Yl in*;now rewrite Memory.
- right;now rewrite Memory. }
right.
pose proof S as(_&_&_&hp&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaP _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaP _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->YgG dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaP _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(Yu0 start after depth dispatch lower child _ M(Yac _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(YtQ child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
destruct(YeEX input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns D Out(reached_trans _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut) (proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime)as(post&end_&YJQ&Post&Continue&Return&Message&Code&New&NewCatalog&FirstPost&HandlePost&WarmPost).
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ Dispatch Post))as MapPost.
pose proof(YeEe post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns Cover MapPost Message(proj1 Layout)HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->YaW finish bs tx msg fence first owns/\ YgD finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaW launch bs tx msg fence first owns/\ YgD launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(YeEi input ctxt s0 k out sys dispatch ended post end_ lower val child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns CellFit BufFit KeyEarly ltac:(lia)ltac:(lia)Front Order D Out Site AtDispatch Post U P ltac:(rewrite Run;exact Cut)DispatchTime(proj1 Layout)Ev Field Eval Return Cover Copy)as(Tables&Final).
assert(TablesFinish:YaW finish bs tx msg fence first owns).
{ change(YaW(Yj finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(YBr ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(Yj finish));rewrite End;exact(YI _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain&_&Byte&_).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(Yj finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(YbJ _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(Yj finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(QTX.reached_byte_order _ _ _ _ Dispatch). }
destruct(YeEj after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)as(launch&AtLaunch&LaunchRun&ActiveChild&LaunchTables&LaunchCatalog&Memory).
assert(Cells:Yd9 child).
{ apply Ylv;rewrite<-(proj2 Md);apply(Ycn dispatch child _ Md(proj1 Layout));[lia|reflexivity|lia|reflexivity]. }
pose proof(YB7 dispatch bs tx msg fence first owns _ Cover Gr)as WarmDispatch.
assert(LinkSlot:Yao dispatch child 112 msg).
{ split;[exact(Ycn dispatch child 112 Md(proj1 Layout)ltac:(lia)eq_refl)|exact Field]. }
destruct(Yd8O input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(reached_trans _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval)as(ChildPtr&Transfer&CodeField).
assert(SameOperand:Yl dispatch msg 104=Yl after msg 24).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&_).
unfold Yl in*.
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth), (f_equal fst DepthData:memory depth=memory after).
exact(eq_trans CodeAt(eq_sym To)). }
assert(Fields:dispatch_startup_fields after ended child msg).
{ destruct Recipients as(ptr&_&_&_&_&_&Flag&_).
split;[exact ChildPtr|split;[exact(eq_trans Transfer Flag)|now rewrite<-SameOperand]]. }
exists launch;split;[exact AtLaunch|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]].
split.
- unfold dispatch_startup_fields,Yl in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:Yl dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(YdZm input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target D(reached_trans _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval Target DispatchTarget)as Operand.
unfold Yl in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth), (f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->YaW tailfin bs tx msg fence first owns/\ YgD tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ intro Exn;subst raised.
destruct(YeEk post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns Cover MapPost Copy)as(Tables&Bound).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler&done_&H&HandlerFrame&Handler&EndTail&Names&Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:YaW handler bs tx msg fence first owns).
{ change(YaW(Yj handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(YBr end_ handler bs pl rows n bo arr tx log buf cell directory floor _ FromCode Bound)as HandlerCatalog.
assert(HandlerChild:YF handler child)by(change(YF(Yj handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(YaP _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(YeEs start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first(ValWord child)owns Cover M(Yac _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site AtHandler))ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup HandlerCatalog Handler)as(AfterHandler&AfterCatalog).
split.
- change(YaW(Yj tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- exact(YBr done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog). }
exists raised,dispatch,ended,val,finish,post,end_,YJQ;split;[exact RaisedReturn|].
split;[exact Dispatch|split;[exact Catalog|split;[exact(FirstDispatch(FirstChild First))|]]].
split;[exact Post|split;[exact Continue|split;[exact Return|split;[exact End|split;[exact Journal|]]]]].
split;[exact Message|].
split;[exact Code|].
split;[exact New|].
split;[exact NewCatalog|].
split;[exact FirstPost|].
split;[exact HandlePost|].
split;[exact WarmPost|].
exact(conj Copy(conj Finished Exceptional)).
Qed.
End QawP.
Module QawQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT Qavh Qcc Qcq Qas QfG Qfv QhA Qlh QET Qacn QZ QbV QaH Qcb Qai Qab QU QN QT QJ QG Qavp QaG QaC Qdl QbU QJC Qavm Qvz QaL Qmm Qow Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QawP.
Theorem YeFe input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys YeJ before/\Ya before(strlit "out")packet/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl after msg 24=Word target/\memory after target=memory sys target/\ system_builder_geometry sys bs tx arr buf floor/\ let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(Yt0 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->Yt0 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\ (YC0 false after after tailfin(ValWord child) /\ Ya3 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaW launch bs tx msg fence first owns/\ YgD launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) \/exists raised dispatch ended val finish post end_ YJQ, (raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\ reached YaA after YaM dispatch/\ YgD dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao dispatch msg 152 first/\ reached YaM dispatch Yxo post/\ evaluate(Yxo,post)=(YdN raised val,end_) /\ Yj ended=Yj end_/\Yj finish=Yj ended/\ YC0 raised after finish tailfin(ValWord child) /\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YJQ/\ Ya3 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yao post msg 152 first/\ Ydu post child msg/\ YaW post bs tx msg fence first owns/\ YeEd post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns/\ (raised=false ->YaW finish bs tx msg fence first owns/\ YgD finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaW launch bs tx msg fence first owns/\ YgD launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\ (raised=true ->YaW tailfin bs tx msg fence first owns/\ YgD tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YaW mid bs tx msg fence first owns ->YgD mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW returned bs tx msg fence first owns/\ YgD returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
destruct(YeFd input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit(YeEE input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&Journal&A&T&B&OutWord&R&Ef&Cl&Target&Lo&Hi&Op&Saved&Geo& (mid&returned&Mid&Frame&Result) &Cases).
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,dir,floor,fence,first,target,stop.
refine(conj Journal(conj A(conj T(conj B(conj OutWord(conj R(conj Ef(conj Cl(conj Target(conj Lo(conj Hi(conj Op(conj Saved(conj Geo(conj _ Cases))))))))))))))).
intro Layout.
destruct(YFk bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)tailfin mid Mid Layout)as(Tables&Catalog).
exact(YFk bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)returned before Frame(Result Tables Catalog)).
Qed.
End QawQ.
Module QawR.
Import Base Classical.
Import panLang.
Import panSem.
Import Ast.
Import QXB QbP QhQ Qav QcC QaW QG QaH QN QT QJ.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Example system_prepared_parent_ok:excludes_site(Yip YbNS(Yjw YbNS))(fun _=>true)body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeFf {F}(sys entry ready:state 64 F):code sys=Yi ->reached body sys preparation entry ->reached body sys prepared ready ->evaluate(preparation,entry)=(None,ready).
Proof.
intros C At Next.
destruct(proj1 preparation_origins)as((D&T) &Only&_).
destruct(Ygi YbNS _ _ D T body sys ready prepared C system_prepared_parent_ok eq_refl Next eq_refl)as(p&u&Parent&Child& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C Parent Matched)as In.
assert(G:YeM(Yjw YbNS)body=[after_open_site]).
{ change(YeM(Yjw YbNS)QG.entry_call=[after_open_site]);exact Only. }
rewrite G in In;destruct In as[<-|[]].
assert(H:reached body sys preparation u)by(eapply reached_child;[exact Parent|apply seq_left_run]).
assert(entry=u)by(exact(YPa sys entry u C At H));subst entry.
unfold after_open_site in Child;inversion Child;subst;assumption.
Qed.
End QawR.
Module QawS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qd7 Qas Qao QaG Qai Qcd QaM QY Qab QaV QaH QaD QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QawL QawN QawO Qg1 Q2A QaJ Qb8 QU Qow Qao QaG QZ.
Theorem YeFg input ctxt s0 k b sys s t child lower msg target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys ->Yj sys=Yj b ->Ya sys(strlit "target")target ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->Yl s child 112=Word msg ->Yl s msg 136=Word(n2w 0) -> (Yl s msg 168=Word(n2w 1) \/Yl s msg 104=Word target) -> (Yl s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->exists head last rv,reached prepared s driver head/\evaluate(driver,head)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\(exists u,caller_path(YkY "frame_start")Yce u prepared s/\Ykr u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Beacon Enter Frame Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
pose proof(reached_trans _ _ _ _ _ _ Beacon Enter)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as Root.
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args prog0 ls sh C0 S0 A E B Arenas;exact(U p x f args prog0 ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeFb input ctxt s0 k lower s t child D Un Pn Root Time Ev Run)as(launch&head&last&rv&Path&Visit&At&Drive&End&Keep).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct(YeFZ input ctxt s0 k lower s launch D Un Pn Root ltac:(lia)Path)as(Names&_).
assert(A:YF launch child)by(unfold YF;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Lroot.
pose proof(YaP _ _ _ _ Visit)as LL;rewrite Run in LL;cbn[snd]in LL.
destruct(evaluate(Yce,launch))as[x y]eqn:R in LL;cbn[snd]in LL.
pose proof(evaluate_clock _ _ _ _ R)as CL.
destruct(YYr input ctxt s0 k lower launch child D Un Pn Lroot ltac:(lia)A)as(rec&Fr&Cur&Floor&Gap).
rewrite Names in Cur.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Q:Ykr launch child).
{ refine(YeFc s launch child rec msg target(YJ _ _ C _ _ Root)Cur Floor Gap _ Room TargetLow Path Link Flag _).
2:{ destruct Code as[Disable|To];[now left|];destruct Operand as[Disable|Saved];[now left|].
right;split;[exact To|intro Held].
exact(YdZL input ctxt s0 k sys lower target b D Beacon Enter Frame Target ltac:(pose proof(Yay _ _ _ _ Scope);lia)U P Yce launch Lroot(eq_trans Held Saved)). }
destruct(YtQ child Fr)as(H&_);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(reached_trans _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj(ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End QawS.
Module QawT.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QawK QawJ Qd7 Qvz QaC Qdl Qas Qao QaG Qai Qcd QaM QjP QY Qab QaV QaH QaD QN QT QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeFh input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock t ->YF s child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->exists launch launched head last out,reached prepared s Yce launch/\ caller_path(YkY "frame_start")Yce launch prepared s/\ globals launch=globals s/\lower<=clock launch/\ evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\ Yj t=Yj last/\ reached Yce launch driver head/\evaluate(driver,head)=(Some(panSem.Return out),last) /\ YF launch child/\YaW launch bs tx msg fence first owns/\ (Ykr launch child ->YaW head bs tx msg fence first owns/\ YgD head bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start U P At Time Ev Cover Group Catalog Run.
destruct(Yhc _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Run)as(launch&launched&Path&Visit&_&Actual).
destruct(Ykp _ _ _ _ _ Path _ _ Actual)as(z&Back&Frame);rewrite Run in Back;injection Back as<-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(YaP _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(YeFX input ctxt s0 k lower s launch bs pl rows n bo arr tx log buf cell directory floor msg fence first owns D U P At ltac:(lia)Path Cover Group Catalog)as(Names&Tables&Before).
assert(LaunchTime:lower<=clock launch)by lia.
assert(Active:YF launch child)by(unfold YF;now rewrite Names).
destruct(YeFY input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns D U P(reached_trans _ _ _ _ _ _ At Visit)ltac:(lia)Active Cover Tables Before Actual)as(head&last&out&Head&Drive&End&Preserve).
exists launch,launched,head,last,out;split;[exact Visit|split;[exact Path|split;[exact Names|split;[exact LaunchTime|]]]].
exact(conj Actual(conj(eq_trans Frame End)(conj Head(conj Drive(conj Active(conj Tables Preserve)))))).
Qed.
End QawT.
Module QawU.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import QaM QJ.
Local Opaque evaluate.
Lemma Y07 {F} mark target(x y:state 64 F)p s:caller_path mark target x p s ->caller_path mark target y p s ->x=y.
Proof.
intros Path;revert y.
induction Path as[Hit|k sh e q s v Miss Arg Shape Next IH|a b s mid Miss Prefix Next IH|k sh f args q s pc ls rt v mid Miss Entry Body Binding ReturnShape Next IH];intros y Other;inversion Other;subst;try congruence.
- match goal with K:caller_path mark target y q(set_var k ?w s) |- _=>assert(w=v)by congruence;subst;exact(IH y K)end.
- match goal with K:caller_path mark target y b ?end_|- _=>assert(end_=mid)by congruence;subst;exact(IH y K)end.
- destruct Entry as(vs&Args&Lookup&Clock).
match goal with E:entry_call s f args ?pc' ?ls' ?rt' |- _=>destruct E as(vs' &Args' &Lookup' &Clock');assert(vs'=vs)by congruence;subst vs';assert(pc'=pc)by congruence;assert(ls'=ls)by congruence;subst end.
match goal with K:caller_path mark target y q(set_var k ?w(set_locals(locals s) ?end_)) |- _=>assert(w=v)by congruence;assert(end_=mid)by congruence;subst;exact(IH y K)end.
Qed.
End QawU.
Module QawV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qd7 Qvz QaC Qdl Qas Qao QaG Qai Qcd QaM QY Qab QaH QaD QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8 Qow Qao QaG QZ QawQ QawR QawS QXB Qcc Qcb Qfv Qacn QaC QawT QawU Q1U Qvz.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeFi input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b body sys ->Yj sys=Yj b ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared ready ->YF ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->exists head last ret,reached prepared ready driver head/\evaluate(driver,head)=(Some(panSem.Return ret),last) /\ Yj t=Yj last/\ (exists tx log buf dir floor msg fence first packet stop,let owns:=QbU.Yaj(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in YaW head bs tx msg fence first owns/\YgD head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(YkY "frame_start")Yce u prepared ready/\Ykr u child.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(YeFe input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)as(after&tailfin&opened&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&Journal&At&Tail&Mark&Name&End&Final&Clock&Target&Lo&Hi&Operand&Stable&Geometry&Publish&Cases).
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Beacon Enter))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YeFf sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\YF launch opened/\ YaW launch bs tx msg fence first(QbU.Yaj(YS bs pl rows n bo arr tx log(Qas.BuilderKeyBuffer buf)fence first)packet stop) /\YgD launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\ dispatch_startup_fields after launch opened msg/\(Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_&_&_&Normal)|(raised&dis&en&val&finish&post&end_&YJQ&Outcome&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Normal&Exn)].
- destruct Normal as(l&R&E&A&G&Bnd&F&O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_&_&l&R&E&A&G&Bnd&F&O);exists l;auto 8. }
destruct Ready as(launch&R&E&A&G&Bnd& (Link&Flag&Code) &O).
assert(ready=launch)by(exact(YdZd sys ready launch C Scope(reached_trans _ _ _ _ _ _ At R)));subst launch.
rewrite Call in E;injection E as<- <-.
pose proof G as(h&os&fs&ws&_&_&Max&BsEnd&TxEnd&Gap&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max.
assert(Choices:Yl ready msg 168=Word(n2w 1) \/Yl ready msg 104=Word target)by(destruct Code as[Disable|To];[now left|right;now rewrite To]).
assert(Saved:Yl ready msg 168=Word(n2w 1) \/memory ready target=memory sys target)by(destruct O as[Disable|Held];[now left|right;exact(eq_trans Held Stable)]).
destruct(YeFg input ctxt s0 k b sys ready t child lower msg target D Beacon Enter Frame Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia)ltac:(lia))as(head&z&ret&Head&Drive&Back& (launch&Path&Quiet) &Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Beacon(reached_trans _ _ _ _ _ _ Enter Scope))as Global.
set(owns:=QbU.Yaj(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in*.
destruct(YeFh input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns D Un Pn Global Cut Ev(fun b len Own=>or_introl Own)G Bnd Call)as(u&uend&actual&done_&v&Visit&Pu&Names&Tc&Eval&EndFrame&Site&DR&Ac&Gu&W).
assert(launch=u)by(exact(Y07 _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(YXI sys actual head C(reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ Visit Site))(reached_trans _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End QawV.
Module QawW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qvz QaC Qdl Qas Qao QaG Qai QaM Qab QaH QN QT QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8 Qow Qao QaG QawQ QawR Qcc Qcb Qfv QaC Qvz.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QawV.
Theorem YeFj input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b body sys ->Yj sys=Yj b ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared ready ->YF ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->exists head last ret,reached prepared ready driver head/\evaluate(driver,head)=(Some(panSem.Return ret),last) /\ Yj t=Yj last/\ (exists tx log buf dir floor msg fence first packet stop,let owns:=QbU.Yaj(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in YaW head bs tx msg fence first owns/\YgD head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\forall a,w2n a<scratchStart ->memory head a=memory ready a.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(YeFi input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child D Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut)as(head&last&ret&Head&Drive&End&Catalog&Words&Launch).
exists head,last,ret;exact(conj Head(conj Drive(conj End(conj Catalog Words)))).
Qed.
End QawW.
Module QawX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT Qcc Qas QfG Qfv QaH Qcb Qai Qab QU QN QT QJ QG QY Qavp QaG Qow Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qavx Qavy Qao QaG Qavz QaJ QawH QfQ Qb8 QqP Qun Qaw4.
Theorem YeFk input ctxt s0 k b out sys lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yas out ->reached Yas out body sys ->lower<=clock(snd(evaluate(body,sys))) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,YgA pl bo a ->memory t a=memory s a) ->YeEx sys lower bs pl rows n bo arr cell(YgA pl bo).
Proof.
intros D start Beacon Pl Out Sys Time Prior Cell U P Prepared.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
refine(YeEz input ctxt s0 k sys lower bs pl rows n bo arr cell _ D Root U P Prepared _).
intros raised s t val child msg tx log buf dir floor fence first target owns Cover Path Run Cut Target Tgt Fr Ev Leaf Slot Link Inputs Handle Order Floor BufLo BufFit Warm Catalog.
pose proof Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo1 input ctxt s0 k out body sys D Out Sys)as(owner1&B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(Ywd input ctxt s0 k out body sys _ _ D Out Sys Bs Sk)as KeyLow.
assert(Tsys:lower<=clock sys)by(pose proof(Yay _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YeF6 input ctxt s0 k b sys _ s pl target lower D Beacon Pl Root Target Tsys U P Path)as(nib&Nib&Nlow&Sponge&PlLow).
exact(YeFV input ctxt s0 k b out sys s t raised val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first target owns D Beacon Pl Target Tgt Prior Out(reached_trans _ _ _ _ _ _ Sys Path)Sys Path Time Fr Ev Link Inputs Handle Slot Order ltac:(lia)ltac:(lia)Cell BufFit KeyEnd ltac:(lia)Cover Warm Catalog Leaf U P Run Cut).
Qed.
End QawX.
Module QDM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT Qas QfG Qfv QaH Qab QN QT QJ Qavp Qow Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qavx Qavy Qao Qavz QfQ QqP Qaw4.
Import QawW QawX FrameIterationWork.
Import QBT QaQ.
Definition YeFl {F} bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(s:state 64 F):=Y7 s bs tx msg fence first owns/\YFK s bs pl rows n bo arr tx log buf cell dir floor(w2n fence).
Import QlT QoL Qau QaK.
Lemma YUK {F}(s t:state 64 F)hp owns rows:Yj t=Yj s ->Ydd s hp owns rows ->Ydd t hp owns rows.
Proof.
intros Frame[All Peers];split;[|exact Peers].
intros r I;destruct(All r I)as((Base&Width&Wide&Content) &Apart).
split;[split;[exact Base|split;[exact Width|split;[exact Wide|]]]|exact Apart].
apply(Yma s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
intros b n a _ _;exact(f_equal(fun z=>memory z a)Frame).
Qed.
Lemma YeFm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:Yj t=Yj s ->YeFl bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->YeFl bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros Frame[Tables(hp&segments&records&zones&old&fresh&index&Ptr&Dir&Block&Tx&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads)].
split.
- destruct Tables as(h&os&fs&ws&H&A&Max&Bs&TxBound&Fence&Msg&Top&B&T&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YUK s t h owns _ Frame Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
- exists hp,segments,records,zones,old,fresh,index.
do 17(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(YUK s t hp _ _ Frame Group).
all:try exact(YuU s t hp dir segments records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
Qed.
End QDM.
Module QST.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qay Qcc QcJ.
Open Scope N_scope.
Import alignment.
Import Qas QcA Qcy Qau QbO Qbh QdB Qfw Qae QaK QBT.
Lemma Ywq {F}(s:state 64 F)hp top base specs xs ys:List.Forall2(YaV s base)specs xs ->List.Forall2(YaV s base)specs ys -> (forall r,List.In r xs ->Ybi s hp r) ->(forall r,List.In r ys ->Ybi s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaV s base spec ?peer|-_=>assert(E:r=peer)by(apply(Ya9 s hp top r peer(Rx r(or_introl eq_refl)) (Ry peer(or_introl eq_refl)));destruct Bound as((_&A) &_);destruct Other as((_&B) &_);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Theorem YeFn {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling msg fence first:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YFK s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YeAJ s pl rows n bs ->(exists idx,YFw s bo arr idx) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) ->aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n(YD bs)+64<=w2n arr+128 ->YbT s bo arr pl rows n bs cell.
Proof.
intros(hp&os&fs&ws&H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds) (top&parts&records&zones&old&fresh&r&H' &Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Payload Journal Log Buf Al Lo End Before KeyEnd.
unfold Yn in H,H';rewrite H in H';injection H' as<-.
assert(Ident:os=old).
{ apply(Ywq s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl I)))). }
subst os.
assert(Rold:forall q,List.In q old ->YaD s hp q).
{ intros q I;exact(Strong q(in_or_app _ _ _(or_introl I))(or_introl I)). }
split;[exact Payload|split;[exact Journal|split]].
- exists hp,log,buf,old,r;split;[exact H|split;[exact Log|split;[exact Buf|split;[exact Al|split;[exact Lo|split;[lia|split;[exact Bl|split]]]]]]].
+split.
*intros x I;destruct(proj1 G x(in_or_app _ _ _(or_introl I)))as(_&Away).
split;[exact(Rold x I)|intros b k p m R S;exact(Away b k p m(or_introl R)S)].
*intros x y X Y Ne;exact(proj2 G x y(in_or_app _ _ _(or_introl X))(in_or_app _ _ _(or_introl Y))Ne).
+split;[rewrite !map_app in Unique;exact(NoDup_app_remove_r _ _(NoDup_app_remove_r _ _ Unique))|split;[intros b k R;exact(Bounds b k(or_introl(or_introl R)))|]].
refine(conj Name(conj Width(conj Start(conj Ready(conj _ Scratch))))).
intros b len p bytes[Prefix|[(-> & ->)|(peer&In&Segment)]]Piece.
*exact(Apart b len p bytes(or_introl Prefix)Piece).
*pose proof(proj2(Ydo s hp r p bytes Ready Piece));right;lia.
*apply(Apart b len p bytes);[right;right;exists peer;split;[apply in_or_app;now left|exact Segment]|exact Piece].
- exists hp,directory,parts,records,zones,buf,floor;split;[exact Dir|split].
+split.
*intros items Bind All;assert(items=old)by(exact(Yvu s hp hp bs _ items old Bind B All Rold)).
subst items;intros x I;exact(Sep x(in_or_app _ _ _(or_introl I))).
*intros q K Q;rewrite Name in K;injection K as Eq.
assert(r=q)by(exact(Ya9 s hp hp r q(YaQ s hp r Ready)(YaQ s hp q Q)Eq));now subst.
+destruct Regions as(BlockRegion&_&Cell&K&S).
exact(conj Floor(conj(conj Before Bound)(conj Buf(conj KeyEnd(conj BlockRegion(conj Cell(conj K S))))))).
Qed.
End QST.
Module Q8o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qay Qcc QcJ Qan.
Open Scope N_scope.
Import alignment.
Import Qas Qau QbO Qbh QdB Qat Qfw Qae Qan Qa8 QaP Qmu Qbl QeB Qby QST Qt8 QBT QaK.
Lemma YeFo {F}(s:state 64 F)bs rows members spec:List.Forall2(YaV s bs)rows members ->List.In spec rows ->exists r,List.In r members/\YaV s bs spec r.
Proof.
intros P;induction P as[|q r qs rs B Rest IH];intros In;[contradiction|].
destruct In as[<-|In];[exists r;auto using in_eq|].
destruct(IH In)as(item&I&R);exists item;split;[now right|exact R].
Qed.
Theorem YeFp {F}(s:state 64 F)bs pl rows n bo arr tx log buf hp cell dir floor ceiling:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YFK s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yn s hp ->w2n YG<=w2n bs -> (forall b k,journal_output_regions(YD bs)log bo arr b k ->YU b k bs 80) ->exists tab,Yzd s hp bs tab(journal_output_regions(YD bs)log bo arr).
Proof.
intros B(top&parts&records&zones&old&fresh&index&Ptr&D&Bl&Tr&Gr&Strong&Rest)Hp Floor Sep.
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YeFo s bs _ _ YaJ Bl(ltac:(apply in_or_app;right;now left)))as(r&In&Slot&Width&Stride).
change(Yau r=20)in Width;change(table_stride r=24)in Stride.
destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as(_&Apart).
pose proof(Strong r(in_or_app _ _ _(or_introl In))(or_introl In))as Ready.
assert(Shape:r=Ynm(Yq r)(table_arrays_at r)).
{ destruct r as[t w lanes arrays];cbn in Width;change(8*lanes=24)in Stride;subst w.
assert(lanes=3)by lia;now subst. }
assert(Head:YV r(Yq r)88)by(left;auto).
pose proof(proj2(Ydo s hp r _ _ Ready Head))as Bound.
pose proof(proj1 Ready)as Low.
assert(Gap:w2n bs+80<=w2n(Yq r)).
{ pose proof(Apart(n2w 88)(w2n bs+80-88)(Yq r)88(or_introl(or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))))Head)as S.
unfold YU in S;change(w2n(n2w 88:word 64))with 88 in S;change(w2n YG)with 2701132496 in Floor;unfold sourceBase in Low;lia. }
exists(Yq r);split;[exact B|split;[exact Slot|split;[exact Floor|split;[exact Gap|split;[exact Bound|split;[exact Sep|]]]]]].
apply(Ycld s hp(Yq r)(table_arrays_at r)).
- now rewrite<-Shape.
- rewrite<-Shape;intros b k p m R S;exact(Apart b k p m(or_introl(or_intror(or_intror(or_intror(or_introl R)))))S).
Qed.
Theorem YeFq {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx ceiling msg fence first:system_builder_geometry en bs tx arr buf floor ->YFw en bo arr oldidx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) -> (forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->Yph t bo(w2n arr+128)[(56,arr);(64,idx)] ->YeAJ t pl rows n bs ->Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YFK t bs pl rows n bo arr tx log buf cell directory floor ceiling ->YbT t bo arr pl rows n bs cell.
Proof.
intros[Buf Order KeyEnd Base Align High Floor] (h&key&l&owner&old&H&K&L&Cap&Low&Before&End&Gap&Out&Read)Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as<-;rewrite J in L;injection L as<-.
destruct Read as(B&_&Sponge&_&_&Apart&_);rewrite Bs in B;injection B as<-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(YeFn t bs pl rows n bo arr tx log buf cell directory floor ceiling msg fence first Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp&os&fs&ws&Hp&_&_&_&_&_&_&_&Bt&_).
destruct(YeFp t bs pl rows n bo arr tx log buf hp cell directory floor ceiling Bt Scan Hp Sponge Apart)as(tab&R).
exists idx,hp,(YD bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End Q8o.
