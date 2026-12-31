From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0006 ProofBatch0002 ProofBatch0011 ProofBatch0046 ProofBatch0047 ProofBatch0010 ProofBatch0005 ProofBatch0001 ProofBatch0060 ProofBatch0021 ProofBatch0067 ProofBatch0028 ProofBatch0059 ProofBatch0039 ProofBatch0007 ProofBatch0040 ProofBatch0012 ProofBatch0013 ProofBatch0023 ProofBatch0068 ProofBatch0024 ProofBatch0025 ProofBatch0049 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0035 ProofBatch0037 ProofBatch0034 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0054 ProofBatch0051 ProofBatch0044 ProofBatch0045 ProofBatch0055 ProofBatch0009 ProofBatch0026 ProofBatch0057 ProofBatch0041 ProofBatch0004 ProofBatch0056 ProofBatch0065 ProofBatch0063.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
Module Qate.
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
Import QQ Qae Qad Qbb Qrl QaP Qvd QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import QY.
Local Opaque guestAst.
Import QCh QG Qcw Qat Qac QatW QatY QqE Qata QaP Qvd Qatc Qatd.
Definition Ye8c {F}(en:state 64 F)frame:=exists hp accounts key segments residents,Yn en hp/\ aligned 3 hp/\ w2n hp<=w2n Yy/\ 96<=w2n hp/\ FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord accounts) /\ Ya en(strlit "addr")key/\ Yov en hp accounts 20 24 segments(fun u=>YGZ u residents) /\ (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ (forall a,YcM key 20 a ->exists b len,segments b len/\YC b len a) /\w2n key+20<=dimword 64/\ owned_below frame hp/\(forall x,cells frame x ->forall b len,residents b len ->Qvd.outside_bytes x b len) /\(forall x,cells frame x ->exists b len,segments b len/\YC b len x).
Lemma Ye8d {F}(en:state 64 F)frame:Ye8c en frame ->Ye8a en frame.
Proof.
intros(hp&accounts&key&segments&residents&H&A&Hi&Lo&Table&Key&I&Bounds&Query&Fit&Bound&Away&Coverage).
exists hp,accounts,key,segments,residents;exact(conj H(conj A(conj Hi(conj Lo(conj Table(conj Key(conj I(conj Bounds(conj Query(conj Fit(conj Bound Away))))))))))).
Qed.
Theorem Ye8e {F}(start s t:state 64 F)frame rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->Ye8c s frame ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return rv),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M B Enter(hp&accounts&key&segments&residents&H&A&Hi&Lo&Table&Key&I&Bounds&Query&Fit&Bound&Away&Coverage)Run a Own.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye8Z s t accounts key rv Ms Table Key Run)as[Fr|(entry&fin&At&Tail&Pre&K&Exit)].
- change(memory(Yj t)a=memory s a);rewrite Fr;reflexivity.
- destruct(Ye8V s hp accounts 20 24 segments(fun u=>YGZ u residents)I)as(Layout&Values).
pose proof(Ye8W s hp accounts 20 24 Ms Layout)as Base.
pose proof(Ye8R s accounts hp Ms Layout)as Low.
assert(He:Yn entry hp)by(change(Yn(Yj entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(Yj entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:Yov entry hp accounts 20 24 segments(fun u=>YGZ u residents))by(change(Yov(Yj entry)hp accounts 20 24 segments(fun u=>YGZ u residents));rewrite Pre;exact I).
destruct(Ye8T start entry fin hp accounts key rv segments residents M B(reached_trans _ _ _ _ _ _ Enter At)He(conj Low Hi)Lo Te Base K Ie Bounds Query Fit Tail)as(_&last&next&Ptr&Align&Size&Room&Next&Rows&Member&Kept).
destruct(Coverage a Own)as(b&len&Seg&Cell);change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(Yj entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End Qate.
Module Qatf.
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
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import Qfw QIT QqE QCh.
Definition Ye8f {F}(s:state 64 F)hp tab segments regions:=Yn s hp/\FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\88<=w2n tab/\ Yov s hp tab 20 24 segments(fun u=>YGZ u regions) /\ (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ (forall b len,regions b len ->w2n b+len<=w2n hp).
Example fresh_keeps_directory:forallb(Qag.entry_ok(strlit "bal_accounts")Ye7z)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")Ye7z Qc4.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qatf.
Module QdB.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qae Qbb Qrl Qaa QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT Qaa.
Local Opaque guestAst.
Import QCh Qat Qqz Qarr QqE QBR Qars Qatf.
Definition YzV:=word 64->account_list_kind->word 64->N->Prop.
Definition YMr(records:word 64->Prop)(zones:YzV)b len:=exists ad k,records ad/\zones ad k b len.
Record account_list_catalog {F}(s:state 64 F)(hp:word 64)(segments:word 64->N->Prop)(records:word 64->Prop)(zones:YzV):Prop:={
catalog_lists:forall ad,records ad ->forall k,YL8 s(zones ad k)ad(Yvg k)(Yuu k);catalog_records:forall ad,records ad ->YxO segments ad 40;catalog_coverage:forall ad k b len,records ad ->zones ad k b len ->YxO segments b len;catalog_record_apart:forall ad peer k b len,records ad ->records peer ->zones peer k b len ->YU ad 40 b len;catalog_lists_apart:forall ad peer k j,records ad ->records peer ->(ad<>peer \/k<>j) ->forall b len q size,zones ad k b len ->zones peer j q size ->YU b len q size;catalog_limit:forall ad k b len,records ad ->zones ad k b len ->w2n b+len<=w2n hp }.
Lemma YE7 {F}(s:state 64 F)(small large:word 64->N->Prop)ad off width: (forall b len,small b len ->large b len) ->YL8 s small ad off width ->YL8 s large ad off width.
Proof.
intros Grow(l&d&n&cap&Fld&W&Used&Cap&Width&Order&Before&Span& (b&len&R&L&H) & (q&size&A&L' &H')).
exists l,d,n,cap;split;[exact Fld|split;[exact W|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Order|split;[exact Before|split;[exact Span|split]]]]]]]].
- exists b,len;exact(conj(Grow b len R)(conj L H)).
- exists q,size;exact(conj(Grow q size A)(conj L' H')).
Qed.
Theorem Ye8g {F}(s:state 64 F)hp tab segments records zones:Yn s hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) ->88<=w2n tab -> (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yov s hp tab 20 24 segments(fun _ ad=>records ad) ->account_list_catalog s hp segments records zones ->Ye8f s hp tab segments(YMr records zones).
Proof.
intros H Name Base Bounds I[Lists RowCover Cover SeparatedRanges Pairs Limit].
split;[exact H|split;[exact Name|split;[exact Base|split;[|split;[exact Bounds|intros b len(ad&k&A&R);exact(Limit ad k b len A R)]]]]].
destruct I as[E|(Layout&Values)];[left;exact E|right;split;[exact Layout|]].
refine(Ybn7 s tab _ _ _ _ Values);intros ad Known u Same.
assert(A:records ad)by(exact(Known s ltac:(unfold Y9C;intros;reflexivity))).
assert(All:forall k,YL8 u(YMr records zones)ad(Yvg k)(Yuu k)).
{ intros k;apply(YE7 u(zones ad k)_ ad _ _);[intros b len R;exists ad,k;auto|].
refine(Ye49 s u _ ad k(Lists ad A k)_).
intros x[->|(b&len&R&Cell)].
- destruct(RowCover ad A)as(b&len&R&L&Upper);apply(Same b len _ R).
assert(O:Yvg k<=32)by(destruct k;cbn;lia);specialize(Bounds b len R);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- destruct(Cover ad k b len A R)as(q&size&S&L&U);apply(Same q size x S);unfold YC in*;lia. }
exact(conj(All BalanceList)(conj(All NonceList)(All CodeList))).
Qed.
Definition YcW {F}(s:state 64 F)hp tab segments records zones:=Yn s hp/\FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\88<=w2n tab/\ (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ Yov s hp tab 20 24 segments(fun _ ad=>records ad) /\account_list_catalog s hp segments records zones.
Lemma Ye8h {F}(s:state 64 F)hp tab segments records zones:YcW s hp tab segments records zones ->Ye8f s hp tab segments(YMr records zones).
Proof. intros(H&Name&Low&B&Index&Lists);exact(Ye8g s hp tab segments records zones H Name Low B Index Lists). Qed.
End QdB.
Module Qatg.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl Qaa QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT Qaa.
Local Opaque guestAst.
Import QCh Qat Qarr QqE QBR Qars QdB.
Lemma Ye8i {F}(s:state 64 F)hp segments records zones ad k x:account_list_catalog s hp segments records zones -> (forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->Ye48 ad k(zones ad k)x ->exists b len,segments b len/\YC b len x.
Proof.
intros[_ R C _ _ _]Bounds A[->|(b&len&In&Cell)].
- destruct(R ad A)as(b&len&S&L&H);exists b,len;split;[exact S|].
assert(O:Yvg k<=32)by(destruct k;cbn;lia);specialize(Bounds b len S);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- destruct(C ad k b len A In)as(q&n&S&Lo&Hi);exists q,n;split;[exact S|unfold YC in*;lia].
Qed.
Theorem Ye8j {F}(s t:state 64 F)hp(stop:word 64)segments(more:word 64->N->Prop)records zones:account_list_catalog s hp segments records zones ->w2n hp<=w2n stop -> (forall b len,segments b len ->w2n b+len<=w2n hp) ->(forall b len,segments b len ->more b len) ->Y9C s t segments ->account_list_catalog t stop more records zones.
Proof.
intros Catalog Grow Bounds Extend Keep.
destruct Catalog as[Lists R C Apart Pairs Limit].
assert(Cover:forall b len,YxO segments b len ->YxO more b len)by(intros b len(q&size&S&L&H);exists q,size;auto).
constructor.
- intros ad A k;refine(Ye49 s t(zones ad k)ad k(Lists ad A k)_).
intros x X;destruct(Ye8i s hp segments records zones ad k x ltac:(constructor;assumption)Bounds A X)as(b&len&S&Cell);exact(Keep b len x S Cell).
- intros;apply Cover,R;assumption.
- intros;apply Cover;eapply C;eassumption.
- exact Apart.
- exact Pairs.
- intros ad k b len A B;specialize(Limit ad k b len A B);lia.
Qed.
End Qatg.
Module Qath.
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
Import QN QT QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl Qaa QaP Qvd QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT Qaa.
Local Opaque guestAst.
Import Qat Qarr QqE QBR Qars QdB Qatg QatE.
Theorem Ye8k {F}(s:state 64 F)hp segments records zones ad peer k j l:account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->records peer ->(ad<>peer \/k<>j) ->Yl s ad(Yvg k)=Word l ->let frame:=Y8Y(Ye48 peer j(zones peer j))(memory s)in exists data n cap,w2n l+24<=w2n data/\YCQ s l data hp n cap(Yuu k)frame.
Proof.
intros Cat Bounds A P Dist Slot frame;pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
apply(Ye3z s(zones ad k)ad(Yvg k)(Yuu k)l hp frame(Lists ad A k)Slot).
- intros x Read;destruct(Ye8i s hp segments records zones peer j x Cat Bounds P Read)as(b&len&R&C);specialize(Bounds b len R);unfold YC in C;lia.
- intros x Read b len R;change(Ye48 peer j(zones peer j)x)in Read.
destruct Read as[->|(q&size&S&C)].
+destruct(Rows peer P)as(q&size&Seg&L&H);specialize(Bounds q size Seg).
pose proof(Apart peer ad k b len P A R)as D;assert(O:Yvg j<=32)by(destruct j;cbn;lia).
unfold Qvd.outside_bytes;rewrite Yo by(pose proof(w2n_lt hp);lia);destruct D;[left|right];lia.
+pose proof(Pairs ad peer k j A P Dist b len q size R S)as D;unfold YC in C;unfold Qvd.outside_bytes;destruct D;[right|left];lia.
Qed.
End Qath.
Module Qati.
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
Import QN QT QU Qdc Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR Qab Qvd QaP QQ Qad Qae Qax Qbe Q4J QJ Qarn Qaro.
Definition indexed_row_tail width arg body:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[arg;Const(n2w width);loc "idx"]body.
Import Q4J.
Theorem Ye8l {F}(s t:state 64 F)width arg body l data hp count cap frame idx rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s arg=Some(ValWord l) ->Ya s(strlit "idx")idx ->YCQ s l data hp count cap width frame -> (forall(writer fin:state 64 F)ptr,Ya writer(strlit "e")ptr -> (forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k) ->w2n ptr+width<=w2n Yy ->evaluate(body,writer)=(Some(panSem.Return rv),fin) ->forall a,outside_bytes a ptr width ->memory fin a=memory writer a) ->evaluate(indexed_row_tail width arg body,s)=(Some(panSem.Return rv),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High Arg Id Layout Writer Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&slot&z&fin&Args&Look&Call&Tail& ->).
change(extra.OPT_MMAP(eval s)[arg;Const(n2w width);loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Arg in Args;change(eval s(loc "idx"))with(FLOOKUP(locals s)(strlit "idx"))in Args;rewrite Id in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ye03 entry z l data hp count cap width frame idx slot M H High eq_refl eq_refl eq_refl Layout Call)as(ptr& -> &Fit&Fr).
lazymatch type of Tail with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Same:forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ne;unfold writer;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
intros a Owned;destruct(Fr a Owned)as(Away&SameCell).
change(memory fin a=memory s a);rewrite(Writer writer fin ptr(YaT _ _ _)Same Fit Tail a Away);exact SameCell.
Qed.
Import QatS Qaro Qarn.
Theorem Ye8m {F}kind(s t:state 64 F)l data hp count cap frame idx rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s(Ye8G kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->YCQ s l data hp count cap(row_width kind)frame ->evaluate(Y6D kind,s)=(Some(panSem.Return rv),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High Arg Id V Layout Run.
refine(Ye8l s t _ _ _ l data hp count cap frame idx rv M H High Arg Id Layout _ Run).
intros writer fin ptr E Same Fit Write;destruct kind.
- destruct V as(payload&V&Ty);apply(Ye3g writer fin ptr(strlit "post_balance")payload rv E);try assumption;rewrite Same by discriminate;exact V.
- destruct V as(c&len&C&L);apply(Ye3a writer fin ptr c len rv E);try assumption;unfold Ya;rewrite Same by discriminate;assumption.
- destruct V as(payload&V&Ty);apply(Ye3g writer fin ptr(strlit "new_value")payload rv E);try assumption;rewrite Same by discriminate;exact V.
Qed.
End Qati.
Module Qatj.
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
Import QN QT QU QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb Qrl QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import Qarr QqE QBR Qars QdB Qath QatS Qati.
Theorem Ye8n {F}kind(s t:state 64 F)hp segments records zones ad peer k j l idx rv:account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->records peer ->(ad<>peer \/k<>j) ->Yl s ad(Yvg k)=Word l ->row_width kind=Yuu k ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s(Ye8G kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Y6D kind,s)=(Some(panSem.Return rv),t) ->YL8 t(zones peer j)peer(Yvg j)(Yuu j).
Proof.
intros Cat Bounds A P Dist Slot W M H High Arg Id V Run.
destruct(Ye8k s hp segments records zones ad peer k j l Cat Bounds A P Dist Slot)as(data&n&cap&Before&Layout).
rewrite<- W in Layout.
pose proof(Ye8m kind s t l data hp n cap _ idx rv M H High Arg Id V Layout Run)as Keep.
refine(Ye49 s t(zones peer j)peer j _ Keep);destruct Cat as[Lists Rows Cover Apart Pairs Limit];exact(Lists peer P j).
Qed.
End Qatj.
Module Qatk.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import Qarr QqE QBR QdB.
Definition Ye8o(zones:YzV)(ad:word 64)k(updated:word 64->N->Prop):YzV:=fun p j=>if decide(p=ad/\j=k)then updated else zones p j.
Theorem Ye8p {F}(s t:state 64 F)hp(stop:word 64)segments(more:word 64->N->Prop)records zones ad k(updated:word 64->N->Prop):account_list_catalog s hp segments records zones ->records ad ->w2n hp<=w2n stop -> (forall b len,segments b len ->w2n b+len<=w2n hp) ->(forall b len,segments b len ->more b len) -> (forall b len,updated b len ->zones ad k b len \/(w2n hp<=w2n b/\w2n b+len<=w2n stop/\YxO more b len)) ->YL8 t updated ad(Yvg k)(Yuu k) -> (forall p j,records p ->(ad<>p \/k<>j) ->YL8 t(zones p j)p(Yvg j)(Yuu j)) ->account_list_catalog t stop more records(Ye8o zones ad k updated).
Proof.
intros[Lists Rows Cover Apart Pairs Limit]A Grow Bounds Ext Shape Live Other.
assert(RecLow:forall p,records p ->w2n p+40<=w2n hp)by(intros p R;destruct(Rows p R)as(b&n&B&L&H);specialize(Bounds b n B);lia).
assert(Inc:forall b n,YxO segments b n ->YxO more b n)by(intros b n(q&z&Q&L&H);exists q,z;auto).
assert(Dist:forall(p:word 64)(j:account_list_kind),~(p=ad/\j=k) ->ad<>p \/k<>j)by(intros p j N;destruct(decide(ad=p))as[->|D];[right;intro E;apply N;split;congruence|left;exact D]).
constructor.
- intros p P j;unfold Ye8o;destruct(decide _)as[(-> & ->)|N];[exact Live|apply Other;auto].
- intros;apply Inc,Rows;assumption.
- intros p j b n P;unfold Ye8o;destruct(decide _)as[(-> & ->)|N];intro S.
+destruct(Shape b n S)as[Old|(_&_&C)];[apply Inc;exact(Cover ad k b n A Old)|exact C].
+apply Inc;exact(Cover p j b n P S).
- intros p q j b n P Q;unfold Ye8o;destruct(decide _)as[(-> & ->)|N];intro S.
+destruct(Shape b n S)as[Old|(L&H&C)];[exact(Apart p ad k b n P A Old)|left;specialize(RecLow p P);lia].
+exact(Apart p q j b n P Q S).
- intros p q i j P Q D b n c z;unfold Ye8o;destruct(decide(p=ad/\i=k))as[(-> & ->)|N],(decide(q=ad/\j=k))as[(-> & ->)|N'];intros X Y.
+destruct D;congruence.
+destruct(Shape b n X)as[B|(L&H&C)];[exact(Pairs ad q k j A Q D b n c z B Y)|right;pose proof(Limit q j c z Q Y);lia].
+destruct(Shape c z Y)as[B|(L&H&C)];[exact(Pairs p ad i k P A D b n c z X B)|left;pose proof(Limit p i b n P X);lia].
+exact(Pairs p q i j P Q D b n c z X Y).
- intros p j b n P;unfold Ye8o;destruct(decide _)as[(-> & ->)|N];intro S.
+destruct(Shape b n S)as[B|(_&H&_)];[pose proof(Limit ad k b n A B);lia|exact H].
+pose proof(Limit p j b n P S);lia.
Qed.
End Qatk.
Module Qatl.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import QD2 Qarr QqE QBR QdB Qatk.
Theorem Ye8q {F}(s t:state 64 F)hp(stop:word 64)segments records zones ad k updated:account_list_catalog s hp segments records zones ->records ad ->w2n hp<=w2n stop -> (forall b len,segments b len ->w2n b+len<=w2n hp) -> ((updated=zones ad k/\stop=hp) \/(updated=Yqj(zones ad k)hp stop/\w2n hp+24<=w2n stop)) ->YL8 t updated ad(Yvg k)(Yuu k) -> (forall p j,records p ->(ad<>p \/k<>j) ->YL8 t(zones p j)p(Yvg j)(Yuu j)) ->exists more,(more=segments \/(more=Yqj segments hp stop/\w2n hp+24<=w2n stop)) /\ account_list_catalog t stop more records(Ye8o zones ad k updated).
Proof.
intros Cat A G B[(-> & ->)|(-> &Size)]Live Other.
- exists segments;split;[left;reflexivity|].
eapply Ye8p;[exact Cat|exact A|lia|exact B|auto|intros;left;assumption|exact Live|exact Other].
- exists(Yqj segments hp stop);split;[right;auto|].
eapply Ye8p;[exact Cat|exact A|exact G|exact B|intros;left;assumption| |exact Live|exact Other].
intros b len[S|(-> & ->)];[left;exact S|right;split;[lia|split;[lia|]]].
exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End Qatl.
Module Qatm.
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
Import QN QT QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl Qaa QaP Qvd QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT Qaa.
Local Opaque guestAst.
Import Qarr QqE.
Lemma Ye8r {F}(s:state 64 F)regions ad off width l hp:YL8 s regions ad off width ->Yl s ad off=Word l ->off+8<=40 -> (forall b len,regions b len ->w2n b+len<=w2n hp) ->exists d n cap,w2n ad+40<=w2n l/\w2n l+24<=w2n d/\w2n d+cap*width<=w2n hp/\YxO regions l 24/\YxO regions d(cap*width) /\ YCQ s l d hp n cap width(Yja(ad+n2w off)%w(Word l)).
Proof.
intros(l' &d&n&cap&Slot&Words&Count&Cap&Width&Order&Before&Span&Head&Buf)Read FieldOff Regions.
rewrite Read in Slot;injection Slot as<-.
assert(Old:w2n d+cap*width<=w2n hp)by(destruct Buf as(b&len&R&_&End);specialize(Regions b len R);lia).
set(a:=(ad+n2w off)%w);set(frame:=Yja a(Word l)).
assert(A:w2n a=w2n ad+off)by(unfold a;apply Yo;pose proof(w2n_lt l);lia).
assert(Layout:YCQ s l d hp n cap width frame).
{ split;[exact Words|split;[exact Count|split;[exact Cap|split;[exact Width|split;[exact Span|]]]]].
intros x Own;change(x=a)in Own;subst x;split;[lia|split;[left;lia|]];intros i J Eq;apply(f_equal w2n)in Eq.
change(w2n a=w2n(l+n2w i)%w)in Eq;assert(Small:i<=16)by(destruct J as[<-|[<-|[<-|[]]]];lia).
rewrite(Yo l i)in Eq by(pose proof(w2n_lt d);lia);lia. }
exists d,n,cap;exact(conj Order(conj Before(conj Old(conj Head(conj Buf Layout))))).
Qed.
End Qatm.
Module Qatn.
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
Import QQ7 QQ Qae Qad Qbb Qrl QUC Qag Qd2.
Definition Ye8s:=Eval vm_compute in call_closure 5000[] [strlit "memcpy"].
Definition Ye8t f:=existsb(fun k=>bool_decide(k=f))Ye8s.
Example growth_copy_heap_closed:forallb(Qag.entry_ok(strlit "heap_ptr")Ye8t)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ye8u {F}(s t:state 64 F)hp count width:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->width*count*2<dimword 64 ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w count) ->evaluate(YdUL,s)=(None,t) ->Yn t(Yab hp(n2w(width*count*2))) /\w2n hp+width*count*2<=w2n(Yab hp(n2w(width*count*2)))<=w2n Yy.
Proof.
intros M H High Fit Es Cap Run;cbv[YdUL Yh guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _[?e] ?tail,_)=_=>assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);destruct(YcVC s t _ e tail _ hp M H High A Run)as(b&fin&Mb&Lb&Mem&Ptr&Room&Lim&Tail&Mt&G&_);unfold Yn;rewrite G,(Yap _ _ growth_copy_heap_closed(tail,b) (proj1 Mb)eq_refl _ _ Tail);rewrite w2n_n2w,N.mod_small in Room by exact Fit;auto end.
Qed.
End Qatn.
Module QSl.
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
Import QN QT QU QZ Qa1 Qnc Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb Qrl QaD Qatn Qag.
Theorem Ye8v {F}(s t:state 64 F)l hp count cap width rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->cap<dimword 64 ->count<=cap ->width*cap*2<dimword 64 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Yl s l 8=Word(n2w count) ->Yl s l 16=Word(n2w cap) ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->let spare:=count<?cap in let stop:=if spare then hp else Yab hp(n2w(width*cap*2))in Yn t stop/\w2n hp+(if spare then 0 else width*cap*2)<=w2n stop<=w2n Yy.
Proof.
intros M H Lim Fit Counts Room List Size N Cap Run.
set(n:=n2w count:word 64)in*;set(c:=n2w cap:word 64)in*;set(esz:=n2w width:word 64)in*.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YtB s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YtB one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")c/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl SeqRun)as(g&Guard&Tail)end.
assert(Mg:mapped g)by(eapply YI;[exact Guard|exact M]).
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(GuardTest:(n<+c)%w=(count<?cap))by(unfold n,c;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity).
rewrite GuardTest in Guard;cbn zeta.
lazymatch type of Tail with evaluate(?p,g)=_=>assert(HeapTail:forall stop,Yn g stop ->Yn last stop)by(intros stop P;unfold Yn;rewrite(Yap _ _ growth_copy_heap_closed(p,g) (proj1 Mg)eq_refl _ _ Tail);exact P)end.
destruct(count<?cap)eqn:Spare;cbn iota in Guard.
- change(evaluate(Skip,entry)=(None,g))in Guard;rewrite evaluate_eqn in Guard;injection Guard as<-.
split;[apply HeapTail;exact H|lia].
- apply N.ltb_ge in Spare;assert(count=cap)by lia;subst count.
destruct(Ye8u entry g hp cap width M H Lim Room Se Ce Guard)as(P&Span);split;[apply HeapTail;exact P|exact Span].
Qed.
End QSl.
Module Qato.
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
Import QN QT QU Qdc Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR Qab Qvd QaP QQ Qad Qae Qax Qar6 QSl Qatn Qag.
Definition pushed_end(hp:word 64)(count cap width:N):=if count<?cap then hp else Yab hp(n2w(width*cap*2)).
Theorem Ye8w {F}(s t:state 64 F)l data hp count cap width frame rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->YCQ s l data hp count cap width frame ->evaluate(Ye01,s)=(Some(panSem.Return rv),t) ->Yn t(pushed_end hp count cap width) /\w2n hp+(if count<?cap then 0 else width*cap*2)<=w2n(pushed_end hp count cap width)<=w2n Yy.
Proof.
intros M H High L W((D&Nn&K) &Count&Cap&Width&Span&Apart)E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&body&ls&rt&slot&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Fit:cap<dimword 64/\width*cap*2<dimword 64)by(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
destruct(Ye8v entry z l hp count cap width slot M H High(proj1 Fit)Count(proj2 Fit)eq_refl eq_refl Nn K Call)as(Ptr&Room).
split;[|exact Room];change(Yn last(pushed_end hp count cap width)).
lazymatch type of Tail with evaluate(?p,?en)=_=>unfold Yn;rewrite(Yap _ _ growth_copy_heap_closed(p,en) (proj1(YI _ _ _ _ Call M))eq_refl _ _ Tail);exact Ptr end.
Qed.
End Qato.
Module Qatp.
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
Import QN QT QU Qa1 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR QaO Qab Qsz Qvd Qar5 QZ Qnc QaP Qgi QQ Qad Qae Qar6 QatP Qato.
Theorem Ye8x {F}(s t:state 64 F)l data hp count cap width frame idx rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->w2n l+24<=w2n data ->w2n data+cap*width<=w2n hp ->YCQ s l data hp count cap width frame ->evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->exists stop base used slots,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\w2n l+24<=w2n base/\w2n base+slots*width<=w2n stop/\ ((base=data/\slots=cap/\stop=hp) \/(base=hp/\slots=cap*2/\stop=Yab hp(n2w(width*cap*2)))) /\ (used=count \/used=count+1) /\YCQ t l base stop used slots width frame.
Proof.
intros M H High L W Id BelowL OldSpan Layout Run;pose proof Layout as((D&Nn&K) &Count&Cap&Width&Span&Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
pose proof(YtB s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YtB _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq YBU Ye01,start)=(Some(panSem.Return rv),z))in Final.
assert(At:Ya start(strlit "p")data/\Ya start(strlit "i")(n2w 0) /\Ya start(strlit "n")(n2w count) /\Ya start(strlit "esz")(n2w width) /\Ya start(strlit "l")l/\Ya start(strlit "idx")idx).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P&J&N&Sz&Ll&Ix).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(YBU,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
pose proof(YGg YBU eq_refl start z _(proj1 M)R)as Fr.
exists hp,data,count,cap;split;[change(Yn(Yj z)hp);rewrite Fr;exact H|split;[lia|split;[exact BelowL|split;[exact OldSpan|split;[left;auto|split;[now left|]]]]]].
change(YCQ(Yj z)l data hp count cap width frame);rewrite Fr;exact Layout.
- pose proof(YGg YBU eq_refl start q _(proj1 M)R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(G:globals q=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybf(strlit "l")YBU eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:Ya q(strlit "esz")(n2w width))by(unfold Ya;rewrite(Ybf(strlit "esz")YBU eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:Ya q(strlit "idx")idx)by(unfold Ya;rewrite(Ybf(strlit "idx")YBU eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:Yn q hp)by(unfold Yn;rewrite G;exact H).
assert(Aq:YCQ q l data hp count cap width frame)by(unfold YCQ,Yfa,Yl;rewrite Mem;exact Layout).
pose proof(YI _ _ _ _ R M)as Mq.
destruct(Ye8D q z l data hp count cap width frame idx rv Mq Hq High Lq Wq Iq BelowL ltac:(nia)Aq Final)as(_&Below&Post).
destruct(Ye8w q z l data hp count cap width frame rv Mq Hq High Lq Wq Aq Final)as(Ptr&Room).
unfold pushed_end in*;destruct(count<?cap).
+exists hp,data,(count+1),cap;split;[exact Ptr|split;[lia|split;[exact Below|split;[exact OldSpan|split;[left;auto|split;[now right|exact(Post hp(N.le_refl _))]]]]]].
+exists(Yab hp(n2w(width*cap*2))),hp,(count+1),(cap*2);split;[exact Ptr|split;[nia|split;[exact Below|split;[nia|split;[right;auto|split;[now right|apply Post;nia]]]]]].
Qed.
End Qatp.
Module Qatq.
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
Import QN QT QU QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb Qrl QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import QD2 Qarr QqE Qatm QatQ Qatp Q4J.
Theorem Ye8y {F}(s t:state 64 F)regions ad off width l hp idx rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->YL8 s regions ad off width ->Yl s ad off=Word l ->off+8<=40 -> (forall b len,regions b len ->w2n b+len<=w2n hp) ->evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->exists ptr stop more,rv=ValWord ptr/\w2n l+24<=w2n ptr/\w2n ptr+width<=w2n Yy/\Yl t ad off=Word l/\Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\ ((more=regions/\stop=hp) \/(more=Yqj regions hp stop/\w2n hp+2*width<=w2n stop)) /\ (forall b len,more b len ->w2n b+len<=w2n stop) /\YL8 t more ad off width.
Proof.
intros M H High L W I Resident Read FieldOff Regions Run.
destruct(Ye8r s regions ad off width l hp Resident Read FieldOff Regions)as(d&n&cap&Order&Before&Old&Head&Buf&Layout).
set(a:=(ad+n2w off)%w)in*;set(frame:=Yja a(Word l))in*.
destruct(Ye03 s t l d hp n cap width frame idx rv M H High L W I Layout Run)as(ptr&Rv&End&Keep).
assert(Value:Yl t ad off=Word l)by(change(memory t a=Word l);rewrite(proj2(Keep a eq_refl));exact Read).
destruct(Ye8E s t l d hp n cap width frame idx rv M H High L W I Before ltac:(pose proof(proj1(proj2 Layout));nia)Layout Run)as(p&base0&used0&cap0&Rv' &Lower&Start&_);rewrite Rv in Rv';injection Rv' as<-.
assert(Above:w2n l+24<=w2n ptr)by lia.
destruct(Ye8x s t l d hp n cap width frame idx rv M H High L W I Before Old Layout Run)as(stop&base&used&slots&Ptr&Grow&Below&Fit&Shape&Change&Layout').
destruct Layout' as(Words' &Count' &Cap' &Width' &Span' &_).
destruct Shape as[(-> & -> & ->)|(-> & -> &Size)].
- exists ptr,hp,regions;split;[exact Rv|split;[exact Above|split;[exact End|split;[exact Value|]]]];split;[exact Ptr|split;[exact Grow|split;[left;auto|split;[exact Regions|]]]].
exists l,d,used,cap;auto 12.
- exists ptr,stop,(Yqj regions hp stop);split;[exact Rv|split;[exact Above|split;[exact End|split;[exact Value|]]]];split;[exact Ptr|split;[exact Grow|split;[right;split;[reflexivity|pose proof(proj1(proj2(proj2 Layout)));nia]|split]]].
+intros b len[R|(-> & ->)];[specialize(Regions b len R)|];lia.
+exists l,hp,used,(cap*2);split;[exact Value|split;[exact Words'|split;[exact Count'|split;[exact Cap'|split;[exact Width'|split;[exact Order|split;[exact Below|split;[exact Span'|split]]]]]]]].
*destruct Head as(b&len&R&Low&HeadEnd);exists b,len;split;[left;exact R|auto].
*exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End Qatq.
Module Qatr.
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
Import QN QT QU Qdc Qaa Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR QaZ Qab Qvd QZ QaP Qgi QQ Qad Qae Qax Qbe QJ Qarn Qaro QatS QqE Qatq Qag Qatn QD2.
Theorem Ye8z {F}kind(s t:state 64 F)regions ad off l hp idx rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s(Ye8G kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->YL8 s regions ad off(row_width kind) ->Yl s ad off=Word l ->off+8<=40 -> (forall b len,regions b len ->w2n b+len<=w2n hp) ->evaluate(Y6D kind,s)=(Some(panSem.Return rv),t) ->exists stop more,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\((more=regions/\stop=hp) \/(more=Yqj regions hp stop/\w2n hp+24<=w2n stop)) /\ (forall b len,more b len ->w2n b+len<=w2n stop) /\Yl t ad off=Word l/\YL8 t more ad off(row_width kind).
Proof.
intros M H High Arg Id V Resident Cell Off Regions Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&slot&z&fin&Args&Look&Call&Tail& ->).
change(extra.OPT_MMAP(eval s)[Ye8G kind;Const(n2w(row_width kind));loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Arg in Args;change(eval s(loc "idx"))with(FLOOKUP(locals s)(strlit "idx"))in Args;rewrite Id in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ye8y entry z regions ad off(row_width kind)l hp idx slot M H High eq_refl eq_refl eq_refl Resident Cell Off Regions Call)as(ptr&stop&more& -> &Lower&Fit&Field&Ptr&Grow&Shape&Bounded&Live).
lazymatch type of Tail with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Same:forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ne;unfold writer;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Keep:forall a,outside_bytes a ptr(row_width kind) ->memory fin a=memory writer a).
{ destruct kind.
- destruct V as(payload&V&Ty);apply(Ye3g writer fin ptr(strlit "post_balance")payload rv(YaT _ _ _));try assumption;rewrite Same by discriminate;exact V.
- destruct V as(c&len&C&L);apply(Ye3a writer fin ptr c len rv(YaT _ _ _));try assumption;unfold Ya;rewrite Same by discriminate;assumption.
- destruct V as(payload&V&Ty);apply(Ye3g writer fin ptr(strlit "new_value")payload rv(YaT _ _ _));try assumption;rewrite Same by discriminate;exact V. }
assert(Key:keeps_key(strlit "heap_ptr")Ye8t(row_fields kind)=true)by(destruct kind;reflexivity).
assert(P:Yn fin stop)by(unfold Yn;rewrite(Yap _ _ growth_copy_heap_closed(_,writer) (proj1(YI _ _ _ _ Call M))Key _ _ Tail);exact Ptr).
destruct Live as(l' &d&n&cap&Slot&Words&Used&Cap&Width&Order&Before&Span&Head&Buf);rewrite Field in Slot;injection Slot as<-.
assert(Ct:Yl fin ad off=Word l).
{ unfold Yl;rewrite Keep;[exact Field|left;rewrite Yo by(pose proof(w2n_lt l);lia);lia]. }
assert(Header:forall i,i<=16 ->Yl fin l i=Yl z l i).
{ intros i Bound;unfold Yl;rewrite Keep;[reflexivity|left;rewrite Yo by(pose proof(w2n_lt d);lia);lia]. }
exists stop,more;split;[exact P|split;[exact Grow|split;[destruct Shape as[S|(S&G)];[left;exact S|right;split;[exact S|destruct kind;cbn in G;lia]]|split;[exact Bounded|split;[exact Ct|]]]]].
exists l,d,n,cap;split;[exact Ct|split;[change(Yfa fin l d n cap);unfold Yfa;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
Qed.
End Qatr.
Module Qats.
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
Import QN QT QU QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qad Qbb Qrl QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import Qarr QqE QBR Qars QdB Qath QatS Q5E.
Theorem Ye90 {F}(s t:state 64 F)hp segments records zones ad peer k j l rv:account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->records peer ->(ad<>peer \/k<>j) ->Yl s ad(Yvg k)=Word l ->code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w(Yuu k)) ->evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->YL8 t(zones peer j)peer(Yvg j)(Yuu j).
Proof.
intros Cat Bounds A P Dist Slot C L W Run.
destruct(Ye8k s hp segments records zones ad peer k j l Cat Bounds A P Dist Slot)as(d&n&cap&Before& (D&Nn&K) &Used&Cap&Width&Span&Apart).
refine(Ye49 s t(zones peer j)peer j _ _).
- destruct Cat as[Lists Rows Cover SeparatedRanges Pairs Limit];exact(Lists peer P j).
- intros a Read;destruct(Apart a Read)as(_&Away&Different).
assert(Small:Yuu k+32<dimword 64/\w2n d+n*Yuu k<=dimword 64)by(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
apply(Ydzt s t l d n(Yuu k)rv C L W D Nn Width(proj1 Small)(proj2 Small)Run a(Different 8 ltac:(cbn;auto))).
destruct Away;[left;assumption|right;nia].
Qed.
End Qats.
Module Qatt.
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
Import QN QT QU Qdc QaD QaI Quu Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6N QfR QZ Q5E.
Theorem Ye91 {F}(s t:state 64 F)l data i n width ret:code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->evaluate(Ydzm,s)=(Some(panSem.Return ret),t) ->Yl t l 8=panSem.Word(n2w(n-1)).
Proof.
intros C L P I Nn W Less Pos Small Fit E.
destruct(YaE Ydzk _ s t ret eq_refl E)as(u&Move&Tail).
destruct(Ydzn s u data i n width C P I W Less Pos Small Fit Move)as(Loc&Frame).
destruct(YaE Ydzl _ u t ret eq_refl Tail)as(z&Store&Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn[eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u Ydzi=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold Ydzi;cbn[eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(YbQ u z _ _ _ _ A V Store)as(_&Updated&_).
rewrite<-n2w_sub in Updated by lia;exact Updated.
Qed.
Theorem Ye92 {F}(l data:word 64)n width:0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->forall i(s t:state 64 F)r,i<=n ->code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->evaluate(While remove_guard YNU,s)=(r,t) ->(r=None \/exists rv,r=Some(panSem.Return rv)) ->Yl t l 8=match r with None=>Yl s l 8|_=>panSem.Word(n2w(n-1))end.
Proof.
intros Pos Small Fit i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s ->t r Le C L P Id Nn W E G.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as<- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as<- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(YNU,dec_clock s))as[[res|]u]eqn:Row in E;pose proof(Ydzr(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as<- <-;destruct G as[H|[rv H]];discriminate H].
injection E as<- <-;exact(Ye91(dec_clock s)u l data i n width _ C L P Id Nn W Lt Pos Small Fit Case).
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Qatt.
Module Qatu.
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
Import QN QT QU Qaa Qa1 Quu Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR QaZ Qad QZ Q5E Qatt Qvd Qgi QaP.
Theorem Ye93 {F}(s t:state 64 F)l data n width ret:code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Yl s l 0=panSem.Word data ->Yl s l 8=panSem.Word(n2w n) ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->Yl t l 8=panSem.Word(n2w n) \/Yl t l 8=panSem.Word(n2w(n-1)).
Proof.
intros C L W D Nn Pos Small Fit E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count&u&Read&Tail& ->).
pose proof(YKj s l 8(n2w n)count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YKj _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq(While remove_guard YNU)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard YNU,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->Yl u l 8=match r with None=>Yl s l 8|_=>panSem.Word(n2w(n-1))end).
{ intros q r Run Flow;apply(Ye92 l data n width Pos Small Fit 0 start q r ltac:(lia)C);try assumption;unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard YNU,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;right;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;left;change(Yl q l 8=panSem.Word(n2w n));rewrite(H q _ R(or_introl eq_refl));exact Nn.
Qed.
Theorem Ye94 {F}(s t:state 64 F)l data hp count cap width frame rv:code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->w2n l+24<=w2n data ->YCQ s l data hp count cap width frame ->evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->exists used,(used=count \/used=count-1) /\YCQ t l data hp used cap width frame.
Proof.
intros C L W Below((D&Nn&K) &Size&Cap&Width&Span&Apart)Run.
assert(Small:width+32<dimword 64/\w2n data+count*width<=dimword 64).
{ change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
pose proof(Ydzt s t l data count width rv C L W D Nn Width(proj1 Small)(proj2 Small)Run)as Keep.
assert(Header:forall off,off=0 \/off=16 ->Yl t l off=Yl s l off).
{ intros off[->| ->];unfold Yl;apply Keep;try(intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate);left;rewrite Yo by(pose proof(w2n_lt data);lia);lia. }
destruct(Ye93 s t l data count width rv C L W D Nn Width(proj1 Small)(proj2 Small)Run)as[H|H]; [exists count|exists(count-1)];split;try solve[auto];split.
all:try(unfold Yfa;rewrite(Header 0(or_introl eq_refl)),(Header 16(or_intror eq_refl));exact(conj D(conj H K))).
all:split;[lia|exact(conj Cap(conj Width(conj Span Apart)))].
Qed.
End Qatu.
Module Qatv.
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
Import QN QT QU QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qad Qbb Qrl QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import Qarr QqE Qatm Qatu Q5E.
Theorem Ye95 {F}(s t:state 64 F)regions ad off width l(hp:word 64)rv:code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->YL8 s regions ad off width ->Yl s ad off=Word l ->off+8<=40 -> (forall b len,regions b len ->w2n b+len<=w2n hp) ->evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->YL8 t regions ad off width.
Proof.
intros C L W Resident Read Off Regions Run.
destruct(Ye8r s regions ad off width l hp Resident Read Off Regions)as(d&n&cap&Order&Before&Old&Head&Buf&Layout).
set(a:=(ad+n2w off)%w)in*;set(frame:=Yja a(Word l))in*.
destruct(Ye94 s t l d hp n cap width frame rv C L W Before Layout Run)as(used&Count& (Words&Size&Cap&Width&Span&_)).
destruct Layout as((D&Nn&K) &Used&_&_&_&Apart).
destruct(Apart a eq_refl)as(_&Away&Different).
assert(Small:width+32<dimword 64/\w2n d+n*width<=dimword 64)by(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
pose proof(Ydzt s t l d n width rv C L W D Nn Width(proj1 Small)(proj2 Small)Run a(Different 8 ltac:(cbn;auto))ltac:(destruct Away;[left;assumption|right;nia]))as Keep.
exists l,d,used,cap;split;[change(memory t a=Word l);rewrite Keep;exact Read|exact(conj Words(conj Size(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))))].
Qed.
End Qatv.
Module Qatw.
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
Import QN QT QU QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import Qarr QBR QdB QatS Qats Qatv.
Theorem Ye96 {F}(s t:state 64 F)hp segments records zones ad k l rv:account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->Yl s ad(Yvg k)=Word l ->code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w(Yuu k)) ->evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->account_list_catalog t hp segments records zones.
Proof.
intros Cat B A Slot C L W Run;pose proof Cat as[Lists Rows Cover Apart Pairs Limit];constructor;try assumption.
intros peer P j;destruct(decide(ad=peer))as[<-|D],(decide(k=j))as[<-|J].
- apply(Ye95 s t(zones ad k)ad(Yvg k)(Yuu k)l hp rv C L W(Lists ad A k)Slot ltac:(destruct k;cbn;lia)(fun b len Own=>Limit ad k b len A Own)Run).
- exact(Ye90 s t hp segments records zones ad ad k j l rv Cat B A P(or_intror J)Slot C L W Run).
- exact(Ye90 s t hp segments records zones ad peer k k l rv Cat B A P(or_introl D)Slot C L W Run).
- exact(Ye90 s t hp segments records zones ad peer k j l rv Cat B A P(or_introl D)Slot C L W Run).
Qed.
End Qatw.
Module Qatx.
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
Import QN QT QaP Qaa Qh5 Qeg Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qd4 QdN QjA Qj7 Qab QgQ.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qgl Qat Qd6 Qpc Qe2 QZ QjC Qc8 Qqz QsK QD2 QmQ QCh QaT Qvd.
Definition Ye97(segments:word 64->N->Prop) (hp x:word 64):=w2n x+8<=w2n hp/\forall b len,segments b len ->Qvd.outside_bytes x b len.
Theorem Ye98 {F}(s t:state 64 F)heap stop tab size stride lanes segments more(records:word 64->Prop):Yov s heap tab size stride segments(fun _ p=>records p) ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->Ylj size -> (more=segments \/more=Yqj segments heap stop) -> (forall x,Ye97 segments heap x ->memory t x=memory s x) ->Yov t stop tab size stride more(fun _ p=>records p).
Proof.
intros In Grows Dom Endian Step Width Shape Same.
assert(Cell:forall ks ns ord pos cap,YdQ s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->Ywl segments tab stride ks ns ord cap ->forall b len a,Ytf tab ks ns ord cap stride b len ->YC b len a ->memory t a=memory s a).
{ intros ks ns ord pos cap Layout End Sep b len a Seg C;apply Same;split.
- pose proof(QD2.table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg);unfold YC in C;lia.
- intros q n Q;destruct(Sep q n Q)as(T&K&Nn&O);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YC in C;unfold Qvd.outside_bytes;[destruct T|destruct K|destruct Nn|destruct O];first[left;lia|right;lia]. }
assert(Widen:forall ks ns ord pos cap,YdQ s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->Ywl segments tab stride ks ns ord cap ->Ywl more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep;destruct Shape as[->| ->];[exact Sep|];intros b len[Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN&NR&OR) &LowK&KR&_);unfold YoM;repeat split;right;lia. }
assert(Move:forall v,Ye3P s segments(fun _ p=>records p)v ->Ye3P t more(fun _ p=>records p)v).
{ intros v Owned future Next;apply(Owned s);intros b len a Old InCell;reflexivity. }
destruct In as[Empty|(Pop&Rows)].
- left;apply(YPF s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;destruct Empty as(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Sep).
unfold Yl;apply(Cell ks ns ord _ _ Layout End Sep tab 88 _(or_introl(conj eq_refl eq_refl)));unfold YC;destruct Layout as((Nf&Nr&_) &Kf&Kr&_);rewrite Yo by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks&ns&ord&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
pose proof Ready as((Layout&H) &_).
pose proof Layout as((Floor&NR&OR) &_&_&_&_&_&_&_&Nodes&_).
assert(Ready2:YwF t tab ks ns ord size stride(2*half)pos next).
{ apply(YbmJ s t tab ks ns ord size stride lanes(2*half)pos next Ready ltac:(lia)Ak Step Width Dom Endian).
exact(Cell ks ns ord pos(2*half)Layout End Sep). }
split.
+exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+pose proof Ready2 as(((_&_&_&_&_&_&_&_&N2&_) &H2) &_).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(Ybn4 s tab ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<=24 ->memory t(Yb1 ns i(n2w k))=memory s(Yb1 ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Cell ks ns ord pos(2*half)Layout End Sep ns((2*half+1)*32)_(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YC;rewrite(Ysb ns i(n2w k) (2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O;lia. }
apply(Records i v I);unfold YfQ in Tag,Val|- *;[rewrite<-(C 24 ltac:(lia));exact Tag|rewrite<-(C 8 ltac:(lia));exact Val].
Qed.
End Qatx.
Module Qaty.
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
Import QN QT QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl QaP Qvd QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import Qarr QqE QBR QdB QatE Qatx.
Theorem Ye99 {F}(s:state 64 F)hp segments records zones ad k l:account_list_catalog s hp segments records zones ->records ad ->Yl s ad(Yvg k)=Word l ->let frame:=Y8Y(Ye97 segments hp)(memory s)in exists data n cap,w2n l+24<=w2n data/\YCQ s l data hp n cap(Yuu k)frame.
Proof.
intros[Lists Rows Cover Apart Pairs Limit]A Slot frame.
apply(Ye3z s(zones ad k)ad(Yvg k)(Yuu k)l hp frame(Lists ad A k)Slot).
- intros a[Bound _];exact Bound.
- intros a[_ Outside]b len Z;destruct(Cover ad k b len A Z)as(q&n&Q&L&H).
specialize(Outside q n Q);unfold Qvd.outside_bytes in*;destruct Outside;[left|right];lia.
Qed.
End Qaty.
Module Qatz.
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
Import QN QT QU QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbb Qrl QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import QCh Qarr QBR QdB QatS Qatw Qaty Qatx Q5E.
Theorem Ye9A {F}(s t:state 64 F)hp segments records zones tab ad k l rv:Yov s hp tab 20 24 segments(fun _ p=>records p) ->account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->Yl s ad(Yvg k)=Word l ->mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w(Yuu k)) ->evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->Yov t hp tab 20 24 segments(fun _ p=>records p) /\account_list_catalog t hp segments records zones.
Proof.
intros Index Cat B A Slot M L W Run;split;[|exact(Ye96 s t hp segments records zones ad k l rv Cat B A Slot(proj1 M)L W Run)].
destruct(Ye99 s hp segments records zones ad k l Cat A Slot)as(d&n&cap&Before& (D&Nn&K) &Used&Cap&Width&Span&Apart).
eapply(Ye98 s t hp hp tab 20 24 3 segments segments records Index(N.le_refl _));[rewrite(proj2 M);exact(proj2(YI _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|left;reflexivity|].
intros a Read;destruct(Apart a Read)as(_&Away&Different).
assert(Small:Yuu k+32<dimword 64/\w2n d+n*Yuu k<=dimword 64)by(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
apply(Ydzt s t l d n(Yuu k)rv(proj1 M)L W D Nn Width(proj1 Small)(proj2 Small)Run a(Different 8 ltac:(cbn;auto))).
destruct Away;[left;assumption|right;nia].
Qed.
End Qatz.
Module Qau0.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import Qat QD2 Qarr QqE QBR QdB.
Definition Ye9B(records:word 64->Prop)(ad p:word 64):=p=ad \/records p.
Definition Ye9C(zones:YzV)(ad:word 64)(fresh:account_list_kind->word 64->N->Prop):YzV:=fun p k=>if decide(p=ad)then fresh k else zones p k.
Theorem Ye9D {F}(s:state 64 F)ad stop segments records zones fresh:account_list_catalog s ad segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n ad) ->w2n ad+40<=w2n stop -> (forall k,YL8 s(fresh k)ad(Yvg k)(Yuu k)) -> (forall k b len,fresh k b len ->w2n ad+40<=w2n b/\w2n b+len<=w2n stop) -> (forall k j,k<>j ->forall b len q size,fresh k b len ->fresh j q size ->YU b len q size) ->account_list_catalog s stop(Yqj segments ad stop)(Ye9B records ad)(Ye9C zones ad fresh).
Proof.
intros[Lists RecordCover Cover Apart Pairs Limit]Bounds Room New NewBounds NewPairs.
assert(RecLow:forall p,records p ->w2n p+40<=w2n ad).
{ intros p P;destruct(RecordCover p P)as(b&len&R&L&H);specialize(Bounds b len R);lia. }
assert(Inside:forall b len,w2n ad<=w2n b ->w2n b+len<=w2n stop ->YxO(Yqj segments ad stop)b len).
{ intros;exists ad,(w2n stop-w2n ad);split;[right;auto|lia]. }
assert(OldCover:forall b len,YxO segments b len ->YxO(Yqj segments ad stop)b len).
{ intros b len(q&size&R&L&H);exists q,size;split;[left;exact R|auto]. }
assert(Old:forall p,Ye9B records ad p ->p<>ad ->records p)by(intros p[->|R]N;congruence).
constructor.
- intros p In k;unfold Ye9C;destruct(decide(p=ad))as[->|N];[apply New|apply Lists;auto].
- intros p[->|R];[apply Inside;lia|apply OldCover,RecordCover;exact R].
- intros p k b len In;unfold Ye9C;destruct(decide(p=ad))as[->|N];intro S.
+specialize(NewBounds k b len S);apply Inside;lia.
+apply OldCover;exact(Cover p k b len(Old p In N)S).
- intros p q k b len P Q;unfold Ye9C;destruct(decide(q=ad))as[->|N];intro S.
+specialize(NewBounds k b len S);destruct P as[->|P];[left;lia|specialize(RecLow p P);left;lia].
+specialize(Old q Q N)as A;destruct P as[->|P];[specialize(Limit q k b len A S);right;lia|exact(Apart p q k b len P A S)].
- intros p q k j P Q Different b len c size;unfold Ye9C;destruct(decide(p=ad))as[->|N],(decide(q=ad))as[->|N'];intros X Y.
+apply(NewPairs k j ltac:(tauto)b len c size X Y).
+specialize(NewBounds k b len X);pose proof(Limit q j c size(Old q Q N')Y);right;lia.
+specialize(NewBounds j c size Y);pose proof(Limit p k b len(Old p P N)X);left;lia.
+exact(Pairs p q k j(Old p P N)(Old q Q N')Different b len c size X Y).
- intros p k b len P;unfold Ye9C;destruct(decide(p=ad))as[->|N];intro S.
+exact(proj2(NewBounds k b len S)).
+pose proof(Limit p k b len(Old p P N)S);lia.
Qed.
End Qau0.
Module Qiy.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import QD2 Qarr QBR QdB Qatk Qau0.
Definition Ye9E(hp:word 64)(old new:word 64->N->Prop):=forall b len,new b len ->old b len \/w2n hp<=w2n b.
Lemma Ye9F hp(mid:word 64)old next final:w2n hp<=w2n mid ->Ye9E hp old next ->Ye9E mid next final ->Ye9E hp old final.
Proof. intros G A B b len F;destruct(B b len F)as[X|L];[exact(A b len X)|right;lia]. Qed.
Lemma Ye9G(hp stop:word 64)records(zones:YzV)ad k(updated:word 64->N->Prop): (updated=zones ad k \/updated=Yqj(zones ad k)hp stop) ->Ye9E hp(YMr records zones)(YMr records(Ye8o zones ad k updated)).
Proof.
intros Shape b len(p&j&P&S);unfold Ye8o in S;destruct(decide _)as[(-> & ->)|N].
- destruct Shape as[->| ->];[left;exists ad,k;auto|];destruct S as[S|(-> & ->)];[left;exists ad,k;auto|right;lia].
- left;exists p,j;auto.
Qed.
Lemma Ye9H(hp:word 64)records zones(fresh:account_list_kind->word 64->N->Prop): (forall k b len,fresh k b len ->w2n hp<=w2n b) ->Ye9E hp(YMr records zones)(YMr(Ye9B records hp)(Ye9C zones hp fresh)).
Proof.
intros Low b len(p&k&A&S);unfold Ye9C in S;destruct(decide(p=hp))as[->|N];[right;exact(Low k b len S)|].
left;exists p,k;destruct A as[Eq|A];[contradiction|auto].
Qed.
Definition Yp1(hp:word 64)(segments:word 64->N->Prop)records zones(more:word 64->N->Prop)rs zs:= (forall b len,segments b len ->more b len) /\(forall p,rs p ->records p \/w2n hp<=w2n p) /\Ye9E hp(YMr records zones)(YMr rs zs).
Lemma Y5s hp segments records zones:Yp1 hp segments records zones segments records zones.
Proof. split;[auto|split;[auto|intros b len R;left;exact R]]. Qed.
Lemma Ye9I hp(mid:word 64)seg records zones next rs zs more final fs:w2n hp<=w2n mid ->Yp1 hp seg records zones next rs zs ->Yp1 mid next rs zs more final fs ->Yp1 hp seg records zones more final fs.
Proof. intros G[E[R P]] [E' [R' P']];split;[auto|split;[|exact(Ye9F hp mid _ _ _ G P P')]].
intros p F;destruct(R' p F)as[X|L];[exact(R p X)|right;lia]. Qed.
End Qiy.
Module Qau1.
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
Import QN QT QU QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb Qrl QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import QD2 Qarr QBR QdB QatS Qatj Qatl Qatk Qatr Qiy.
Theorem Ye9J {F}kind(s t:state 64 F)hp segments records zones ad k l idx rv:account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->Yl s ad(Yvg k)=Word l ->row_width kind=Yuu k ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s(Ye8G kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Y6D kind,s)=(Some(panSem.Return rv),t) ->exists stop more zones',Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\(more=segments \/(more=Yqj segments hp stop/\w2n hp+24<=w2n stop)) /\Yp1 hp segments records zones more records zones' /\account_list_catalog t stop more records zones'.
Proof.
intros Cat B A Slot W M H High Arg Id V Run.
pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
pose proof(Lists ad A k)as Live;rewrite<- W in Live.
destruct(Ye8z kind s t(zones ad k)ad(Yvg k)l hp idx rv M H High Arg Id V Live Slot ltac:(destruct k;cbn;lia) (fun b len Own=>Limit ad k b len A Own)Run)as(stop&updated&Ptr&Grow&Shape&Bounded&Slot' &Post).
rewrite W in Post.
destruct(Ye8q s t hp stop segments records zones ad k updated Cat A(proj1 Grow)B Shape Post(fun peer j Reg Dist=>Ye8n kind s t hp segments records zones ad peer k j l idx rv Cat B A Reg Dist Slot W M H High Arg Id V Run))as(more&Same&Final).
exists stop,more,(Ye8o zones ad k updated);split;[exact Ptr|split;[exact Grow|split;[exact Same|split;[|exact Final]]]].
split;[intros b len S;destruct Same as[->|(-> &_)];[exact S|left;exact S]|].
split;[auto|]. apply(Ye9G hp stop records zones ad k updated);destruct Shape as[(S&_)|(S&_)];auto.
Qed.
End Qau1.
Module Qau2.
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
Import QN QT QU QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb Qrl QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import QCh QD2 Qarr QBR QdB QatS Qati Qau1 Qaty Qatx Qiy.
Theorem Ye9K {F}kind(s t:state 64 F)hp segments records zones tab ad k l idx rv:Yov s hp tab 20 24 segments(fun _ p=>records p) ->account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->Yl s ad(Yvg k)=Word l ->row_width kind=Yuu k ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s(Ye8G kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Y6D kind,s)=(Some(panSem.Return rv),t) ->exists stop more zones',Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\(more=segments \/(more=Yqj segments hp stop/\w2n hp+24<=w2n stop)) /\Yp1 hp segments records zones more records zones' /\Yov t stop tab 20 24 more(fun _ p=>records p) /\account_list_catalog t stop more records zones'.
Proof.
intros Index Cat B A Slot W M H High Arg Id V Run.
destruct(Ye9J kind s t hp segments records zones ad k l idx rv Cat B A Slot W M H High Arg Id V Run)as(stop&more&new&Ptr&Grow&Shape&Progress&Final).
destruct(Ye99 s hp segments records zones ad k l Cat A Slot)as(data&n&cap&Before&Layout);rewrite<-W in Layout.
pose proof(Ye8m kind s t l data hp n cap _ idx rv M H High Arg Id V Layout Run)as Keep.
exists stop,more,new;split;[exact Ptr|split;[exact Grow|split;[exact Shape|split;[exact Progress|split;[|exact Final]]]]].
eapply(Ye98 s t hp stop tab 20 24 3 segments more records Index(proj1 Grow));[rewrite(proj2 M);exact(proj2(YI _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|destruct Shape as[S|(S&_)];auto|exact Keep].
Qed.
End Qau2.
Module Qau3.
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
Import QN QT QU Qdc Qaa QaN QaD QaI Quu Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR QaZ Qab Qvd Qam QZ QaP Qgi QQ Qad Qae QaI Qfn QJ.
Import list.
Import Qbe QatO Qarq.
Lemma Ye9L {F}(s t:state 64 F)l data hp count cap frame idx val ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->w2n l+24<=w2n data ->w2n l+24<=w2n hp ->YCQ s l data hp count cap 16 frame ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Ye3t,s)=(Some(panSem.Return ret),t) ->let base:=if count<?cap then data else hp in let slots:=if count<?cap then cap else cap*2 in w2n l+24<=w2n base/\forall later:word 64,w2n hp<=w2n later ->YCQ t l base later(count+1)slots 16 frame.
Proof.
intros M H High L BelowD BelowH Layout Id Value Run;cbn zeta.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root Ye3t s)Run)as(vs&b&ls&rt&slot&z&last&Args&Look&Enter&Get&Post&Tail&End&_).
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ye8C entry z l data hp count cap 16 frame slot M H High eq_refl eq_refl Layout Get)as(-> &After).
set(base:=if count<?cap then data else hp)in*;set(slots:=if count<?cap then cap else cap*2)in*.
set(ptr:=(base+n2w count*n2w 16)%w)in*.
assert(Below:w2n l+24<=w2n base)by(unfold base;destruct(count<?cap);assumption).
destruct(YaE(Store(loc "e")(loc "idx"))_ _ _ _ eq_refl Tail)as(u&Put&Next).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(S:Ya writer(strlit "e")ptr)by(apply YaT).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
assert(Nv:Ya writer(strlit "new_nonce")val)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Value).
destruct(YbQ writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_&_&Cells).
pose proof(proj1(Ybm _ _ _ _ Put))as LU.
assert(Su:Ya u(strlit "e")ptr)by(unfold Ya;rewrite LU;exact S).
assert(Vu:Ya u(strlit "new_nonce")val)by(unfold Ya;rewrite LU;exact Nv).
destruct(YcV _ _ _ _ _ _ Next)as(v&PutN&Exit);pose proof(return_state _ _ _ _ Exit)as ->.
destruct(YbQ u v _(loc "new_nonce")_ _(Ybg u _ _(n2w 8)Su)Vu PutN)as(_&_&CellsN).
split;[exact Below|intros later HighLater].
destruct(After later HighLater)as(Words&Max&Capacity&Width&Span&Rest).
assert(Addr:w2n ptr=w2n base+count*16)by(unfold ptr;rewrite word_mul_n2w;apply Yo;pose proof(w2n_lt Yy);lia).
assert(Header:forall off,off<=16 ->Yl t l off=Yl z l off).
{ intros off Bound;unfold Yl;rewrite(f_equal(fun x=>memory x(l+n2w off)%w)End:memory t _=memory v _),CellsN,Cells;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt Yy);lia);lia. }
split;[|exact(conj Max(conj Capacity(conj Width(conj Span Rest))))];unfold Yfa;rewrite !Header by lia;exact Words.
Qed.
End Qau3.
Module Qau4.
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
Import QN QT QU Qdc Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR Qab Qvd QaP QQ Qad Qae Qfn QJ.
Import list.
Import Qarq QSl Qato Qag Qatn.
Lemma Ye9M {F}(s t:state 64 F)l data hp count cap frame ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->YCQ s l data hp count cap 16 frame ->evaluate(Ye3t,s)=(Some(panSem.Return ret),t) ->Yn t(pushed_end hp count cap 16) /\w2n hp+(if count<?cap then 0 else 16*cap*2)<=w2n(pushed_end hp count cap 16)<=w2n Yy.
Proof.
intros M H High L((D&Nn&K) &Count&Cap&Width&Span&Apart)Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root Ye3t s)Run)as(vs&b&ls&rt&slot&z&last&Args&Look&Enter&Get&Post&Tail&End&_).
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Fit:cap<dimword 64/\16*cap*2<dimword 64)by(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;lia).
destruct(Ye8v entry z l hp count cap 16 slot M H High(proj1 Fit)Count(proj2 Fit)eq_refl eq_refl Nn K Get)as(Ptr&Room).
split;[|exact Room];change(Yn(Yj t)(pushed_end hp count cap 16));rewrite End;change(Yn last(pushed_end hp count cap 16)).
lazymatch type of Tail with evaluate(?p,?en)=_=>unfold Yn;rewrite(Yap _ _ growth_copy_heap_closed(p,en) (proj1(YI _ _ _ _ Get M))eq_refl _ _ Tail);exact Ptr end.
Qed.
End Qau4.
Module Qau5.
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
Import QN QT QU Qa1 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR Q5E QaO Qab Qvd QZ QaP QQ Qad Qae QJ.
Import list.
Import Qarp Qarq QZ QaO Qab Qarr QqE QatE Qath QatS QBR QdB Qars.
Theorem Ye9N {F}(s t:state 64 F)hp segments records zones ad peer j l idx val ret:account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->records peer ->(ad<>peer \/NonceList<>j) ->Yl s ad 24=Word l ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Ye3v,s)=(Some(panSem.Return ret),t) ->YL8 t(zones peer j)peer(Yvg j)(Yuu j).
Proof.
intros Cat Bounds A Reg Dist Slot M H High L Id Value Run.
destruct(Ye8k s hp segments records zones ad peer NonceList j l Cat Bounds A Reg Dist Slot)as(data&count&cap&BeforeData&Layout).
set(frame:=Y8Y(Ye48 peer j(zones peer j))(memory s))in*.
change(YCQ s l data hp count cap 16 frame)in Layout.
refine(Ye49 s t(zones peer j)peer j _ _);[destruct Cat as[Lists Rows Cover SeparatedRanges Pairs Limit];exact(Lists peer Reg j)|].
intros a Owned;change(cells frame a)in Owned.
pose proof Layout as((D&Nn&K) &Size&Cap&Width&Span&Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
pose proof(YKj s l 8(n2w count)v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YKj _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in*end.
change(evaluate(Seq(While remove_guard nonce_step)Ye3t,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:Ya scan(strlit "p")data/\Ya scan(strlit "i")(n2w 0) /\Ya scan(strlit "n")(n2w count) /\Ya scan(strlit "new_nonce")val/\Ya scan(strlit "idx")idx/\Ya scan(strlit "l")l).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P&J&N&V&I&ListPtr).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
exact(Ye3r data count val a ltac:(pose proof(w2n_lt Yy);lia)ltac:(destruct(Apart a Owned)as(_&Away&_);unfold Qvd.outside_bytes in*;unfold outside_bytes;lia)0 scan z _ ltac:(lia)P J N V R(or_intror(ex_intro _ ret eq_refl))).
- pose proof(Ye3s 0 scan q J R)as Same.
assert(Lq:Ya q(strlit "l")l/\Ya q(strlit "idx")idx/\Ya q(strlit "new_nonce")val).
{ repeat split;unfold Ya;lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Ybf key(While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq&Iq&Vq).
assert(Hq:Yn q hp)by(change(Yn(Yj q)hp);rewrite Same;exact H).
assert(Layq:YCQ q l data hp count cap 16 frame)by(change(YCQ(Yj q)l data hp count cap 16 frame);rewrite Same;exact Layout).
change(memory z a=memory s a);rewrite(Ye3u q z l data hp count cap frame idx val ret(YI _ scan _ _ R M)Hq High Lq Layq Iq Vq Final a Owned).
change(memory(Yj q)a=memory s a);rewrite Same;reflexivity.
Qed.
End Qau5.
Module Qau6.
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
Import QN QT QU Qaa Qa1 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR QaZ Q5E QaO Qab Qvd QZ QaP Qgi QQ Qad Qae QJ.
Import list.
Import Qarp Qarq QZ QaO Qab Qau3 Qarr QqE Qatm Qau4 Qato Qatn Qag QD2.
Theorem Ye9O {F}(s t:state 64 F)regions ad l hp idx val ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->YL8 s regions ad 24 16 ->Yl s ad 24=Word l ->(forall b len,regions b len ->w2n b+len<=w2n hp) ->evaluate(Ye3v,s)=(Some(panSem.Return ret),t) ->exists stop more,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\((more=regions/\stop=hp) \/(more=Yqj regions hp stop/\w2n hp+24<=w2n stop)) /\ (forall b len,more b len ->w2n b+len<=w2n stop) /\Yl t ad 24=Word l/\YL8 t more ad 24 16.
Proof.
intros M H High L Id Value Resident Cell Regions Run.
destruct(Ye8r s regions ad 24 16 l hp Resident Cell ltac:(lia)Regions)as(data&count&cap&Order&BeforeData&Old&Head&Buf&Layout).
set(a:=(ad+n2w 24)%w)in*;set(frame:=Yja a(Word l))in*.
assert(BeforeHeap:w2n l+24<=w2n hp)by lia.
pose proof Layout as((D&Nn&K) &Size&Cap&Width&Span&Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
pose proof(YKj s l 8(n2w count)v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YKj _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in*end.
change(evaluate(Seq(While remove_guard nonce_step)Ye3t,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:Ya scan(strlit "p")data/\Ya scan(strlit "i")(n2w 0) /\Ya scan(strlit "n")(n2w count) /\Ya scan(strlit "new_nonce")val/\Ya scan(strlit "idx")idx/\Ya scan(strlit "l")l).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P&J&N&V&I&ListPtr).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
assert(Header:forall off,off<=16 ->Yl z l off=Yl s l off).
{ intros off Bound;refine(Ye3r data count val(l+n2w off)%w ltac:(pose proof(w2n_lt Yy);lia)_ 0 scan z _ ltac:(lia)P J N V R(or_intror(ex_intro _ ret eq_refl))).
left;rewrite Yo by(pose proof(w2n_lt data);lia);lia. }
assert(Field:Yl z ad 24=Word l).
{ change(memory z a=Word l);rewrite(Ye3r data count val a ltac:(pose proof(w2n_lt Yy);lia)ltac:(left;unfold a;rewrite Yo by(pose proof(w2n_lt l);lia);lia)0 scan z _ ltac:(lia)P J N V R(or_intror(ex_intro _ ret eq_refl)));exact Cell. }
assert(Ptr:Yn z hp)by(unfold Yn;rewrite(Yap _ _ growth_copy_heap_closed(While remove_guard nonce_step,scan) (proj1 M)eq_refl _ _ R);exact H).
exists hp,regions;split;[exact Ptr|split;[lia|split;[left;auto|split;[exact Regions|split;[exact Field|]]]]].
exists l,data,count,cap;split;[exact Field|split;[change(Yfa z l data count cap);unfold Yfa;rewrite !Header by lia;exact(proj1 Layout)|]].
exact(conj Size(conj Cap(conj Width(conj Order(conj BeforeData(conj Span(conj Head Buf))))))).
- pose proof(Ye3s 0 scan q J R)as Same.
assert(Lq:Ya q(strlit "l")l/\Ya q(strlit "idx")idx/\Ya q(strlit "new_nonce")val).
{ repeat split;unfold Ya;lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Ybf key(While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq&Iq&Vq).
assert(Hq:Yn q hp)by(change(Yn(Yj q)hp);rewrite Same;exact H).
assert(Layq:YCQ q l data hp count cap 16 frame)by(change(YCQ(Yj q)l data hp count cap 16 frame);rewrite Same;exact Layout).
destruct(Ye9L q z l data hp count cap frame idx val ret(YI _ scan _ _ R M)Hq High Lq BeforeData BeforeHeap Layq Iq Vq Final)as(Below&Post).
pose proof(YI _ scan _ _ R M)as Mq.
destruct(Ye9M q z l data hp count cap frame ret Mq Hq High Lq Layq Final)as(Ptr&Room).
assert(Field:Yl z ad 24=Word l).
{ change(memory z a=Word l);rewrite(Ye3u q z l data hp count cap frame idx val ret Mq Hq High Lq Layq Iq Vq Final a eq_refl).
change(memory(Yj q)a=Word l);rewrite Same;exact Cell. }
unfold pushed_end in*;destruct(count<?cap).
+exists hp,regions;split;[exact Ptr|split;[lia|split;[left;auto|split;[exact Regions|split;[exact Field|]]]]].
destruct(Post hp(N.le_refl _))as(Words&NewCount&_);exists l,data,(count+1),cap;split;[exact Field|exact(conj Words(conj NewCount(conj Cap(conj Width(conj Order(conj Below(conj Span(conj Head Buf))))))))].
+set(stop:=Yab hp(n2w(16*cap*2)))in*;exists stop,(Yqj regions hp stop);split;[exact Ptr|split;[lia|split;[right;split;[reflexivity|lia]|split]]].
*intros b len[S|(-> & ->)];[specialize(Regions b len S)|];lia.
*split;[exact Field|]. destruct(Post stop ltac:(lia))as(Words&NewCount&NewCap&_&NewSpan&_).
exists l,hp,(count+1),(cap*2);split;[exact Field|split;[exact Words|split;[exact NewCount|split;[exact NewCap|split;[exact Width|split;[exact Order|split;[exact Below|split;[exact NewSpan|split]]]]]]]].
-- destruct Head as(b&len&Rb&Low&End);exists b,len;split;[left;exact Rb|auto].
-- exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End Qau6.
Module Qau7.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR Qab QZ QaP QQ Qad Qae QJ.
Import list.
Import QZ Qab Qarr QD2 QatS QBR QdB Qau5 Qatl Qatk Qau6 Qiy.
Theorem Ye9P {F}(s t:state 64 F)hp segments records zones ad l idx val ret:account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->Yl s ad 24=Word l ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Ye3v,s)=(Some(panSem.Return ret),t) ->exists stop more zones',Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\(more=segments \/(more=Yqj segments hp stop/\w2n hp+24<=w2n stop)) /\Yp1 hp segments records zones more records zones' /\account_list_catalog t stop more records zones'.
Proof.
intros Cat B A Slot M H High L I V Run.
pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
destruct(Ye9O s t(zones ad NonceList)ad l hp idx val ret M H High L I V(Lists ad A NonceList)Slot(fun b len Own=>Limit ad NonceList b len A Own)Run)as(stop&updated&Ptr&Grow&Shape&Bounded&Slot' &Post).
destruct(Ye8q s t hp stop segments records zones ad NonceList updated Cat A(proj1 Grow)B Shape Post(fun peer j Reg Dist=>Ye9N s t hp segments records zones ad peer j l idx val ret Cat B A Reg Dist Slot M H High L I V Run))as(more&Same&Final).
exists stop,more,(Ye8o zones ad NonceList updated);split;[exact Ptr|split;[exact Grow|split;[exact Same|split;[|exact Final]]]].
split;[intros b len S;destruct Same as[->|(-> &_)];[exact S|left;exact S]|].
split;[auto|]. apply(Ye9G hp stop records zones ad NonceList updated);destruct Shape as[(S&_)|(S&_)];auto.
Qed.
End Qau7.
Module Qau8.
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
Import QN QT QU Qa1 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR Q5E QaO Qab Qvd QaP QQ Qad Qae QJ.
Import list.
Import Qarp Qarq QaO Qab Qarr QatS QBR QdB.
Theorem Ye9Q {F}(s t:state 64 F)hp l idx val ret data count cap frame:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->YCQ s l data hp count cap 16 frame ->evaluate(Ye3v,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High L Id Value Layout Run a Owned.
pose proof Layout as((D&Nn&K) &Size&Cap&Width&Span&Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
pose proof(YKj s l 8(n2w count)v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YKj _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in*end.
change(evaluate(Seq(While remove_guard nonce_step)Ye3t,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:Ya scan(strlit "p")data/\Ya scan(strlit "i")(n2w 0) /\Ya scan(strlit "n")(n2w count) /\Ya scan(strlit "new_nonce")val/\Ya scan(strlit "idx")idx/\Ya scan(strlit "l")l).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P&J&N&V&I&ListPtr).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
exact(Ye3r data count val a ltac:(pose proof(w2n_lt Yy);lia)ltac:(destruct(Apart a Owned)as(_&Away&_);unfold Qvd.outside_bytes in*;unfold outside_bytes;lia)0 scan z _ ltac:(lia)P J N V R(or_intror(ex_intro _ ret eq_refl))).
- pose proof(Ye3s 0 scan q J R)as Same.
assert(Lq:Ya q(strlit "l")l/\Ya q(strlit "idx")idx/\Ya q(strlit "new_nonce")val).
{ repeat split;unfold Ya;lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Ybf key(While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq&Iq&Vq).
assert(Hq:Yn q hp)by(change(Yn(Yj q)hp);rewrite Same;exact H).
assert(Layq:YCQ q l data hp count cap 16 frame)by(change(YCQ(Yj q)l data hp count cap 16 frame);rewrite Same;exact Layout).
change(memory z a=memory s a);rewrite(Ye3u q z l data hp count cap frame idx val ret(YI _ scan _ _ R M)Hq High Lq Layq Iq Vq Final a Owned).
change(memory(Yj q)a=memory s a);rewrite Same;reflexivity.
Qed.
End Qau8.
Module Qau9.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR Qab QZ QaP QQ Qad Qae QJ.
Import list.
Import QZ Qab Qarr QD2 QatS QBR QdB Qau7 Qaty Qau8 Qatx QCh Qiy.
Theorem Ye9R {F}(s t:state 64 F)hp segments records zones tab ad l idx val ret:Yov s hp tab 20 24 segments(fun _ p=>records p) ->account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->Yl s ad 24=Word l ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Ye3v,s)=(Some(panSem.Return ret),t) ->exists stop more zones',Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\(more=segments \/(more=Yqj segments hp stop/\w2n hp+24<=w2n stop)) /\Yp1 hp segments records zones more records zones' /\Yov t stop tab 20 24 more(fun _ p=>records p) /\account_list_catalog t stop more records zones'.
Proof.
intros Index Cat B A Slot M H High L I V Run.
destruct(Ye9P s t hp segments records zones ad l idx val ret Cat B A Slot M H High L I V Run)as(stop&more&new&Ptr&Grow&Shape&Progress&Final).
destruct(Ye99 s hp segments records zones ad NonceList l Cat A Slot)as(data&n&cap&Before&Layout).
pose proof(Ye9Q s t hp l idx val ret data n cap _ M H High L I V Layout Run)as Keep.
exists stop,more,new;split;[exact Ptr|split;[exact Grow|split;[exact Shape|split;[exact Progress|split;[|exact Final]]]]].
eapply(Ye98 s t hp stop tab 20 24 3 segments more records Index(proj1 Grow));[rewrite(proj2 M);exact(proj2(YI _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|destruct Shape as[S|(S&_)];auto|exact Keep].
Qed.
End Qau9.
Module QauA.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qae Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import QCh QD2 Qarr QBR QdB QatS.
Lemma Ye9S {F}(s t:state 64 F)hp(stop:word 64)tab segments more records oldzones newzones:YcW s hp tab segments records oldzones ->Yn t stop ->88<=w2n hp ->w2n hp<=w2n stop -> (more=segments \/(more=Yqj segments hp stop/\w2n hp+24<=w2n stop)) ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->Yov t stop tab 20 24 more(fun _ p=>records p) ->account_list_catalog t stop more records newzones ->YcW t stop tab more records newzones.
Proof.
intros(_&Name&Floor&Bounds&_&_)H Lower G Shape Tab Index Cat;split;[exact H|split;[rewrite Tab;exact Name|split;[exact Floor|split;[|auto]]]].
intros b len Seg;destruct Shape as[->|(-> &Room)];[specialize(Bounds b len Seg);lia|].
destruct Seg as[S|(-> & ->)];[specialize(Bounds b len S);lia|].
lia.
Qed.
End QauA.
Module QauB.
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
Import QQ Qae Qad Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT QWE QZu.
Import QEG Q2X QY Quz Qag.
Local Opaque guestAst.
Import Qac QD2 QatK QatL QG Qcw Qat QBR QdB Qatg Qau0 QCh Qqz.
Theorem Ye9T {F}(start s t:state 64 F)ad tab1 accounts rv segments records zones:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y7L s ->Yn s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->Yov s ad accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s ad segments records zones -> (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n ad) -> (forall caller key,reached Y7L s YZG caller ->Ya caller(strlit "addr")key ->w2n key+20<=dimword 64/\forall a,YcM key 20 a ->exists b len,segments b len/\YC b len a) ->evaluate(Y7L,s)=(Some(panSem.Return rv),t) ->rv=ValWord ad/\exists end_fields hp fresh,Yn t hp/\aligned 3 hp/\w2n ad+40<=w2n end_fields/\w2n end_fields<=w2n hp<=w2n Yy/\ Yov t hp accounts 20 24(Yqj segments ad end_fields) (fun _ p=>Ye9B records ad p) /\account_list_catalog t hp(Yqj segments ad end_fields)(Ye9B records ad)(Ye9C zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\Y9C s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Catalog Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye3K s t ad tab1 rv Ms H Low High Al A Old Run)as(caller&fin&tab2&l1&l2&l3&d1&d2&d3&stop&At&Publish&Exit&Mc&AdC&Hc&S1&S2&L1&D1&L2&D2&L3&D3&Before&New).
destruct(Ye3N caller fin rv(proj1 Mc)Publish)as(tab&key&Table&Key).
destruct accounts_key_preserved as(Entries&Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(Yai _ _ Entries _ _ _ _(proj1 Ms)Good At));exact Tab).
rewrite Tc in Table;injection Table as<-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(Ye3S s caller ad stop accounts 20 24 3 segments(fun _ p=>records p)In ltac:(lia)Dom(reached_byte_order _ _ _ _ At)eq_refl(or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own)))Before)as Index.
pose proof(Ye47 caller(n2w 0)ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop(New(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))ltac:(lia)L1 D1 L2 D2 L3(proj1 D3))as(Lists&Range&Apart).
assert(OldLists:account_list_catalog caller ad segments records zones).
{ refine(Ye8j s caller ad ad segments segments records zones Catalog ltac:(lia) (fun b len Own=>proj2(proj2(Bounds b len Own))) (fun _ _ S=>S)_).
intros b len x Own Cell;apply Before;unfold YC in Cell;specialize(Bounds b len Own);lia. }
pose proof(Ye9D caller ad stop segments records zones _ OldLists(fun b len Own=>proj2(proj2(Bounds b len Own)))ltac:(lia)Lists Range Apart)as Added.
assert(Wider:Yov caller stop accounts 20 24(Yqj segments ad stop)(fun _ p=>Ye9B records ad p)).
{ destruct Index as[E|(Layout&Values)];[left;exact E|right;split;[exact Layout|]].
refine(Ybn7 caller accounts _ _ _ _ Values);intros p Known u Same;right;exact(Known u Same). }
destruct(Query caller key At Key)as(Fit&Covered).
assert(Space:forall b len,Yqj segments ad stop b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop).
{ intros b len[B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(Ye80 caller fin ad stop accounts key rv(fun _ p=>Ye9B records ad p) (Yqj segments ad stop)Mc Hc(Ye82 start caller stop M Base(reached_trans _ _ _ _ _ _ Enter At)Hc) (proj2 D3)Floor AdC Tc Key Wider ltac:(intros;left;reflexivity)Space ltac:(intros a W;destruct(Covered a W)as(b&len&B&Cell);exists b,len;split;[left;exact B|exact Cell])Fit Publish)as(Result&hp&Ptr&Align&Room&Next&Values&Resident&Kept).
assert(Final:Y9C caller t(Yqj segments ad stop)).
{ intros b len x Own Cell;change(memory(Yj t)x=memory caller x);rewrite Exit;exact(Kept b len x Own Cell). }
split;[exact Result|exists stop,hp,(Ye45 l1 l2 l3 d1 d2 d3);split;[change(Yn(Yj t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
split;[change(Yov(Yj t)hp accounts 20 24(Yqj segments ad stop)(fun _ p=>Ye9B records ad p));rewrite Exit;exact Next|split].
- eapply Ye8j;[exact Added|lia|intros b len Own;exact(proj2(proj2(Space b len Own)))|auto|exact Final].
- split;[intros k b len R;specialize(Range k b len R);lia|]. intros b len a OldSeg Cell;rewrite(Final b len a(or_introl OldSeg)Cell);apply Before;specialize(Bounds b len OldSeg);unfold YC in Cell;lia.
Qed.
End QauB.
Module QauC.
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
Import QQ Qae Qad Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT QZu.
Import QY.
Local Opaque guestAst.
Import QD2 QCh QG Qcw Qat Qac QatM QatN.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yov s hp tab size stride segments owns ->Yov t hp tab size stride segments owns.
Proof. destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import QBR QdB Qau0 Qatg QauB.
Theorem Ye9U {F}(start s t:state 64 F)ad accounts key rv segments records zones:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YIs s ->Yn s ad ->sourceBase<=w2n ad<=w2n Yy ->96<=w2n ad ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->Ya s(strlit "addr")key ->Yov s ad accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s ad segments records zones -> (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n ad) -> (forall a,YcM key 20 a ->exists b len,segments b len/\YC b len a) ->w2n key+20<=dimword 64 ->evaluate(YIs,s)=(Some(panSem.Return rv),t) ->rv=ValWord ad/\exists end_fields hp fresh,Yn t hp/\aligned 3 hp/\w2n ad+40<=w2n end_fields/\w2n end_fields<=w2n hp<=w2n Yy/\ Yov t hp accounts 20 24(Yqj segments ad end_fields) (fun _ p=>Ye9B records ad p) /\account_list_catalog t hp(Yqj segments ad end_fields)(Ye9B records ad)(Ye9C zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\Y9C s t segments.
Proof.
intros M B Enter H(Low&High)Older Tab Base Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye83 s t ad accounts key rv Ms H Low High Tab Key Run)as(entry&fin&tab1&At&Fill&Exit&Me&He& (Lo&Hi) &Al&Ad&Old&G&Ke&Mem&Dom&Endian).
assert(EntryCatalog:account_list_catalog entry ad segments records zones).
{ eapply Ye8j;[exact Catalog|lia|intros b len Own;exact(proj2(proj2(Bounds b len Own)))|auto|intros b len x Own Cell;rewrite Mem;reflexivity]. }
destruct(Ye9T start entry fin ad tab1 accounts rv segments records zones M B(reached_trans _ _ _ _ _ _ Enter At)He Lo Hi Al Ad Older Old G Base(builder_index_transport s entry ad accounts 20 24 segments(fun _ p=>records p)Mem Dom Endian In)EntryCatalog Bounds ltac:(intros caller k Here K;unfold Ya in K,Ke;rewrite(Ye8A F entry caller(proj1 Me)Here),Ke in K;injection K as<-;exact(conj Fit Query))Fill)as(Result&end_fields&hp&fresh&Ptr&Align&Size&Room&Next&Lists&NewRange&Kept).
split;[exact Result|exists end_fields,hp,fresh;split;[change(Yn(Yj t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
split;[change(Yov(Yj t)hp accounts 20 24(Yqj segments ad end_fields)(fun _ p=>Ye9B records ad p));rewrite Exit;exact Next|split].
- eapply Ye8j;[exact Lists|lia| |auto|].
+intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+intros b len x S C;change(memory(Yj t)x=memory fin x);rewrite Exit;reflexivity.
- split;[exact NewRange|]. intros b len a OldSeg Cell;change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End QauC.
Module QauD.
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
Import QQ Qae Qad Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import QY.
Local Opaque guestAst.
Import QD2 QCh QG Qcw Qat Qac QatW QatZ Qata QdB Qau0 Qatg QauC Qiy.
Lemma catalog_same_frame {F}(s t:state 64 F)(hp:word 64)(segments:word 64->N->Prop)records zones:Yj t=Yj s ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->account_list_catalog s hp segments records zones ->account_list_catalog t hp segments records zones.
Proof. intros E Bounds Old;eapply Ye8j;[exact Old|lia|exact Bounds|auto|intros b len x S C;change(memory(Yj t)x=memory s x);rewrite E;reflexivity]. Qed.
Theorem Ye9V {F}(start s t:state 64 F)hp accounts key ptr segments records zones:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->96<=w2n hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->Yov s hp accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s hp segments records zones -> (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall a,YcM key 20 a ->exists b len,segments b len/\YC b len a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists next more records' zones',Yn t next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ (forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n next) /\ Yov t next accounts 20 24 more(fun _ p=>records' p) /\account_list_catalog t next more records' zones' /\records' ptr/\Yp1 hp segments records zones more records' zones' /\Y9C s t segments.
Proof.
intros M B Enter H Al High Older Table Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye8V s hp accounts 20 24 segments(fun _ p=>records p)In)as(Layout&Values).
pose proof(Ye8W s hp accounts 20 24 Ms Layout)as Base.
pose proof(Ye8R s accounts hp Ms Layout)as Low.
destruct(Ye8U s t accounts key ptr records Ms Table Key Values Run)as[(Member&Fr)|(entry&fin&At&Tail&Pre&K&Exit)].
- exists hp,segments,records,zones;split;[change(Yn(Yj t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(Yov(Yj t)hp accounts 20 24 segments(fun _ p=>records p));rewrite Fr;exact In|split].
+eapply catalog_same_frame;[exact Fr|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog].
+split;[exact Member|split;[apply Y5s|]];intros b len a Seg Cell;change(memory(Yj t)a=memory s a);rewrite Fr;reflexivity.
- assert(He:Yn entry hp)by(change(Yn(Yj entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(Yj entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:Yov entry hp accounts 20 24 segments(fun _ p=>records p))by(change(Yov(Yj entry)hp accounts 20 24 segments(fun _ p=>records p));rewrite Pre;exact In).
assert(Ce:account_list_catalog entry hp segments records zones)by(eapply catalog_same_frame;[exact Pre|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog]).
destruct(Ye9U start entry fin hp accounts key(ValWord ptr)segments records zones M B(reached_trans _ _ _ _ _ _ Enter At)He(conj Low High)Older Te Base K Ie Ce Bounds Query Fit Tail)as(Result&end_fields&next&fresh&Ptr&Align&Size&Room&Next&Rows&NewRange&Kept).
injection Result as Eq;subst ptr.
exists next,(Yqj segments hp end_fields),(Ye9B records hp),(Ye9C zones hp fresh);split;[change(Yn(Yj t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+intros b len[Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+split;[change(Yov(Yj t)next accounts 20 24(Yqj segments hp end_fields)(fun _ p=>Ye9B records hp p));rewrite Exit;exact Next|split].
*eapply catalog_same_frame;[exact Exit|intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia|exact Rows].
*split;[left;reflexivity|split;[split;[intros;left;assumption|split;[intros p[->|R];[right;lia|left;exact R]|apply Ye9H;exact NewRange]]|]];intros b len a Seg Cell;change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(Yj entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End QauD.
Module QlT.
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
Import QN QT QU QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb Qrl QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import QEG Qag.
Local Opaque guestAst.
Import QCh Qarr QBR QdB QatS Qatz Qau2 Qau9 QEG Qag QauA QatW Qata Qiy.
Lemma Ye9W {F}(s:state 64 F)hp tab segments records zones:mapped s ->YcW s hp tab segments records zones ->88<=w2n hp.
Proof.
intros M(_&_&_&_&Index&_);destruct(Ye8V s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout&_).
pose proof(Ye8R s tab hp M Layout)as Low;unfold sourceBase in Low;lia.
Qed.
Theorem Ye9X {F}kind(s t:state 64 F)hp tab segments records zones ad k l idx rv:YcW s hp tab segments records zones ->records ad ->Yl s ad(Yvg k)=Word l ->row_width kind=Yuu k ->mapped s ->w2n hp<=w2n Yy ->eval s(Ye8G kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Y6D kind,s)=(Some(panSem.Return rv),t) ->exists stop more zones',w2n hp<=w2n stop<=w2n Yy/\Yp1 hp segments records zones more records zones' /\YcW t stop tab more records zones'.
Proof.
intros Dir A Slot W M Hi Arg Id V Run;pose proof Dir as(H&Name&Floor&Bounds&Index&Cat).
destruct(Ye9K kind s t hp segments records zones tab ad k l idx rv Index Cat(fun b len Own=>proj2(proj2(Bounds b len Own)))A Slot W M H Hi Arg Id V Run)as(stop&more&new&Ptr&Grow&Shape&Progress&Next&Lists).
exists stop,more,new;split;[exact Grow|split;[exact Progress|]].
refine(Ye9S s t hp stop tab segments more records zones new Dir Ptr(Ye9W s hp tab segments records zones M Dir)(proj1 Grow)Shape _ Next Lists).
exact(Yap _ _(proj1 accounts_key_preserved) (Y6D kind,s) (proj1 M)ltac:(destruct kind;vm_compute;reflexivity)_ _ Run).
Qed.
Theorem Ye9Y {F}(s t:state 64 F)hp tab segments records zones ad l idx val rv:YcW s hp tab segments records zones ->records ad ->Yl s ad 24=Word l ->mapped s ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Ye3v,s)=(Some(panSem.Return rv),t) ->exists stop more zones',w2n hp<=w2n stop<=w2n Yy/\Yp1 hp segments records zones more records zones' /\YcW t stop tab more records zones'.
Proof.
intros Dir A Slot M Hi L I V Run;pose proof Dir as(H&Name&Floor&Bounds&Index&Cat).
destruct(Ye9R s t hp segments records zones tab ad l idx val rv Index Cat(fun b len Own=>proj2(proj2(Bounds b len Own)))A Slot M H Hi L I V Run)as(stop&more&new&Ptr&Grow&Shape&Progress&Next&Lists).
exists stop,more,new;split;[exact Grow|split;[exact Progress|]].
refine(Ye9S s t hp stop tab segments more records zones new Dir Ptr(Ye9W s hp tab segments records zones M Dir)(proj1 Grow)Shape _ Next Lists).
exact(Yap _ _(proj1 accounts_key_preserved) (Ye3v,s) (proj1 M)eq_refl _ _ Run).
Qed.
Import QauD Qatn.
Lemma YuU {F}(s t:state 64 F)hp tab segments records zones:Yj t=Yj s ->YcW s hp tab segments records zones ->YcW t hp tab segments records zones.
Proof.
intros E(H&Name&Floor&B&Index&Lists);split;[change(Yn(Yj t)hp);rewrite E;exact H|split].
- change(FLOOKUP(globals(Yj t))(strlit "bal_accounts")=Some(ValWord tab));rewrite E;exact Name.
- split;[exact Floor|split;[exact B|split]].
+change(Yov(Yj t)hp tab 20 24 segments(fun _ p=>records p));rewrite E;exact Index.
+exact(catalog_same_frame s t hp segments records zones E(fun b len Own=>proj2(proj2(B b len Own)))Lists).
Qed.
Theorem Ye9Z {F}(s t:state 64 F)hp tab segments records zones ad k l rv:YcW s hp tab segments records zones ->records ad ->Yl s ad(Yvg k)=Word l ->mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w(Yuu k)) ->evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->YcW t hp tab segments records zones.
Proof.
intros Dir A Slot M L W Run;pose proof Dir as(H&Name&Floor&B&Index&Cat).
destruct(Ye9A s t hp segments records zones tab ad k l rv Index Cat(fun b len Own=>proj2(proj2(B b len Own)))A Slot M L W Run)as(Next&Lists).
split;[|split;[|exact(conj Floor(conj B(conj Next Lists)))]].
- unfold Yn;rewrite(Yap _ _ growth_copy_heap_closed(Yh guestFn_bal_list_remove_idx,s)(proj1 M)eq_refl _ _ Run);exact H.
- rewrite(Yap _ _(proj1 accounts_key_preserved)(Yh guestFn_bal_list_remove_idx,s)(proj1 M)eq_refl _ _ Run);exact Name.
Qed.
End QlT.
Module QauE.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qbb Qrl Qaa QaP Qvd QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT Qaa.
Local Opaque guestAst.
Import Qat QD2 Qarr QqE QBR Qars QdB Qatg QatS QauA.
Import QlT Qiy Qatx.
Theorem Ye9a {F}(s t:state 64 F)hp stop tab segments more records zones(writes:word 64->N->Prop):YcW s hp tab segments records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t stop ->w2n hp<=w2n stop ->(more=segments \/(more=Yqj segments hp stop/\w2n hp+24<=w2n stop)) ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall x,w2n x+8<=w2n hp ->(forall b n,writes b n ->Qvd.outside_bytes x b n) ->memory t x=memory s x) -> (forall b n,writes b n ->YxO segments b n) -> (forall ad b n,records ad ->writes b n ->YU ad 40 b n) -> (forall ad k p len b n,records ad ->zones ad k p len ->writes b n ->YU p len b n) ->YcW t stop tab more records zones/\Yp1 hp segments records zones more records zones.
Proof.
intros Dir M Dom Byte H G Shape Tab Same Covered RecordsAway ListsAway.
pose proof Dir as(OldH&Name&Floor&Bounds&I&Cat);pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
assert(Ext:forall b n,segments b n ->more b n)by(intros b n S;destruct Shape as[->|(-> &_)];[exact S|left;exact S]).
split;[|split;[exact Ext|split;[auto|intros b n R;left;exact R]]].
refine(Ye9S s t hp stop tab segments more records zones zones Dir H(Ye9W s hp tab segments records zones M Dir)G Shape Tab _ _).
- refine(Ye98 s t hp stop tab 20 24 3 segments more records I G Dom Byte eq_refl(or_introl(or_introl eq_refl))_ _).
+destruct Shape as[S|(S&_)];auto.
+intros x[Bound Out];apply Same;[exact Bound|].
intros b n W;destruct(Covered b n W)as(p&len&R&L&U);destruct(Out p len R);unfold Qvd.outside_bytes;[left|right];lia.
- assert(Inc:forall p n,YxO segments p n ->YxO more p n)by(intros p n(q&len&Q&L&U);exists q,len;auto).
constructor;try assumption.
+intros ad A k;refine(Ye49 s t _ ad k(Lists ad A k)_).
intros x X;apply Same.
*destruct(Ye8i s hp segments records zones ad k x Cat(fun b len Own=>proj2(proj2(Bounds b len Own)))A X)as(b&n&W&C);specialize(Bounds b n W);unfold YC in C;lia.
*intros b n W;destruct X as[->|(p&len&R&C)].
-- destruct(Rows ad A)as(q&cap&Q&L&U);specialize(Bounds q cap Q);destruct(RecordsAway ad b n A W);unfold Qvd.outside_bytes;assert(O:Yvg k<=32)by(destruct k;cbn;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);[left|right];lia.
-- destruct(ListsAway ad k p len b n A R W);unfold YC in C;unfold Qvd.outside_bytes;[left|right];lia.
+intros;apply Inc,Rows;assumption.
+intros;apply Inc;eapply Cover;eassumption.
+intros ad k b n A R;pose proof(Limit ad k b n A R);lia.
Qed.
End QauE.
Module QauF.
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
Import Qhf Qag QbY Qab Qau Qfw QjO Qee Qa8.
Import alignment.
Import Qfw QD2 Qat Qatf Qatg QdB.
Theorem Ye9b {F}(start s t:state 64 F)lower tx tab segments records zones:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YcW s tx tab segments records zones ->exists stop,aligned 3 stop/\w2n tx+72<=w2n stop<=w2n Yy/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) /\ YcW t stop tab(Yqj segments tx stop)records zones.
Proof.
intros M B Enter Prior Saved Cut Run(H&Name&Base&Bounds&I&Resident).
destruct(Ytx start s t lower M B Enter Prior Saved Cut Run)as(old&Ptr&T&Bg&Dom&Byte&Cells).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPI start s t M B Enter Run)as(base&stop&Low&Next&T' &Q&A&Size&Layout).
rewrite T in T';injection T' as<-.
exists stop;split;[exact A|split;[exact Size|split;[exact T|split;[exact Q|split]]]].
- rewrite(Yap _ _(proj1 fresh_keeps_directory) (_,s)(YJ _ _(proj1 M)_ _ Enter)(proj2 fresh_keeps_directory)_ _ Run);exact Name.
- split;[exact Base|split].
+intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+split.
*apply(Ye3R s t tx stop tab 20 24 3 segments(fun _ p=>records p)88 I ltac:(lia)Dom Byte eq_refl(or_introl(or_introl eq_refl))Base);[intros b len S;specialize(Bounds b len S);lia|exact Cells].
*eapply Ye8j;[exact Resident|lia|intros b len S;exact(proj2(proj2(Bounds b len S)))|intros;left;assumption|].
intros b len a S Cell;apply Cells;specialize(Bounds b len S);unfold YC in Cell;lia.
Qed.
End QauF.
Module Qx9.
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
Import QN QT QaP Qaa Qh5 Qeg Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qd4 QdN QjA Qj7 Qab QgQ.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qgl Qat Qd6 Qpc Qe2 QZ QjC Qc8 Qqz QsK QD2 QmQ QCh QaT.
Definition YVl {F}(s:state 64 F)(heap tab:word 64)size stride segments b len:=exists ks ns ord pos cap,YdQ s tab ks ns ord pos size stride cap/\w2n ord+(cap+1)*8<=w2n heap/\2<=cap/\ Yl s tab 80=Word(n2w cap) /\ Ywl segments tab stride ks ns ord cap/\Ytf tab ks ns ord cap stride b len.
Theorem Ye9c {F}(s t:state 64 F)heap stop tab size stride lanes segments more(records:word 64->Prop):Yov s heap tab size stride segments(fun _ p=>records p) ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->Ylj size -> (more=segments \/more=Yqj segments heap stop) -> (forall b len,YVl s heap tab size stride segments b len ->forall x,YC b len x ->memory t x=memory s x) ->Yov t stop tab size stride more(fun _ p=>records p).
Proof.
intros In Grows Dom Endian Step Width Shape Same.
assert(Cell:forall ks ns ord pos cap,YdQ s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->2<=cap ->Yl s tab 80=Word(n2w cap) ->Ywl segments tab stride ks ns ord cap ->forall b len a,Ytf tab ks ns ord cap stride b len ->YC b len a ->memory t a=memory s a).
{ intros ks ns ord pos cap Layout End Min Cap Sep b len a Seg C;apply(Same b len);[exists ks,ns,ord,pos,cap;auto 8|exact C]. }
assert(Widen:forall ks ns ord pos cap,YdQ s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->Ywl segments tab stride ks ns ord cap ->Ywl more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep;destruct Shape as[->| ->];[exact Sep|];intros b len[Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN&NR&OR) &LowK&KR&_);unfold YoM;repeat split;right;lia. }
assert(Move:forall v,Ye3P s segments(fun _ p=>records p)v ->Ye3P t more(fun _ p=>records p)v).
{ intros v Owned future Next;apply(Owned s);intros b len a Old InCell;reflexivity. }
destruct In as[Empty|(Pop&Rows)].
- left;apply(YPF s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;destruct Empty as(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Sep).
pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Cap.
unfold Yl;apply(Cell ks ns ord _ _ Layout End ltac:(lia)Cap Sep tab 88 _(or_introl(conj eq_refl eq_refl)));unfold YC;destruct Layout as((Nf&Nr&_) &Kf&Kr&_);rewrite Yo by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks&ns&ord&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
pose proof Ready as((Layout&H) &_).
pose proof(proj2(H 80(n2w(2*half))ltac:(auto)))as Cap.
pose proof Layout as((Floor&NR&OR) &_&_&_&_&_&_&_&Nodes&_).
assert(Ready2:YwF t tab ks ns ord size stride(2*half)pos next).
{ apply(YbmJ s t tab ks ns ord size stride lanes(2*half)pos next Ready ltac:(lia)Ak Step Width Dom Endian).
exact(Cell ks ns ord pos(2*half)Layout End ltac:(lia)Cap Sep). }
split.
+exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+pose proof Ready2 as(((_&_&_&_&_&_&_&_&N2&_) &H2) &_).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(Ybn4 s tab ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<=24 ->memory t(Yb1 ns i(n2w k))=memory s(Yb1 ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Cell ks ns ord pos(2*half)Layout End ltac:(lia)Cap Sep ns((2*half+1)*32)_(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YC;rewrite(Ysb ns i(n2w k) (2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O;lia. }
apply(Records i v I);unfold YfQ in Tag,Val|- *;[rewrite<-(C 24 ltac:(lia));exact Tag|rewrite<-(C 8 ltac:(lia));exact Val].
Qed.
End Qx9.
Module Qel.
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
Import QN QT QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import QmQ.
Local Opaque guestAst.
Import Qat QD2 Qarr QqE.
Import QatS.
Import Qx9 QdB QBR.
Definition YeK {F}(s:state 64 F)hp tab segments records(zones:YzV) (b:word 64)len:=YVl s hp tab 20 24 segments b len \/(records b/\len=40) \/exists ad k,records ad/\Yl s ad(Yvg k)=Word b/\len=24.
Lemma Ye9d {F}(s:state 64 F)hp segments records zones ad k l:account_list_catalog s hp segments records zones ->records ad ->Yl s ad(Yvg k)=Word l ->YxO(zones ad k)l 24.
Proof.
intros[Lists Rows Cov Apart Pairs Limit]A Read;destruct(Lists ad A k)as(l' &d&n&cap&Slot&W&Used&Cap&Width&Order&Before&Span&Head&Buf).
rewrite Slot in Read;injection Read as<-;exact Head.
Qed.
Lemma Yn1 {F}(s:state 64 F)hp tab segments records zones:YcW s hp tab segments records zones ->forall b len,YeK s hp tab segments records zones b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros(H&Name&Floor&Bounds&I&Cat)b len[Table|[(R& ->)|(ad&k&A&Slot& ->)]].
- destruct Table as(ks&ns&ord&pos&cap&Layout&End&Min&_&Sep&Piece).
pose proof(QD2.table_segments_fit s _ _ _ _ _ _ _ _ hp Layout End b len Piece)as Fit.
destruct Layout as((Tn&No&_) &Tk&Kn&_);destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- destruct Cat as[_ Rows _ _ _ _];destruct(Rows b R)as(q&n&Q&L&U);specialize(Bounds q n Q);lia.
- destruct(Ye9d s hp segments records zones ad k b Cat A Slot)as(p&n&Z&L&U).
destruct Cat as[_ _ Cov _ _ _];destruct(Cov ad k p n A Z)as(q&m&Q&L' &U');specialize(Bounds q m Q);lia.
Qed.
Lemma YCS {F}(s:state 64 F)hp tab segments records zones b len:account_list_catalog s hp segments records zones ->YxO segments b len -> (forall ad,records ad ->YU ad 40 b len) -> (forall ad k p n,records ad ->zones ad k p n ->YU p n b len) ->forall p n,YeK s hp tab segments records zones p n ->YU p n b len.
Proof.
intros Cat(q&size&Q&L&U)Rows Zones p n[Table|[(R& ->)|(ad&k&A&Slot& ->)]].
- destruct Table as(ks&ns&ord&pos&cap&Layout&End&Min&_&Sep&Piece);destruct(Sep q size Q)as(T&K&Nn&O).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[destruct T|destruct K|destruct Nn|destruct O];unfold YU;first[right;lia|left;lia].
- exact(Rows p R).
- destruct(Ye9d s hp segments records zones ad k p Cat A Slot)as(d&size' &Z&L' &U');destruct(Zones ad k d size' A Z);[left|right];lia.
Qed.
End Qel.
Module QkK.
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
Import QN QT QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qbb Qrl Qaa QaP Qgi QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT Qaa.
Local Opaque guestAst.
Import Qat QD2 Qarr QqE.
Import QatS QauA.
Import QlT Qx9 QdB QBR Qel.
Theorem Yp7 {F}(s t:state 64 F)hp(stop:word 64)tab segments more records zones:YcW s hp tab segments records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t stop ->w2n hp<=w2n stop ->(more=segments \/(more=Yqj segments hp stop/\w2n hp+24<=w2n stop)) ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b len,YeK s hp tab segments records zones b len ->forall a,YC b len a ->memory t a=memory s a) ->YcW t stop tab more records zones.
Proof.
intros Dir M Dom Byte H G Shape Tab Same;pose proof Dir as(OldH&Name&Floor&Bounds&I&Cat);pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
assert(Inc:forall p n,YxO segments p n ->YxO more p n).
{ intros p n(q&len&Q&L&U);exists q,len;destruct Shape as[->|(-> &_)];[auto|split;[left;exact Q|auto]]. }
refine(Ye9S s t hp stop tab segments more records zones zones Dir H(Ye9W s hp tab segments records zones M Dir)G Shape Tab _ _).
- refine(Ye9c s t hp stop tab 20 24 3 segments more records I G Dom Byte eq_refl(or_introl(or_introl eq_refl))_ _).
+destruct Shape as[S|(S&_)];auto.
+intros b len Seg a C;exact(Same b len(or_introl Seg)a C).
- constructor;try assumption.
+intros ad A k;destruct(Lists ad A k)as(l&d&n&cap&Slot&Words&Used&Cap&Width&Order&Before&Span&Head&Buf).
assert(Field:Yl t ad(Yvg k)=Word l).
{ unfold Yl;rewrite(Same ad 40(or_intror(or_introl(conj A eq_refl))));[exact Slot|unfold YC].
assert(O:Yvg k<=32)by(destruct k;cbn;lia);rewrite Yo by(pose proof(w2n_lt l);lia);lia. }
assert(Header:forall off,off<=16 ->Yl t l off=Yl s l off).
{ intros off O;unfold Yl;apply(Same l 24);[right;right;exists ad,k;auto|unfold YC;rewrite Yo by(pose proof(w2n_lt d);lia);lia]. }
exists l,d,n,cap;split;[exact Field|split;[unfold Yfa;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
+intros;apply Inc,Rows;assumption.
+intros;apply Inc;eapply Cover;eassumption.
+intros ad k b n A R;pose proof(Limit ad k b n A R);lia.
Qed.
End QkK.
Module Qeu.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import Qarr.
Import QatS.
Import QdB Qiy QBR Qel.
Definition Yw3(directory:word 64)(records:word 64->Prop)(zones:YzV)(lo:N):=lo<=w2n directory/\(forall ad,records ad ->lo<=w2n ad) /\ forall ad k b len,records ad ->zones ad k b len ->lo<=w2n b.
Lemma Yvv {F}(s:state 64 F)hp directory segments records zones lo:account_list_catalog s hp segments records zones ->Yw3 directory records zones lo ->forall b len,YeK s hp directory segments records zones b len ->lo<=w2n b.
Proof.
intros Cat(Tab&Records&Lists)b len[Table|[(R& ->)|(ad&k&A&Slot& ->)]].
- destruct Table as(ks&ns&ord&pos&cap&Layout&End&Min&_&Sep&Piece).
destruct Layout as((Tn&No&_) &Tk&Kn&_).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- exact(Records b R).
- destruct(Ye9d s hp segments records zones ad k b Cat A Slot)as(p&n&Z&Low&High).
pose proof(Lists ad k p n A Z);lia.
Qed.
Lemma Ye9e hp directory segments records zones more rs zs lo:Yw3 directory records zones lo ->lo<=w2n hp ->Yp1 hp segments records zones more rs zs ->Yw3 directory rs zs lo.
Proof.
intros(T&Records&Lists)Bound(_&R&Z);split;[exact T|split].
- intros ad A;destruct(R ad A)as[Old|New];[exact(Records ad Old)|lia].
- intros ad k b n A B;destruct(Z b n ltac:(exists ad,k;auto))as[(peer&j&Old&Own)|New];[exact(Lists peer j b n Old Own)|lia].
Qed.
End Qeu.
Module Q6B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDs Qau Qa8 Qae QcP Qa0 Qbh Qdi QaT Qbl QJ Qab Qad QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qaru QR1.
Definition Ye9f {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=let owns:=YdF(Ye7j bs pl rows n log bo arr builder tx)tx in exists hp old fresh,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\w2n bs+80<=w2n tx/\w2n tx+72<=w2n hp/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\List.Forall2(YaV s tx)tx_rows fresh/\ List.NoDup(map Yq(old++fresh)) /\Yd6 s hp owns(old++fresh) /\ (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
End Q6B.
Module QLi.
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
Import QDs Qhk Qau QbO Qa8 Qat Qaa QcP QbG Qa0 Qbh Qdi QbC QaT Qbl Qy6 Qcq QZ QQ QJ Qab QU Qad QT QpS QR1.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qcw QhD QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Q6B QR1.
Definition Ye9g {F}(s:state 64 F)bs pl rows n bo arr tx log builder key width:=forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp(YdF(Ye7j bs pl rows n log bo arr builder tx)tx)(old++fresh) ->forall x,YcM key width x ->exists r b len,List.In r fresh/\YV r b len/\YC b len x.
Theorem Ye9h {F}(s t:state 64 F)bs pl rows n bo arr tx log builder br dst key value ret:let owns:=YdF(Ye7j bs pl rows n log bo arr builder tx)tx in mapped s ->Ye9f s bs pl rows n bo arr tx log builder ->List.In br(block_rows++[YaJ]) ->Yl s bs(record_offset br)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size br<=dimword 64 ->Ye9g s bs pl rows n bo arr tx log builder key(record_key_size br) ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Ye9f t bs pl rows n bo arr tx log builder/\ (forall b len x,owns b len ->YC b len x ->memory t x=memory s x) /\ forall off tab,List.In off(map record_offset tx_rows) ->Yl s tx off=Word tab ->Yl t tab 24=Yl s tab 24.
Proof.
intros owns M(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique0&Group&Bounds)Bin D Dest K V Fit Query Run.
destruct(Ybq s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
rewrite D in Dptr;injection Dptr as Di.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
specialize(Query hp old fresh Block Tx Group).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(Ycxt s t hp owns pre item(post++fresh)key value ret Group Unique Bounds ltac:(rewrite Dsize;intros x Q;destruct(Query x Q)as(r&b&len&R&Seg&Cell);exists b,len;split;[right;exists r;split;[apply in_or_app;right;apply in_or_app;right;exact R|exact Seg]|exact Cell])ltac:(now rewrite Dsize)H Al Limit M ltac:(congruence)K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YC b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Counts:forall off tab,List.In off(map record_offset tx_rows) ->Yl s tx off=Word tab ->Yl t tab 24=Yl s tab 24).
{ intros off tab I Field;apply in_map_iff in I as(spec& <- &Member).
destruct(Ybq s tx _ _ spec Tx Member)as(xs&peer&ys&Seq& ((_&Slot) &_)).
rewrite Field in Slot;injection Slot as Eq;subst tab.
assert(In:List.In peer(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:YV peer(Yq peer)88)by(left;auto).
assert(Inside:List.In peer(pre++item::(post++fresh)))by(apply in_or_app;right;right;apply in_or_app;right;rewrite Seq;apply in_elt).
pose proof(proj2(Ydo s hp peer _ _(proj1(proj1 Group peer Inside))Seg))as B.
unfold Yl;apply(Keep(Yq peer)88);[right;exists peer;auto|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact(conj W Counts)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyJ s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n Yy)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(YcyP pre item(post++fresh)a)as Same;rewrite<-ListEq in Same.
destruct(YcyQ old fresh _ Same)as(old' &fresh' &NewList&OldSame&TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(YcyR t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(YcyR t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+rewrite<-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
Definition Yxm {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=Ye9g s bs pl rows n bo arr tx log builder.
Theorem Ye9i {F}(s t:state 64 F)bs pl rows n bo arr tx log builder br dst key value ret:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->List.In br(block_rows++[YaJ]) ->Yl s bs(record_offset br)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size br<=dimword 64 ->Yxm s bs pl rows n bo arr tx log builder key(record_key_size br) ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Ya3 t bs pl rows n bo arr tx log builder/\ (forall b len x,owns b len ->YC b len x ->memory t x=memory s x) /\ forall off tab,List.In off(map record_offset tx_rows) ->Yl s tx off=Word tab ->Yl t tab 24=Yl s tab 24.
Proof. exact(Ye9h s t bs pl rows n bo arr tx log builder br dst key value ret). Qed.
End QLi.
Module QauG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qfu Qae Qad Qab QU Qat Qgl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhr Qh7 Qd4 Qhx.
Import lemmas.
Import panLang.
Import Qgl Qcw.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QeS Qhr QaNk QMA Qcw QaNl Qmu Q9U QaNn QaNo.
Import alignment.
Import QaT Qgl Qa8 Qjt Qau Qcy QcA Qfu QNZ.
Theorem Ye9j {F}(s t:state 64 F)hp top r q owns key value ret:YaD s hp r ->YaD t top q ->Yq q=Yq r ->Yav owns r -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall a,YcM key(Yau r)a ->exists b n,owns b n/\YC b n a) ->w2n key+Yau r<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)).
Proof.
intros(Base&W&Wide&Min&Ak&An&Ao&End&Shape)Final Address Away Bounds Query Fit H Al Hi M T K V Run.
set(tab:=Yq r)in*;set(a:=table_arrays_at r)in*;set(size:=Yau r)in*;set(stride:=table_stride r)in*.
pose proof(proj1(YfK _ _)Away)as Sep.
destruct Shape as[(Lay&Head&Empty)|(pos&next&Ready&Range&Twice)].
- destruct(YbXD s t tab(n2w 1)size stride(array_keys a)(array_nodes a)(array_order a)(n2w 0)(Yc5 a)(Word value)ret M T V Empty Head ltac:(change(1<=2*array_half a);lia)ltac:(change(0<2*array_half a);lia)Lay Run)as(G&Live).
assert(R:YaD t hp r).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right]]]]].
exists(n2w 1),(n2w 2);split;[eapply Ybd2;[change(1<=2*array_half a);lia|exact Live]|change(0<2<=2*array_half a/\2=2*1);lia]. }
left;exact(Ya9 t top hp q r(YaQ t top q Final)(YaQ t hp r R)Address).
- set(P:=fun ks ns ord cap=>Ywl owns tab stride ks ns ord cap/\((ks=array_keys a/\ns=array_nodes a/\ord=array_order a/\cap=Yc5 a) \/w2n hp<=w2n ks)).
assert(Entry:YH3 s hp tab size stride P).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;split;[split;[exact Sep|left;repeat split;reflexivity]|].
exact(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End))))))). }
destruct(Ybm8 s t tab hp key(Word value)ret size stride(table_lanes r)P Entry ltac:(intros ks ns ord cap sn so[Old Origin]N O;split;[intros b n B;destruct(Old b n B)as(Head&_);specialize(Bounds b n B);split;[exact Head|split;[left;lia|split;left;lia]]|right;lia])H Al Hi Base W eq_refl ltac:(intros ks ns ord cap p nx Rd[S Origin];pose proof Rd as(((_&_&_&_&Small&_) &_) &_);apply YbmE;[unfold Ylj in W;lia|exact Small|exact Fit|intros x X;destruct(Query x X)as(b&n&B&L&U);specialize(Bounds b n B);lia|];intros x X;destruct(Query x X)as(b&n&B&Cell);destruct(S b n B)as(A1&A2&A3&A4);unfold YbmC;pose proof(contained_outside _ _ _ _ _ Cell A1);pose proof(contained_outside _ _ _ _ _ Cell A2);pose proof(contained_outside _ _ _ _ _ Cell A3);pose proof(contained_outside _ _ _ _ _ Cell A4);tauto)M T K V Run)as(stop&Ptr&Align&Room&ks&ns&ord&half&p&nx& (S&Origin) &Rd&Count&Twice' &Min' &Ak' &An' &Ao' &End').
set(new:=Build_table_arrays ks ns ord half).
assert(R:YaD t stop(YdP r new)).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min'|split;[exact Ak'|split;[exact An'|split;[exact Ao'|split;[exact End'|right]]]]].
exists p,nx;auto. }
pose proof(Ya9 t top stop q(YdP r new)(YaQ t top q Final)(YaQ t stop _ R)Address)as ->.
destruct Origin as[(-> & -> & -> &Cap)|Fresh];[left|right;exact Fresh].
assert(E:half=array_half a)by(change(2*half=2*array_half a)in Cap;lia);subst half;unfold new,a;destruct r as[addr bytes lanes arrays];destruct arrays;reflexivity.
Qed.
End QauG.
Module QauH.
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
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qhf QbY Qab Qau Qfw Qa8 Qcw Qat.
Import alignment.
Lemma middle_members {A}(p q:list A)r x:List.In x(p++r::q) <->List.In x(r::p++q).
Proof. rewrite in_app_iff;cbn[List.In];rewrite in_app_iff;tauto. Qed.
Import QauG.
Theorem Ye9k {F}(s t:state 64 F)hp stop owns pre r post a key value ret:Yd6 s hp owns(pre++r::post) ->List.NoDup(map Yq(pre++r::post)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall cell,YcM key(Yau r)cell ->exists b n,YnU owns(pre++post)b n/\YC b n cell) ->w2n key+Yau r<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yd6 t stop owns(pre++YdP r a::post) ->YdP r a=r \/w2n hp<=w2n(array_keys a).
Proof.
intros Group Unique Bounds Query Fit H Al High M T K V Run Final.
assert(In:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
assert(After:List.In(YdP r a)(pre++YdP r a::post))by(apply in_or_app;right;left;reflexivity).
destruct(proj1 Group r In)as(Ready&Sep).
refine(Ye9j s t hp stop r(YdP r a)(YnU owns(pre++post))key value ret Ready(proj1(proj1 Final _ After))eq_refl _ _ Query Fit H Al High M T K V Run).
- intros b n c k[O|(q&Q&S)]C;[exact(Sep b n c k O C)|].
assert(Q':List.In q(pre++r::post))by(apply in_app_or in Q as[L|R];apply in_or_app;[left;exact L|right;right;exact R]).
refine(proj2 Group r q In Q' _ b n c k S C).
intro Eq;rewrite map_app in Unique;cbn[map]in Unique;pose proof(List.NoDup_remove_2(map Yq pre)(map Yq post)(Yq r)Unique)as N;apply N;rewrite<-map_app,Eq;apply in_map;exact Q.
- intros b n[O|(q&Q&S)];[exact(Bounds b n O)|].
assert(Q':List.In q(pre++r::post))by(apply in_app_or in Q as[L|R];apply in_or_app;[left;exact L|right;right;exact R]).
destruct(proj1(proj1 Group q Q'))as(Base&Width&Wide&Live);exact(YhM _ _ _ _ _ _ Live Base Wide b n S).
Qed.
End QauH.
Module QauI.
Import Qas.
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
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf QbY Qab Qbh Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG Qhk QbC Qcq QhD Qdi Qy6 QauH QcA.
Theorem Ye9l {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret extra:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall hp,Yn s hp ->forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav extra item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top old fresh,Yn t top/\aligned 3 top/\w2n top<=w2n Yy/\ List.Forall2(YaV t bs)(block_rows++[YaJ])old/\ List.Forall2(YaV t tx)tx_rows fresh/\ Yd6 t top(fun b len=>owns b len \/extra b len)(old++fresh) /\ (forall hp,Yn s hp ->w2n hp<=w2n top) /\ (forall b len x,owns b len \/extra b len ->YC b len x ->memory t x=memory s x) /\ forall h xs ys,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])xs ->List.Forall2(YaV s tx)tx_rows ys ->Yd6 s h owns(xs++ys) -> (forall q,List.In q(old++fresh) ->exists r,List.In r(xs++ys) /\Yq q=Yq r/\(q=r \/w2n h<=w2n(array_keys(table_arrays_at q)))) /\ (forall r,List.In r(xs++ys) ->Yq r<>tab ->List.In r(old++fresh)).
Proof.
intros owns(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)Member Slot M T K V Fit Query Extra Sep Run.
set(regions:=fun b len=>owns b len \/extra b len).
assert(Full:Yd6 s hp regions(old++fresh)).
{ split;[|exact(proj2 Group)];intros item In;destruct(proj1 Group item In)as(Rdy&Away);split;[exact Rdy|].
intros base len c k[O|E]Seg;[exact(Away base len c k O Seg)|exact(Sep hp old fresh H Block Tx Group item In base len c k E Seg)]. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|E];[exact(Bounds b len O)|exact(Extra hp H b len E)]. }
set(specs:=if in_block then block_rows++[YaJ]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaV s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. specialize(Query hp old fresh Block Tx Group);rewrite ListEq in Unique,Full,Query.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
destruct(Ycxt s t hp regions pre item post key value ret Full Unique RegionBounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len& [O|[E|(q&InQ&Diff&Seg)]] &C);exists b,len;split;try exact C; [left;left;exact O|left;right;exact E|right;exists q;split;[apply in_app_or in InQ as[L|[E|R]];[apply in_or_app;left;exact L|exfalso;apply Diff;congruence|apply in_or_app;right;exact R]|exact Seg]])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
pose proof(Ye9k s t hp stop regions pre item post a key value ret Full Unique RegionBounds ltac:(rewrite Size;intros cell Q;destruct(Query cell Q)as(b&len& [O|[E|(q&InQ&Diff&Seg)]] &C);exists b,len;split;try exact C; [left;left;exact O|left;right;exact E|right;exists q;split;[apply in_app_or in InQ as[L|[E|R]];[apply in_or_app;left;exact L|exfalso;apply Diff;congruence|apply in_or_app;right;exact R]|exact Seg]])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run Kept)as Origin.
assert(W:forall b len x,owns b len ->YC b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyJ s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
pose proof(YcyP pre item post a)as Same;rewrite<-ListEq in Same.
destruct(YcyQ old fresh _ Same)as(old' &fresh' &NewList&OldSame&TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[lia|split]]].
- refine(YcyR t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(YcyR t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[rewrite<-NewList;exact Kept|split].
*intros h Y;unfold Yn in Y;rewrite H in Y;injection Y as<-;lia.
*split;[intros b len x In Cell;exact(Keep b len x(or_introl In)Cell)|].
intros h xs ys Hp B Y Gr;unfold Yn in Hp;rewrite H in Hp;injection Hp as<-.
destruct(YqU s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Group B Y Gr)as(<- & <-).
split.
-- intros q Q;rewrite<-NewList in Q;rewrite ListEq;apply in_app_or in Q as[L|[<-|R]].
++exists q;split;[apply in_or_app;left;exact L|auto].
++exists item;split;[apply in_or_app;right;left;reflexivity|split;[reflexivity|exact Origin]].
++exists q;split;[apply in_or_app;right;right;exact R|auto].
-- intros r In NotDestination;rewrite<-NewList;rewrite ListEq in In;apply in_app_or in In as[L|[<-|R]].
++apply in_or_app;left;exact L.
++congruence.
++apply in_or_app;right;right;exact R.
Qed.
Theorem Ye9m {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret extra:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall hp,Yn s hp ->forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav extra item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top old fresh,Yn t top/\aligned 3 top/\w2n top<=w2n Yy/\ List.Forall2(YaV t bs)(block_rows++[YaJ])old/\ List.Forall2(YaV t tx)tx_rows fresh/\ Yd6 t top(fun b len=>owns b len \/extra b len)(old++fresh) /\ (forall hp,Yn s hp ->w2n hp<=w2n top) /\ (forall b len x,owns b len \/extra b len ->YC b len x ->memory t x=memory s x) /\ forall h xs ys,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])xs ->List.Forall2(YaV s tx)tx_rows ys ->Yd6 s h owns(xs++ys) -> (forall q,List.In q(old++fresh) ->exists r,List.In r(xs++ys) /\Yq q=Yq r/\(q=r \/w2n h<=w2n(array_keys(table_arrays_at q)))) /\ (forall r,List.In r(xs++ys) ->Yq r<>tab ->List.In r(old++fresh)).
Proof.
intros owns G Member Slot M T K V Fit Query Extra Sep Run.
eapply(Ye9l s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra G Member Slot M T K V Fit);[|exact Extra|exact Sep|exact Run].
intros hp old fresh Bl Tx Gr a Q;destruct(Query hp old fresh Bl Tx Gr a Q)as(b&len& [O|Peer] &W).
- exists b,len;exact(conj(or_introl O)W).
- exists b,len;exact(conj(or_intror(or_intror Peer))W).
Qed.
Theorem Ye9n {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret extra:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall hp,Yn s hp ->forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav extra item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top old fresh,Yn t top/\aligned 3 top/\w2n top<=w2n Yy/\ List.Forall2(YaV t bs)(block_rows++[YaJ])old/\ List.Forall2(YaV t tx)tx_rows fresh/\ Yd6 t top(fun b len=>owns b len \/extra b len)(old++fresh) /\ (forall hp,Yn s hp ->w2n hp<=w2n top) /\ forall b len x,owns b len \/extra b len ->YC b len x ->memory t x=memory s x.
Proof.
intros owns G Member Slot M T K V Fit Query Extra Sep Run.
destruct(Ye9m s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra G Member Slot M T K V Fit Query Extra Sep Run)as(stop&os&fs&P&Al&Hi&Bl&Tx&Group&Grow&Keep&Origin).
exists stop,os,fs;exact(conj P(conj Al(conj Hi(conj Bl(conj Tx(conj Group(conj Grow Keep))))))).
Qed.
End QauI.
Module QtZ.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import Qat Qarr QqE QBR QdB Qatg QatS.
Import QauE Qaj QauC.
Lemma Ye9o {F}(s t:state 64 F)hp tab segments records zones:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YcW s hp tab segments records zones ->YcW t hp tab segments records zones.
Proof.
intros D Dom Byte(H&Name&Floor&Bounds&I&Cat).
pose proof(f_equal fst D:memory t=memory s)as Mem;pose proof(f_equal snd D:globals t=globals s)as Gl.
split;[unfold Yn;rewrite Gl;exact H|split;[rewrite Gl;exact Name|split;[exact Floor|split;[exact Bounds|split]]]].
- exact(builder_index_transport s t hp tab 20 24 segments(fun _ p=>records p)Mem Dom Byte I).
- eapply Ye8j;[exact Cat|lia|intros b len S;exact(proj2(proj2(Bounds b len S)))|auto|intros b len a S C;rewrite Mem;reflexivity].
Qed.
Definition Ye9p(records:word 64->Prop)(zones:YzV) (buf:word 64)n:= (forall ad,records ad ->YU ad 40 buf n) /\forall ad k p len,records ad ->zones ad k p len ->YU p len buf n.
Lemma Ye9q {F}(s t:state 64 F)hp tab segments records zones buf:mapped s ->YcW s hp tab segments records zones ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->YxO segments buf 52 ->Ye9p records zones buf 52 ->YcW t hp tab segments records zones.
Proof.
intros M Dir Gl Dom Byte Keep Cover(Rows&Away).
refine(proj1(Ye9a s t hp hp tab segments segments records zones(fun b len=>b=buf/\len=52)Dir M Dom Byte ltac:(unfold Yn;rewrite Gl;exact(proj1 Dir)) (N.le_refl _) (or_introl eq_refl)ltac:(rewrite Gl;reflexivity)_ _ _ _)).
- intros x B Out;apply Keep;exact(Out buf 52(conj eq_refl eq_refl)).
- intros b len(-> & ->);exact Cover.
- intros ad b len R(-> & ->);exact(Rows ad R).
- intros ad k p len b n A Z(-> & ->);exact(Away ad k p len A Z).
Qed.
End QtZ.
Module QUf.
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
Import QDs Qau Qa8 Qat Qaa QcP QbG Qa0 Qbh Qdi QbC QaT Qbl QZ QJ Qab QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QnE Qd6 QaDv.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q6B Qab QcA Qcy QdQ.
Definition YSl {F}(s:state 64 F)bs pl rows n bo arr tx log builder r:=Yl s tx 16=Word(Yq r) /\ exists hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old/\ List.Forall2(YaV s tx)tx_rows fresh/\ Yd6 s hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) /\ List.In r fresh.
Definition YL9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:=forall r,YSl s bs pl rows n bo arr tx log builder r ->YSl t bs pl rows n bo arr tx log builder r.
Lemma Ye9r {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh r:YSl s bs pl rows n bo arr tx log builder r ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) ->List.In r fresh.
Proof.
intros(_&h&os&fs&B&Y&Group&In)Bl Tx Gr.
destruct(YqU s h hp bs tx _ _ os fs old fresh _ _ B Y Group Bl Tx Gr)as(<- & <-).
exact In.
Qed.
Lemma Ye9s {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh r:List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) ->List.In r(old++fresh) ->Yl s tx 16=Word(Yq r) ->YSl s bs pl rows n bo arr tx log builder r.
Proof.
intros B T G InR Slot.
assert(Row:List.In(Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
destruct(Ybq s tx tx_rows fresh _ T Row)as(pre&q&post&Cut& ((_&SlotQ) &_)).
assert(InQ:List.In q fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(E:Yq r=Yq q).
{ change(Yl s tx 16=Word(Yq q))in SlotQ;congruence. }
pose proof(proj1(proj1 G r InR))as R.
pose proof(proj1(proj1 G q(in_or_app _ _ _(or_intror InQ))))as Q.
pose proof(Ya9 s hp hp r q(YaQ s hp r R) (YaQ s hp q Q)E)as ->.
split;[exact Slot|exists hp,old,fresh;exact(conj B(conj T(conj G InQ)))].
Qed.
Lemma Ye9t {F}(s t:state 64 F)tx:w2n tx+72<=dimword 64 ->YoL s t tx 72 ->Yl t tx 16=Yl s tx 16.
Proof.
intros Fit(_&Keep);unfold Yl;apply Keep.
unfold YC;rewrite Yo by lia;lia.
Qed.
Lemma Ye9u {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log builder old fresh:List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) ->List.Forall2(YaV t bs)(block_rows++[YaJ])old ->List.Forall2(YaV t tx)tx_rows fresh ->Yd6 t top(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) ->Yl t tx 16=Yl s tx 16 ->YL9 s t bs pl rows n bo arr tx log builder.
Proof.
intros B T G B' T' G' Word r Member.
pose proof(Ye9r s hp bs pl rows n bo arr tx log builder old fresh r Member B T G)as InR.
split;[rewrite Word;exact(proj1 Member)|exists top,old,fresh;exact(conj B'(conj T'(conj G' InR)))].
Qed.
Lemma Ye9v {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log builder old fresh:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->w2n hp<=w2n top ->w2n bs+80<=dimword 64 ->w2n tx+72<=dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->YoL s t bs 80 ->YoL s t tx 72 -> (forall r b len a,List.In r(old++fresh) ->YV r b len ->YC b len a ->memory t a=memory s a) ->List.Forall2(YaV t bs)(block_rows++[YaJ])old/\ List.Forall2(YaV t tx)tx_rows fresh/\Yd6 t top owns(old++fresh).
Proof.
intros owns Block Tx Group Larger BF TF Dom Byte Bs TxF Keep;split.
- apply(transfer_table_bindings s t bs _ _ 80 BF);[|exact Bs|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 TF);[|exact TxF|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+exact(Yyc s t hp top owns _ Group Larger Dom Byte Keep).
Qed.
Lemma Ye9w {F}(s:state 64 F)bs pl rows n bo arr tx log builder r:YSl s bs pl rows n bo arr tx log builder r ->Yau r=20.
Proof.
intros(Slot&hp&old&fresh&B&T&G&InR).
assert(Row:List.In(Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
destruct(Ybq s tx tx_rows fresh _ T Row)as(pre&q&post&Cut& ((_&SlotQ) &Width&_)).
assert(InQ:List.In q fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(E:Yq r=Yq q).
{ change(Yl s tx 16=Word(Yq q))in SlotQ;congruence. }
pose proof(proj1(proj1 G r(in_or_app _ _ _(or_intror InR))))as R.
pose proof(proj1(proj1 G q(in_or_app _ _ _(or_intror InQ))))as Q.
now rewrite(Ya9 s hp hp r q(YaQ s hp r R) (YaQ s hp q Q)E).
Qed.
Lemma Ye9x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Yj t=Yj s ->YL9 s t bs pl rows n bo arr tx log builder.
Proof.
intros Frame r R;change(YSl(Yj t)bs pl rows n bo arr tx log builder r).
now rewrite Frame.
Qed.
End QUf.
Module Ql5.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf Qag QbY Qab Qbh Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG Qcq QauI QkK Qel QdB Qiy QtZ QBR QEG Qag QD2 QqE QUf.
Definition YuV segments records zones r:=forall b len,YV r b len ->YxO segments b len/\Ye9p records zones b len.
Definition Yw6(segments:word 64->N->Prop)(hp stop:word 64):=if decide(w2n hp+24<=w2n stop)then Yqj segments hp stop else segments.
Theorem Ye9y {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret(external:word 64->N->Prop):let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in YcW s hp directory segments records zones ->Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s h owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav external item) -> (forall old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->YuV segments records zones item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top,let more:=Yw6 segments hp top in w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\YcW t top directory more records zones/\ exists os fs,List.Forall2(YaV t bs)(block_rows++[YaJ])os/\List.Forall2(YaV t tx)tx_rows fs/\Yd6 t top owns(os++fs) /\ (forall xs ys,List.Forall2(YaV s bs)(block_rows++[YaJ])xs ->List.Forall2(YaV s tx)tx_rows ys ->Yd6 s hp owns(xs++ys) -> (forall q,List.In q(os++fs) ->exists r,List.In r(xs++ys) /\Yq q=Yq r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))) /\ (forall r,List.In r(xs++ys) ->Yq r<>tab ->List.In r(os++fs))) /\ Yl t tx 16=Yl s tx 16/\ (forall r,List.In r(os++fs) ->Yav external r) /\ (forall b len a,external b len ->YC b len a ->memory t a=memory s a) /\ (forall b len a,YeK s hp directory segments records zones b len ->YC b len a ->memory t a=memory s a).
Proof.
intros owns Dir G Member Slot M T K V Fit Query BoundsExternal ApartExternal Sep Run;pose proof Dir as(H&Name&Floor&Bounds&I&Cat).
set(extra:=fun b len=>YeK s hp directory segments records zones b len \/external b len).
assert(Size:forall h,Yn s h ->forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P b len[Piece|Ext];unfold Yn in H,P;rewrite H in P;injection P as<-.
- exact(Yn1 s hp directory segments records zones Dir b len Piece).
- exact(BoundsExternal b len Ext). }
assert(Apart:forall h old fresh,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav extra item).
{ intros h old fresh P B Y Group item In b len c k[Piece|Ext]Seg.
2:{ exact(ApartExternal h old fresh P B Y Group item In b len c k Ext Seg). }
unfold Yn in P;rewrite H in P;injection P as<-.
destruct(Sep old fresh B Y Group item In c k Seg)as(Cov&Ra&Za).
exact(YCS s hp directory segments records zones c k Cat Cov Ra Za b len Piece). }
assert(ExtendedQuery:forall h xs ys,List.Forall2(YaV s bs)(block_rows++[YaJ])xs ->List.Forall2(YaV s tx)tx_rows ys ->Yd6 s h owns(xs++ys) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/exists q,List.In q(xs++ys) /\Yq q<>tab/\YV q b len) /\YC b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b&len&R&W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(QauI.Ye9l s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra G Member Slot M T K V Fit ExtendedQuery Size Apart Run)as(top&os&fs&P&Align&Hi&Bl&Tx&Group&Grow&Keep&Origin).
pose proof(Grow hp H)as Grows.
set(more:=Yw6 segments hp top).
assert(Shape:more=segments \/(more=Yqj segments hp top/\w2n hp+24<=w2n top))by(unfold more,Yw6;destruct(decide _);auto).
exists top;fold more;split;[exact Grows|split].
- split;[intros b len S;destruct Shape as[->|(-> &_)];[exact S|left;exact S]|split;[auto|intros b len R;left;exact R]].
- split.
2:{ exists os,fs;split;[exact Bl|split;[exact Tx|split]].
- split;[|exact(proj2 Group)];intros item In;destruct(proj1 Group item In)as(Rdy&Away);split;[exact Rdy|intros b len c k O Seg;exact(Away b len c k(or_introl O)Seg)].
- split;[intros xs ys B Y Gr;exact(Origin hp xs ys H B Y Gr)|].
pose proof G as(h&_&_&Ptr&_&_&_&TxFit&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split.
+apply(Ye9t s t tx ltac:(pose proof(w2n_lt hp);lia)).
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a Cell;apply(Keep tx 72 a);[left;right;auto|exact Cell].
+split.
*intros q In b len c k Ext Seg;exact(proj2(proj1 Group q In)b len c k(or_intror(or_intror Ext))Seg).
*split.
-- intros b len a Ext W;exact(Keep b len a(or_intror(or_intror Ext))W).
-- intros b len a D W;exact(Keep b len a(or_intror(or_introl D))W). }
refine(Yp7 s t hp top directory segments more records zones Dir M(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))P Grows Shape _ _).
+exact(Yap _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run).
+intros b len Seg a C;exact(Keep b len a(or_intror(or_introl Seg))C).
Qed.
End Ql5.
Module Qf5.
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
Import QaX.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qay Qbh Qau Qfw Qa0 Qa8 Qat.
Import alignment.
Import QcP QbG QbC.
Import alignment.
Import Qbb QhV Ql5 QUf.
Definition Ymr {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones:=exists old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old/\ List.Forall2(YaV s tx)tx_rows fresh/\Yd6 s hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) /\ forall item,List.In item(old++fresh) ->YuV segments records zones item.
Theorem Ye9z {F}(s t:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones:let buf:=YD bs in Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->Ymr t hp bs pl rows n bo arr tx log builder segments records zones/\YL9 s t bs pl rows n bo arr tx log builder.
Proof.
intros buf(old&fresh&Block&Tx&Gr&Sep)Lo End High Dom Byte W.
assert(Bs:YoL s t bs 80)by(split;[exact Dom|intros a[L E];apply W;left;lia]).
assert(TxFrame:YoL s t tx 72)by(split;[exact Dom|intros a[L E];apply W;right;lia]).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Keep:forall r b len a,List.In r(old++fresh) ->YV r b len ->YC b len a ->memory t a=memory s a).
{ intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away buf 64 b len(active_key_region bs pl rows n bo arr tx log builder)Sg).
unfold YU in Away;apply W;lia. }
destruct(Ye9v s t hp hp bs pl rows n bo arr tx log builder old fresh Block Tx Gr(N.le_refl _)ltac:(lia)Fit Dom Byte Bs TxFrame Keep)as(B&T&Group).
split;[exists old,fresh;exact(conj B(conj T(conj Group Sep)))|].
exact(Ye9u s t hp hp bs pl rows n bo arr tx log builder old fresh Block Tx Gr B T Group(Ye9t s t tx Fit TxFrame)).
Qed.
Theorem YeA0 {F}(s t:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones:let buf:=YD bs in Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->Ymr t hp bs pl rows n bo arr tx log builder segments records zones.
Proof.
intros buf Snap Lo End Fit Dom Byte W.
exact(proj1(Ye9z s t hp bs pl rows n bo arr tx log builder segments records zones Snap Lo End Fit Dom Byte W)).
Qed.
End Qf5.
Module QeN.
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
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8 Qcw Qat.
Import alignment.
Import alignment.
Import Qbb Qf5 Qiy QqE QtZ Qcw QLi QdB QaP.
Definition YcL segments records zones b len:=YxO segments b len/\Ye9p records zones b len.
Lemma YZs hp segments records zones more rs zs b len:YcL segments records zones b len ->w2n b+len<=w2n hp ->Yp1 hp segments records zones more rs zs ->YcL more rs zs b len.
Proof.
intros((p&n&P&L&U) &RecordApart&ListApart)End(Ext&Records&Regions);split;[exists p,n;auto|split].
- intros ad A;destruct(Records ad A);[apply RecordApart;assumption|right;lia].
- intros ad k q cap A Q;destruct(Regions q cap ltac:(exists ad,k;auto))as[(peer&j&Old&S)|Low];[exact(ListApart peer j q cap Old S)|right;lia].
Qed.
Lemma YeA1 {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones key width:Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->Yxm s bs pl rows n bo arr tx log builder key width ->forall a,YcM key width a ->exists b len,segments b len/\YC b len a.
Proof.
intros(old&fresh&B&Y&Group&Sep)Words a Query.
destruct(Words hp old fresh B Y Group a Query)as(r&b&len&R&Seg&Cell).
assert(In:List.In r(old++fresh))by(apply in_or_app;right;exact R).
destruct(Sep r In b len Seg)as((p&cap&P&L&U) &_).
exists p,cap;split;[exact P|unfold YC in*;lia].
Qed.
Lemma YeA2 segments records zones b len a:YcL segments records zones b len ->YC b len a -> (exists p n,segments p n/\YC p n a) /\ (forall p n,YMr records zones p n ->Qvd.outside_bytes a p n).
Proof.
intros((p&n&P&L&U) &_&Z)Cell;split.
- exists p,n;split;[exact P|unfold YC in*;lia].
- intros q cap(ad&k&A&Own);destruct(Z ad k q cap A Own);unfold YC in Cell;unfold Qvd.outside_bytes;[right|left];lia.
Qed.
End QeN.
Module QoN.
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
Import QDs Qau Qa8 Qat QbG Qa0 Qbh Qdi QaT Qbl QJ Qab QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QnE Qd6 QaDv.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q6B Qab QcA Q4K QdB Qeu Ql5 QeN QdN Qb2 Qay Qan.
Import Parameters.
Definition Y5d {F}(s:state 64 F)hp bs segments records zones:= (forall items,List.Forall2(YaV s bs)(block_rows++[YaJ])items -> (forall r,List.In r items ->YaD s hp r) ->forall r,List.In r items ->YuV segments records zones r) /\ (forall r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) ->YaD s hp r ->YuV segments records zones r).
Lemma Yt3 {F}(s:state 64 F)hp r:YaD s hp r ->forall b len,YV r b len ->w2n(Yq r)<=w2n b.
Proof.
intros(_&_&_&_&_&_&_&_&Shape)b len Segment.
assert(L:exists pos,YdQ s(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r)) (array_order(table_arrays_at r))pos(Yau r)(table_stride r)(Yc5(table_arrays_at r))).
{ destruct Shape as[(Lay&_)|(p&n& ((Lay&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
destruct Segment as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem YeA3 {F}(s:state 64 F)bs pl rows n bo arr:sourceBase<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n arr ->YGT s bs pl rows n bo arr ->exists hp directory last buf,let parts:=Y7J directory last hp in YcW s hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\ Yw3 directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\ w2n arr+128<=w2n hp/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ Y5d s hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\ YcL parts(fun _=>False)(fun _ _ _ _=>False)bs 80/\ YcL parts(fun _=>False)(fun _ _ _ _=>False)buf 64/\ YcL parts(fun _=>False)(fun _ _ _ _=>False)(YD bs)52/\ forall cell,w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->YcL parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros Low Before KeyEnd(hp&log&directory&buf&items&H&Journal&Buf&Built&Place&Fit&Rows&Group&Unique&Bounds).
destruct(Ye8B s directory buf hp Built ltac:(lia))as(last&Name&Index&Gap&After&Empty).
set(parts:=Y7J directory last hp).
assert(Located:88<=w2n directory/\w2n arr+128<=w2n hp)by(unfold sourceBase in Low;lia).
assert(Protected:forall b len,parts b len ->YcL parts(fun _=>False)(fun _ _ _ _=>False)b len).
{ intros b len Seg;split;[exists b,len;split;[exact Seg|lia]|split;intros;contradiction]. }
exists hp,directory,last,buf;fold parts.
split.
- split;[exact H|split;[exact Name|split;[exact(proj1 Located)|split]]].
+intros b len(L&S&E&_);auto.
+split;[left;exact Empty|constructor;intros;contradiction].
- split;[split;[exact Place|split;intros;contradiction]|].
split;[exact(proj2 Located)|split;[exact Buf|split]].
+split.
*intros old B R;destruct(Yvu s hp hp bs _ items old Rows B(fun r In=>proj1(proj1 Group r In))R).
intros r Member b len Segment;apply Protected.
pose proof(proj1 Group r Member)as(Ready&Apart).
pose proof(YhM _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front&Width&End).
assert(S:YbC bs pl rows n log bo arr directory hp directory(w2n hp-w2n directory)).
{ unfold YbC;right;right;right;right;left;split;reflexivity. }
pose proof(Apart directory(w2n hp-w2n directory)b len S Segment)as A.
unfold parts,Y7J,YU in*;destruct A;repeat split;try lia.
*intros r Global Ready b len Segment;apply Protected.
assert(Addr:Yq r=last).
{ change(FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord(Yq r)))in Global.
rewrite Index in Global;injection Global;auto. }
pose proof(Yt3 s hp r Ready b len Segment)as Earlier.
pose proof(YhM _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front&Width&End).
rewrite Addr in Earlier.
exact(conj Front(conj Width(conj End(or_intror Earlier)))).
+split.
*apply Protected;unfold parts,Y7J,sourceBase in*;repeat split;lia.
*split.
-- apply Protected;unfold parts,Y7J;repeat split;lia.
-- split.
++apply Protected;unfold parts,Y7J;unfold sourceBase in Low;repeat split;lia.
++intros cell Floor Earlier;split;[|split;intros;contradiction].
exists(n2w 88:word 64),(w2n bs+80-88);change(w2n(n2w 88:word 64))with 88.
change(w2n YG)with 2701132496 in Floor.
unfold parts,Y7J,sourceBase in*;change(w2n(n2w 88:word 64))with 88;repeat split;lia.
Qed.
End QoN.
Module Qq7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhY QoN Qpv QdB Qbh QcA Qcy Qb2 Qaa Qau QbO QdQ QmV Qa8 QaP Qab QeS Qae Qbl QaT Qat QZ.
Open Scope N_scope.
Definition YZn {F}(s t:state 64 F)(hp bs:word64):=forall a,88<=w2n a ->w2n a+8<=w2n hp ->w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->memory t a=memory s a.
Local Lemma YeA4 {F}(s t:state 64 F)hp top bs r:YaD s hp r ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YZn s t hp bs ->Yav(fun b len=>b=bs/\len=80)r ->YaD t top r.
Proof.
intros R Grow Dom Byte Keep Apart.
pose proof R as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yf8 s t hp top _ _ _(table_lanes r)_ Content Grow Width eq_refl Dom Byte _).
intros b n a S(Lo&Hi).
pose proof(Ydo s hp r b n R S)as(Lower&End).
pose proof(Apart bs 80 b n(conj eq_refl eq_refl)S)as Away.
unfold YU in Away;unfold sourceBase in Base;apply Keep;lia.
Qed.
Section BlockTables.
Context {F:Type}.
Variables(s t:state 64 F)(hp top bs:word64).
Hypothesis Grow:w2n hp<=w2n top.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byte:be t=be s.
Hypothesis Keep:YZn s t hp bs.
Hypothesis Header:88<=w2n bs/\w2n bs+80<=w2n hp.
Hypothesis BuilderIndex:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false).
Local Lemma YeA5 items:List.Forall2(YaV s bs)(block_rows++[YaJ])items ->List.Forall2(YaV t bs)(block_rows++[YaJ])items.
Proof.
intros Rows.
set(plan:=block_rows++[YaJ])in*.
assert(Slots:forall row,List.In row plan ->record_offset row<=48 \/record_offset row=72).
{ unfold plan;intros row H;cbn[block_rows YaJ List.app List.In]in H.
repeat destruct H as[<-|H];try(left;reflexivity);try(left;vm_compute;discriminate);try(right;reflexivity);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs((D&Slot) &Width&Stride)Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)].
split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Slot| | |]].
all:specialize(Slots spec(or_introl eq_refl));rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply IH;intros q In;apply Slots;now right.
Qed.
Local Lemma YeA6 r items:Yav(YOe bs hp items)r ->Yav(fun b len=>b=bs/\len=80)r.
Proof.
intros A b len c k(-> & ->)S.
pose proof(A(n2w 88)(w2n bs+80-88)c k(or_introl(conj eq_refl eq_refl))S)as H.
unfold YU in H|-*;change(w2n(n2w 88:word 64))with 88 in H.
pose proof(proj1 Header)as Low;destruct H;[left|right];lia.
Qed.
Theorem YeA7 pl rows n bo arr:Yn s hp ->Yn t top ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->YIA s bs pl rows n bo arr ->YIA t bs pl rows n bo arr.
Proof.
intros H P J K(h&log&buf&items&r&Old&Journal&Buffer&Align&Arr&Fit&Rows&Group&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch).
unfold Yn in H,Old;rewrite H in Old;injection Old as<-.
assert(B:List.Forall2(YaV t bs)(block_rows++[YaJ])items).
{ exact(YeA5 items Rows). }
assert(G:Yd6 t top(YEo bs pl rows n log bo arr buf)items).
{ apply(Yyc s t hp top _ items Group Grow Dom Byte).
intros q b len a In S(Lo&Hi).
pose proof(Ydo s hp q b len(proj1(proj1 Group q In))S)as(Lower&End).
pose proof(proj1(proj1(proj1 Group q In)))as Min.
assert(Seg:YEo bs pl rows n log bo arr buf bs 80)by(left;auto).
pose proof(proj2(proj1 Group q In)bs 80 b len Seg S)as A.
unfold YU in A;unfold sourceBase in Min;apply Keep;lia. }
exists top,log,buf,items,r;split;[exact P|split;[now rewrite J|split;[now rewrite K|]]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact B|split;[exact G|split;[exact ND|split]]]]]].
- intros b len Seen;specialize(Bounds b len Seen);lia.
- split;[now rewrite BuilderIndex|].
split;[exact Width|split;[exact Order|split;[exact(YeA4 s t hp top bs r Ready Grow Dom Byte Keep(YeA6 r _ Apart))|split;[|exact Scratch]]]].
intros b len c k[Prefix|[(-> & ->)|Peer]]Segment.
+exact(Apart b len c k(or_introl Prefix)Segment).
+right;pose proof(Ydo s hp r c k Ready Segment)as(_&End);lia.
+exact(Apart b len c k(or_intror(or_intror Peer))Segment).
Qed.
Theorem YeA8 pl rows n bo arr segments records zones:Yn s hp ->YIA s bs pl rows n bo arr ->Y5d s hp bs segments records zones ->Y5d t top bs segments records zones.
Proof.
intros H(h&log&buf&rows0&r&Old&Journal&Buffer&Align&Arr&Fit&Rows&Group&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch) (Peers&IndexView).
unfold Yn in H,Old;rewrite H in Old;injection Old as<-.
assert(B:List.Forall2(YaV t bs)(block_rows++[YaJ])rows0)by(exact(YeA5 rows0 Rows)).
assert(R:forall q,List.In q rows0 ->YaD s hp q)by(intros q In;exact(proj1(proj1 Group q In))).
assert(ReadyTop:forall q,List.In q rows0 ->YaD t top q).
{ intros q In;apply(YeA4 s t hp top bs q(R q In)Grow Dom Byte Keep).
intros b len d size(-> & ->)S;apply(proj2(proj1 Group q In)bs 80 d size);[left;auto|exact S]. }
split.
- intros other B' R' q In.
assert(Same:other=rows0).
{ exact(Yvu t top top bs _ other rows0 B' B R' ReadyTop). }
subst other;exact(Peers rows0 Rows R q In).
- intros q Name Q.
assert(Same:q=r).
{ apply(Ya9 t top top q r(YaQ t top q Q) (YaQ t top r(YeA4 s t hp top bs r Ready Grow Dom Byte Keep(YeA6 r _ Apart)))).
rewrite BuilderIndex,Index in Name;injection Name as Address;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End BlockTables.
Lemma YeA9 {F}(s t:state 64 F)hp top bs:w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->88<=w2n bs/\w2n bs+80<=w2n hp ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->forall pl rows n bo arr,Yn s hp ->Yn t top ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->YIA s bs pl rows n bo arr ->YIA t bs pl rows n bo arr.
Proof.
intros Grow D B Keep;apply(YeA7 s t hp top bs Grow D B).
intros a L U _;exact(Keep a L U).
Qed.
Lemma YeAA {F}(s t:state 64 F)hp top bs:w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->88<=w2n bs/\w2n bs+80<=w2n hp ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->forall pl rows n bo arr segments records zones,Yn s hp ->YIA s bs pl rows n bo arr ->Y5d s hp bs segments records zones ->Y5d t top bs segments records zones.
Proof.
intros Grow D B Keep;apply(YeA8 s t hp top bs Grow D B).
intros a L U _;exact(Keep a L U).
Qed.
End Qq7.
Module QEc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qac QbY QaYj Qmz QaZ Qab Qak Qdm QTF QaA QaR Qaz Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section TransactionTrace.
Context {F:Type}.
Variable invariant:state 64 F->Prop.
Hypothesis frame_closed:forall s t,Yj t=Yj s ->invariant s ->invariant t.
Variable start:state 64 F.
Variable lower:N.
Hypothesis decoder_returns:forall s t ret,reached QG.entry_call start Ym9 s ->evaluate(Ym9,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->invariant s ->invariant t.
Hypothesis transaction_returns:forall s t ret,reached QG.entry_call start Yaf s ->evaluate(Yaf,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->invariant s ->invariant t.
Lemma YeAB(s t:state 64 F)k e:evaluate(Assign Local k e,s)=(None,t) ->Yj t=Yj s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e);[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate].
intros[= <-];reflexivity.
Qed.
Lemma YeAC(s t:state 64 F):mapped start ->reached QG.entry_call start Yai9 s ->evaluate(Yai9,s)=(None,t) ->lower<=clock t ->invariant s ->invariant t.
Proof.
intros M At Run Cut Table;destruct(Ya2 _ _ _ _ Run)as(u&First&Rest).
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya2 _ _ _ _ Rest)as(v&Call&More).
destruct(Ya2 _ _ _ _ More)as(w&Sk&Advance);rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(Visit:reached QG.entry_call start YLs s)by(eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]).
assert(NZ:clock s<>0)by(exact(Ykz _ _ _ _ Call)).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yaf,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M At))Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(R:reached QG.entry_call start Yaf en)by(eapply reached_child;[exact Visit|apply called_run with(rt:=rt);exists vs;auto]).
pose proof(evaluate_clock _ _ _ _ Advance)as C;change(clock t<=clock z)in C.
pose proof(transaction_returns _ _ _ R Body ltac:(lia) (frame_closed s en eq_refl Table))as Z.
apply(frame_closed _ _(YeAB _ _ _ _ Advance)).
refine(frame_closed z _ _ Z);reflexivity.
Qed.
Lemma YeAD(s t:state 64 F):mapped start ->reached QG.entry_call start YdI s ->evaluate(YdI,s)=(None,t) ->lower<=clock t ->invariant s ->invariant t.
Proof.
intros M At Run Cut Tab;pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold YdI in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym9,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Ym9,en))as[[r|]z]eqn:Decode;[destruct r|];try discriminate Run.
destruct(_&&_)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(Yai9,?st)]=>set(cont:=st)in*end.
destruct(evaluate(Yai9,cont))as[o last]eqn:Tail;injection Run as -> <-.
assert(Entry:QJ.entry_call s(strlit "decode_transaction")decode_args Ym9 ls rt)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]).
assert(D:reached QG.entry_call start Ym9 en)by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Entry]).
apply Bool.andb_true_iff in Shapes as[Sh Rt];apply bool_decide_spec in Sh,Rt.
assert(C:reached QG.entry_call start Yai9 cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
change(lower<=clock last)in Cut.
pose proof(evaluate_clock _ _ _ _ Tail)as C1;change(clock last<=clock z)in C1.
pose proof(evaluate_clock _ _ _ _ Decode)as C2.
pose proof(decoder_returns en z _ D Decode ltac:(lia) (frame_closed s en eq_refl Tab))as Tz.
pose proof(YeAC cont last M C Tail Cut(frame_closed z cont eq_refl Tz))as Tl.
refine(frame_closed last _ _ Tl);reflexivity.
Qed.
Lemma YeAE(s t:state 64 F)ds js:mapped start ->block_transactions s t ds js ->reached QG.entry_call start Yet s ->lower<=clock t ->invariant s ->invariant t.
Proof.
intros M Trace;induction Trace;intros At Cut Head;[exact Head|].
match goal with G:Yan _ _=true,R:evaluate(YdI,dec_clock s)=(None,u),T:block_transactions u t _ _|- _=>destruct(Ybqz _ _ _ _ At G R)as(Iter&Next);pose proof(Ycvo _ _ _ _ T)as C;apply IHTrace;[exact Next|exact Cut|];exact(YeAD(dec_clock s)u M Iter R ltac:(lia) (frame_closed s(dec_clock s)eq_refl Head))end.
Qed.
Theorem YeAF(s t:state 64 F):mapped start ->reached QG.entry_call start Yet s ->evaluate(Yet,s)=(None,t) ->lower<=clock t ->invariant s ->invariant t.
Proof.
intros M At Run Cut Head;destruct(YaC YE Yet s)as(k&K).
destruct(proj2(YaiG _ _ _ _(proj1(path_mapped _ _ _ _ M At))Run K)eq_refl)as(ds&js&Trace&_).
exact(YeAE s t ds js M Trace At Cut Head).
Qed.
End TransactionTrace.
End QEc.
Module Qcc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qb2 QkK Qel Qeu QoN Qq7 QhY QcJ QOC QDx Qmz QJ Qae Qaa Qai Qab QeS QQ QG QT Qac Qci Qad Qar Qd2 Qag Qby Qs8 QO3.
Open Scope N_scope.
Definition YeAG:=Eval vm_compute in call_closure 5000[] [strlit "decode_transaction"].
Definition YeAH f:=existsb(fun k=>bool_decide(k=f))YeAG.
Definition Yhh:=[strlit "bs";strlit "bo";sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf";strlit "bal_accounts";Yag false].
Example checked_decoder_catalog_globals:forallb(fun k=>forallb(Qag.entry_ok k YeAH)(functions guestAst) &&keeps_key k YeAH Ym9)Yhh=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeAI {F}(start s t:state 64 F)lower v hp:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Ym9 s ->Yn s hp ->88<=w2n hp ->evaluate(Ym9,s)=(Some(panSem.Return v),t) ->exists top,Yn t top/\w2n hp<=w2n top/\w2n top<=w2n Yy/\older_words s t hp/\ (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B U P Cut At H Low Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ refine(Yli Ycpe start s Ym9 lower decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(base&fp&sp& (Heap&Fp&Sp) &Order).
unfold Yn in H,Heap;rewrite H in Heap;injection Heap as<-.
assert(Ptr:YaI s hp fp sp)by(exact(conj H(conj Fp Sp))).
assert(Word:forall a,w2n a+8<=w2n hp ->exists top,YaI t top fp sp/\YbA top fp sp/\w2n hp+400<=w2n top/\memory t a=memory s a)by(intros a Fit;exact(YcqC s t hp fp sp v a Ms Ptr Order Fit Run)).
assert(Spare:w2n(n2w 0:word 64)+8<=w2n hp)by(change(w2n(n2w 0:word 64))with 0;lia).
destruct(Word(n2w 0)Spare)as(top&Post&Ord&Grow&_).
assert(Top:w2n top<=w2n Yy).
{ change(w2n top<=scratchStart);exact(proj1(proj2 Ord)). }
exists top;split;[exact(proj1 Post)|split;[lia|split;[exact Top|split]]].
- intros a _ Fit;destruct(Word a Fit)as(other&_&_&_&W);exact W.
- intros k In;pose proof checked_decoder_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys k In);apply Bool.andb_true_iff in Keys as(C&K).
exact(Yap _ _ C(Ym9,s)(proj1 Ms)K _ _ Run).
Qed.
Import QeN Qay Qat QZ.
Definition YeAJ {F}(s:state 64 F)pl rows n bs:=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\88<=w2n pl/\w2n pl+64<=w2n bs/\ sourceBase<=w2n rows/\w2n rows+44*w2n n<=w2n bs/\Yl s pl 48=Word rows/\Yl s pl 56=Word n.
Definition YbT {F}(s:state 64 F)bo arr pl rows n bs cell:=YeAJ s pl rows n bs/\(exists idx,YFw s bo arr idx) /\YIA s bs pl rows n bo arr/\ exists hp directory parts records zones keybuf floor,YcW s hp directory parts records zones/\ Y5d s hp bs parts records zones/\ Yw3 directory records zones floor/\w2n arr+128<=floor<=w2n hp/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\ w2n(YD bs)+64<=w2n arr+128/\ YcL parts records zones bs 80/\ YcL parts records zones cell 8/\ YcL parts records zones keybuf 64/\ YcL parts records zones(YD bs)52.
Theorem YeAK {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->YZn s t hp bs -> (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
Proof.
intros M H P Span Dom Byte Keep Keys((Bs&PlLow&PlEnd&RLo&REnd&Rows&N) & (idx&Journal) &Index&h&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
unfold Yn in H,P.
pose proof(proj1 Dir)as H';unfold Yn in H';rewrite H in H';injection H' as<-.
destruct(proj1 Block)as(b&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_&_&Top).
assert(Header:88<=w2n bs/\w2n bs+80<=w2n hp)by(lia).
assert(WordField:forall base off,88<=w2n base ->w2n base+off+8<=w2n hp ->w2n base+off<w2n bs+56 \/w2n bs+72<=w2n base+off ->Yl t base off=Yl s base off).
{ intros base off Low End Safe;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(KeyIndex:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;unfold Yhh;cbn[List.In];tauto).
assert(KeyLog:FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))by(apply Keys;unfold Yhh;cbn[List.In];tauto).
assert(KeyBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf"))by(apply Keys;unfold Yhh;cbn[List.In];tauto).
assert(KeyBs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;unfold Yhh;cbn[List.In];tauto).
split.
- split;[now rewrite KeyBs|split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]]].
split;rewrite WordField by lia;assumption.
- split;[|split].
+destruct Journal as(h0&key&log&bs0&tab&H0&Sk&J&Cap&Low&Before&End&Gap&Out&Read).
unfold Yn in H0;rewrite H in H0;injection H0 as<-.
exists idx,top,key,log,bs0,tab;split;[exact P|].
split;[rewrite Keys by(unfold Yhh;cbn[List.In];tauto);exact Sk|].
split;[now rewrite KeyLog|split;[rewrite Keys by(unfold Yhh;cbn[List.In];tauto);exact Cap|]].
split;[exact Low|split;[exact Before|split;[exact End|split;[exact Gap|split]]]].
*assert(OutRegion:journal_output_regions key log bo arr bo 72)by(left;right;left;auto).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Read)))))bo 72 OutRegion)as OutApart.
pose proof(proj1 Read)as BRead;rewrite Bs in BRead;injection BRead as Eq;subst bs0.
unfold YU in OutApart.
destruct Out as(Bo&Width& (q&HQ&Alloc) &Fields);rewrite H in HQ;injection HQ as<-.
assert(BoLow:88<=w2n bo)by(lia).
split;[rewrite Keys by(unfold Yhh;cbn[List.In];tauto);exact Bo|split;[exact Width|split]].
-- exists top;split;[exact P|lia].
-- intros off val In;destruct(Fields off val In)as(Fit&Mem&Value).
assert(Offset:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Fit|split;[now rewrite Dom|rewrite WordField by lia;exact Value]].
*apply(YcuM t hp top bs0 tab _);[|exact(proj1 Span)].
apply(Ycuc s t hp bs0 tab _ Read KeyBs Dom Byte).
pose proof Read as(B&_&FloorBs&_).
rewrite Bs in B;injection B as<-.
intros a Lower EndAddr;apply Keep;lia.
+exact(YeA7 s t hp top bs(proj1 Span)Dom Byte Keep Header KeyIndex pl rows n bo arr H P KeyLog KeyBuf Index).
+exists top,directory,parts,records,zones,keybuf,floor;split.
*refine(Yp7 s t hp top directory parts parts records zones Dir M Dom Byte P(proj1 Span)(or_introl eq_refl)_ _).
-- apply Keys;unfold Yhh;cbn[List.In];tauto.
-- intros base size Part a(Begin&End).
pose proof(Yn1 s hp directory parts records zones Dir base size Part)as(Low&_&Last).
pose proof(YCS s hp directory parts records zones bs 80(proj2(proj2(proj2(proj2(proj2 Dir))))) (proj1 Block)(proj1(proj2 Block))(proj2(proj2 Block))base size Part)as Apart.
unfold YU in Apart;apply Keep;lia.
*split.
-- exact(YeA8 s t hp top bs(proj1 Span)Dom Byte Keep Header KeyIndex pl rows n bo arr parts records zones H Index Views).
-- split;[exact Address|split;[lia|split;[now rewrite KeyBuf|auto]]].
Qed.
Lemma YeAL {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp -> (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
Proof.
intros M H P Span Dom Byte Keep.
apply(YeAK s t bo arr pl rows n bs cell hp top M H P Span Dom Byte).
intros a L U _;exact(Keep a L U).
Qed.
Theorem YeAM {F}(start s t:state 64 F)lower v bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Ym9 s ->evaluate(Ym9,s)=(Some(panSem.Return v),t) ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
Proof.
intros M B U P Cut At Run Catalog.
pose proof Catalog as(_&_&_&hp&directory&parts&records&zones&keybuf&floor&Dir&_&_&Range&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YeAI start s t lower v hp M B U P ltac:(lia)At(proj1 Dir)ltac:(lia)Run)as(top&Ptr&Grow&Limit&Words&Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
exact(YeAL s t bo arr pl rows n bs cell hp top Ms(proj1 Dir)Ptr(conj Grow Limit)D Byte Words Keys Catalog).
Qed.
Lemma Yyf {F}(s t:state 64 F)bo arr pl rows n bs cell:mapped s ->Yj t=Yj s ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
Proof.
intros M Frame Catalog.
pose proof Catalog as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h&key&log&owner&tab&H&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H';unfold Yn in H,H';rewrite H' in H,Alloc;injection Alloc as<-.
assert(Globals:globals t=globals s)by(exact(f_equal globals Frame)).
apply(YeAL s t bo arr pl rows n bs cell hp hp M H' ltac:(unfold Yn;now rewrite Globals) (conj(N.le_refl _)(proj2 Range)) (f_equal memaddrs Frame)(f_equal be Frame)).
- intros a _ _;exact(f_equal(fun x=>memory x a)Frame).
- intros k _;now rewrite Globals.
- exact Catalog.
Qed.
Import QEc QbY Qak.
Theorem YeAN {F}(start s t:state 64 F)lower bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall en last v,reached QG.entry_call start Yaf en ->evaluate(Yaf,en)=(Some(panSem.Return v),last) ->lower<=clock last ->YbT en bo arr pl rows n bs cell ->YbT last bo arr pl rows n bs cell) ->reached QG.entry_call start Yet s ->evaluate(Yet,s)=(None,t) ->lower<=clock t ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
Proof.
intros M B U P Tx At Run Cut Catalog.
set(inv:=fun u:state 64 F=>mapped u/\YbT u bo arr pl rows n bs cell).
assert(Frame:forall u v,Yj v=Yj u ->inv u ->inv v).
{ intros u v Eq(Mu&C);split.
- change(mapped(Yj v));now rewrite Eq.
- exact(Yyf u v bo arr pl rows n bs cell Mu Eq C). }
assert(Decode:forall u v ret,reached QG.entry_call start Ym9 u ->evaluate(Ym9,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu&C);split;[exact(YI _ _ _ _ Eval Mu)|].
exact(YeAM start u v lower ret bo arr pl rows n bs cell M B U P Time Site Eval C). }
assert(Body:forall u v ret,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu&C);split;[exact(YI _ _ _ _ Eval Mu)|exact(Tx u v ret Site Eval Time C)]. }
exact(proj2(YeAF inv Frame start lower Decode Body s t M At Run Cut(conj(path_mapped _ _ _ _ M At)Catalog))).
Qed.
Import QjO Qee QIT Qc4.
Example checked_fresh_catalog_globals:forallb(fun k=>forallb(Qag.entry_ok k Ye7z)(functions guestAst) &&keeps_key k Ye7z Qc4.fresh_tx_call)Yhh=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeAO {F}(start s t:state 64 F)lower bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qc4.fresh_tx_call s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
Proof.
intros M B U P Cut At Run Catalog.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Ytx start s t lower M B At U P ltac:(lia)Run)as(hp&H&Ts&_&Dom&Byte&Keep).
destruct(YPI start s t M B At Run)as(owner&top&_&_&Tx&Ptr&_&Range&_).
rewrite Ts in Tx;injection Tx as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(YeAL s t bo arr pl rows n bs cell hp top Ms H Ptr ltac:(lia)Dom Byte Keep);[|exact Catalog].
intros key In;pose proof checked_fresh_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys key In);apply Bool.andb_true_iff in Keys as(C&K).
exact(Yap _ _ C(Qc4.fresh_tx_call,s)(proj1 Ms)K _ _ Run).
Qed.
End Qcc.
Module QXT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat Qaa Qa0 Qdi QbC QaT Qbl Qcq QZ QQ QJ Qab QU QT QpS QVf.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QqS QOZ.
Theorem YeAP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr cell pins ret:mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->88<=w2n cell ->w2n cell+8<=w2n bs ->Y4h pins ->Ywf s tx pins ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxm s bs pl rows n bo arr tx log builder addr 20 ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ya3 t bs pl rows n bo arr tx log builder/\ forall a,YFD tx cell pins a ->memory t a=memory s a.
Proof.
intros M G Floor Before Offsets Pins Addr Fit Query Run.
pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YpV s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en bs(record_offset row)=Word(Yq item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Q:Yxm en bs pl rows n bo arr tx log builder addr 20)by(change(Yxm(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
destruct(Ye9i en fin bs pl rows n bo arr tx log builder row(Yq item)addr(n2w 1)rv Me Ge Member Se T K V Fit Q Body)as(New&Words&Counts).
split;[change(Ya3(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
intros a Own;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;change(memory fin a=memory en a).
destruct Own as[->|[->|(off&tab&I& [->| ->])]].
- apply(Words(n2w 88)(w2n bs+80-88));[left;right;right;right;right;right;auto|].
unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
- apply(Words tx 72);[right;auto|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- pose proof(Ye4X off(Offsets off tab I))as FitOff.
apply(Words tx 72);[right;auto|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- apply(Counts off tab);[exact(Offsets off tab I)|].
change(Yl(Yj en)tx off=Word tab);rewrite Entry;exact(proj2(proj1(Pins off tab I))).
Qed.
End QXT.
Module QauJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qd2 Qeg.
Open Scope N_scope.
Local Abbreviation index_body:= (Yh guestFn_idx_start_account).
Local Abbreviation account_body:= (Yh guestFn_get_pre_tx_account).
Local Abbreviation mark_body:= (Yh guestFn_record_pre_state_read).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Abbreviation witness:= (Yh guestFn_ws_get_account_optional).
Definition YeAQ:=Eval vm_compute in(call_closure 5000[] [strlit "idx_start_account"]).
Definition YeAR(f:funname) :=existsb(fun g=>bool_decide(g=f))YeAQ.
Section Index.
Context {F:Type}(start:state 64 F)(a:word 64).
Hypothesis Code:code start=Yi.
Definition YeAS(p:prog 64):=forall u v rv,reached index_body start p u ->evaluate(p,u)=(Some(panSem.Return rv),v) ->memory v a=memory u a.
Hypothesis SetterKeeps:YeAS setter.
Hypothesis Read:YeAS witness.
End Index.
End QauJ.
Module QX2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QJ Qe8 Qav Qc7 QcX QcY Qag QauJ.
Open Scope N_scope.
Local Abbreviation index_body:= (Yh guestFn_idx_start_account).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition witness_binding(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.
Example index_witness_checked:forallb(YaF witness_binding Qc7.writer_family)(functions guestAst)=true/\ witness_binding after_block_read=true/\YD7 index_body=true/\ forallb(Qag.entry_ok YaG YeAR)(functions guestAst)=true/\ keeps_key YaG YeAR index_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QX2.
Module QYi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl Qcq QQ QG QJ Qaf QY Qab Qac QU QT Qag QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT Qqu QVf QX2 Qj9 QcX Qhp QhG Qai Qan QcY Qah QaV.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Theorem YeAT input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib cell pins lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->FLOOKUP(globals entry)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->Y4h pins ->Ya3 s bs pl rows n bo arr tx log builder ->Ywf s tx pins ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxm s bs pl rows n bo arr tx log builder addr 20 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya3 t bs pl rows n bo arr tx log builder/\forall a,YFD tx cell pins a ->memory t a=memory s a.
Proof.
intros D start Root At Nib Nlo Floor Prior Off G Pin Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ Root)as Ce;pose proof(YJ _ _ Ce _ _ At)as Cs.
destruct(Yqm block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)].
- change(Ya3(Yj t)bs pl rows n bo arr tx log builder/\forall a,YFD tx cell pins a ->memory(Yj t)a=memory s a).
rewrite Fr;split;[exact G|reflexivity].
- assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(YeAP en fin bs pl rows n bo arr tx log builder addr cell pins val(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))ltac:(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G)Low Prior Off ltac:(change(Ywf(Yj en)tx pins);rewrite Eq;exact Pin)Arg Fit ltac:(change(Yxm(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query)Mark)as(New&Keep).
assert(Gb:Ya3 before bs pl rows n bo arr tx log builder)by(change(Ya3(Yj before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
assert(Pb:Ywf before tx pins).
{ change(Ywf(Yj before)tx pins);rewrite Back;change(Ywf fin tx pins).
apply(Ye4V en fin tx cell pins);[change(Ywf(Yj en)tx pins);rewrite Eq;exact Pin|exact(proj1(evaluate_invariants _ _ _ _ Mark))|exact Keep]. }
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_&_&_&Closed&Key).
assert(Nb:FLOOKUP(globals before)YaG=Some(ValWord nib))by(rewrite(proj2(Yai _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaP _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
pose proof(Yd6C input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv D Full Nb ltac:(lia)U P Gb ltac:(lia)Read Time)as Gl.
split;[change(Ya3(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Gl|].
pose proof Gb as(hp&xs&ys&H&Al&Max&BL&TL&_).
intros a Owned;destruct(Ye4Z before bs pl rows n bo arr tx log builder hp cell pins Gb H Low Prior ltac:(lia)Off(fun off tab I=>proj2(proj1(Pb off tab I)))a Owned)as(Old&Room).
pose proof(YkF before last a rv(YJ _ _(proj1 M)_ _ Full) (initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Full H Max Room Nb ltac:(lia)ltac:(lia)U P Read Time)Read)as W.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Eq.
change(memory last a=memory en a);rewrite W;change(memory(Yj before)a=memory en a);rewrite Back;exact(Keep a Owned).
Qed.
End QYi.
Module QX3.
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
Import QDs Qau Qa8 Qat QcP Qa0 Qbh Qdi QbC QaT Qbl Qcq QZ QJ Qab QU QT QpS QR1.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qcw QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qart QLi QnE Qd6 QaDv.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q6B QR1.
Definition YeAU {F}(at_item now:state 64 F)bs pl rows n bo arr tx log builder aw:=memaddrs at_item=memaddrs now/\Yl now tx 16=Word aw/\ forall hp old fresh r,List.Forall2(YaV now bs)(block_rows++[YaJ])old ->List.Forall2(YaV now tx)tx_rows fresh ->Yd6 now hp(YdF(Ye7j bs pl rows n log bo arr builder tx)tx)(old++fresh) ->List.In r fresh ->Yq r=aw ->forall b len a,YV r b len ->YC b len a ->memory at_item a=memory now a.
Theorem YeAV {F}(at_item finish now:state 64 F)bs pl rows n bo arr tx log builder aw ordinal addr value:Ye9f now bs pl rows n bo arr tx log builder ->YeAU at_item now bs pl rows n bo arr tx log builder aw ->Ya at_item(strlit "t")aw ->Ya at_item(strlit "ordinal")ordinal ->evaluate(item_body,at_item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->w2n addr+20<=dimword 64/\Ye9g now bs pl rows n bo arr tx log builder addr 20.
Proof.
intros G(Dom&Field&Frame)T I Run.
assert(From:forall hp old fresh,List.Forall2(YaV now bs)(block_rows++[YaJ])old ->List.Forall2(YaV now tx)tx_rows fresh ->Yd6 now hp(YdF(Ye7j bs pl rows n log bo arr builder tx)tx)(old++fresh) ->w2n addr+20<=dimword 64/\forall x,YcM addr 20 x ->exists r b len,List.In r fresh/\YV r b len/\YC b len x).
{ intros hp old fresh B Tx Gr;set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(right;left;reflexivity).
destruct(Ybq now tx _ fresh row Tx Member)as(xs&r&ys&Eq& (_&Ptr) &Size&_).
change(Yl now tx 16=Word(Yq r))in Ptr;rewrite Field in Ptr;injection Ptr as Id.
assert(R:List.In r fresh)by(rewrite Eq;apply in_elt).
assert(In:List.In r(old++fresh))by(apply in_or_app;auto).
pose proof(Ye4C now hp r(proj1(proj1 Gr r In))at_item Dom(Frame hp old fresh r B Tx Gr R(eq_sym Id)))as Classified.
destruct(YblI at_item finish(Yq r)ordinal _ _ ltac:(now rewrite<-Id)I Classified Run)as[Bad|(key&v&Match&Fit&Words)];[discriminate Bad|].
injection Match as A V;subst key;change(Yau r=20)in Size;rewrite Size in Fit,Words.
split;[exact Fit|intros x Q;destruct(Words x Q)as(b&len&Seg&Cell);exists r,b,len;auto]. }
split;[destruct G as(h&xs&ys&_&_&_&_&_&_&_&B&Tx&_&Gr&_);exact(proj1(From h xs ys B Tx Gr))|].
intros hp old fresh B Tx Gr;exact(proj2(From hp old fresh B Tx Gr)).
Qed.
Definition YeAW {F}(item now:state 64 F)bs pl rows n bo arr tx log builder:=YeAU item now bs pl rows n bo arr tx log builder.
Theorem YeAX {F}(at_item finish now:state 64 F)bs pl rows n bo arr tx log builder aw ordinal addr value:Ya3 now bs pl rows n bo arr tx log builder ->YeAW at_item now bs pl rows n bo arr tx log builder aw ->Ya at_item(strlit "t")aw ->Ya at_item(strlit "ordinal")ordinal ->evaluate(item_body,at_item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->w2n addr+20<=dimword 64/\Yxm now bs pl rows n bo arr tx log builder addr 20.
Proof. exact(YeAV at_item finish now bs pl rows n bo arr tx log builder aw ordinal addr value). Qed.
End QX3.
Module QyZ.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaf QJ QaP Qur Qcz QbV QaA Qao QY.
Import Qab Qeg.
Local Opaque evaluate Yi.
Local Abbreviation Yin:= (Yh guestFn_merge_tx_into_block).
Lemma YeAY {F} (s t:state 64 F)name body:FLOOKUP(code s)name=Some([],(body,One)) ->evaluate(Call(Some(None,None))name[],s) = (None,t) ->exists u v,reached(Call(Some(None,None))name[])s body(set_locals FEMPTY(dec_clock s)) /\ evaluate(body,set_locals FEMPTY(dec_clock s)) = (Some(panSem.Return v),u) /\ Yj t=Yj u/\clock t=clock u.
Proof.
intros Decl Run.
assert(Lookup:lookup_code(code s)name([] :list(panSem.v 64)) =Some(body,(FEMPTY,One))).
{ unfold lookup_code. rewrite Decl.
cbn[list.LENGTH list.ZIP List.map fst snd].
assert(Distinct:list.LIST_REL(fun(arg:varname*shape) (value:panSem.v 64) =>snd arg=shape_of value) [] [])by constructor.
now rewrite(proj2(bool_decide_spec _)Distinct). }
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&v&u&Args&Found&Body&_& ->).
change(Some[] =Some vs)in Args. injection Args as<-.
rewrite Lookup in Found. injection Found as<- <- <-.
assert(Clock:clock s<>0%N).
{ intro Zero. rewrite evaluate_eqn in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite Lookup,Zero in Run. discriminate. }
exists u,v. split; [|split; [exact Body|split;reflexivity]].
eapply reached_child; [apply reached_root|].
apply(called_run _ _ _ _ _ _ One). exists[]. auto.
Qed.
Theorem Y2w {F}(s t:state 64 F):code s=Yi ->evaluate(Yba,s)=(None,t) ->exists build next en z val,reached Yba s Ybs build/\ evaluate(Ybs,build)=(None,next) /\Yj build=Yj s/\ reached Yba s Yin en/\Yj en=Yj next/\ evaluate(Yin,en)=(Some(panSem.Return val),z) /\Yj t=Yj z/\clock t=clock z.
Proof.
intros C Run;destruct(YeAY s t(strlit "incorporate_tx_into_block")_ ltac:(rewrite C;exact incorporated_lookup)Run)as(fin&rv&Site&Body&End&Time).
rewrite incorporation_body_exact in Site,Body.
destruct(YdA _ _ _ _ _(Ynh Ybs eq_refl)Body)as(next&Build&Tail).
destruct(YdA _ _ _ _ _(Ynh Y8l eq_refl)Tail)as(last&Merge&Return).
rewrite(Yp4 _ _ _ Return)in End,Time.
change(Yj t=Yj last)in End;change(clock t=clock last)in Time.
assert(At:reached Yba s Y8l next).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Build]|apply seq_left_run]. }
destruct(YeAY next last(strlit "merge_tx_into_block")Yin ltac:(rewrite(YJ _ _ C _ _ At);exact merge_root_decl)Merge)as(z&val&In&Eval&Final&Cl).
exists(set_locals FEMPTY(dec_clock s)),next,(set_locals FEMPTY(dec_clock next)),z,val.
split;[eapply reached_child;[exact Site|apply seq_left_run]|split;[exact Build|split;[reflexivity|split;[exact(reached_trans _ _ _ _ _ _ At In)|split;[reflexivity|split;[exact Eval|split;congruence]]]]]].
Qed.
End QyZ.
Module QCN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj7 QN QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qar4 QEK Qarv QMw Qeg.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWU QaT Qa0 QEK Qfy QXC QaM Qkn Qcz Qab QyZ QZh QSB QdO.
Theorem YeAZ {F}(s t:state 64 F):code s=Yi ->evaluate(Ybs,s)=(None,t) ->exists b mid,reached Ybs s(While outer_guard Ycz)b/\ Yj b=Yj s/\evaluate(While outer_guard Ycz,b)=(None,mid) /\ reached Ybs s YbB mid/\ (Yqk mid ->Yj t=Yj mid) /\ exists last ret,evaluate(YbB,mid)=(Some(panSem.Return ret),last) /\ Yj t=Yj last/\clock t=clock last.
Proof.
intros C Run.
destruct(YeAY s t(strlit "update_builder_from_tx")YjD ltac:(rewrite C;exact builder_decl)Run)as(final&ret&At&Eval&Last&Clock).
rewrite builder_entry_shape in At,Eval;unfold YTN in At,Eval.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Eval)as(ix&u&_&A1&R1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 R1)as(aw&v&_&A2&R2& ->).
rewrite account_scan_shape in A2,R2;unfold Y9t in A2,R2.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 R2)as(cap&z&_&A3&R3& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A3 R3)as(i&last&_&A4&R4& ->).
lazymatch type of R4 with evaluate(_,?st)=_=>set(b:=st)in*end.
rewrite evaluate_eqn in R4;cbn[evaluate_body]in R4;rewrite fix_clock_evaluate in R4.
destruct(evaluate(While outer_guard Ycz,b))as[[r|]mid]eqn:Loop in R4.
{ pose proof(YfF(While outer_guard Ycz)eq_refl _ _ _ Loop)as Bad;injection R4 as -> <-;exact(False_rect _ Bad). }
assert(Here:reached Ybs s(While outer_guard Ycz)b)by(eapply reached_child;[exact A4|apply seq_left_run]).
exists b,mid;split;[exact Here|split;[reflexivity|split;[exact Loop|split;[eapply reached_child;[exact A4|apply seq_right_run;exact Loop]|]]]].
split.
- intros(tx&tab&Ts&Slot&Zero);rewrite Last;change(Yj last=Yj mid).
exact(Ye67 mid last tx tab ret Ts Slot Zero R4).
- exists last,ret;exact(conj R4(conj Last Clock)).
Qed.
Theorem YeAa {F}(s t:state 64 F):code s=Yi ->evaluate(Ybs,s)=(None,t) ->exists b mid,reached Ybs s(While outer_guard Ycz)b/\ Yj b=Yj s/\evaluate(While outer_guard Ycz,b)=(None,mid) /\ reached Ybs s YbB mid/\ (Yqk mid ->Yj t=Yj mid).
Proof.
intros C Run.
destruct(YeAZ s t C Run)as(b&mid&Reach&Frame&Loop&Tail&Empty&_).
exists b,mid;exact(conj Reach(conj Frame(conj Loop(conj Tail Empty)))).
Qed.
End QCN.
Module QZK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj7 QN QT QJ Qaf.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qar4 QEK Qarv QMw Qeg.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWU QaT Qa0 QEK Qfy QaM Qkn Qab QZh QGx Qsz QeX QCN.
Lemma YeAb {F} root(s:state 64 F)P:code s=Yi ->Yyg root s P(YuJ YPg) ->Yyg root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Live). }
unfold YuJ in Reader;apply existsb_exists in Reader as(name&In&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name[strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:Yj fin=Yj en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item);exact(YGg(Yh guestFn_htab_item)eq_refl en fin _(YJ _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_memeq);exact(YZw en fin _(YJ _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq);exact(YGg(Yh guestFn_u256_eq)eq_refl en fin _(YJ _ _ C _ _ Visit)Ev).
Qed.
End QZK.
Module QZL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj7 QN QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qar4 QEK Qarv QMw Qeg.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWU QaT Qa0 QEK Qfy QaM Qcz Qab QZh QGx QCN QbV QZK Qcq QOZ.
Definition YeAc {F}(names:list mlstring)(en:state 64 F)bs pl rows n bo arr tx log builder cell pins:=forall f(vs:list(panSem.v 64))cmd ls rt b u z val,List.In f names ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return val),z) ->Ya3 u bs pl rows n bo arr tx log builder ->Ywf u tx pins ->Ya3 z bs pl rows n bo arr tx log builder/\ (forall a,YFD tx cell pins a ->memory z a=memory u a).
Local Abbreviation withdrawal_account_transfers:= (YeAc YPg).
End QZL.
Module QVv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qcg Qa7 Qbg QnX QaW Qag QG QY QJ Qaf QN QT.
Theorem YMG input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)sys ->reached(Yh guestFn_process_withdrawals)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Safe&_).
assert(Bad:Yfu Yea YcQI YOV(Yh guestFn_process_withdrawals)=false)by(vm_compute;reflexivity).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
exists bs;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yai _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End QVv.
Module Qf7.
Import Base.
Import words alignment.
Import lemmas.
Import QaT Qbl Qad Qay.
Open Scope N_scope.
Definition YeAd(r:record_table) :list N:=let slots:=N.max 2(2*record_half r)+1 in[88;slots*record_stride r;slots*32;slots*8].
Definition YeAe:=List.flat_map YeAd(block_rows++[YaJ]).
Definition YeAf:=List.fold_left(fun(p:word 64)n=>Yab p(n2w n)).
Lemma YeAg bs:YD bs=YeAf YeAe(Yab bs(n2w 80)).
Proof. reflexivity. Qed.
Definition YeAh:=List.fold_right(fun n total=>n+7+total)0.
Lemma YeAi(p:word 64)n:w2n p+n+7<dimword 64 ->w2n p+n<=w2n(Yab p(n2w n))<=w2n p+n+7.
Proof.
intros Room;unfold Yab;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in*;change(2^3)with 8.
rewrite !N.mod_small by lia.
pose proof(N.div_mod(w2n p+(n+7))8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n p+(n+7))8 ltac:(discriminate));lia.
Qed.
Lemma YeAj sizes(p:word 64):w2n p+YeAh sizes<dimword 64 ->w2n p<=w2n(YeAf sizes p).
Proof.
revert p;induction sizes as[|n rest IH];intros p Fit;[reflexivity|].
change(w2n p+(n+7+YeAh rest)<dimword 64)in Fit.
destruct(YeAi p n ltac:(lia))as[Lo Hi].
change(w2n p<=w2n(YeAf rest(Yab p(n2w n)))).
specialize(IH(Yab p(n2w n))ltac:(lia));lia.
Qed.
Lemma YlH(bs:word 64):w2n bs<=w2n Yy ->w2n bs+80<=w2n(YD bs).
Proof.
intros Fit;change(w2n bs<=2952790016)in Fit.
assert(Cost:YeAh YeAe<1000000)by(vm_compute;reflexivity).
rewrite YeAg.
destruct(YeAi bs 80 ltac:(change(dimword 64)with 18446744073709551616;lia))as[Lo Hi].
pose proof(YeAj YeAe(Yab bs(n2w 80))ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
Qed.
End Qf7.
Module QVL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QJ Qcg QEK Qf7 Qay.
Open Scope N_scope.
Lemma Y9m {F}(s:state 64 F)bo arr idx w:withdrawal_tables s bo arr idx w ->installed_key_address s ->w_buf w=YD(w_bs w) /\ w2n(w_bs w)+80<=w2n(YD(w_bs w)) /\w2n(YD(w_bs w))+64<=w2n(w_ts w).
Proof.
intros(hp&a&d&e&H&Al&Max&K&J&Cap&B&T&Low&BufEnd&LogEnd&OutEnd&ArrEnd&Before&BEnd&BtEnd&R0&R1&R2&R3&Rest) (bs&Bs&Key).
rewrite B in Bs;injection Bs as<-;rewrite K in Key;injection Key as Eq.
split;[exact Eq|split;[apply YlH;lia|rewrite<-Eq;lia]].
Qed.
End QVL.
Module QV2.
Import Base.
Import finite_map.
Import panSem.
Import Ast.
Import QeD Qag QJ QN QT.
Lemma YeAk {F}(en u:state 64 F)q:code en=Yi ->reached(Yh guestFn_process_withdrawals)en q u ->FLOOKUP(globals u)Ybv=FLOOKUP(globals en)Ybv.
Proof.
intros C At;apply(proj2(Yai _ _(proj1 builder_key_checks)_ _ _ _ C(eq_refl:keeps_key Ybv YhP(Yh guestFn_process_withdrawals)=true)At)).
Qed.
End QV2.
Module QauK.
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
Import Qeg Qaq QcC QU QaX QG.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Import Qfy QaDu.
Definition YeAl(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "idx_start_account")|_=>false end.
Definition YeAm:=match Ycz with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YeAn:=match YeAm with Seq p _=>p|_=>Skip end.
Definition YeAo:=match YeAn with If _ p _=>p|_=>Skip end.
Definition YeAp:=match YeAo with Dec _ _ _ q=>q|_=>Skip end.
Definition YeAq:=match YeAp with Dec _ _ _ q=>q|_=>Skip end.
Definition YeAr:=[binding_tail;seq_first;conditional_yes;declaration_tail;declaration_tail].
Example scan_index_route_checked:unique_route YeAr YeAl Ycz YeAq.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QbL QY QdV Qc9 QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Definition YeAs(p:prog 64):=match p with|Dec k _ _(Seq _(Seq _(DecCall _ _ f(Var Global tab::_)_)))=>bool_decide(k=strlit "kb" /\f=strlit "htab_get" /\tab=strlit "bal_idx_accts")|_=>false end.
Example account_index_caller_checked:YAU YeAs Ymt(YbSH(strlit "idx_start_account")) /\ YUL(strlit "idx_start_account")=[YeAq] /\ FLOOKUP Yi(strlit "idx_start_account")=Some([(strlit "addr",One)],(index_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst Yi.
Lemma YeAt {F} scope(initial b en:state 64 F):excludes_site(Yip YeAs Ymt)(fun _=>true)scope=true ->YeAs scope=false ->code initial=Yi ->reached QG.entry_call initial scope b ->reached scope b index_body en ->exists caller addr,reached scope b YeAq caller/\Ya caller(strlit "addr")addr/\ Ya en(strlit "addr")addr/\Yj en=Yj caller.
Proof.
intros Allowed Off C Root At;destruct account_index_caller_checked as((D&P) &Only&Fn).
pose proof(YJ _ _ C _ _ Root)as Cb.
destruct(Ygi _ _ _ D P scope b en index_body Cb Allowed Off At eq_refl)as(site&caller&Site&_& [Bad|(f&args&ls&rt&Name&Here& (vs&Args&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_name(strlit "idx_start_account")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Root Site)Mark)as Member.
change(List.In site(YUL(strlit "idx_start_account")))in Member;rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_account"=strlit "idx_start_account" /\ [Var Local(strlit "addr")]=args)in Here;destruct Here as[_<-].
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals caller)(strlit "addr"))as[v|]eqn:Ptr in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(YJ _ _ Cb _ _ Site),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <-|discriminate Look].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|q v' aa vv Sh Rest];subst.
destruct(YfD v(eq_sym Sh))as[addr ->];exists caller,addr;exact(conj Site(conj Ptr(conj eq_refl eq_refl))).
Qed.
End QauK.
Module QauL.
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
Import Qeg QU QaX QG.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Import QaDt Qfy QaDu Qbp QauK Q8G QKV Qd2 Qab QeD.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Definition YeAu(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_pre_tx_account")|_=>false end.
Definition YeAv:=[declaration_tail;seq_second;seq_second;binding_tail;seq_second].
Example account_miss_route:unique_route YeAv YeAu index_body(YqP false).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example account_miss_scope:scope_route YeAv YeAu index_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition index_tail:=match index_body with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YeAw:=Eval vm_compute in call_closure 5000[] [strlit "idx_start_account"].
Definition YeAx f:=negb(bool_decide(f=strlit "idx_start_account")) &&existsb(fun k=>bool_decide(k=f))YeAw.
Example index_no_recursion:forallb(YaF YeAs YeAx)(functions guestAst)=true/\ excludes_site YeAs YeAx index_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YeAy {F}(s t:state 64 F):code s=Yi ->reached index_body s index_body t ->t=s.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(_& ->)|(p&u&Edge&Next)];[reflexivity|].
change(child_run(Dec(strlit "kb")One(Var Global(strlit "bal_key_buf"))index_tail)s p u)in Edge;inversion Edge;subst.
lazymatch type of Next with reached _ ?st _ _=>pose proof(YaU _ _(proj1 index_no_recursion)index_tail st index_body t C(proj2 index_no_recursion)Next)as Bad;discriminate Bad end.
Qed.
Import extra.
Import Qbb QwA QbB QaM Qeg.
Import asm.
Definition YeAz:=match index_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition YeB0:=match YeAz with Seq _ q=>q|_=>panLang.Skip end.
Definition YeB1:=match YeB0 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YeB2:=match YeB1 with Seq p _=>p|_=>panLang.Skip end.
Lemma YeB3 {F}(s t:state 64 F):evaluate(YeB2,s)=(None,t) ->t=s.
Proof.
change YeB2 with(@panLang.If 64(Cmp NotEqual(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip).
intro Run;destruct(Yq9 _ _ _ _ Run)as[(w&_&_&Yes)|No];[rewrite evaluate_eqn in Yes;cbn[evaluate_body]in Yes;destruct(eval s _);[destruct(_<=?_)|];discriminate Yes|congruence].
Qed.
Lemma YeB4 {F}(initial s t:state 64 F)buf addr:code initial=Yi ->reached QG.entry_call initial index_body s ->reached index_body s(YqP false)t ->FLOOKUP(globals s)Ybv=Some(ValWord buf) ->Ya s(strlit "addr")addr ->w2n buf+64<=dimword 64 ->Ya t(strlit "addr")addr/\YdV s t(w2n buf)64.
Proof.
intros C Root At KB Addr Fit;pose proof(YJ _ _ C _ _ Root)as Cs.
destruct(Ybl1 _ _ _ _ _ _ _ _ account_miss_route account_miss_scope C Root At)as(x&X&p1&y1&A1&B1&p2&y2&A2&B2&p3&y3&A3&B3&p4&y4&A4&B4&p5&y5&A5&B5&Id&End).
pose proof(YeAy s x Cs X)as ->.
change(Some index_tail=Some p1)in A1;injection A1 as<-.
change(Some YeAz=Some p2)in A2;injection A2 as<-.
change(Some YeB0=Some p3)in A3;injection A3 as<-.
change(Some YeB1=Some p4)in A4;injection A4 as<-.
change(Some(YqP false)=Some p5)in A5;injection A5 as<-;subst y5.
assert(C3:code y3=Yi)by(exact(YJ _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)B1)B2)B3))).
change(child_run(Seq YeB2(YqP false))y4(YqP false)t)in B5;inversion B5;subst.
match goal with H:evaluate(YeB2,_)=(None,_)|-_=>apply YeB3 in H;subst t end.
change(child_run(Dec(strlit "kb")One(Var Global(strlit "bal_key_buf"))index_tail)s index_tail y1)in B1;inversion B1;subst.
lazymatch type of B2 with child_run _ ?st _ _=>change(child_run(Seq Ye04 YeAz)st YeAz y2)in B2 end;inversion B2;subst.
change(child_run(Seq(Ye05(strlit "addr")8 20)YeB0)y2 YeB0 y3)in B3;inversion B3;subst.
change(child_run(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_idx_accts");Var Local(strlit "kb")]YeB1)y3 YeB1 y4)in B4;inversion B4;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C3,Fn in Look;destruct(_&&_)%bool in Look;discriminate Look.
- change(FLOOKUP(globals s)Ybv=Some val)in H5;rewrite KB in H5;injection H5 as<-.
destruct(YMq(set_var(strlit "kb")(ValWord buf)s)y2 buf Ye04(or_introl eq_refl)Cs ltac:(reflexivity)Fit H2)as(L2&W2).
assert(C2:code y2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H2);exact Cs).
assert(K2:Ya y2(strlit "kb")buf)by(unfold Ya;rewrite L2;reflexivity).
destruct(YMq y2 y3 buf _(or_intror(or_introl eq_refl))C2 K2 Fit H3)as(L3&W3).
destruct H9 as(vs&Args&Look&Tick);rewrite C3 in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(Ywu(set_locals ls(dec_clock y3))u val0 C3 H11)as Fr.
split.
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals y3)(strlit "addr")=Some(ValWord addr)).
rewrite L3,L2;exact Addr.
+intros a Away;change(memory(Yj u)a=memory s a);rewrite Fr;change(memory y3 a=memory s a).
exact(eq_trans(W3 a Away)(W2 a Away)).
Qed.
End QauL.
Module QauM.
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
Import string.
Import Qeg QU QaX QG.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Import QaDt Qfy QaDu.
Import extra.
Import list.
Import asm.
Import QauK QanK QaDv QbL.
Definition scan_guard:exp 64:=Cmp NotEqual(RField 0(Var Local(strlit "s"))) (panLang.Const(n2w 0)).
Definition YeB5:=match YeAm with Seq _ q=>q|_=>panLang.Skip end.
Lemma YeB6:Ycz=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item") [Var Local(strlit "aw");Var Local(strlit "i")]YeAm.
Proof. reflexivity. Qed.
Lemma YeB7 {F}(x:state 64 F)body ls rt:code x=Yi ->QJ.entry_call x(strlit "htab_item")[Var Local(strlit "aw");Var Local(strlit "i")]body ls rt ->body=item_body/\exists aw i,Ya x(strlit "aw")aw/\FLOOKUP ls(strlit "t")=Some(ValWord aw) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "aw"))as[a|]eqn:A in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)(strlit "i"))as[i|]eqn:I in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(YfD a(eq_sym H))as[aw ->]end.
match goal with H:snd(_,One)=shape_of i|- _=>destruct(YfD i(eq_sym H))as[ord ->]end.
split;[reflexivity|exists aw,ord;exact(conj A(conj eq_refl eq_refl))].
Qed.
Lemma YeB8 {F} scope(initial b caller:state 64 F)addr:scope_route YeAr YeAl scope ->code initial=Yi ->reached QG.entry_call initial scope b ->reached scope b YeAq caller ->Ya caller(strlit "addr")addr ->exists x en finish aw i value,reached scope b Ycz x/\ Ya x(strlit "aw")aw/\Ya en(strlit "t")aw/\Ya en(strlit "ordinal")i/\ evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\ Yj en=Yj x/\Yj en=Yj caller.
Proof.
intros Scope C Root Site Key;pose proof(YJ _ _ C _ _ Root)as Cb.
destruct(Ybl1 _ _ _ _ _ _ _ _ scan_index_route_checked Scope C Root Site)as(x&X&p1&y1&A1&B1&p2&y2&A2&B2&p3&y3&A3&B3&p4&y4&A4&B4&p5&y5&A5&B5&Id&End).
change(Some YeAm=Some p1)in A1;injection A1 as<-.
change(Some YeAn=Some p2)in A2;injection A2 as<-.
change(Some YeAo=Some p3)in A3;injection A3 as<-.
change(Some YeAp=Some p4)in A4;injection A4 as<-.
change(Some YeAq=Some p5)in A5;injection A5 as<-;subst y5.
change(child_run(Dec(strlit "post")One(RField 2(Var Local(strlit "s")))YeAq)y4 YeAq caller)in B5;inversion B5;subst.
change(child_run(Dec(strlit "addr")One(RField 1(Var Local(strlit "s")))YeAp)y3 YeAp y4)in B4;inversion B4;subst.
change(child_run(If scan_guard YeAo panLang.Skip)y2 YeAo y3)in B3;inversion B3;subst.
lazymatch type of B2 with child_run _ ?st _ ?en=>change(child_run(Seq YeAn YeB5)st YeAn en)in B2 end;inversion B2;subst.
rewrite YeB6 in B1;inversion B1;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YJ _ _ Cb _ _ X),item_decl in Look;destruct(_&&_)%bool in Look;discriminate Look end.
- destruct(YeB7 x _ _ _(YJ _ _ Cb _ _ X)H11)as(-> &aw&i&Aw&T&I).
change(Some val0=Some(ValWord addr))in Key;injection Key as ->.
destruct(Ydq2 _ _ _ H13)as[Empty|(key&value&Fields)].
+rewrite Empty in H9;cbn[scan_guard eval set_var set_locals locals empty_item]in H9;rewrite FLOOKUP_UPDATE in H9.
injection H9 as<-;discriminate H4.
+rewrite Fields in H7;cbn[eval set_var set_locals locals]in H7;rewrite FLOOKUP_UPDATE in H7;injection H7 as ->.
exists x,(set_locals ls(dec_clock x)),u,aw,i,value;split;[exact X|split;[exact Aw|split;[exact T|split;[exact I|split;[now rewrite<-Fields|]]]]].
split;[reflexivity|].
exact(eq_sym(YCa(fun st:state 64 F=>st)(fun _=>false)ltac:(intros f Bad;discriminate Bad)item_body eq_refl(set_locals ls(dec_clock x))u _(YJ _ _ Cb _ _ X)H13)).
Qed.
End QauM.
Module QauN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDs Qau Qa8 Qat Qaa QcP Qa0 Qdi QaT Qbl QZ QJ Qab QT QpS QR1.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qaru ProtectedGlobal QOZ QaP.
Import Qbb QX3 Q6B QR1.
Lemma YeB9 {F}(item entry now:state 64 F)bs pl rows n bo arr tx log builder aw(buf:word 64):Yj item=Yj entry ->memaddrs entry=memaddrs now ->Yl entry tx 16=Word aw ->w2n tx+72<=dimword 64 ->Ycxp builder buf ->w2n buf+64<=w2n tx ->YdV entry now(w2n buf)64 ->YeAU item now bs pl rows n bo arr tx log builder aw.
Proof.
intros Frame Dom Field Fit Lo Hi Same.
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base&size&Cover&Bl&Bh).
assert(Region:YdF(Ye7j bs pl rows n log bo arr builder tx)tx base size)by(left;exact Cover).
split;[change(memaddrs(Yj item)=memaddrs now);rewrite Frame;exact Dom|split].
- unfold Yl in*;rewrite Same;[exact Field|right;rewrite Yo by lia;lia].
- intros hp old fresh r B T Gr In _ b len a Seg Bound.
assert(Member:List.In r(old++fresh))by(apply in_or_app;auto).
destruct(proj1 Gr r Member)as(_&Apart);pose proof(Apart _ _ _ _ Region Seg)as Away.
change(memory(Yj item)a=memory now a);rewrite Frame;change(memory entry a=memory now a);symmetry;apply Same.
unfold YC in Bound;unfold YU in Away;lia.
Qed.
End QauN.
Module QUS.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import Qav.
Import string.
Import Qeg QH8 QU QaX QG.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Import Qfy Qcz QaDu QauK Qd2 QXC Qkn Qbp QaL QMw QH8.
Definition YeBA(p:prog 64):=match p with|DecCall _ _ f[Var Local k;_]_=>bool_decide(f=strlit "htab_item" /\k=strlit "aw")|_=>false end.
Definition builder_family:=Eval vm_compute in call_closure 5000[] [strlit "update_builder_from_tx"].
Definition YSr f:=negb(bool_decide(f=strlit "update_builder_from_tx")) &&existsb(fun k=>bool_decide(k=f))builder_family.
Example aw_protected:forallb(YaF YeBA YSr)(functions guestAst)=true/\ local_path_check(strlit "aw")YSr YN9=true/\YeBA Ycz=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeBB {F}(s x:state 64 F)k sh e q:reached(Dec k sh e q)s Ycz x ->exists v,eval s e=Some v/\reached q(set_var k v s)Ycz x.
Proof.
intros R;destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|inversion Edge;subst;eauto].
Qed.
Theorem YeBC {F}(b x:state 64 F)tx aw:code b=Yi ->FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) ->Yao b tx 16 aw ->reached Ybs b Ycz x ->Ya x(strlit "aw")aw.
Proof.
intros C Ts Slot R;destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
change(child_run(panLang.Call(Some(None,None))(strlit "update_builder_from_tx")[])b p u)in Edge;inversion Edge;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick);change(Some[]=Some vs)in Args;injection Args as<-;unfold lookup_code in Look;rewrite C,builder_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look]end.
change(reached YjD(set_locals FEMPTY(dec_clock b))Ycz x)in Tail.
rewrite builder_entry_shape in Tail;destruct(YeBB _ _ _ _ _ _ Tail)as(idx&Read&Rest).
unfold YTN in Rest;destruct(YeBB _ _ _ _ _ _ Rest)as(v&LoadedValue&Path).
lazymatch type of LoadedValue with eval ?st _=Some v=>change(eval st(field_load "ts" 16)=Some v)in LoadedValue;rewrite(Ye4H st "ts" tx 16 aw Ts Slot)in LoadedValue end;injection LoadedValue as<-.
destruct aw_protected as(Closed&PathOK&Mark).
unfold Ya;lazymatch type of Path with reached _ ?st _ _=>rewrite(Ybkn _ _ _ _ st Closed C PathOK _ _ Path Mark);reflexivity end.
Qed.
End QUS.
Module QauO.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import Qav.
Import string.
Import Qeg QaX.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Import Qfy QaDu QUS QauK QauM.
Local Abbreviation loop:= (While outer_guard Ycz).
Local Abbreviation closed:= (excludes_site YeBA YSr).
Example account_tail_closed:closed YeAm=true/\ closed YbB=true/\ YSr(strlit "htab_item")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeBD {F}(s t:state 64 F)p:code s=Yi ->child_run Ycz s p t ->closed p=true.
Proof.
intros C E;rewrite YeB6 in E;inversion E;subst.
- eapply YeP;[exact(proj1 aw_protected)|exact C|eassumption|exact(proj2(proj2 account_tail_closed))].
- exact(proj1 account_tail_closed).
Qed.
End QauO.
Module QUq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDs Qau Qa8 Qa0 Qdi QaT Qbl QZ QQ QG QJ Qaf QY Qab QU QT QN QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QX2 Qj9 QcX.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QXj QYi QX3 QKV QcX QauL QauM QauK QauN Qba Qfy QeD QUS QauO QaDt Qav Qbp.
Example iteration_index_scope:scope_route YeAr YeAl Ycz.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeBE {F}(x y:state 64 F):code x=Yi ->reached Ycz x Ycz y ->y=x.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(_& <-)|(p&u&Edge&Tail)];[reflexivity|].
pose proof(YeBD x u p C Edge)as Closed.
pose proof(YaU _ _(proj1 aw_protected)p u Ycz y(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))Closed Tail)as Bad;discriminate Bad.
Qed.
Theorem YeBF {F}(initial b en u:state 64 F)bs pl rows n bo arr tx log builder buf:mapped initial ->reached QG.entry_call initial Ycz b ->reached Ycz b index_body en -> (forall aw,Ya b(strlit "aw")aw ->Yl b tx 16=Word aw) ->FLOOKUP(globals en)Ybv=Some(ValWord buf) ->Ycxp builder buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->reached index_body en(YqP false)u ->exists item finish aw i addr value,Ya u(strlit "addr")addr/\YeAU item u bs pl rows n bo arr tx log builder aw/\ Ya item(strlit "t")aw/\Ya item(strlit "ordinal")i/\ evaluate(Yh guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish).
Proof.
intros M Root At Write KB Lo Hi Fit Site.
destruct(YeAt Ycz initial b en eq_refl eq_refl(proj1 M)Root At)as(caller&addr&Call&In&Arg&Entry).
destruct(YeB8 Ycz initial b caller addr iteration_index_scope(proj1 M)Root Call In)as(x&item&finish&aw&i&value&X&Aw&T&I&Item&Orig&Exit).
pose proof(YeBE b x(YJ _ _(proj1 M)_ _ Root)X)as ->.
destruct(YeB4 initial en u buf addr(proj1 M)(reached_trans _ _ _ _ _ _ Root At)Site KB Arg ltac:(pose proof(w2n_lt tx);lia))as(Key&Keep).
assert(Slot:Yl en tx 16=Word aw).
{ change(Yl(Yj en)tx 16=Word aw);rewrite Entry,<-Exit,Orig;exact(Write aw Aw). }
exists item,finish,aw,i,addr,value;split;[exact Key|split;[|exact(conj T(conj I Item))]].
apply(YeB9 item en u bs pl rows n bo arr tx log builder aw buf);try assumption.
- congruence.
- symmetry;exact(YbJ _ _ _ _ Site).
Qed.
Theorem YeBG {F}(initial b en u:state 64 F)bs pl rows n bo arr tx log builder buf:mapped initial ->reached QG.entry_call initial Ycz b ->reached Ycz b index_body en -> (forall aw,Ya b(strlit "aw")aw ->Yl b tx 16=Word aw) ->FLOOKUP(globals en)Ybv=Some(ValWord buf) ->Ycxp builder buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->reached index_body en(YqP false)u ->exists item finish aw i addr value,Ya u(strlit "addr")addr/\YeAW item u bs pl rows n bo arr tx log builder aw/\ Ya item(strlit "t")aw/\Ya item(strlit "ordinal")i/\ evaluate(Yh guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish).
Proof. exact(YeBF initial b en u bs pl rows n bo arr tx log builder buf). Qed.
End QUq.
Module QauP.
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
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qbh Qau Qfw QbO Qa0 QdQ Qa8 Qat.
Import alignment.
Import QcP QbG QbC Qcq Qdi.
Import alignment.
Import QIT QcA Qb2.
Lemma YeBH {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf:Ya3 en bs pl rows n bo arr tx log builder ->Yn en hp ->Yn last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false) ->YFf en bs pl rows n bo arr tx log builder buf ->YFf last bs pl rows n bo arr tx log builder buf.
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
destruct(Index hp old fresh Hp Block Tx Gr)as(r&Global&Width&Order&Ready&Apart&Scratch).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf8 en last hp next _ _ _(table_lanes r)_ Content(proj1 Span)W eq_refl Dom Byte _).
intros b len x Seg[Cell End];pose proof(Ydo en hp r b len Ready Seg).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
End QauP.
Module QauQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat Qa0 Qbh Qdi QbC QaT Qbl QJ Qab QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import QdQ.
Definition active_record_cells(bs tx:word 64)(members:list table_instance)(x:word 64):=YC bs 80 x \/YC tx 72 x \/exists r b len,List.In r members/\YV r b len/\YC b len x.
Import QcA.
Lemma YeBI {F}(en last:state 64 F)bs tx hp next owns old fresh xs ys:w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n hp<=w2n next ->List.Forall2(YaV en bs)(block_rows++[YaJ])old ->List.Forall2(YaV en tx)tx_rows fresh ->Yd6 en hp owns(old++fresh) ->memaddrs last=memaddrs en ->be last=be en -> (forall x,active_record_cells bs tx(old++fresh)x ->memory last x=memory en x) ->List.Forall2(YaV last bs)(block_rows++[YaJ])xs ->List.Forall2(YaV last tx)tx_rows ys ->Yd6 last next owns(xs++ys) ->old=xs/\fresh=ys.
Proof.
intros BsFit TxFit Grow Block Tx Gr Dom Byte Old Bo Tf Full.
refine(YqU last next next bs tx _ _ old fresh xs ys owns owns _ _ _ Bo Tf Full).
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;left;exact In]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;right;left;exact In]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
- apply(Yyc en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg Cell;apply Old;right;right;exists r,b,len;auto.
Qed.
End QauQ.
Module QauR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau QbO Qa8 Qat Qae Qa0 Qdi QaT Qbl Qcq QJ Qab QT QpS QR1.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qaru ProtectedGlobal QOZ QaP.
Import QIT QauQ QhV Qay Qbb.
Theorem YeBJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf:let buf:=YD bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Ya3 s bs pl rows n bo arr tx log builder ->YFf s bs pl rows n bo arr tx log builder keybuf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->YFf t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch).
pose proof(QhV.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold Yn in Ph;rewrite Globals,H in Ph;injection Ph as<-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a[Bound|[Bound|(q&b&len&R&Seg&Cell)]];apply Around.
- unfold YC in Bound;lia.
- unfold YC in Bound;lia.
- pose proof(proj2(proj1 Gr q R)_ _ _ _ Region Seg);unfold YU,buf in*;unfold YC in Cell;lia. }
destruct(YeBI s t bs tx hp hp _ old fresh xs ys ltac:(lia)TL(N.le_refl _)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf8 s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Ydo s hp r b len Ready Seg);unfold YC in Cell;right;lia.
Qed.
End QauR.
Module QauS.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf Qag QbY Qab Qbh Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG Qcq QIT QauI QcA QatJ.
Theorem YeBK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) ->YFf s bs pl rows n bo arr tx log builder buf ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YFf t bs pl rows n bo arr tx log builder buf.
Proof.
intros owns G Member Slot M T K V Fit Query Index Run.
destruct G as(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&B&Y&ND&Gr&Bounds).
destruct(Index hp old fresh H B Y Gr)as(r&Name&Width&Order&Ready&Apart&Scratch).
assert(Extra:forall h,Yn s h ->forall b len,YV r b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P;unfold Yn in P;rewrite H in P;injection P as<-;destruct Ready as(L&_&Wide&Content);exact(YhM s hp _ _ _ _ Content L Wide). }
assert(Sep:forall h xs ys,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])xs ->List.Forall2(YaV s tx)tx_rows ys ->Yd6 s h owns(xs++ys) ->forall item,List.In item(xs++ys) ->Yav(YV r)item).
{ intros h xs ys P B' Y' Gr' item In;destruct(YqU s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
apply YCN;intros b len c k Seg Sr;exact(Apart b len c k(or_intror(or_intror(ex_intro _ item(conj In Seg))))Sr). }
assert(Orig:Ya3 s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
destruct(Ye9n s t bs pl rows n bo arr tx log builder in_block row tab key value ret(YV r)Orig Member Slot M T K V Fit Query Extra Sep Run)as(top&os&fs&P&Align&Hi&Bo&Tf&Full&Grow&Keep).
intros h xs ys P' B' T' Gr';unfold Yn in P';rewrite P in P';injection P' as<-.
destruct(YqU t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- rewrite(Yap _ _(proj1 fill_preserves_builder_index) (Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run);exact Name.
- split;[exact Width|split;[exact Order|split]].
+destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
refine(Yf8 s t hp top _ _ _(table_lanes r)_ Content(Grow hp H)W eq_refl Dom _ _).
*assumption.
*intros b len x Seg Cell;exact(Keep b len x(or_intror Seg)Cell).
+split;[|exact Scratch];intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q&In&Sq)]].
*exact(Apart b len c k(or_introl Pfx)Seg).
*exact(Apart b len c k(or_intror(or_introl Tx))Seg).
*destruct(proj2(proj1 Full q In)c k b len(or_intror Seg)Sq);unfold YU;auto.
Qed.
Theorem YeBL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,owns b len/\YC b len a) ->YFf s bs pl rows n bo arr tx log builder buf ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YFf t bs pl rows n bo arr tx log builder buf.
Proof.
intros owns G Member Slot M T K V Fit Query Index Run.
refine(YeBK s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf G Member Slot M T K V Fit _ Index Run).
intros hp old fresh B Y Gr a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;auto.
Qed.
End QauS.
Module QauT.
Import Qas.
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
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf QbY Qab Qay Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG QeF QbC Qcq QhV Qay.
Import alignment.
Import QauS QIT.
Lemma YeBM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf:mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->YFf s bs pl rows n bo arr tx log builder keybuf ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yec 40 "k",s)=(None,t) ->YFf t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros M G Index addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcM addr(record_key_size row)a ->exists b len,YdF(YbC bs pl rows n log bo arr builder tx)tx b len/\YC b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YC;rewrite(YoB addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:YFf en bs pl rows n bo arr tx log builder keybuf)by(change(YFf(Yj en)bs pl rows n bo arr tx log builder keybuf);rewrite Entry;exact Index).
change(YFf(Yj t)bs pl rows n bo arr tx log builder keybuf);rewrite Exit.
exact(YeBL en fin bs pl rows n bo arr tx log builder false row(Yq item)addr(n2w 1)rv keybuf Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Ie Body).
Qed.
End QauT.
Module QauU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Q9V QhV Qabu Qcq Qay QIT QauP QauR QauT QDn.
Lemma YeBN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf:Ya3 s bs pl rows n bo arr tx log builder ->YFf s bs pl rows n bo arr tx log builder keybuf ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YFf t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros G Index Data Dom Byte;pose proof G as(hp&old&fresh&Ptr&Al&Hi&_).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(YeBH s t bs pl rows n bo arr tx log builder hp hp keybuf);try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Theorem YeBO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret keybuf:let buf:=YD bs in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->YFf s bs pl rows n bo arr tx log builder keybuf ->w2n buf+64<=w2n arr+128 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YFf t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros buf M G Index Early Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPW _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(YeBN s t bs pl rows n bo arr tx log builder keybuf G Index Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
pose proof(YeBN s en bs pl rows n bo arr tx log builder keybuf G Index Before De Be)as Ie.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRb entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y67 entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0;pose proof(YeBJ entry z bs pl rows n bo arr tx log builder keybuf Lo Floor Early Ge0 Ie Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Iz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
destruct(Yd6M u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&_).
pose proof(YeBM u mid bs pl rows n bo arr tx log builder keybuf Mu Gz0 Iz ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as Im.
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(YeBN mid t bs pl rows n bo arr tx log builder keybuf Gm Im All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End QauU.
Module QZX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG QT QJ QVv QEK Qcq QOZ QatC QQ Qah Qac QY.
Open Scope N_scope.
Import Classical.
Import QZL QVL QDn Qeg QbV Qcz Qcq QOZ.
Import QauU QIT.
Theorem YeBP input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u z val buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Yba en ->withdrawal_tables en bo arr idx w ->88<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->map fst pins=[24;32;48] ->reached Yba en Ybs b ->reached Ybs b(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return val),z) ->Ya3 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->Ywf u(w_ts w)pins ->YFf u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->Ya3 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder/\YFf z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf/\ (forall a,YFD(w_ts w)cell pins a ->memory z a=memory u a).
Proof.
intros D start Root ToMerge W Low High Offsets Build FromBuild Run Group Pin Index.
pose proof(reached_trans _ _ _ _ _ _ Build FromBuild)as Site.
pose proof(reached_trans _ _ _ _ _ _ ToMerge Site)as At.
assert(M:mapped u)by(refine(path_mapped _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At));split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Y9m en bo arr idx w W(YMG input ctxt s0 k body _ en D Root ToMerge))as(Id&Lo&Hi).
destruct(YMG input ctxt s0 k body _ u D Root At)as(bs&Bs&Key).
pose proof Group as(h&old&fresh&_&_&_&_&_&B&_);rewrite B in Bs;injection Bs as<-.
split;[exact(Yd6O u z _ pl rows n bo arr _ _ builder val M Group Key Lo Hi Run)|].
split;[|refine(Ye7c u z _ pl rows n bo arr _ _ builder cell pins val M Group Key Lo Hi Low High Offsets _ Run);intros off tab I;exact(proj2(proj1(Pin off tab I)))].
refine(YeBO u z _ pl rows n bo arr _ _ builder val buf M Group Index _ Key Lo Hi Run).
pose proof W as(hp&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_);rewrite<-Id;lia.
Qed.
End QZX.
Module QauV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Qyo Q9V QDn QtZ QdB Qiy Quz QqE Qfn.
Theorem YeBQ {F}(s t:state 64 F)buf rv:mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->evaluate(getcode,s)=(Some(panSem.Return rv),t) -> (Yx t=Yx s/\memaddrs t=memaddrs s/\be t=be s) \/exists u mid,reached getcode s(Yec 40 "k")u/\Ya u(strlit "k")buf/\ globals u=globals s/\memaddrs u=memaddrs s/\be u=be s/\YdV s u(w2n buf)52/\ evaluate(Yec 40 "k",u)=(None,mid) /\ Yx t=Yx mid/\memaddrs t=memaddrs mid/\be t=be mid.
Proof.
intros M Sk Fit Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YPW _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t rv(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- left;exact(conj Data(conj Dom Byte)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by(exact(Quz.reached_byte_order _ _ _ _ At)).
rewrite(proj1 code_insert_suffix)in Body,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Body)as(vs&b&ls&rt&val&z&last' &A&L&AtMake&Make&Here&Tail&Close&Tick).
destruct(YfD val(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>set(mk:=entry)in*end.
assert(Sk':FLOOKUP(globals mk)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Sk).
pose proof(YRb mk z buf(ValWord key)(proj1 Me)Sk' Fit Make)as Id;injection Id as ->.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Key:Ya u(strlit "k")buf)by(apply YaT).
pose proof(reached_child _ _ _ _ _ _ Here(seq_left_run _ _ _))as Visit.
destruct(YjT mk z buf _(proj1 Me)Sk' Fit Make)as(Gz&Around).
assert(Gl:globals u=globals s)by(change(globals z=globals s);rewrite Gz;exact Ge).
assert(Du:memaddrs u=memaddrs s)by(change(memaddrs z=memaddrs s);rewrite(proj1(evaluate_invariants _ _ _ _ Make));exact De).
assert(Bu:be u=be s)by(change(be z=be s);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact Be).
assert(Read:YdV s u(w2n buf)52)by(intros a O;change(memory z a=memory s a);rewrite(Around a O);change(memory en a=memory s a);rewrite(f_equal fst Before:memory en=memory s);reflexivity).
pose proof(YI _ _ _ _ Write(YI _ _ _ _ Make Me))as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid).
{ rewrite Final;change(Yx(Yj last)=Yx mid);rewrite Close;exact LastData. }
assert(SameDom:memaddrs t=memaddrs mid)by(now rewrite(proj2 Mt),(proj2 Mm)).
assert(SameByte:be t=be mid).
{ pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be). }
right;exists u,mid.
exact(conj Visit(conj Key(conj Gl(conj Du(conj Bu(conj Read(conj Write(conj All(conj SameDom SameByte))))))))).
Qed.
Theorem YeBR {F}(s t:state 64 F)hp tab segments records zones buf rv(preserved:state 64 F->word64->(word64->N->Prop)->Prop):mapped s ->YcW s hp tab segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->YxO segments buf 52 ->Ye9p records zones buf 52 ->preserved s hp segments -> (forall x y h rs,w2n hp<=w2n h ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->preserved x h rs ->preserved y h rs) -> (forall u mid,reached getcode s(Yec 40 "k")u ->Ya u(strlit "k")buf ->YcW u hp tab segments records zones ->globals u=globals s ->memaddrs u=memaddrs s ->be u=be s ->YdV s u(w2n buf)52 ->evaluate(Yec 40 "k",u)=(None,mid) ->exists stop more,w2n hp<=w2n stop/\Yp1 hp segments records zones more records zones/\YcW mid stop tab more records zones/\preserved mid stop more) ->evaluate(getcode,s)=(Some(panSem.Return rv),t) ->exists stop more,w2n hp<=w2n stop/\Yp1 hp segments records zones more records zones/\YcW t stop tab more records zones/\preserved t stop more.
Proof.
intros M Dir Sk Fit Cover Away InitialPreserved Preserve Mark Run.
destruct(YeBQ s t buf rv M Sk Fit Run)as[(Data&Dom&Byte)|(u&mid&At&Key&Gl&Dom&Byte&Read&Write&Final&SameDom&SameByte)].
- exists hp,segments;split;[lia|split;[apply Y5s|split]].
+exact(Ye9o s t hp tab segments records zones Data Dom Byte Dir).
+exact(Preserve s t hp segments(N.le_refl _)Data Dom Byte InitialPreserved).
- pose proof(Ye9q s u hp tab segments records zones buf M Dir Gl Dom Byte Read Cover Away)as D.
destruct(Mark u mid At Key D Gl Dom Byte Read Write)as(stop&more&Grow&Progress&After&Marked).
exists stop,more;split;[exact Grow|split;[exact Progress|split]].
+exact(Ye9o mid t stop tab more records zones Final SameDom SameByte After).
+exact(Preserve mid t stop more Grow Final SameDom SameByte Marked).
Qed.
End QauV.
Module Q6e.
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
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qbb Ql5 QqE QdB QtZ QdN.
Lemma Y09 {F}(s t:state 64 F)hp top tab segments records zones r q:YcW s hp tab segments records zones ->YuV segments records zones r ->YaD t top q ->Yq q=Yq r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->YuV(Yw6 segments hp top)records zones q.
Proof.
intros Dir Sep(Base&W&Wide&Live)Addr Origin.
pose proof Dir as(P&Name&Floor&Bounds&I& [Lists Rows Cov Apart Pairs Limit]).
assert(Ext:forall b n,segments b n ->Yw6 segments hp top b n)by(intros b n S;unfold Yw6;destruct(decide _);[left|];exact S).
assert(Old:forall p n,YV r p n ->YxO(Yw6 segments hp top)p n/\Ye9p records zones p n).
{ intros p n R;destruct(Sep p n R)as((b&len&S&L&H) &A);split;[exists b,len;auto|exact A]. }
intros b len Seg;destruct Origin as[->|Low];[exact(Old b len Seg)|].
pose proof(YhM _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb&Min&End).
assert(Header:b=Yq q/\ len=88 \/w2n hp<=w2n b).
{ destruct Live as(Min' &Ak&An&Ao&E&Shape).
assert(L:exists pos,YdQ t(Yq q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(Yau q)(table_stride q)(Yc5(table_arrays_at q))).
{ destruct Shape as[(Lay&_)|(p&n& ((Lay&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[rewrite Addr;exact(Old _ _(or_introl(conj eq_refl eq_refl)))|].
split.
- exists hp,(w2n top-w2n hp);split;[unfold Yw6;destruct(decide _)as[Y|N];[right;auto|exfalso;lia]|lia].
- split.
+intros ad A;destruct(Rows ad A)as(b' &n&S&L&U);specialize(Bounds b' n S);left;lia.
+intros ad k p n A Z;pose proof(Limit ad k p n A Z);left;lia.
Qed.
End Q6e.
Module QauW.
Import Qas.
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
Import QZ QU Qhf QbY Qab Qbh Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG Qcq Qel QdB Qiy QBR Ql5 Q6e Qf5 QUf QcA.
Theorem YeBS {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret(external:word 64->N->Prop):let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in YcW s hp directory segments records zones ->Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s h owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav external item) -> (forall old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->YuV segments records zones item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\YcW t top directory more records zones/\Ymr t top bs pl rows n bo arr tx log builder more records zones/\ (forall r,YSl s bs pl rows n bo arr tx log builder r ->Yq r<>tab ->YSl t bs pl rows n bo arr tx log builder r) /\ (forall b len a,external b len ->YC b len a ->memory t a=memory s a) /\ (forall b len a,YeK s hp directory segments records zones b len ->YC b len a ->memory t a=memory s a).
Proof.
intros owns Dir G Member Slot M T K V Fit Query BoundsExternal ApartExternal Sep Run;pose proof Dir as(P&_).
destruct(Ye9y s t hp directory segments records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir G Member Slot M T K V Fit Query BoundsExternal ApartExternal Sep Run)as(top&Grow&Progress&Final&os&fs&Bl&Tx&Group&Origin&Field&_&Keep&KeepDirectory).
exists top,(Yw6 segments hp top);split;[exact Grow|split;[exact Progress|split;[exact Final|split]]].
2:{ split;[|exact(conj Keep KeepDirectory)].
intros r Present Diff;destruct Present as(SlotR&h&xs&ys&X&Y&Gr&In).
pose proof G as(base&old&fresh&Ptr&_&_&_&_&_&_&B&Y' &_&Canon&_).
unfold Yn in Ptr;rewrite P in Ptr;injection Ptr as<-.
destruct(YqU s hp h bs tx _ _ old fresh xs ys _ _ B Y' Canon X Y Gr)as(<- & <-).
exact(Ye9s t top bs pl rows n bo arr tx log builder os fs r Bl Tx Group(proj2(Origin old fresh B Y' Canon)r(in_or_app _ _ _(or_intror In))Diff)ltac:(congruence)). }
exists os,fs;split;[exact Bl|split;[exact Tx|split;[exact Group|]]].
destruct G as(h&old&fresh&H&Al&High&BsFit&TxFit&Bs&Ts&B&Y&ND&Before&Bounds).
unfold Yn in H;rewrite P in H;injection H as<-.
intros q In;destruct(proj1(Origin old fresh B Y Before)q In)as(r&R&Addr&Loc).
exact(Y09 s t hp top directory segments records zones r q Dir(Sep old fresh B Y Before r R)(proj1(proj1 Group q In))Addr Loc).
Qed.
Theorem YeBT {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in YcW s hp directory segments records zones ->Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s h owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->YuV segments records zones item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\YcW t top directory more records zones/\Ymr t top bs pl rows n bo arr tx log builder more records zones/\ (forall r,YSl s bs pl rows n bo arr tx log builder r ->Yq r<>tab ->YSl t bs pl rows n bo arr tx log builder r).
Proof.
intros owns Dir G Member Slot M T K V Fit Query Sep Run.
assert(ExtQuery:forall h os fs,List.Forall2(YaV s bs)(block_rows++[YaJ])os ->List.Forall2(YaV s tx)tx_rows fs ->Yd6 s h owns(os++fs) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/False \/exists q,List.In q(os++fs) /\Yq q<>tab/\YV q b len) /\YC b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W]. }
destruct(YeBS s t hp directory segments records zones bs pl rows n bo arr tx log builder in_block row tab key value ret(fun _ _=>False)Dir G Member Slot M T K V Fit ExtQuery ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Sep Run)as(top&more&Grow&Progress&Final&Snapshot&Account&_).
exists top,more;exact(conj Grow(conj Progress(conj Final(conj Snapshot Account)))).
Qed.
End QauW.
Module QauX.
Import Qas.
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
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf QbY Qab Qay Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG QeF QbC Qcq QhV Qay.
Import alignment.
Import QlT QdB Qiy Qf5 QcA QauW QUf Qcy.
Theorem YeBU {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder:mapped s ->YcW s hp tab segments records zones ->Ya3 s bs pl rows n bo arr tx log builder ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yec 40 "k",s)=(None,t) ->exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\YcW t top tab more records zones/\Ymr t top bs pl rows n bo arr tx log builder more records zones/\YL9 s t bs pl rows n bo arr tx log builder.
Proof.
intros M Dir G Snapshot addr FitKey Addr Run;pose proof Dir as(P&Name&Floor&DB&I&Cat).
pose proof G as(h&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yn in H;rewrite P in H;injection H as<-.
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&Cut& (Slot&Width&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcM addr(record_key_size row)a ->exists b len,YdF(YbC bs pl rows n log bo arr builder tx)tx b len/\YC b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YC;rewrite(YoB addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(D:YcW en hp tab segments records zones)by(exact(YuU s en hp tab segments records zones Entry Dir)).
assert(Snap:Ymr en hp bs pl rows n bo arr tx log builder segments records zones).
{ change(Ymr(Yj en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Entry;exact Snapshot. }
destruct(Snap)as(os&fs&B&Y&Group&Sep).
destruct(YeBT en fin hp tab segments records zones bs pl rows n bo arr tx log builder false row(Yq item)addr(n2w 1)rv D Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)ltac:(intros h xs ys B' Y' Gr' a Q;destruct(Covered a Q)as(b&len&R&C);exists b,len;auto)ltac:(intros xs ys B' Y' Gr';destruct(YqU en hp hp bs tx _ _ os fs xs ys _ _ B Y Group B' Y' Gr')as(<- & <-);exact Sep)Body)as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact(YuU fin t top tab more records zones Exit Final)|split]]].
- change(Ymr(Yj t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
- intros r Present;change(YSl(Yj t)bs pl rows n bo arr tx log builder r);rewrite Exit.
apply Retains.
+change(YSl(Yj en)bs pl rows n bo arr tx log builder r);rewrite Entry;exact Present.
+intro E.
pose proof(Ye9r s hp bs pl rows n bo arr tx log builder old fresh r Present Block Tx Gr)as InR.
assert(InI:List.In item fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror InR))))as R.
pose proof(proj1(proj1 Gr item(in_or_app _ _ _(or_intror InI))))as I'.
pose proof(Ya9 s hp hp r item(YaQ s hp r R) (YaQ s hp item I')E)as ->.
pose proof(Ye9w s bs pl rows n bo arr tx log builder item Present);change(Yau item=52)in Width;lia.
Qed.
End QauX.
Module QauY.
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
Import QN QT QaD Quu Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR Qab QaP Qfn QJ Qaf Qbk Qar8 Qeg.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QzR QjA QatH Qaf.
Local Abbreviation YhC:=(Yh0 false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Theorem YeBV {F}storage(s t:state 64 F)rv:let allocation:=Yh0 storage in code s=Yi ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->exists en fin value,reached allocation s setter en/\evaluate(setter,en)=(Some(panSem.Return value),fin) /\Yj t=Yj fin.
Proof.
intros allocation C Run;destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root allocation s)Run)as(vs&alloc&ls&YeBW&v&mid&last&Args&Look&Enter&Get&Post&Tail&End&Clock).
lazymatch type of Tail with evaluate(_,?st)=_=>change(evaluate(Ye0N storage,st)=(Some(panSem.Return rv),last))in Tail;change(reached allocation s(Ye0N storage)st)in Post end.
destruct storage;cbn[Ye0N Ye0M Yh guestFn_idx_start_account guestFn_idx_start_storage body]in Post,Tail.
all:repeat(let next:=fresh "u" in lazymatch type of Tail with evaluate(Seq ?p(Seq ?q ?rest),?st)=_=>destruct(YaE p(Seq q rest)st last rv eq_refl Tail)as(next&Step&Rest);pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Step))as Next;clear Tail Post Step;rename Next into Post,Rest into Tail end).
all:lazymatch type of Tail with evaluate(Seq ?call ?ret,?st)=_=>destruct(YaE call ret st last rv eq_refl Tail)as(next&Step&Return);pose proof(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))as Call end.
all:rewrite(return_state _ _ _ _ Return)in End.
all:destruct(Ydi _ _ None _ _ Step)as(p&l&rt&value&fin&E&Eval&Frame&_).
all:destruct E as(vals&A&L&Tick);rewrite(YJ _ _ C _ _ Call)in L;pose proof L as Original;lookup_merge_table_body L(Yh guestFn_htab_set).
all:eexists;exists fin,value;split;[|split;[exact Eval|exact(eq_trans End Frame)]].
all:eapply reached_child;[exact Call|eapply called_run;exists vals;split;[exact A|split;[rewrite(YJ _ _ C _ _ Call);exact Original|exact Tick]]].
Qed.
End QauY.
Module QauZ.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR Qab QaP QJ Qaf Qeg.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QzR Qb2 QjA Qav QatH Qaq QcC Qaf.
Local Abbreviation YhC:=(Yh0 false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QH8.
Definition YeBX(p:prog 64):=match p with|Call _ f(_::Var Local k::_)|DecCall _ _ f(_::Var Local k::_)_=>YJr f&&negb(bool_decide(k=strlit "kb")) |Call _ f _|DecCall _ _ f _ _=>YJr f|_=>false end.
Example fill_key_path_for storage:local_path_check(strlit "kb")YPr(Yh0 storage)=true/\ forallb(YaF YeBX YPr)(functions guestAst)=true/\ excludes_site YeBX YPr(Yh0 storage)=true.
Proof. destruct storage;vm_compute;repeat split;reflexivity. Qed.
Lemma YeBY args site:YN site(strlit "htab_set")args ->YeBX site=false ->exists dst tail,args=dst::Var Local(strlit "kb")::tail.
Proof.
intros Here;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];destruct args as[|dst[|key tail]];try discriminate;destruct key;try discriminate;destruct v;try discriminate;cbn[YeBX YJr];intros Eq;apply Bool.negb_false_iff in Eq;apply bool_decide_spec in Eq;subst;eauto.
Qed.
Theorem YeBZ {F}storage(s en:state 64 F)buf:let allocation:=Yh0 storage in code s=Yi ->Ya s(strlit "kb")buf ->reached allocation s setter en ->Ya en(strlit "key")buf.
Proof.
intros allocation C KB At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygi YGs(fun _=>false)YJr Decl Parents allocation s en setter C ltac:(destruct storage;reflexivity)ltac:(destruct storage;reflexivity)At eq_refl)as(site&caller&Site&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate|].
unfold YJr in Name;apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1(proj2(fill_key_path_for storage)))_ _ _ _ C(proj2(proj2(fill_key_path_for storage)))Site)as Ok.
destruct(YeBY args site Here Ok)as(dst&tail& ->).
assert(Mark:Ye7o site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(Ybkn _ _ _ _ s fill_routines_no_setter C(proj1(fill_key_path_for storage))_ _ Site Mark)as Slot.
destruct Enter as(vs&Args&Look&Tick);rewrite(YJ _ _ C _ _ Site)in Look.
destruct(Y2K _ _ _ Look)as(tab&key&val& -> &_&Key&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval caller dst);[|discriminate Args].
change(eval caller(Var Local(strlit "kb")))with(FLOOKUP(locals caller)(strlit "kb"))in Args.
unfold Ya in KB;rewrite Slot,KB in Args;destruct(extra.OPT_MMAP(eval caller)tail);[injection Args as _ ->_|discriminate Args];exact Key.
Qed.
End QauZ.
Module Qaua.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT.
Import lemmas.
Import Qau Qa8 Qat QaT.
Open Scope N_scope.
Import Parameters.
Import Qfw QU Qad Qhk Qe6 QQ Qae.
Import alignment.
Import QauH Qcw.
Theorem YeBa {F}(en z:state 64 F)hp r buf val rv owns:let protected:=Yvf owns buf in mapped en ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yau r<=60 ->YaD en hp r ->Yav protected r -> (forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->aligned 3 buf ->w2n buf+64<=dimword 64 ->Ya en(strlit "t")(Yq r) ->Ya en(strlit "key")buf ->Ya en(strlit "value")val ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),z) ->exists top arrays,Yn z top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YaD z top(YdP r arrays) /\Yav protected(YdP r arrays) /\ (YdP r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\ forall b len a,protected b len ->YC b len a ->memory z a=memory en a.
Proof.
intros protected M H A Limit Width Ready Apart Bounds Align Fit T K V Run.
assert(Gr:Yd6 en hp protected[r]).
{ split;[intros q[<-|[]];exact(conj Ready Apart)|intros q v[<-|[]] [<-|[]]Ne;congruence]. }
assert(Q:forall a,YcM buf(Yau r)a ->exists b len,YnU protected([]++[])b len/\YC b len a).
{ intros a KeyWord;destruct(Ycxk owns buf(Yau r)Width Align Fit a KeyWord)as(b&len&Region&In).
exists b,len;split;[left;exact Region|exact In]. }
destruct(Ycxt en z hp protected[]r[]buf val rv Gr ltac:(constructor;[intros[]|constructor])Bounds Q ltac:(lia)H A Limit M T K V Run)as(top&arrays&Hp&Al&Span&G&Kept).
destruct(proj1 G(YdP r arrays)(or_introl eq_refl))as(New&Frame).
exists top,arrays;split;[exact Hp|split;[exact Al|split;[exact Span|split;[exact New|split;[exact Frame|split]]]]].
+exact(Ye9k en z hp top protected[]r[]arrays buf val rv Gr ltac:(constructor;[intros[]|constructor])Bounds Q ltac:(lia)H A Limit M T K V Run G).
+intros b len a O Cell;apply(Kept b len a);[left;exact O|exact Cell].
Qed.
End Qaua.
Module Qaub.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat Qae Qa0 Qdi QaT Qbl QQ QG QJ Qaf QY Qab Qac QU Qad QT Qag QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qaru QOZ Qeg QaP Qag Qg0 Qaq Qcj QG QaJ Qyo Qav QasS QzR Qb2.
Local Abbreviation YhC:=(Yh0 false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QXj Qnk Qdo QatG QatI QoL Qbj Qba Qat Qag QatJ QauY QauZ Qaua Qe6 QkC QPZ QjA.
Example index_set_heap_observer:forallb(YaF YGs QkC.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem builder_index_setter_heap_range {F}storage(initial s en:state 64 F):let allocation:=Yh0 storage in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->YgH s ->reached allocation s setter en ->YgH en.
Proof.
intros allocation M Base Root Range At.
assert(Rel:YV5 allocation s 0).
{ intros p u args body ls sh w R;exact(Ywo initial M Base p u args body ls sh w(reached_trans _ _ _ _ _ _ Root R)). }
refine(YbdS allocation s 0(YJ _ _(proj1 M)_ _ Root) (eq_trans(YQU _ _ _ _ Root)Base)Rel YGs index_set_heap_observer Range ltac:(destruct storage;reflexivity)setter en At eq_refl(N.le_0_l _)).
Qed.
Example index_allocation_keeps_destination storage:forallb(Qag.entry_ok(Yag storage)YPr)(functions guestAst)=true/\ keeps_key(Yag storage)YPr(Yh0 storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.
Theorem builder_index_allocation_updates_row {F}storage(initial s t:state 64 F)hp r buf rv owns:let allocation:=Yh0 storage in let protected:=Yvf owns buf in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->Yau r<=60 ->YaD s hp r ->Yav protected r -> (forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->aligned 3 buf ->w2n buf+64<=dimword 64 ->Ya s(strlit "kb")buf ->FLOOKUP(globals s)(Yag storage)=Some(ValWord(Yq r)) ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->exists top arrays,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YaD t top(YdP r arrays) /\Yav protected(YdP r arrays) /\ (YdP r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\ forall b len x,owns b len ->YC b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros allocation protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(proj1 Ms)as C.
destruct(YeBV storage s t rv C Run)as(en&z&ret&Site&SetRun&End).
destruct(Ye0T storage s en C Site)as(tab&key&val&Table&T&K&V).
rewrite(proj2(Yai _ _(proj1(index_allocation_keeps_destination storage))_ _ _ _ C(proj2(index_allocation_keeps_destination storage))Site)),Name in Table;injection Table as<-.
pose proof(YeBZ storage s en buf C KB Site)as Arg.
destruct(YpP Ybjp allocation s en setter(w2n hp)setter_floor_checked C ltac:(destruct storage;vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h&Ptr&Grow&Limit).
destruct(builder_index_setter_heap_range storage initial s en M Base Root(ex_intro _ hp(conj H(conj Low(conj Max A))))Site)as(h' &P&_&_&Al).
rewrite Ptr in P;injection P as<-.
assert(Live:YaD en h r).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf8 s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbJ _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(YhM s hp _ _ _ _ Content L Wide b len Seg)as(_&_&B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Away.
apply(Ye7t storage s en hp buf Ms H Max KB Fit Site a);unfold YC in Cell;unfold YU in Away;lia. }
destruct(YeBa en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit Width Live Apart ltac:(intros b len O;specialize(Bounds b len O);lia)Align Fit T Arg V SetRun)as(top&arrays&Hp&Ag&Span&New&Away&Origin&Words).
exists top,arrays;split;[change(Yn(Yj t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|split;[|split;[exact Away|split]]]]].
- change(YaD(Yj t)top(YdP r arrays));rewrite End;exact New.
- destruct Origin as[Same|NewArrays];[left;exact Same|right;lia].
- intros b len x O Cell Outside;change(memory(Yj t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
apply(Ye7t storage s en hp buf Ms H Max KB Fit Site x);[specialize(Bounds b len(or_introl O));unfold YC in Cell;lia|exact Outside].
Qed.
Theorem YeBb {F}(initial s t:state 64 F)hp r buf rv owns:let protected:=Yvf owns buf in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YhC s ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->Yau r=28 ->YaD s hp r ->Yav protected r -> (forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->aligned 3 buf ->w2n buf+64<=dimword 64 ->Ya s(strlit "kb")buf ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) ->evaluate(YhC,s)=(Some(panSem.Return rv),t) ->exists top arrays,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YaD t top(YdP r arrays) /\Yav protected(YdP r arrays) /\ (YdP r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\ forall b len x,owns b len ->YC b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
exact(builder_index_allocation_updates_row false initial s t hp r buf rv owns M Base Root H A Low Max ltac:(lia)Ready Apart Bounds Align Fit KB Name Run).
Qed.
End Qaub.
Module Qauc.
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
Import QaX.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qbh Qau Qfw Qa0 Qa8 Qat.
Import alignment.
Import QcP QbG QbC.
Import alignment.
Import Qbb Ql5 Qf5 Qiy QUf.
Lemma YeBc {F}(s:state 64 F)hp r segments records zones more rs zs:YaD s hp r ->YuV segments records zones r ->Yp1 hp segments records zones more rs zs ->YuV more rs zs r.
Proof.
intros(Base&Width&Wide&Live)Sep(Ext&Records&Regions)b len W.
destruct(Sep b len W)as((p&n&P&L&H) &R&Z).
pose proof(YhM _ _ _ _ _ _ Live Base Wide b len W)as(_&_&Bound).
split;[exists p,n;auto|split].
- intros ad A;destruct(Records ad A);[apply R;assumption|right;lia].
- intros ad k q cap A Q;destruct(Regions q cap ltac:(exists ad,k;auto))as[(peer&j&Old&S)|Low];[exact(Z peer j q cap Old S)|right;lia].
Qed.
Theorem YeBd {F}(s t:state 64 F)hp(stop:word 64)bs pl rows n bo arr tx log builder segments records zones more rs zs:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->Yp1 hp segments records zones more rs zs ->w2n hp<=w2n stop ->w2n bs+80<=dimword 64 ->w2n tx+72<=dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->YoL s t bs 80 ->YoL s t tx 72 -> (forall old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall r b len a,List.In r(old++fresh) ->YV r b len ->YC b len a ->memory t a=memory s a) ->Ymr t stop bs pl rows n bo arr tx log builder more rs zs/\YL9 s t bs pl rows n bo arr tx log builder.
Proof.
intros owns(old&fresh&Block&Tx&Group&Sep)Grow Larger BF TF Dom Byte Bs TxF Keep.
destruct(Ye9v s t hp stop bs pl rows n bo arr tx log builder old fresh Block Tx Group Larger BF TF Dom Byte Bs TxF(Keep old fresh Block Tx Group))as(B&T&Gr).
split.
- exists old,fresh;split;[exact B|split;[exact T|split;[exact Gr|]]].
intros r In;exact(YeBc s hp r segments records zones more rs zs(proj1(proj1 Group r In))(Sep r In)Grow).
- exact(Ye9u s t hp stop bs pl rows n bo arr tx log builder old fresh Block Tx Group B T Gr(Ye9t s t tx TF TxF)).
Qed.
End Qauc.
Module QjQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDs Qau Qa8 Qat Qae Qaa QcP QbG Qa0 Qbh Qdi QaT Qbl Qcq QQ QG QJ Qaf Qab Qac QU QT Qag QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qaru QOZ Qeg QaP Qag QG QzR Qb2.
Local Abbreviation YhC:=(Yh0 false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QmV QXj QatG QatI QoL Qat Qag QatJ QauY QauZ Qe6 QkC QjA Qaub QIT QauQ QkK Qel QdB QqE QD2 Qiy QtZ Qauc Qf5 Ql5 Q6e QcA QUf.
Definition Yrr {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp(YdF(YbC bs pl rows n log bo arr region tx)tx)(old++fresh) ->exists r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) /\Yau r=28/\w2n arr+128<=w2n(Yq r) /\ YaD s hp r/\Yav(YOe bs tx(old++fresh))r/\Yav(fun b len=>b=buf/\len=64)r/\ YuV segments records zones r.
Lemma YeBe {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:Yrr s bs pl rows n bo arr tx log region buf segments records zones ->YFf s bs pl rows n bo arr tx log region buf.
Proof.
intros Indexed hp old fresh H Bl Tx Group.
destruct(Indexed hp old fresh H Bl Tx Group)as(r&Key&W&O&R&Apart&Scratch&_).
exists r;exact(conj Key(conj W(conj O(conj R(conj Apart Scratch))))).
Qed.
Example fill_preserves_account_directory:forallb(Qag.entry_ok(strlit "bal_accounts")YPr)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")YPr YhC=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeBf {F}(initial s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log buf rv:let region:=BuilderKeyBuffer buf in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YhC s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Ya3 s bs pl rows n bo arr tx log region ->Yrr s bs pl rows n bo arr tx log region buf segments records zones ->YcW s hp directory segments records zones ->Ymr s hp bs pl rows n bo arr tx log region segments records zones ->YxO segments buf 64 ->Ye9p records zones buf 64 ->evaluate(YhC,s)=(Some(panSem.Return rv),t) ->exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\ YcW t top directory more records zones/\Ymr t top bs pl rows n bo arr tx log region more records zones/\ Yrr t bs pl rows n bo arr tx log region buf more records zones/\YL9 s t bs pl rows n bo arr tx log region.
Proof.
intros region M Base Root Low Before Hi Align KB Group Index Dir Snapshot Covered(RecordAway&ListsAway)Run.
destruct Group as(h&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as<-.
destruct(Index hp old fresh(proj1 Dir)B T Gr)as(r&Global&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
set(pieces:=YeK s hp directory segments records zones).
set(pinned:=YOe bs tx(old++fresh)).
set(owns:=fun b len=>pinned b len \/pieces b len).
assert(Sep:Yav(Yvf owns buf)r).
{ intros b k c len[[O|Piece]|O]Seg.
- exact(Apart b k c len O Seg).
- destruct(SeparatedRanges c len Seg)as(Cover&Rows&Lists).
exact(YCS s hp directory segments records zones c len(proj2(proj2(proj2(proj2(proj2 Dir)))))Cover Rows Lists b k Piece).
- exact(Scratch b k c len O Seg). }
assert(Range:forall b k,Yvf owns buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|Piece]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L&W&Wide&Content);exact(YhM s hp _ _ _ _ Content L Wide b k Seg).
- exact(Yn1 s hp directory segments records zones Dir b k Piece).
- unfold sourceBase in Low;lia. }
destruct(YeBb initial s t hp r buf rv owns M Base Root(proj1 Dir)A ltac:(lia)Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia)KB Global Run)as(top&arrays&Ptr&Al&Span&New&Away&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
set(more:=Yw6 segments hp top).
assert(Shape:more=segments \/(more=Yqj segments hp top/\w2n hp+24<=w2n top))by(unfold more,Yw6;destruct(decide _);auto).
assert(Growth:Yp1 hp segments records zones more records zones).
{ split;[|split;[auto|intros b len Q;left;exact Q]].
intros b len S;destruct Shape as[->|(-> &_)];[exact S|left;exact S]. }
assert(GoalDir:YcW t top directory more records zones).
{ refine(Yp7 s t hp top directory segments more records zones Dir(path_mapped _ _ _ _ M Root)D Byte Ptr(proj1 Span)Shape(Yap _ _(proj1 fill_preserves_account_directory)(YhC,s)(YJ _ _(proj1 M)_ _ Root)(proj2 fill_preserves_account_directory)_ _ Run)_).
intros b len Piece a Cell;apply(Words b len a);[right;exact Piece|exact Cell|].
pose proof(YCS s hp directory segments records zones buf 64(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered RecordAway ListsAway b len Piece)as Out.
unfold YC in Cell;unfold YU in Out;lia. }
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros x[Bcell|[Tcell|(q&b&k&In&Seg&Cell)]].
- apply(Words(n2w 88)(w2n bs+80-88)x);[left;left;auto|unfold YC in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia|unfold YC in Bcell;lia].
- apply(Words tx 72 x);[left;right;left;auto|exact Tcell|unfold YC in Tcell;lia].
- apply(Words b k x);[left;right;right;exists q;auto|exact Cell|].
assert(Buf:YdF(YbC bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold YbC,region;cbn[builder_base YqX];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold YU in*;unfold YC in Cell;lia. }
assert(Kept:Ymr t top bs pl rows n bo arr tx log region more records zones/\YL9 s t bs pl rows n bo arr tx log region).
{ refine(YeBd s t hp top bs pl rows n bo arr tx log region segments records zones more records zones Snapshot Growth(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D Byte _ _ _).
- split;[exact D|intros a C;apply Keep;left;exact C].
- split;[exact D|intros a C;apply Keep;right;left;exact C].
- intros xs ys X Y All q b len a In Seg Cell.
destruct(YqU s hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-).
apply Keep;right;right;exists q,b,len;auto. }
exists top,more;split;[exact(proj1 Span)|split;[exact Growth|split;[exact GoalDir|split;[exact(proj1 Kept)|split;[|exact(proj2 Kept)]]]]].
intros h xs ys Ph B' T' Gr';unfold Yn in Ph;rewrite Ptr in Ph;injection Ph as<-.
destruct(YeBI s t bs tx hp top _ old fresh xs ys ltac:(lia)TL(proj1 Span)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists(YdP r arrays);split.
- rewrite(Yap _ _(proj1 fill_preserves_builder_index)(YhC,s)(YJ _ _(proj1 M)_ _ Root)(proj2 fill_preserves_builder_index)_ _ Run);exact Global.
- split;[exact Width|split;[exact Order|split;[exact New|split;[|split]]]].
+intros b len c k O Seg;exact(Away b len c k(or_introl(or_introl O))Seg).
+intros b len c k O Seg;exact(Away b len c k(or_intror O)Seg).
+exact(Y09 s t hp top directory segments records zones r(YdP r arrays)Dir SeparatedRanges New eq_refl Origin).
Qed.
End QjQ.
Module Qaud.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau QbO Qa8 Qat Qae Qa0 Qdi QaT Qbl Qcq QJ Qab QT QpS QR1.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qaru ProtectedGlobal QOZ QaP.
Import QauQ QhV Qay Qbb QjQ Qab.
Theorem YeBg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:let buf:=YD bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Ya3 s bs pl rows n bo arr tx log builder ->Yrr s bs pl rows n bo arr tx log builder keybuf segments records zones ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->Yrr t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&Catalog).
pose proof(QhV.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold Yn in Ph;rewrite Globals,H in Ph;injection Ph as<-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a[Bound|[Bound|(q&b&len&R&Seg&Cell)]];apply Around.
- unfold YC in Bound;lia.
- unfold YC in Bound;lia.
- pose proof(proj2(proj1 Gr q R)_ _ _ _ Region Seg);unfold YU,buf in*;unfold YC in Cell;lia. }
destruct(YeBI s t bs tx hp hp _ old fresh xs ys ltac:(lia)TL(N.le_refl _)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf8 s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Ydo s hp r b len Ready Seg);unfold YC in Cell;right;lia.
Qed.
End Qaud.
Module QWZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDs Qau Qa8 Qat Qae QcP QbG Qa0 Qdi QaT Qbl Qcq QQ QJ Qab QU QT QpS QR1.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qaru Q8G ProtectedGlobal QOZ QaP.
Import QauQ QjQ Qab.
Lemma YeBh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Yj t=Yj s ->Yrr s bs pl rows n bo arr tx log builder buf segments records zones ->Yrr t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(Yrr(Yj t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.
Theorem YeBi {F}(s t:state 64 F)p buf bs pl rows n bo arr tx log segments records zones:YBH p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yrr s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones ->evaluate(p,s)=(None,t) ->Yrr t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones.
Proof.
intros Piece M K Low Hi Group Index Run.
destruct Group as(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&Catalog).
destruct(YMq s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(Loc&Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(YuO k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr(BuilderKeyBuffer buf)tx buf eq_refl Hi)as(base0&size0&Cover&Bl&Bh).
assert(Region:YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
intros h xs ys Ph B' T' Gr';unfold Yn in Ph;rewrite Same,H in Ph;injection Ph as<-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a[Bound|[Bound|(q&b&len&R&Seg&Cell)]];apply Around.
- unfold YC in Bound;lia.
- unfold YC in Bound;lia.
- pose proof(proj2(proj1 Gr q R)_ _ _ _ Region Seg);unfold YU in*;unfold YC in Cell;lia. }
destruct(YeBI s t bs tx hp hp _ old fresh xs ys ltac:(lia)TL(N.le_refl _)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Same|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yf8 s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Scratch buf 64 b len(conj eq_refl eq_refl)Seg).
unfold YU in*;unfold YC in Cell;lia.
Qed.
End QWZ.
Module Qaue.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf Qag QbY Qab Qbh Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG Qcq QauI QcA QatJ Qb2.
Import QjQ.
Theorem YeBj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav external item) ->Yrr s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yrr t bs pl rows n bo arr tx log builder buf next records zones/\ (exists hp top r,Yn s hp/\Yn t top/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) /\ FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) /\ YaD s hp r/\YaD t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
destruct G as(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&B&Y&ND&Gr&Bounds).
destruct(Index hp old fresh H B Y Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
set(extra:=fun b len=>YV r b len \/external b len).
assert(Extra:forall h,Yn s h ->forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P b len[Segment|Other];[|exact(BoundsExternal h P b len Other)].
unfold Yn in P;rewrite H in P;injection P as<-.
destruct Ready as(L&_&Wide&Content);exact(YhM s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])xs ->List.Forall2(YaV s tx)tx_rows ys ->Yd6 s h owns(xs++ys) ->forall item,List.In item(xs++ys) ->Yav extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k[Segment|Other]Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(YqU s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len(or_intror(or_intror(ex_intro _ item(conj In Field))))Segment)as Separate'.
unfold YU in*;tauto. }
assert(Orig:Ya3 s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(YaV s bs)(block_rows++[YaJ])xs ->List.Forall2(YaV s tx)tx_rows ys ->Yd6 s h owns(xs++ys) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/exists q,List.In q(xs++ys) /\Yq q<>tab/\YV q b len) /\YC b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b&len&R&W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(Ye9l s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top&os&fs&P&Align&Hi&Bo&Tf&Full&Grow&Keep&_).
assert(SameName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(exact(Yap _ _(proj1 fill_preserves_builder_index) (Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
assert(ReadyAtExit:YaD t top r).
{ pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Content(Grow hp H)W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x(or_intror(or_introl Seg))Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold Yn in P';rewrite P in P';injection P' as<-.
destruct(YqU t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- now rewrite SameName.
- split;[exact Width|split;[exact Order|split]].
+exact ReadyAtExit.
+split;[|split;[exact Scratch|]].
*intros b len c k Own Seg;destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- destruct(proj2(proj1 Full q In)c k b len(or_intror(or_introl Seg))Sq);unfold YU;auto.
*intros b len Piece;destruct(SeparatedRanges b len Piece)as((p&size&Owned&L&U) &Away).
split;[exists p,size;auto|exact Away].
Qed.
Theorem YeBk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yav external item) ->Yrr s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yrr t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
exact(proj1(YeBj s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run)).
Qed.
Theorem YeBl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp owns(old++fresh) ->forall a,YcM key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YC b len a) ->Yrr s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yrr t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(YeBk s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones(fun _ _=>False)G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W].
Qed.
End Qaue.
Module Qauf.
Import Qas.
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
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf QbY Qab Qay Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG QeF QbC Qcq QhV Qay.
Import alignment.
Import QdB QjQ QWZ Qaue.
Theorem YeBm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments next records zones:mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->Yrr s bs pl rows n bo arr tx log builder keybuf segments records zones -> (forall b len,segments b len ->next b len) ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yec 40 "k",s)=(None,t) ->Yrr t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
pose proof G as(hp&old&fresh&_&_&_&BsFit&TxFit&Bs&Ts&Block&Tx&_&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcM addr(record_key_size row)a ->exists b len,YdF(YbC bs pl rows n log bo arr builder tx)tx b len/\YC b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YC;rewrite(YoB addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:Yrr en bs pl rows n bo arr tx log builder keybuf segments records zones)by(exact(YeBh s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(YeBh fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(YeBl en fin bs pl rows n bo arr tx log builder false row(Yq item)addr(n2w 1)rv keybuf segments next records zones Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)_ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b&len&R&C);exists b,len;auto.
Qed.
End Qauf.
Module Qxu.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV Qac QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QhV Qabu Qcq Qay QDn QtZ QdB Qiy QqE QauV QauX Qf5 Qaud QjQ Qauf QUf QcP QbG.
Theorem YeBn {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:let buf:=YD bs in mapped s ->YcW s hp tab segments records zones ->Ya3 s bs pl rows n bo arr tx log builder ->Yrr s bs pl rows n bo arr tx log builder keybuf segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->YxO segments buf 52 ->Ye9p records zones buf 52 ->evaluate(getcode,s)=(Some(panSem.Return rv),t) ->exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\YcW t top tab more records zones/\ Ymr t top bs pl rows n bo arr tx log builder more records zones/\Ya3 t bs pl rows n bo arr tx log builder/\ Yrr t bs pl rows n bo arr tx log builder keybuf more records zones/\YL9 s t bs pl rows n bo arr tx log builder/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
pose proof Dir as(P&_);pose proof G as(h&old&fresh&H&Al&High&BsFit&TxFit&Rest);unfold Yn in H;rewrite P in H;injection H as<-.
refine(YeBR s t hp tab segments records zones buf rv(fun x stop more=>Ymr x stop bs pl rows n bo arr tx log builder more records zones/\ Ya3 x bs pl rows n bo arr tx log builder/\ Yrr x bs pl rows n bo arr tx log builder keybuf more records zones/\YL9 s x bs pl rows n bo arr tx log builder/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a))M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(fun _ _ _=>eq_refl)))))_ _ Run).
- intros x y stop more Grow Data Dom Byte(Snap&Gr&Ix&Retained&Earlier).
assert(Keep:YdV x y(w2n buf)52)by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(Ye9z x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia)Dom Byte Keep)as(Tables&Retains).
split;[exact Tables|].
split.
+exact(Y67 x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+split.
*exact(YeBg x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y67 s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(YeBg s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Ye9z s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)as(TablesU&Retained).
destruct(YeBU u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu TablesU Fit Key Mark)as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+exact(proj1(Yd6M u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+split.
*exact(YeBm u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu(proj1 Progress)Fit Key Mark).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- intros a L E.
destruct(Yd6M u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&Words).
assert(Prefix:YdF(YbC bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbC;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem YeBo {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:let buf:=YD bs in mapped s ->YcW s hp tab segments records zones ->Ya3 s bs pl rows n bo arr tx log builder ->Yrr s bs pl rows n bo arr tx log builder keybuf segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->YxO segments buf 52 ->Ye9p records zones buf 52 ->evaluate(getcode,s)=(Some(panSem.Return rv),t) ->exists top more,w2n hp<=w2n top/\Yp1 hp segments records zones more records zones/\YcW t top tab more records zones/\ Ymr t top bs pl rows n bo arr tx log builder more records zones/\Ya3 t bs pl rows n bo arr tx log builder/\ Yrr t bs pl rows n bo arr tx log builder keybuf more records zones/\YL9 s t bs pl rows n bo arr tx log builder.
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
destruct(YeBn s t hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv M Dir G Index Snapshot Sk Lo End Early Covered Away Run)as(top&more&Span&Growth&Final&Tables&Stable&Ix&Write&_).
exists top,more;exact(conj Span(conj Growth(conj Final(conj Tables(conj Stable(conj Ix Write)))))).
Qed.
End Qxu.
Module Qaug.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import list.
Local Opaque guestAst.
Import Qeg QcC Qav QatS QbV Qdc QdV QaW.
Definition YeBp(storage:bool):list(exp 64):=if storage then[RField 1(loc "sl");Const(n2w 40);loc "idx"]else[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"].
Definition YeBq storage:=Call(Some(None,None))(strlit "bal_list_remove_idx")(YeBp storage).
Definition YeBr(p:prog 64):=match p with|Dec n _ _(Dec ptr _ _(Dec i _ _(Seq(While _(Seq(If _(Seq(If _(Call _ f _)_)_)_)_) ) (panLang.Return _))))=>bool_decide(n=strlit "n" /\ptr=strlit "p" /\i=strlit "i" /\f=strlit "memcpy") |_=>false end.
Definition YeBs(f:funname):=bool_decide(f=strlit "bal_list_remove_idx").
Example removal_callers_checked:forallb(Yrn YeBr YeBs)(functions guestAst)=true/\ forallb(YaF(Yip YeBr(fun _=>false))(fun _=>true))(functions guestAst)=true/\ (YeM(QdV.invokes_name(strlit "bal_list_remove_idx"))Yba= [YeBq true;YeBq false] \/YeM(QdV.invokes_name(strlit "bal_list_remove_idx"))Yba=[YeBq false;YeBq true]).
Proof. vm_compute;split;[reflexivity|split;[reflexivity|first[left;reflexivity|right;reflexivity]]]. Qed.
End Qaug.
Module Q47.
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
Import Qaug Qdc QaDt QaX QbV QJ QN QT Qab.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YeBt(storage:bool):=if storage then strlit "sl" else strlit "m".
Definition YeBu(storage:bool):exp 64:=if storage then loc "t" else Var Global(strlit "bal_accounts").
Definition YeBv(storage:bool):exp 64:=if storage then loc "slot" else loc "addr".
Definition YeBw:prog 64:=panLang.Return(Const(n2w 0)).
Definition YeBx storage:=If(Cmp Equal(RField 0(Var Local(YeBt storage)))(Const(n2w 0)))YeBw Skip.
Definition YeBy(storage:bool):=if storage then Seq(If(Cmp Equal(panLang.Load One(Op Add[RField 1(loc "sl");Const(n2w 8)]))(Const(n2w 0))) (Call(Some(None,None))(strlit "htab_del")[loc "t";loc "slot"])Skip)YeBw else YeBw.
Definition YeBz storage:=Seq(YeBq storage)(YeBy storage).
Definition YeC0 storage:=Seq(YeBx storage)(YeBz storage).
Definition YeC1 storage:=DecCall(YeBt storage)(Comb[One;One])(strlit "htab_get")[YeBu storage;YeBv storage](YeC0 storage).
Definition YeC2:=[binding_tail;seq_second;seq_first].
Definition YeC3 storage(p:prog 64):=match p with|Call _ f[panLang.Load _ _;_;_]=>negb storage&&bool_decide(f=strlit "bal_list_remove_idx") |Call _ f[RField _ _;_;_]=>storage&&bool_decide(f=strlit "bal_list_remove_idx") |_=>false end.
Example removal_route_checked storage:unique_route YeC2(YeC3 storage)(YeC1 storage)(YeBq storage) /\scope_route YeC2(YeC3 storage)Yba.
Proof. destruct storage;vm_compute;repeat split;reflexivity. Qed.
End Q47.
Module Qauh.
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
Import Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import Qaf.
Import list.
Local Opaque guestAst.
Import Qeg Qav QatS Qdc Q47 Qat2 Qbp Qaf.
Definition YeC4(p:prog 64):=match p with|DecCall _ _ f[Var Global tab;Var Local arg]_=>bool_decide(f=strlit "htab_get" /\tab=strlit "bal_accounts" /\arg=strlit "addr") |_=>false end.
Definition YeC5 f:=Ye7B f&&negb(existsb(fun k=>bool_decide(k=f))(strlit "bal_ensure_account"::Ye79)).
Example directory_lookup_excluded:forallb(YaF YeC4 YeC5)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeC6 {F} dst sh args tail(s t:state 64 F)q:code s=Yi ->excludes_site YeC4 YeC5 tail=true ->reached(DecCall dst sh(strlit "htab_get")args tail)s q t ->YeC4 q=true ->t=s.
Proof.
intros C Safe At Mark;destruct(Ya5 _ _ _ _ At)as[(_&E)|(p&u&Edge&More)];[congruence|].
assert(Cu:code u=Yi)by(eapply YJ;[exact C|eapply reached_child;[apply reached_root|exact Edge]]).
assert(X:excludes_site YeC4 YeC5 p=true).
{ inversion Edge;subst;[eapply YeP;[exact directory_lookup_excluded|exact C|eassumption|reflexivity]|assumption]. }
pose proof(YaU _ _ directory_lookup_excluded _ _ _ _ Cu X More);congruence.
Qed.
Definition first_tail(p:prog 64):=match p with DecCall _ _ _ _ next=>next|_=>Skip end.
Local Abbreviation ensure:= (Yh guestFn_bal_ensure_account).
Lemma YeC7 {F} root(s t:state 64 F)q key:List.In root Y20 ->code s=Yi ->Ya s(strlit "addr")key ->reached root s q t ->(q=ensure \/q=YeC1 false) ->Yj t=Yj s/\Ya t(strlit "addr")key.
Proof.
intros V C Key At Which.
assert(Mark:YeC4 q=true)by(destruct Which as[->| ->];reflexivity).
assert(Tail:excludes_site YeC4 YeC5(first_tail root)=true)by(destruct V as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
assert(Entry:root=YeC1 false \/root=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](first_tail root))by(destruct V as[<-|[<-|[<-|[<-|[]]]]];first[left;reflexivity|right;reflexivity]).
destruct Entry as[->|R].
- assert(E:t=s)by(eapply YeC6;[exact C|exact Tail|exact At|exact Mark]);subst;auto.
- remember(first_tail root)as tail;clear Heqtail;subst root.
destruct(Ya5 _ _ _ _ At)as[(E&_)|(p&u&Edge&More)];[subst q;discriminate Mark|].
assert(Cu:code u=Yi)by(eapply YJ;[exact C|eapply reached_child;[apply reached_root|exact Edge]]).
inversion Edge;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vals&Args&Look&Tick)end.
change(extra.OPT_MMAP(eval s)[loc "addr"]=Some vals)in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(loc "addr")=Some(ValWord key))in Key;rewrite Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(ensure,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of More with reached(DecCall ?dst ?sh _ ?args ?body) ?en _ _=>assert(E:t=en)by(exact(YeC6 dst sh args body en t q Cu eq_refl More Mark))end;subst t;split;reflexivity.
+pose proof(YaU _ _ directory_lookup_excluded _ _ _ _ Cu Tail More);congruence.
Qed.
End Qauh.
Module Qaui.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qae Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import QCh QqE QaP Qate Qauh Qat2 Q47.
Theorem YeC8 {F} root(s t:state 64 F)q frame:List.In root Y20 ->code s=Yi ->Ye8c s frame ->reached root s q t -> (q=Yh guestFn_bal_ensure_account \/q=YeC1 false) ->Ye8c t frame.
Proof.
intros V C(hp&tab&key&segments&regions&H&A&Hi&Lo&Name&Key&I&Bounds&Query&Fit&Bound&Away&Coverage)At Which.
destruct(YeC7 root s t q key V C Key At Which)as(Fr&K).
exists hp,tab,key,segments,regions;split;[change(Yn(Yj t)hp);rewrite Fr;exact H|split;[exact A|split;[exact Hi|split;[exact Lo|split]]]].
- change(FLOOKUP(globals(Yj t))(strlit "bal_accounts")=Some(ValWord tab));rewrite Fr;exact Name.
- split;[exact K|split;[change(Yov(Yj t)hp tab 20 24 segments(fun u=>YGZ u regions));rewrite Fr;exact I|]].
exact(conj Bounds(conj Query(conj Fit(conj Bound(conj Away Coverage))))).
Qed.
End Qaui.
Module Qauj.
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
Import QN QT Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import list.
Local Opaque guestAst.
Import Qeg QatS QbV QaDt QaX Qarr QUA.
Definition YeC9:=Dec(strlit "l")One(Yj8(strlit "ad")24)Ye3v.
Definition nonce_route:=[binding_tail;declaration_tail].
Definition YeCA(p:prog 64):=match p with|Dec n _ _(Dec ptr _ _(Dec i _ _(Seq(While _ _) (DecCall _ _ f[Var Local _;Const sz]_))))=>bool_decide(n=strlit "n" /\ptr=strlit "p" /\i=strlit "i" /\f=strlit "lst_push" /\w2n sz=16) |_=>false end.
Example nonce_route_checked:unique_route nonce_route YeCA(Yh guestFn_add_nonce_change)Ye3v/\scope_route nonce_route YeCA Yba.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qauj.
Module Qauk.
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
Import QN QT QU QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb Qrl QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import Qaf.
Import list.
Local Opaque guestAst.
Import Qeg QatS Qdc QaDt QaX QG Qarr Qef Qauj Qat2.
Theorem YeCB {F} root(start before caller:state 64 F)l:List.In root Y20 ->code start=Yi ->reached QG.entry_call start root before ->reached root before Ye3v caller ->Ya caller(strlit "l")l ->exists en fin ad,reached root before(Yh guestFn_bal_ensure_account)en/\ evaluate(Yh guestFn_bal_ensure_account,en)=(Some(panSem.Return(ValWord ad)),fin) /\ Yj caller=Yj fin/\Yl fin ad 24=Word l.
Proof.
intros V C Enter Here L.
assert(Scope:scope_route nonce_route YeCA root)by(destruct V as[<-|[<-|[<-|[<-|[]]]]];vm_compute;repeat split;reflexivity).
destruct(Ybl1 _ _ _ _ _ _ _ _(proj1 nonce_route_checked)Scope C Enter Here)as(x&X&p&a&D&Bind&q&b&E&DecStep&Id&End).
change(Some YeC9=Some p)in D;injection D as<-.
change(Some Ye3v=Some q)in E;injection E as<-;subst b.
unfold YeC9 in DecStep;inversion DecStep;subst.
match goal with H:eval _ _=Some ?v|- _=>unfold Ya in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;change(Some v=Some(ValWord l))in L;injection L as ->end.
change(child_run(DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]YeC9)x YeC9 a)in Bind.
inversion Bind;subst.
all:match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as Ent;destruct H as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YJ _ _(YJ _ _ C _ _ Enter)_ _ X)in Look end.
all:assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity);rewrite Decl in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
- discriminate Look.
- injection Look as<- _ Ty;destruct val as[[ad]| |];try discriminate Ty.
match goal with H:eval ?u _=Some(ValWord l) |- _=>destruct(YMJ u(strlit "ad")24 l H)as(other&A&Slot)end.
unfold Ya in A;cbn[set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE in A;injection A as<-.
eexists _,_,_;split;[eapply reached_child;[exact X|eapply bound_run;exact Ent]|split;[eassumption|split;[reflexivity|exact Slot]]].
Qed.
End Qauk.
Module Qaul.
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
Import QQ Qae Qbb Qrl QaP Qvd QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import QY.
Local Opaque guestAst.
Import QG QqE Qatb QaP Qvd Qatd Qauk Qat2 Qarr.
Theorem YeCC {F} root(start before:state 64 F)frame:List.In root Y20 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root before -> (forall en,reached root before(Yh guestFn_bal_ensure_account)en ->Ye8a en frame) ->forall u l,reached root before Ye3v u ->Ya u(strlit "l")l ->forall h,Yn u h ->Ye3w u l h frame.
Proof.
intros Root M B Enter Directory u l At L h Ptr.
destruct(YeCB root start before u l Root(proj1 M)Enter At L)as(en&fin&ad&Here&Run&Fr&Slot).
destruct(Directory en Here)as(hp&accounts&key&segments&residents&H&A&Hi&Lo&Table&Key&I&Bounds&Query&Fit&Bound&Away).
destruct(Ye8Y start en fin hp accounts key ad segments residents M B(reached_trans _ _ _ _ _ _ Enter Here)H A Hi Lo Table Key I Bounds Query Fit Run)as(next&more&regions&P&Align&Room&Ext&Sized&Index& (_&Nonce&_) &G).
assert(P':Yn u next)by(change(Yn(Yj u)next);rewrite Fr;exact P).
unfold Yn in Ptr,P';rewrite Ptr in P';injection P' as<-.
destruct(Ye3z fin regions ad 24 16 l h frame Nonce Slot)as(data&n&cap&Before&Layout).
- intros x X;specialize(Bound x X);lia.
- intros x X b len R;destruct G as[->|(stop&Size& ->)];[exact(Away x X b len R)|].
destruct R as[R|(-> & ->)];[exact(Away x X b len R)|left;exact(Bound x X)].
- exists data,n,cap;change(YCQ(Yj u)l data h n cap 16 frame);rewrite Fr;exact Layout.
Qed.
End Qaul.
Module Qaum.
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
Import QN QT QU Qdc Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR Qab QaP QJ Qaf QasX Qaq QatS QdV QaW Qav QcC QbV QatT Qat2.
Definition storage_upsert(p:prog 64):=match p with|DecCall _ _ f[Var Local _;_;_]_=>bool_decide(f=strlit "lst_upsert_idx")|_=>false end.
Example storage_upsert_closed:forallb(YaF storage_upsert Ye7B)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeCD root:List.In root Y20 ->excludes_site(Yip Ye8H(fun _=>false))(fun _=>true)root=true/\Ye8H root=false/\ excludes_site storage_upsert Ye7B root=true/\ List.Forall(fun p=>exists kind,p=Y6D kind)(collect_sites(QdV.invokes_name(strlit "lst_upsert_idx"))root).
Proof.
intros[<-|[<-|[<-|[<-|[]]]]];repeat split;try reflexivity;repeat constructor;first[exists BalanceRow;reflexivity|exists CodeRow;reflexivity].
Qed.
Theorem YeCE {F} root(before en:state 64 F)l:List.In root Y20 ->code before=Yi ->reached root before(Yh guestFn_lst_upsert_idx)en ->Ya en(strlit "l")l ->exists kind caller,reached root before(Y6D kind)caller/\eval caller(Ye8G kind)=Some(ValWord l) /\ Ya en(strlit "esz")(n2w(row_width kind)) /\Yj en=Yj caller/\kind<>StorageRow.
Proof.
intros Root C At L;pose proof(YeCD _ Root)as(Safe&Off&NoStorage&Sites);destruct upsert_entry_checked as(D&Parents).
destruct(Ygi Ye8H(fun _=>false)Ye8I D Parents root before en _ C Safe Off At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Mark:QdV.invokes_name(strlit "lst_upsert_idx")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(Yc3 _ _ _ _ _ C Visit Mark)as Member.
assert(Kind:exists kind,site=Y6D kind).
{ apply in_app_or in Member;destruct Member as[Own|Global].
- rewrite List.Forall_forall in Sites;exact(Sites site Own).
- assert(All:List.In site(YeM(QdV.invokes_name(strlit "lst_upsert_idx"))Yba))by(apply in_or_app;right;exact Global).
pose proof upsert_calls_checked as AllKinds;rewrite List.Forall_forall in AllKinds;exact(AllKinds site All). }
destruct Kind as(kind& ->).
assert(K:kind<>StorageRow)by(intro E;subst kind;pose proof(YaU storage_upsert Ye7B storage_upsert_closed root before _ caller C NoStorage Visit)as Abs;discriminate Abs).
change(strlit "lst_upsert_idx"=strlit "lst_upsert_idx" /\[Ye8G kind;Const(n2w(row_width kind));loc "idx"]=args)in Here;destruct Here as[_<-].
cbn[extra.OPT_MMAP]in A;destruct(eval caller(Ye8G kind))as[v|]eqn:Arg in A;[|discriminate A];destruct(eval caller(loc "idx"))as[idx|]in A;[injection A as<-|discriminate A].
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Visit),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
change(Some v=Some(ValWord l))in L;injection L as ->.
exists kind,caller;repeat split;try assumption;reflexivity.
Qed.
End Qaum.
Module Qaun.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfR Qab Qvd QaP QQ Qae QJ QatS Qav QcC Qat2 QatV Qaum Qatd QatU QG Qac.
Theorem YeCF {F} root(start before:state 64 F)frame:List.In root Y20 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root before -> (forall en,reached root before(Yh guestFn_bal_ensure_account)en ->Ye8a en frame) ->forall width,width=24 \/width=40 ->forall u l,reached root before(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "esz")(n2w width) ->forall hp,Yn u hp ->exists data count cap,YCQ u l data hp count cap width frame.
Proof.
intros Root M B Enter Directory width Width u l Here L W hp Ptr.
destruct(YeCE root before u l Root(proj1(path_mapped _ _ _ _ M Enter))Here L)as(kind&caller&At&Arg&Size&Fr&Kind).
assert(Eq:width=row_width kind).
{ unfold Ya in W,Size;rewrite W in Size;injection Size as E;destruct Width as[->| ->];destruct kind;try reflexivity;discriminate E. }
subst width;assert(Safe:excludes_site(Yip Ye8L Ye8M)(fun _=>true)root=true/\Ye8L root=false)by(destruct Root as[<-|[<-|[<-|[<-|[]]]]];split;reflexivity).
pose proof(Ye8K kind caller l Arg)as Src.
destruct kind;[| |contradiction];destruct Src as(ad&Ad&Slot).
- destruct(Ye8b root start before caller(Y6D BalanceRow)frame ad 16 40 l M B Enter(proj1 Safe)(proj2 Safe)Directory At eq_refl Ad(or_introl(conj eq_refl eq_refl))Slot)as(h&data&n&cap&P&Order&Layout).
assert(P':Yn u h)by(change(Yn(Yj u)h);rewrite Fr;exact P);unfold Yn in Ptr,P';rewrite Ptr in P';injection P' as<-;exists data,n,cap;change(YCQ(Yj u)l data hp n cap 40 frame);rewrite Fr;exact Layout.
- destruct(Ye8b root start before caller(Y6D CodeRow)frame ad 32 24 l M B Enter(proj1 Safe)(proj2 Safe)Directory At eq_refl Ad(or_intror(conj eq_refl eq_refl))Slot)as(h&data&n&cap&P&Order&Layout).
all:assert(P':Yn u h)by(change(Yn(Yj u)h);rewrite Fr;exact P);unfold Yn in Ptr,P';rewrite Ptr in P';injection P' as<-;exists data,n,cap;change(YCQ(Yj u)l data hp n cap 24 frame);rewrite Fr;exact Layout.
Qed.
End Qaun.
Module Qauo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat2 Qat4 QOZ Q4J Qarr Qarm QIa Qdo QU QQ Qac QN QT QJ QY QaP Qad Qae.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qau.
Import Parameters.
Import Qcz Qate Qatd Qaul Qaun QG Qdo QasT QasU QasV Qarn Qaro Qeg.
Theorem YeCG {F}(start b u z:state 64 F)frame f(vs:list(panSem.v 64))cmd ls rt rv hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybs b ->List.In f Ye79 ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Ybs b cmd u ->Yn u hp ->w2n hp<=w2n Yy -> (forall en,reached cmd u(Yh guestFn_bal_ensure_account)en ->Ye8c en frame) -> (forall en,reached cmd u(Yh guestFn_bal_list_remove_idx)en ->Ye3W en frame) ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->forall a,cells frame a ->memory z a=memory u a.
Proof.
intros M B Enter Names Look At H Hi Directory Remove Run.
pose proof(path_mapped _ _ _ _ M Enter)as Mb;pose proof(path_mapped _ _ _ _ Mb At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Enter At)as Root.
assert(V:List.In cmd Y20).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];cbn[Y20 map List.In];tauto. }
assert(Read:forall en,reached cmd u(Yh guestFn_bal_ensure_account)en ->Ye8a en frame)by(intros en Here;apply Ye8d;apply Directory;assumption).
assert(Ensure:forall en fin ret,reached cmd u(Yh guestFn_bal_ensure_account)en ->evaluate(Yh guestFn_bal_ensure_account,en)=(Some(panSem.Return ret),fin) ->forall a,cells frame a ->memory fin a=memory en a).
{ intros en fin ret Here;exact(Ye8e start en fin frame ret M B(reached_trans _ _ _ _ _ _ Root Here)(Directory en Here)). }
destruct(Ye7G cmd V)as(_&_&_&Safe&_).
assert(Floor:forall q en,reached cmd u q en ->Ye8P q=true ->exists h,Yn en h/\w2n hp<=w2n h<=w2n Yy).
{ intros q en Here Obs;exact(YpP Ye8P cmd u en q(w2n hp)builder_list_observed(proj1 Mu)Safe(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Here Obs). }
assert(Push:forall width,width=24 \/width=40 ->forall en fin ret l idx,reached cmd u(Yh guestFn_lst_upsert_idx)en ->Ya en(strlit "l")l ->Ya en(strlit "idx")idx ->Ya en(strlit "esz")(n2w width) ->evaluate(Yh guestFn_lst_upsert_idx,en)=(Some(panSem.Return ret),fin) ->Ye3b en fin width frame ret).
{ intros width W en fin ret l idx Here L I Size Eval;destruct(Floor _ en Here eq_refl)as(h&Ptr&Grow&Top).
destruct(YeCF cmd start u frame V M B Root Read width W en l Here L Size h Ptr)as(d&n&cap&Layout).
exact(Ye03 en fin l d h n cap width frame idx ret(path_mapped _ _ _ _ Mu Here)Ptr Top L Size I Layout Eval). }
assert(Nonce:forall en l,reached cmd u Ye3v en ->Ya en(strlit "l")l ->exists h,Yn en h/\w2n h<=w2n Yy/\Ye3w en l h frame).
{ intros en l Here L;destruct(Floor _ en Here eq_refl)as(h&Ptr&Grow&Top);exists h;exact(conj Ptr(conj Top(YeCC cmd start u frame V M B Root Read en l Here L h Ptr))). }
pose proof(reached_root cmd u)as Self;destruct Names as[<-|[<-|[<-|[<-|[]]]]].
- lookup_merge_table_body Look(Yh guestFn_add_balance_change).
destruct(Ye5T b u(proj1 Mb)At)as(payload&Value&Shape).
exact(Ye3h _ u u z frame payload rv(proj1 Mu)Self Value Shape Ensure(Push 40(or_intror eq_refl))Run).
- lookup_merge_table_body Look(Yh guestFn_add_nonce_change).
destruct(Ye5W b u(proj1 Mb)At)as(idx&val&Id&N).
exact(Ye3y _ u u z frame idx val rv Mu Self Id N Ensure Nonce Run).
- lookup_merge_table_body Look(Yh guestFn_add_code_change).
destruct(Ye5Z b u(proj1 Mb)At)as(c&n&C&Nn).
exact(Ye3e _ u u z frame c n rv(proj1 Mu)Self C Nn Ensure(Push 24(or_introl eq_refl))Run).
- lookup_merge_table_body Look(Yh guestFn_bal_remove_change).
refine(Ye3Y _ u z frame rv(or_introl eq_refl) (proj1 Mu)Remove _ Run).
intros en fin Here;exact(False_rect _(Ye7H _ u en V(proj1 Mu)Here)).
Qed.
End Qauo.
Module Qaup.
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
Import Qaug QaDt QaX Q0V QGI QG QJ Qaf QN QT QU QwA Qab.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q47 QbH.
Lemma YeCH {F} p q(s t:state 64 F):q<>p ->child_run(Seq p q)s p t ->s=t.
Proof. intros Other E;inversion E;subst;congruence. Qed.
Lemma YeCI {F} p q(s t:state 64 F):p<>q ->child_run(Seq p q)s q t ->evaluate(p,s)=(None,t).
Proof. intros Other E;inversion E;subst;congruence. Qed.
Theorem YeCJ {F} root storage(start before caller:state 64 F)ptr:scope_route YeC2(YeC3 storage)root ->code start=Yi ->reached QG.entry_call start root before ->reached root before(YeBq storage)caller ->eval caller(RField 1(Var Local(YeBt storage)))=Some(ValWord ptr) ->exists x en ret tab key,reached root before(YeC1 storage)x/\ eval x(YeBu storage)=Some(ValWord tab) /\eval x(YeBv storage)=Some(ValWord key) /\ reached root before(Yh guestFn_htab_get)en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Yj en=Yj x/\ evaluate(Yh guestFn_htab_get,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),ret) /\Yj caller=Yj x.
Proof.
intros Scope C Enter Here Read.
destruct(Ybl1 _ _ _ _ _ _ _ _(proj1(removal_route_checked storage))Scope C Enter Here)as(x&X&p&a&D&Bind&q&b&E&SeqStep&j&c&J&LeftStep&Id&End).
change(Some(YeC0 storage)=Some p)in D;injection D as<-.
change(Some(YeBz storage)=Some q)in E;injection E as<-.
change(Some(YeBq storage)=Some j)in J;injection J as<-;subst c.
pose proof(YeCH(YeBq storage)(YeBy storage)_ _ ltac:(intro Eq;destruct storage;discriminate Eq)LeftStep)as Same;subst b.
pose proof(YeCI(YeBx storage)(YeBz storage)_ _ ltac:(discriminate)SeqStep)as GuardRun.
pose proof(YJ _ _(YJ _ _ C _ _ Enter)_ _ X)as Cx.
destruct(Yl0 _ _ _ _ _ _ _ _ x a(proj1(removal_route_checked storage))Cx Bind)as(body&ls&rt&val&u&Ent&Get& ->).
pose proof Ent as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite Cx,get_decl in Look.
cbn[extra.OPT_MMAP]in Args;destruct(eval x(YeBu storage))as[tv|]eqn:T in Args;[|discriminate Args];destruct(eval x(YeBv storage))as[kv|]eqn:K in Args;[injection Args as<-|discriminate Args].
destruct(_&&_)%bool eqn:B in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in B as(_&S);apply bool_decide_spec in S;inversion S as[|? ? ? ? Ty Rest];subst;inversion Rest as[|? ? ? ? Ky _];subst.
destruct tv as[[tab]| |];try discriminate Ty;destruct kv as[[key]| |];try discriminate Ky.
lazymatch type of Get with evaluate(_,?en)=_=>set(get:=en)in*end.
lazymatch type of GuardRun with evaluate(_,?choice)=_=>set(bound:=choice)in*end.
assert(Row:FLOOKUP(locals bound)(YeBt storage)=Some val)by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence);destruct(YLQ get u val Get)as[Missing|(st&v&Site&Value&Hit)];rewrite evaluate_eqn in GuardRun;cbn[YeBx evaluate_body eval]in GuardRun;rewrite Row in GuardRun.
+rewrite Missing in GuardRun;change(evaluate(YeBw,bound)=(None,caller))in GuardRun.
unfold YeBw in GuardRun;rewrite(evaluate_eqn(panLang.Return _))in GuardRun;discriminate GuardRun.
+rewrite Hit in GuardRun;change(evaluate(Skip,bound)=(None,caller))in GuardRun;rewrite evaluate_eqn in GuardRun;injection GuardRun as<-.
rewrite Hit in Row.
cbn[eval]in Read;rewrite Row in Read;change(Some v=Some(ValWord ptr))in Read;injection Read as ->.
rewrite Hit in*;exists x,get,u,tab,key;split;[exact X|split;[exact T|split;[exact K|split;[eapply reached_child;[exact X|unfold YeC1;eapply bound_run;exact Ent]|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[eassumption|]]]].
exact(Ywu get u _(YJ _ _(YJ _ _ C _ _ Enter)_ _ X)ltac:(eassumption)).
Qed.
End Qaup.
Module Qauq.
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
Import Qdc QN QT QJ Qaf QU QdV QaW QcC Qav Qaq QbV.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition account_change_args off width:list(exp 64):=[loc "addr";Const(n2w off);Const(n2w width);loc "idx"].
Definition account_change_call off width:=Call(Some(None,None))(strlit "bal_remove_change")(account_change_args off width).
Definition YeCK(p:prog 64):=match p with|DecCall _ _ f _(Seq(If _ _ _) (Seq(Call _ g _) (panLang.Return _)))=>bool_decide(f=strlit "htab_get" /\g=strlit "bal_list_remove_idx") |_=>false end.
Definition YeCL(f:funname):=bool_decide(f=strlit "bal_remove_change").
Definition YeCM off width:=(off=16/\width=40) \/(off=24/\width=16) \/(off=32/\width=24).
Example change_origins:forallb(Yrn YeCK YeCL)(functions guestAst)=true/\ forallb(YaF(Yip YeCK(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example change_calls:YeM(QdV.invokes_name(strlit "bal_remove_change"))Yba= [account_change_call 16 40;account_change_call 24 16;account_change_call 32 24].
Proof. vm_compute;reflexivity. Qed.
Theorem YeCN {F}(before en:state 64 F):code before=Yi ->reached Yba before(Yh guestFn_bal_remove_change)en ->exists off width,YeCM off width/\Ya en(strlit "which")(n2w off) /\Ya en(strlit "esz")(n2w width).
Proof.
intros C At;destruct change_origins as(D&Parents).
destruct(Ygi YeCK(fun _=>false)YeCL D Parents Yba before en _ C eq_refl eq_refl At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Mark:QdV.invokes_name(strlit "bal_remove_change")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(Yc3 _ _ _ _ _ C Visit Mark)as Member;rewrite change_calls in Member.
assert(Caller:exists off width,YeCM off width/\site=account_change_call off width).
{ destruct Member as[<-|[<-|[<-|[]]]];[exists 16,40|exists 24,16|exists 32,24];unfold YeCM;intuition. }
destruct Caller as(off&width&Shape& ->);change(strlit "bal_remove_change"=strlit "bal_remove_change" /\account_change_args off width=args)in Here;destruct Here as[_<-].
assert(Decl:FLOOKUP Yi(strlit "bal_remove_change")=Some([(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_remove_change,One)))by(vm_compute;reflexivity).
cbn[account_change_args extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals caller)(strlit "addr"))in A;[|discriminate A];destruct(FLOOKUP(locals caller)(strlit "idx"))in A;[injection A as<-|discriminate A].
unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Visit),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
exists off,width;split;[exact Shape|split;reflexivity].
Qed.
End Qauq.
Module Qaur.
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
Import Qaug Qdc QaDt QaX QG QbV QJ Qaf QN QT QU Qab.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaO Qaup QZ Q47 Qauq QbH QeR Qtw.
Lemma YeCO {F}storage(x caller:state 64 F)k:k<>YeBt storage ->code x=Yi ->follows_route YeC2(YeC1 storage)x(YeBq storage)caller ->FLOOKUP(locals caller)k=FLOOKUP(locals x)k.
Proof.
intros Different C(p&a&D&Bind&q&b&E&Step&j&c&J&LeftStep&Id&End).
change(Some(YeC0 storage)=Some p)in D;injection D as<-.
change(Some(YeBz storage)=Some q)in E;injection E as<-.
change(Some(YeBq storage)=Some j)in J;injection J as<-;subst c.
pose proof(YeCH(YeBq storage)(YeBy storage)_ _ ltac:(intro Eq;destruct storage;discriminate Eq)LeftStep)as Same;subst b.
pose proof(YeCI(YeBx storage)(YeBz storage)_ _ ltac:(discriminate)Step)as Run.
rewrite(Ybf k(YeBx storage)eq_refl _ _ _ Run Logic.I).
destruct(Yl0 _ _ _ _ _ _ _ _ x a(proj1(removal_route_checked storage))C Bind)as(body&ls&rt&val&u&Ent&Get& ->).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YeCP {F}(start before caller:state 64 F)l w idx:code start=Yi ->reached QG.entry_call start Yba before ->reached Yba before(YeBq false)caller ->extra.OPT_MMAP(eval caller)(YeBp false)=Some[ValWord l;ValWord w;ValWord idx] ->exists ad off width,YeCM off width/\w=n2w width/\eval caller(RField 1(loc "m"))=Some(ValWord ad) /\Yl caller ad off=Word l.
Proof.
intros C Enter Here Args.
destruct(Ybl1 _ _ _ _ _ _ _ _(proj1(removal_route_checked false))(proj2(removal_route_checked false))C Enter Here)as(x&X&Path).
destruct(YeCN before x(YJ _ _ C _ _ Enter)X)as(off&width&Shape&O&W).
pose proof(YJ _ _(YJ _ _ C _ _ Enter)_ _ X)as Cx.
assert(Off:Ya caller(strlit "which")(n2w off)).
{ unfold Ya;rewrite(YeCO false x caller(strlit "which")ltac:(discriminate)Cx Path);exact O. }
assert(Width:Ya caller(strlit "esz")(n2w width)).
{ unfold Ya;rewrite(YeCO false x caller(strlit "esz")ltac:(discriminate)Cx Path);exact W. }
change(extra.OPT_MMAP(eval caller)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some[ValWord l;ValWord w;ValWord idx])in Args.
cbn[extra.OPT_MMAP]in Args;change(eval caller(loc "esz")=Some(ValWord(n2w width)))in Width;rewrite Width in Args.
destruct(eval caller(panLang.Load One _))as[v|]eqn:Read in Args;[|discriminate Args];destruct(eval caller(loc "idx"))in Args;[injection Args as -> <- _|discriminate Args].
destruct(Yb5l caller _ l Read)as(a&Addr&_&Cell).
destruct(YBt caller _ _ _ Addr)as(ad&delta&A&D&Eq).
change(eval caller(loc "which")=Some(ValWord(n2w off)))in Off;rewrite Off in D;injection D as<-;injection Eq as ->.
exists ad,off,width;auto 8.
Qed.
End Qaur.
Module Qaus.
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
Import Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import Qaf.
Import list.
Local Opaque guestAst.
Import Qeg QcC Qav Qaq QatS QbV QdV QaW Qaug Q47 Qat2.
Example vector_storage_removal_closed:forallb(YaF(YeC3 true)Ye7B)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeCQ root:List.In root Y20 ->excludes_site(Yip YeBr(fun _=>false))(fun _=>true)root=true/\YeBr root=false/\ excludes_site(YeC3 true)Ye7B root=true/\ List.Forall(fun p=>p=YeBq false)(collect_sites(QdV.invokes_name(strlit "bal_list_remove_idx"))root).
Proof. intros[<-|[<-|[<-|[<-|[]]]]];repeat split;try reflexivity;repeat constructor. Qed.
Theorem YeCR {F} root(before en:state 64 F):List.In root Y20 ->code before=Yi ->reached root before(Yh guestFn_bal_list_remove_idx)en ->exists caller l width idx,reached root before(YeBq false)caller/\ extra.OPT_MMAP(eval caller)(YeBp false)=Some[ValWord l;ValWord width;ValWord idx] /\ Ya en(strlit "l")l/\Ya en(strlit "esz")width/\Yj en=Yj caller.
Proof.
intros V C At;pose proof(YeCQ _ V)as(Safe&Off&NoStorage&Local);destruct removal_callers_checked as(D&Parents&Sites).
destruct(Ygi YeBr(fun _=>false)YeBs D Parents root before en _ C Safe Off At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Mark:QdV.invokes_name(strlit "bal_list_remove_idx")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(Yc3 _ _ _ _ _ C Visit Mark)as Member.
assert(Caller:site=YeBq false).
{ apply in_app_or in Member;destruct Member as[Own|Global].
- rewrite List.Forall_forall in Local;exact(Local site Own).
- assert(All:List.In site(YeM(QdV.invokes_name(strlit "bal_list_remove_idx"))Yba))by(apply in_or_app;right;exact Global).
assert(K:site=YeBq true \/site=YeBq false)by(destruct Sites as[S|S];rewrite S in All;destruct All as[<-|[<-|[]]];auto).
destruct K as[->|E];[|exact E].
pose proof(YaU(YeC3 true)Ye7B vector_storage_removal_closed root before _ caller C NoStorage Visit)as Abs;discriminate Abs. }
subst site;change(strlit "bal_list_remove_idx"=strlit "bal_list_remove_idx" /\YeBp false=args)in Here;destruct Here as[_<-].
assert(Decl:FLOOKUP Yi(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Visit),Decl in Look;destruct(_&&_)%bool eqn:B in Look;[injection Look as<- _|discriminate Look].
apply Bool.andb_true_iff in B as(_&Sh);apply bool_decide_spec in Sh.
inversion Sh as[|? a ? ? Ta R];subst;inversion R as[|? b ? ? Tb R2];subst;inversion R2 as[|? c ? tail Tc R3];subst;inversion R3;subst.
destruct a as[[l]| |];try discriminate Ta;destruct b as[[w]| |];try discriminate Tb;destruct c as[[i]| |];try discriminate Tc.
exists caller,l,w,i;repeat split;try assumption;reflexivity.
Qed.
End Qaus.
Module Qaut.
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
Import QaDt QaX QG QbV QJ Qaf QN QT QwA Qab.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaup QZ Q47 QY Qaur Qaus Qat2 Qatd QqE Qata Qarm Qvd QaP Qad.
Theorem YeCS {F} root(start merge before en:state 64 F)frame:List.In root Y20 ->code start=Yi ->reached QG.entry_call start Yba merge ->reached Yba merge root before -> (forall x,reached root before(YeC1 false)x ->Ye8a x frame) ->reached root before(Yh guestFn_bal_list_remove_idx)en ->Ye3W en frame.
Proof.
intros V C Start Enter Directory Here.
pose proof(YJ _ _ C _ _ Start)as Cm;pose proof(YJ _ _ Cm _ _ Enter)as Cb.
destruct(YeCR root before en V Cb Here)as(caller&l&w&idx&Visit&Args&L&W&Frame).
destruct(YeCP start merge caller l w idx C Start(reached_trans _ _ _ _ _ _ Enter Visit)Args)as(ad&off&width&Shape& -> &Read&Cell).
assert(Scope:scope_route YeC2(YeC3 false)root)by(destruct V as[<-|[<-|[<-|[<-|[]]]]];vm_compute;repeat split;reflexivity).
destruct(YeCJ root false start before caller ad Scope C(reached_trans _ _ _ _ _ _ Start Enter)Visit Read)as(x&get&ret&tab&addr&Site&T&K&At&Te&Ke&Pre&Run&Post).
destruct(Directory x Site)as(hp&accounts&key&segments&regions&H&A&Hi&Lo&Name&Key&I&Bounds&Query&Fit&Bound&Away).
change(FLOOKUP(globals x)(strlit "bal_accounts")=Some(ValWord tab))in T;rewrite Name in T;injection T as<-.
destruct(Ye8V x hp accounts 20 24 segments(fun u=>YGZ u regions)I)as(Layout&Values).
assert(Rows:YpR get accounts(YGZ x regions))by(change(YpR(Yj get)accounts(YGZ x regions));rewrite Pre;exact Values).
destruct(YNP get ret accounts addr ad _(YJ _ _ Cb _ _ At)Te Ke Rows Run)as(Bal&Nonce&Code).
assert(Field:YL8 x regions ad off width)by(destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];assumption).
change(Yl(Yj caller)ad off=Word l)in Cell;rewrite Post in Cell.
destruct(Ye3z x regions ad off width l hp frame Field Cell Bound Away)as(data&n&cap&Before&List).
assert(Same:Yj en=Yj x)by(congruence).
change(YCQ(Yj x)l data hp n cap width frame)in List;rewrite<-Same in List.
destruct List as((Data&Count&Capacity) &Nn&Positive&Nonzero&Fits&Apart).
exists l,data,n,width;split;[exact L|split;[exact W|split;[exact Data|split;[exact Count|split;[exact Nonzero|split]]]]].
- destruct Shape as[(_& ->)|[(_& ->)|(_& ->)]];vm_compute;reflexivity.
- split;[pose proof(w2n_lt Yy);nia|].
intros a Own;destruct(Apart a Own)as(_&Sep&Different);split;[apply Different;cbn;auto|].
unfold Qvd.outside_bytes in Sep;destruct Sep;[left;assumption|right;nia].
Qed.
End Qaut.
Module Qauu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl QJ Qab QT Qag Qd2 QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qaru QOZ Qeg QaP Qag QauQ QmE Qb2 Qas.
Definition YeCT bs tx cell pins members r x:=active_record_cells bs tx members x \/YFD tx cell pins x \/YE2 r x.
Definition YeCU:=Eval vm_compute in call_closure 5000[] (map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]).
Definition YeCV f:=existsb(fun k=>bool_decide(k=f))YeCU.
Example vector_index_closed:forallb(Qag.entry_ok(Yag false)YeCV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qauu.
Module Qauv.
Import Qas.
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
Import QaX Qad.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qhf QbY Qab Qbh Qau Qfw Qa0 QbG QcP Qa8.
Import alignment.
Import Qfw QqE Qate Qat Qatf QLi QaP.
Theorem YeCW {F}(en:state 64 F)hp tab key segments regions frame bs pl rows n bo arr tx log builder old fresh:Ye8f en hp tab segments regions ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 ->Yxm en bs pl rows n bo arr tx log builder key 20 ->List.Forall2(YaV en bs)(block_rows++[YaJ])old ->List.Forall2(YaV en tx)tx_rows fresh ->Yd6 en hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) -> (forall r b len,List.In r fresh ->YV r b len ->YxO segments b len) -> (forall x,cells frame x ->exists b len,segments b len/\YC b len x) -> (forall x,cells frame x ->forall b len,regions b len ->Qvd.outside_bytes x b len) ->Ye8c en frame.
Proof.
intros(H&Name&Base&I&Bounds&Resident)Align(Low&High)Key Fit Words Bl Tx Gr Arrays Covered Away.
exists hp,tab,key,segments,regions;split;[exact H|split;[exact Align|split;[exact High|split;[exact Low|split;[exact Name|split;[exact Key|split;[exact I|split;[exact Bounds|split]]]]]]]].
- intros x Q;destruct(Words hp old fresh Bl Tx Gr x Q)as(r&b&len&R&Seg&Cell).
destruct(Arrays r b len R Seg)as(base&size&Known&Lower&Upper);exists base,size;split;[exact Known|unfold YC in*;lia].
- split;[exact Fit|split;[|exact(conj Away Covered)]].
intros x Own;destruct(Covered x Own)as(b&len&R&Cell);specialize(Bounds b len R);unfold YC in Cell;lia.
Qed.
End Qauv.
Module Qauw.
Import Qas Qaa.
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
Import QaX Qad.
Import SourceSemantics.
Import Qbl QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qhf QbY Qab Qbh Qau Qfw QbO Qa0 Qa8 Qat.
Import alignment.
Import QcP QbG QbC QcX.
Import alignment.
Import Qbb Ql5 QcA Qf5 QLi QdB QeN QOZ QVf Qauu Qauv Qate QaP QatE.
Lemma YeCX {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones cell pins a:Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->YcL segments records zones tx 72 ->YcL segments records zones cell 8 ->w2n tx+72<=w2n hp ->Y4h pins ->Ywf s tx pins ->YFD tx cell pins a ->exists b len,YcL segments records zones b len/\YC b len a.
Proof.
intros(os&fs&B&Y&Group&Sep)Tx Cell Fit Off Pins[->|[->|(offset&tab&In& [->| ->])]].
- exists cell,8;split;[exact Cell|unfold YC;lia].
- exists tx,72;split;[exact Tx|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- pose proof(Ye4X offset(Off offset tab In))as Room.
exists tx,72;split;[exact Tx|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- pose proof(Off offset tab In)as Field.
apply in_map_iff in Field as(row&Offset&R).
destruct(Ybq s tx tx_rows fs row Y R)as(pre&item&post&Cut&Slot&_).
pose proof(proj2(proj1(Pins offset tab In)))as At.
rewrite<-Offset,(proj2 Slot)in At;injection At as<-.
assert(Member:List.In item(os++fs))by(apply in_or_app;right;rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(Seg:YV item(Yq item)88)by(left;auto).
exists(Yq item),88;split;[exact(Sep item Member _ _ Seg)|].
pose proof(Ydo s hp item _ _(proj1(proj1 Group item Member))Seg)as(_&End).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem YeCY {F}(s:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder cell pins old fresh r key:YcW s hp directory segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->YcL segments records zones bs 80 ->YcL segments records zones tx 72 ->YcL segments records zones cell 8 ->YuV segments records zones r ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->w2n tx+72<=w2n hp ->Y4h pins ->Ywf s tx pins ->Ya s(strlit "addr")key ->w2n key+20<=dimword 64 ->Yxm s bs pl rows n bo arr tx log builder key 20 ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) ->Ye8c s(Y8Y(YeCT bs tx cell pins(old++fresh)r)(memory s)).
Proof.
intros Dir Snapshot Block Tx Cell Index Align Bound Fit Off Pins Addr AddrFit Key B Y Group.
pose proof Snapshot as(os&fs&O&Fs&Both&Sep).
destruct(YqU s hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B Y Group)as(<- & <-).
set(frame:=Y8Y(YeCT bs tx cell pins(os++fs)r)(memory s)).
assert(Geometry:forall a,cells frame a ->exists b len,YcL segments records zones b len/\YC b len a).
{ intros a[[Bcell|[Tcell|(q&b&len&R&Seg&C)]]|[Pin|(b&len&Seg&C)]].
- exists bs,80;auto.
- exists tx,72;auto.
- exists b,len;exact(conj(Sep q R b len Seg)C).
- exact(YeCX s hp bs pl rows n bo arr tx log builder segments records zones cell pins a Snapshot Tx Cell Fit Off Pins Pin).
- exists b,len;exact(conj(Index b len Seg)C). }
refine(YeCW s hp directory key segments(YMr records zones)frame bs pl rows n bo arr tx log builder os fs(Ye8h s hp directory segments records zones Dir)Align Bound Addr AddrFit Key O Fs Both _ _ _).
- intros peer b len In S;assert(R:List.In peer(os++fs))by(apply in_or_app;right;exact In);exact(proj1(Sep peer R b len S)).
- intros a A;destruct(Geometry a A)as(b&len&P&C);exact(proj1(YeA2 segments records zones b len a P C)).
- intros a A;destruct(Geometry a A)as(b&len&P&C);exact(proj2(YeA2 segments records zones b len a P C)).
Qed.
End Qauw.
Module Qaux.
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
Import QEG Qag.
Local Opaque guestAst.
Import QCh QG Qcw Qat Qac QatW Qata QdB QauD Qiy.
Theorem YeCZ {F}(start s t:state 64 F)hp tab segments records zones key ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->YcW s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key -> (forall a,YcM key 20 a ->exists b len,segments b len/\YC b len a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists stop more rs zs,aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\rs ptr/\ (forall b len,segments b len ->more b len) /\Y9C s t segments/\Yp1 hp segments records zones more rs zs/\YcW t stop tab more rs zs.
Proof.
intros M Base Enter(H&Name&Floor&Bounds&Index&Lists)Al High Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye8V s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout&_).
pose proof(Ye8R s tab hp Ms Layout)as Low.
destruct(Ye9V start s t hp tab key ptr segments records zones M Base Enter H Al High ltac:(unfold sourceBase in Low;lia)Name Key Index Lists Bounds Query Fit Run)as(stop&more&rs&zs&Ptr&Align&Grow&Ext&Sized&Next&Post&Member&Progress&Kept).
exists stop,more,rs,zs;split;[exact Align|split;[exact Grow|split;[exact Member|split;[exact Ext|split;[exact Kept|split;[exact Progress|]]]]]].
split;[exact Ptr|split;[|exact(conj Floor(conj Sized(conj Next Post)))]].
rewrite(Yap _ _(proj1 accounts_key_preserved)(Yh guestFn_bal_ensure_account,s)(proj1 Ms)eq_refl _ _ Run);exact Name.
Qed.
End Qaux.
Module Qauy.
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
Local Opaque guestAst.
Import QG Qcw Qat Qac QdB Qaux QlT Qfn Qdc Qbe Qiy.
Lemma bound_account_scalar {F}(s t mid:state 64 F)q key vs b ls rt val rv:extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_&&_)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Theorem YeCa {F}(start s t:state 64 F)q hp tab segments records zones key rv:let root:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]q in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->YcW s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key -> (forall a,YcM key 20 a ->exists b len,segments b len/\YC b len a) ->w2n key+20<=dimword 64 ->evaluate(root,s)=(Some(panSem.Return rv),t) ->exists caller last ptr stop more rs zs,reached QG.entry_call start q caller/\evaluate(q,caller)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ Ya caller(strlit "ad")ptr/\(forall x,x<>strlit "ad" ->FLOOKUP(locals caller)x=FLOOKUP(locals s)x) /\ aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\rs ptr/\Yp1 hp segments records zones more rs zs/\YcW caller stop tab more rs zs.
Proof.
intros root M Base Enter Dir Al Hi Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Enter Run)as(vs&b&ls&rt&val&mid&last&Args&Look&At&Call&Post&Tail&Exit&Tick).
destruct(bound_account_scalar s t mid q(strlit "ad")vs b ls rt val rv Args Look Call Run)as(ptr& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:YcW entry hp tab segments records zones)by(exact(YuU s entry hp tab segments records zones eq_refl Dir)).
destruct(YeCZ start entry mid hp tab segments records zones key ptr M Base At D Al Hi eq_refl Query Fit Call)as(stop&more&rs&zs&Align&Grow&Member&Ext&Kept&Progress&After).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
exists caller,last,ptr,stop,more,rs,zs;split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply YaT|split]]]].
- intros x N;unfold caller;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(conj Align(conj Grow(conj Member(conj Progress(YuU mid caller stop tab more rs zs eq_refl After))))).
Qed.
End Qauy.
Module Qauz.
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
Import QQ Qbb Qrl QaA QaP QJ Qbk Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import Qarr QBR QdB QatS Qdc Qdb QlT Q47 Qaug Qao Qbk QaA Qtw QeR.
Lemma YeCb {F}(s t:state 64 F)hp tab segments records zones k ad idx rv:mapped s ->YcW s hp tab segments records zones ->records ad ->eval s(RField 1(loc "m"))=Some(ValWord ad) ->Ya s(strlit "which")(n2w(Yvg k)) ->Ya s(strlit "esz")(n2w(Yuu k)) ->Ya s(strlit "idx")idx ->evaluate(YeBz false,s)=(Some(panSem.Return rv),t) ->YcW t hp tab segments records zones.
Proof.
intros M Dir A Read Off Width Id Run.
destruct(YdA _ _ _ _ _(Ynh(YeBq false)eq_refl)Run)as(u&Step&End).
destruct(Ydi s u None(strlit "bal_list_remove_idx")(YeBp false)Step)as(b&ls&sh&v&fin& (vs&Args&Look&Tick) &Call&Frame&Local).
change(extra.OPT_MMAP(eval s)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "esz")=Some(ValWord(n2w(Yuu k))))in Width;change(eval s(loc "idx")=Some(ValWord idx))in Id;rewrite Width,Id in Args.
destruct(eval s(panLang.Load One _))as[out|]eqn:E in Args;[|discriminate];injection Args as<-.
destruct(Yg4 _ _ _ E)as(l& ->).
destruct(Yb5l s _ l E)as(a&Addr&_&Cell);destruct(YBt s _ _ _ Addr)as(p&delta&P&D&Eq).
rewrite Read in P;injection P as<-;change(eval s(loc "which")=Some(ValWord(n2w(Yvg k))))in Off;rewrite Off in D;injection D as<-;injection Eq as ->.
assert(Decl:FLOOKUP Yi(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(Ye9Z entry fin hp tab segments records zones ad k l v(YuU s entry hp tab segments records zones eq_refl Dir)A Cell M eq_refl eq_refl Call)as Final.
change(evaluate(panLang.Return(Const(n2w 0)),u)=(Some(panSem.Return rv),t))in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exact(YuU fin(empty_locals u)hp tab segments records zones Frame Final).
Qed.
End Qauz.
Module Qav0.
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
Import QQ Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Import QwA.
Local Opaque guestAst.
Import Qarr QBR QdB QatS Qac Qdc Qdb Qfn QlT Q47 Qao Qauz QwA QGI Qab Qata.
Theorem YeCc {F}(s t:state 64 F)hp tab segments records zones k key idx rv:mapped s ->YcW s hp tab segments records zones ->Ya s(strlit "addr")key ->Ya s(strlit "which")(n2w(Yvg k)) ->Ya s(strlit "esz")(n2w(Yuu k)) ->Ya s(strlit "idx")idx ->evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->YcW t hp tab segments records zones.
Proof.
intros M Dir Key Off Width Id Run;pose proof Dir as(H&Name&Floor&Bounds&Index&Lists).
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root(YeC1 false)s)Run)as(vs&b&ls&rt&val&z&last&Args&Look&GetAt&Call&At&Tail&Exit&Tick).
cbn[YeBu YeBv extra.OPT_MMAP loc eval]in Args;rewrite Name,Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(get:=en)in*end.
pose proof(Ywu get z _(proj1 M)Call)as Fr.
destruct(YLQ _ _ _ Call)as[->|(st&v&Site&LoadedValue& ->)].
- lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn[YeBt set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[YeC0 evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YeBx false))in Tail;cbn[YeBx YeBt YeBw evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(Const(n2w 0)),entry)with|(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YeBz false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-.
apply(YuU s t hp tab segments records zones);[rewrite Exit;exact Fr|exact Dir].
- destruct(Yg4 _ _ _ LoadedValue)as(ad& ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord ad]))by(unfold entry;cbn[YeBt set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[YeC0 evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YeBx false))in Tail;cbn[YeBx YeBt YeBw evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(Skip,entry)with|(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YeBz false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn Skip)in Tail;change(evaluate(YeBz false,entry)=(Some(panSem.Return rv),last))in Tail.
destruct(Ye8V s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout&Values).
pose proof(YNP get z tab key ad records(proj1 M)eq_refl eq_refl Values Call)as A.
assert(Local:forall x,x<>strlit "m" ->FLOOKUP(locals entry)x=FLOOKUP(locals s)x)by(intros x N;unfold entry;cbn[YeBt set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
apply(YuU last t hp tab segments records zones Exit).
refine(YeCb entry last hp tab segments records zones k ad idx rv(path_mapped _ _ _ _ M At) (YuU s entry hp tab segments records zones Fr Dir)A _ _ _ _ Tail).
+cbn[eval loc];rewrite Row;reflexivity.
+unfold Ya;rewrite Local by discriminate;exact Off.
+unfold Ya;rewrite Local by discriminate;exact Width.
+unfold Ya;rewrite Local by discriminate;exact Id.
Qed.
End Qav0.
Module Qav1.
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
Import QN QT QU QZ Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qax QQ Qad Qbb Qrl QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import Qat Qarr QBR QdB QatS QlT Qauy Qac Qcw Qdc Qef Qdb.
Definition account_row_pair kind k:=(kind=BalanceRow/\k=BalanceList) \/(kind=CodeRow/\k=CodeList).
Import Qiy.
Lemma account_row_returned_list {F}kind k(s t:state 64 F)ptr rv:account_row_pair kind k ->Ya s(strlit "ad")ptr ->evaluate(Y6D kind,s)=(Some(panSem.Return rv),t) ->exists l,eval s(Ye8G kind)=Some(ValWord l) /\Yl s ptr(Yvg k)=Word l.
Proof.
intros Pair Ad Run;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&mid&last&Args&Rest).
change(extra.OPT_MMAP(eval s)[Ye8G kind;Const(n2w(row_width kind));loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Ye8G kind))as[v|]eqn:E;[|discriminate].
destruct Pair as[(-> & ->)|(-> & ->)];destruct(Yg4 _ _ _ E)as(l& ->);exists l;split;[reflexivity| |reflexivity|].
all:destruct(YMJ s _ _ l E)as(p&P&Cell);unfold Ya in P;rewrite Ad in P;injection P as<-;exact Cell.
Qed.
Theorem YeCd {F}kind k(start s t:state 64 F)hp tab segments records zones key idx rv:account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh(Ye8F kind))s ->YcW s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key -> (forall a,YcM key 20 a ->exists b len,segments b len/\YC b len a) ->w2n key+20<=dimword 64 ->Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Yh(Ye8F kind),s)=(Some(panSem.Return rv),t) ->exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy/\Yp1 hp segments records zones more rs zs/\YcW t stop tab more rs zs.
Proof.
intros Pair M Base At Dir Al High Key Query Fit I V Run.
assert(Body:Yh(Ye8F kind)=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](Y6D kind))by(destruct Pair as[(-> &_)|(-> &_)];reflexivity).
rewrite Body in At,Run.
destruct(YeCa start s t(Y6D kind)hp tab segments records zones key rv M Base At Dir Al High Key Query Fit Run)as(caller&last&ptr&mid&seg&rs&zs&Here&Tail&Exit&Ad&Locals&Align&Grow&Member&First&Next).
destruct(account_row_returned_list kind k caller last ptr rv Pair Ad Tail)as(l&Arg&Cell).
assert(Id:Ya caller(strlit "idx")idx)by(unfold Ya;rewrite Locals by discriminate;exact I).
assert(Values:row_values kind caller).
{ destruct Pair as[(-> &_)|(-> &_)].
- destruct V as(w&Val&Ty);exists w;rewrite Locals by discriminate;auto.
- destruct V as(c&len&C&L);exists c,len;unfold Ya;rewrite !Locals by discriminate;auto. }
destruct(Ye9X kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity) (path_mapped _ _ _ _ M Here)(proj2 Grow)Arg Id Values Tail)as(stop&more&fresh&Room&Second&End).
exists stop,more,rs,fresh;split;[lia|split;[eapply Ye9I;[exact(proj1 Grow)|exact First|exact Second]|]];exact(YuU last t stop tab more rs fresh Exit End).
Qed.
End Qav1.
Module Qav2.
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
Import QN QT QU Qa1 Qa6 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbb Qrl QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhl QaT.
Local Opaque guestAst.
Import Qat QBR QdB QatS QlT Qauy Qac Qcw Qef Qdb Qbe Qarr QaM Qiy.
Theorem YeCe {F}(start s t:state 64 F)hp tab segments records zones key idx val rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_add_nonce_change)s ->YcW s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key -> (forall a,YcM key 20 a ->exists b len,segments b len/\YC b len a) ->w2n key+20<=dimword 64 ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Yh guestFn_add_nonce_change,s)=(Some(panSem.Return rv),t) ->exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy/\Yp1 hp segments records zones more rs zs/\YcW t stop tab more rs zs.
Proof.
intros M Base At Dir Al High Key Query Fit I V Run.
destruct(YeCa start s t _ hp tab segments records zones key rv M Base At Dir Al High Key Query Fit Run)as(caller&last&ptr&mid&seg&rs&zs&Here&Tail&Exit&Ad&Locals&Align&Grow&Member&First&Next).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&Read&Rest& ->);destruct(Yg4 _ _ _ Read)as(l& ->).
destruct(YMJ caller _ _ l Read)as(p&P&Cell);unfold Ya in P;rewrite Ad in P;injection P as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(scan:=st)in*end.
assert(Same:Yj scan=Yj caller)by reflexivity.
assert(D:YcW scan mid tab seg rs zs)by(exact(YuU caller scan mid tab seg rs zs Same Next)).
assert(Id:Ya scan(strlit "idx")idx/\Ya scan(strlit "new_nonce")val).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,!Locals by discriminate;auto. }
destruct(Ye9Y scan u mid tab seg rs zs ptr l idx val rv D Member Cell(path_mapped _ _ _ _ M Here)(proj2 Grow)(YaT _ _ _)(proj1 Id)(proj2 Id)Rest)as(stop&more&fresh&Room&Second&End).
exists stop,more,rs,fresh;split;[lia|split;[eapply Ye9I;[exact(proj1 Grow)|exact First|exact Second]|]].
apply(YuU u t stop tab more rs fresh);[rewrite Exit;reflexivity|exact End].
Qed.
End Qav2.
Module Qav3.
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
Import Qdc QN QT QJ Qaf QcC Qav QbV.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition account_change_args off width:list(exp 64):=[loc "addr";Const(n2w off);Const(n2w width);loc "idx"].
Definition account_change_call off width:=Call(Some(None,None))(strlit "bal_remove_change")(account_change_args off width).
Import Qauq QatS.
Definition YeCf(p:prog 64):N:=match p with|DecCall _ One f _(DecCall _ One g[panLang.Load _ _;Const w;_]_)=>if bool_decide(f=strlit "bal_ensure_account" /\g=strlit "lst_upsert_idx")then if bool_decide(w=n2w 40)then 1 else if bool_decide(w=n2w 24)then 2 else 0 else 0|DecCall _ One f _(Dec n _(panLang.Load _ _) (Dec _ _ _(Dec _ _ _ _)))=>if bool_decide(f=strlit "bal_ensure_account" /\n=strlit "l")then 3 else 0|_=>if YeCK p then 4 else 0 end.
Definition YeCg(body p:prog 64):=negb(YeCf p=?0) &&(YeCf p=?YeCf body).
Definition YeCh(name:funname)(body:prog 64):=forallb(Yrn(YeCg body)(fun f=>bool_decide(f=name)))(functions guestAst) &&forallb(YaF(Yip(YeCg body)(fun _=>false))(fun _=>true))(functions guestAst) &&excludes_site(Yip(YeCg body)(fun _=>false))(fun _=>true)Yba&&negb(YeCg body Yba) &&YeCg body body.
Example vector_origin_checks:YeCh(strlit "add_balance_change")(Yh guestFn_add_balance_change)=true/\ YeCh(strlit "add_nonce_change")(Yh guestFn_add_nonce_change)=true/\ YeCh(strlit "add_code_change")(Yh guestFn_add_code_change)=true/\ YeCh(strlit "bal_remove_change")(Yh guestFn_bal_remove_change)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeCi {F}name body(before en:state 64 F):YeCh name body=true ->code before=Yi ->reached Yba before body en ->exists vs ls rt,lookup_code Yi name vs=Some(body,(ls,rt)) /\locals en=ls.
Proof.
intros Check C At;unfold YeCh in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((D&Parents) &Safe) &Off) &Yes);apply negb_true_iff in Off.
destruct(Ygi(YeCg body)(fun _=>false)(fun f=>bool_decide(f=name))D Parents Yba before en body C Safe Off At Yes)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn;exists vals,ls,rt;rewrite(YJ _ _ C _ _ Visit)in Look;auto.
Qed.
End Qav3.
Module Qav4.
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
Import QN QT QJ QU QbV.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QatS Qav3 QbL.
Import list.
Ltac vector_lookup_types Look Locals Decl:=revert Locals;unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool eqn:OK in Look;[|discriminate Look];apply Bool.andb_true_iff in OK as[_ Rel];apply bool_decide_spec in Rel;repeat match type of Rel with list.LIST_REL _(_::_)_=>inversion Rel;subst;clear Rel;match goal with H:list.LIST_REL _ _ _|-_=>rename H into Rel end end;inversion Rel;subst;clear Rel;injection Look as<-;let Loc:=fresh in intro Loc;unfold Ya;rewrite Loc;cbn[snd]in*;repeat match goal with H:One=shape_of ?x|- _=>destruct(YfD x(eq_sym H))as[? ->];clear H end.
Lemma YeCj {F}(before en:state 64 F):code before=Yi ->reached Yba before(Yh guestFn_add_balance_change)en ->exists key idx,Ya en(strlit "addr")key/\Ya en(strlit "idx")idx/\row_values BalanceRow en.
Proof.
intros C At;destruct(YeCi _ _ before en(proj1 vector_origin_checks)C At)as(vs&ls&rt&Look&Locals).
assert(Decl:FLOOKUP Yi(strlit "add_balance_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])],(Yh guestFn_add_balance_change,One)))by(vm_compute;reflexivity).
unfold row_values;vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma YeCk {F}(before en:state 64 F):code before=Yi ->reached Yba before(Yh guestFn_add_nonce_change)en ->exists key idx val,Ya en(strlit "addr")key/\Ya en(strlit "idx")idx/\Ya en(strlit "new_nonce")val.
Proof.
intros C At;destruct(YeCi _ _ before en(proj1(proj2 vector_origin_checks))C At)as(vs&ls&rt&Look&Locals).
assert(Decl:FLOOKUP Yi(strlit "add_nonce_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)],(Yh guestFn_add_nonce_change,One)))by(vm_compute;reflexivity).
vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma YeCl {F}(before en:state 64 F):code before=Yi ->reached Yba before(Yh guestFn_add_code_change)en ->exists key idx,Ya en(strlit "addr")key/\Ya en(strlit "idx")idx/\row_values CodeRow en.
Proof.
intros C At;destruct(YeCi _ _ before en(proj1(proj2(proj2 vector_origin_checks)))C At)as(vs&ls&rt&Look&Locals).
assert(Decl:FLOOKUP Yi(strlit "add_code_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_add_code_change,One)))by(vm_compute;reflexivity).
unfold row_values;vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma YeCm {F}(before en:state 64 F):code before=Yi ->reached Yba before(Yh guestFn_bal_remove_change)en ->exists key idx,Ya en(strlit "addr")key/\Ya en(strlit "idx")idx.
Proof.
intros C At;destruct(YeCi _ _ before en(proj2(proj2(proj2 vector_origin_checks)))C At)as(vs&ls&rt&Look&Locals).
assert(Decl:FLOOKUP Yi(strlit "bal_remove_change")=Some([(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_remove_change,One)))by(vm_compute;reflexivity).
vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
End Qav4.
